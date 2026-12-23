/-
Perturbations of the two parts of a bare map.
-/
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.Value.Basic
import Canon.Lemmas.BareCurves.Value.Parts
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# Products of perturbations

A bare map has a part in an open and closed set and a part in the complement.  Two perturbations
give a third one, which perturbs the first part by the first one and the second part by the second.

## Main definition

* `BareCurves.splitFamily hJ hσ hU Λ₁ Λ₂`: the product of the perturbations `Λ₁` and `Λ₂`.
-/

open Filter Function Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

attribute [local instance] StatementNotions.OpenModuli.borderedRiemannSurface_opens

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  {L : Set X}

/-- Near a given map the same points are sent into an open and closed set. -/
theorem eventually_apply_mem_iff (u : BareMap L) {U : Set X} (hU : IsClopen U)
    {P : Finset u.carrier} {O : Set u.carrier} (hO : IsOpen O) (hPO : ↑P ⊆ O) :
    ∀ᶠ q in nearly σ J u P, ∀ p ∉ O, q.1.toFun (q.2 p) ∈ U ↔ u.toFun p ∈ U := by
  have hA := hU.preimage u.continuous_toFun
  let V : Set (u.carrier × X) := (u.toFun ⁻¹' U) ×ˢ U ∪ (u.toFun ⁻¹' U)ᶜ ×ˢ Uᶜ
  have hV : IsOpen V := (hA.isOpen.prod hU.isOpen).union
    (hA.compl.isOpen.prod hU.compl.isOpen)
  have huV (p : u.carrier) : (p, u.toFun p) ∈ V := by
    by_cases h : u.toFun p ∈ U
    · exact .inl ⟨h, h⟩
    · exact .inr ⟨h, h⟩
  refine mem_of_superset (mem_inf_of_left ((hasBasis_approach u P).mem_of_mem (i := (O, V))
    ⟨⟨hO, hPO⟩, hV, huV⟩)) fun q hq p hp => ?_
  rcases hq.2.1 p hp with h | h
  · exact iff_of_true h.2 h.1
  · exact iff_of_false h.2 h.1

open Classical in
/-- The branches of the perturbation `Λ` for the part of a bare map in `U`. -/
def partBranch (Λ : StaticFamily σ J L) {U : Set X} (hU : IsClopen U) (u : BareMap L)
    (k : Fin Λ.number) (p : u.carrier) : EndoField E X := fun x =>
  if h : u.toFun p ∈ U ∧ x ∈ U then Λ.branch () (partIn u hU) k ⟨p, h.1⟩ x else J x

section Branch

variable (Λ : StaticFamily σ J L) {U : Set X} (hU : IsClopen U) (u : BareMap L)

theorem partBranch_of_mem {k : Fin Λ.number} {p : u.carrier} {x : X} (hp : u.toFun p ∈ U)
    (hx : x ∈ U) : partBranch Λ hU u k p x = Λ.branch () (partIn u hU) k ⟨p, hp⟩ x :=
  dif_pos ⟨hp, hx⟩

theorem partBranch_of_not {k : Fin Λ.number} {p : u.carrier} {x : X}
    (h : ¬(u.toFun p ∈ U ∧ x ∈ U)) : partBranch Λ hU u k p x = J x :=
  dif_neg h

theorem contMDiff_partBranch (hJ : IsAlmostComplexStructure J) (k : Fin Λ.number) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : u.carrier × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (partBranch Λ hU u k q.1 q.2) := by
  classical
  rintro ⟨p, x⟩
  let A : Opens u.carrier := ⟨u.toFun ⁻¹' U, hU.isOpen.preimage u.continuous_toFun⟩
  have hA : IsClopen ((A : Set u.carrier) ×ˢ U) := (hU.preimage u.continuous_toFun).prod hU
  by_cases h : (p, x) ∈ (A : Set u.carrier) ×ˢ U
  · let s : u.carrier → A := fun p' => if h' : u.toFun p' ∈ U then ⟨p', h'⟩ else ⟨p, h.1⟩
    have hs' (p' : u.carrier) (h' : u.toFun p' ∈ U) : s p' = ⟨p', h'⟩ := dif_pos h'
    have hs : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ s p := by
      refine (ContMDiffAt.subtypeVal_comp_iff A s p).1 (contMDiffAt_id.congr_of_eventuallyEq ?_)
      filter_upwards [A.isOpen.mem_nhds h.1] with p' hp'
      rw [comp_apply, hs' p' hp']
      rfl
    refine (((Λ.contMDiff () (partIn u hU) k) (s p, x)).comp (p, x)
      ((hs.comp (p, x) contMDiffAt_fst).prodMk contMDiffAt_snd)).congr_of_eventuallyEq ?_
    filter_upwards [hA.isOpen.mem_nhds h] with q hq
    refine congrArg (Bundle.TotalSpace.mk' _ _) ((partBranch_of_mem Λ hU u hq.1 hq.2).trans ?_)
    exact congrArg (fun p => Λ.branch () (partIn u hU) k p q.2) (hs' q.1 hq.1).symm
  · refine ((hJ.contMDiff x).comp (p, x) contMDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [hA.compl.isOpen.mem_nhds h] with q hq
    exact congrArg (Bundle.TotalSpace.mk' _ _) (partBranch_of_not Λ hU u hq)

theorem eventually_partBranch (hσ : σ.IsTamed J) {P : Finset u.carrier} {O : Set u.carrier}
    (hO : IsOpen O) (hPO : ↑P ⊆ O) {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in nearly σ J u P, ∃ π : Equiv.Perm (Fin Λ.number), ∀ k, ∀ p ∉ O, ∀ x ∈ K,
      IsWithin σ J ε x (partBranch Λ hU q.1 (π k) (q.2 p) x) (partBranch Λ hU u k p x) := by
  let P' : Finset (partIn u hU).carrier := P.preimage Subtype.val Subtype.val_injective.injOn
  have hP' (p : (partIn u hU).carrier) : p ∈ P' ↔ p.1 ∈ P := Finset.mem_preimage
  have h1 := Λ.continuity () (partIn u hU) P' (Subtype.val ⁻¹' O)
    (hO.preimage continuous_subtype_val) (fun p hp => hPO ((hP' p).1 hp)) K hK ε hε
  rw [nhds_discrete, pure_prod, eventually_map] at h1
  filter_upwards [eventually_apply_mem_iff u hU hO hPO,
    eventually_partIn hU hP' h1 hO hPO] with q hq ⟨ψ, ⟨π, hπ⟩, hψ⟩
  refine ⟨π, fun k p hp x hx => ?_⟩
  by_cases h : u.toFun p ∈ U ∧ x ∈ U
  · have h2 := hπ k ⟨p, h.1⟩ hp x hx
    have h3 : ψ ⟨p, h.1⟩ = ⟨q.2 p, (hq p hp).2 h.1⟩ := Subtype.ext (hψ ⟨p, h.1⟩ hp)
    rw [partBranch_of_mem Λ hU u h.1 h.2, partBranch_of_mem Λ hU q.1 ((hq p hp).2 h.1) h.2, ← h3]
    exact h2
  · rw [partBranch_of_not Λ hU u h, partBranch_of_not Λ hU q.1 fun h' =>
      h ⟨(hq p hp).1 h'.1, h'.2⟩]
    exact isWithin_self hσ ε x _

end Branch

/-- The branches for a part have the properties of the branches and of `J`. -/
theorem partBranch_induction {Λ : StaticFamily σ J L} {U : Set X} {hU : IsClopen U} {u : BareMap L}
    {x : X} {P : (TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) → Prop} (hJ : P (J x))
    (k : Fin Λ.number) (p : u.carrier) (h : ∀ v k p, P (Λ.branch () v k p x)) :
    P (partBranch Λ hU u k p x) := by
  by_cases hp : u.toFun p ∈ U ∧ x ∈ U
  · rw [partBranch_of_mem Λ hU u hp.1 hp.2]
    exact h _ _ _
  · rwa [partBranch_of_not Λ hU u hp]

open Classical in
/-- **The product** of two perturbations: the part of a bare map in `U` is perturbed by `Λ₁`, the
part outside `U` by `Λ₂`. -/
def splitFamily (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {U : Set X} (hU : IsClopen U)
    (Λ₁ Λ₂ : StaticFamily σ J L) : StaticFamily σ J L where
  number := Λ₁.number * Λ₂.number
  number_pos := Nat.mul_pos Λ₁.number_pos Λ₂.number_pos
  branch _ u k p := U.piecewise (partBranch Λ₁ hU u (finProdFinEquiv.symm k).1 p)
    (partBranch Λ₂ hU.compl u (finProdFinEquiv.symm k).2 p)
  comp_self _ u k p x := by
    by_cases h : x ∈ U
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact partBranch_induction (P := fun A => A.comp A = -ContinuousLinearMap.id ℝ _)
        (hJ.comp_self x) _ p fun v k p => Λ₁.comp_self () v k p x
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact partBranch_induction (P := fun A => A.comp A = -ContinuousLinearMap.id ℝ _)
        (hJ.comp_self x) _ p fun v k p => Λ₂.comp_self () v k p x
  contMDiff _ u k q := by
    by_cases h : q.2 ∈ U
    · refine (contMDiff_partBranch Λ₁ hU u hJ (finProdFinEquiv.symm k).1 q).congr_of_eventuallyEq ?_
      filter_upwards [(hU.isOpen.preimage continuous_snd).mem_nhds h] with q hq
      exact congrArg (Bundle.TotalSpace.mk' _ _) (piecewise_eq_of_mem _ _ _ hq)
    · refine (contMDiff_partBranch Λ₂ hU.compl u hJ
        (finProdFinEquiv.symm k).2 q).congr_of_eventuallyEq ?_
      filter_upwards [(hU.compl.isOpen.preimage continuous_snd).mem_nhds h] with q hq
      exact congrArg (Bundle.TotalSpace.mk' _ _) (piecewise_eq_of_notMem _ _ _ hq)
  exists_support := by
    obtain ⟨K₁, hK₁, hL₁, h₁⟩ := Λ₁.exists_support
    obtain ⟨K₂, hK₂, hL₂, h₂⟩ := Λ₂.exists_support
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, hL₁.union_left hL₂, fun _ u k p x hx => ?_⟩
    rw [mem_union, not_or] at hx
    by_cases h : x ∈ U
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact partBranch_induction (P := fun A => A = J x) rfl _ p fun v k p => h₁ () v k p x hx.1
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact partBranch_induction (P := fun A => A = J x) rfl _ p fun v k p => h₂ () v k p x hx.2
  continuity _ u P O hO hPO K hK ε hε := by
    rw [nhds_discrete, pure_prod, eventually_map]
    filter_upwards [eventually_partBranch Λ₁ hU u hσ hO hPO hK hε,
      eventually_partBranch Λ₂ hU.compl u hσ hO hPO hK hε] with q ⟨π₁, h₁⟩ ⟨π₂, h₂⟩
    refine ⟨finProdFinEquiv.symm.trans ((π₁.prodCongr π₂).trans finProdFinEquiv), fun k p hp x hx =>
      ?_⟩
    rw [Equiv.trans_apply, Equiv.trans_apply, finProdFinEquiv.symm_apply_apply]
    by_cases h : x ∈ U
    · rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ h]
      exact h₁ _ p hp x hx
    · rw [piecewise_eq_of_notMem _ _ _ h, piecewise_eq_of_notMem _ _ _ h]
      exact h₂ _ p hp x hx

section Solutions

variable {hJ : IsAlmostComplexStructure J} {hσ : σ.IsTamed J} {U : Set X} {hU : IsClopen U}
  {Λ₁ Λ₂ : StaticFamily σ J L} {u : BareMap L}

open Classical in
theorem splitFamily_branch_of_mem {k : Fin (splitFamily hJ hσ hU Λ₁ Λ₂).number} {p : u.carrier}
    {x : X} (hx : x ∈ U) : (splitFamily hJ hσ hU Λ₁ Λ₂).branch () u k p x =
      partBranch Λ₁ hU u (finProdFinEquiv.symm k).1 p x :=
  piecewise_eq_of_mem _ _ _ hx

open Classical in
theorem splitFamily_branch_of_notMem {k : Fin (splitFamily hJ hσ hU Λ₁ Λ₂).number} {p : u.carrier}
    {x : X} (hx : x ∉ U) : (splitFamily hJ hσ hU Λ₁ Λ₂).branch () u k p x =
      partBranch Λ₂ hU.compl u (finProdFinEquiv.symm k).2 p x :=
  piecewise_eq_of_notMem _ _ _ hx

/-- The product of small perturbations is small. -/
theorem isSmall_splitFamily {ε : ℝ} (h₁ : Λ₁.IsSmall ε) (h₂ : Λ₂.IsSmall ε) :
    (splitFamily hJ hσ hU Λ₁ Λ₂).IsSmall ε := fun _ u k p x => by
  by_cases h : x ∈ U
  · rw [splitFamily_branch_of_mem h]
    exact partBranch_induction (P := fun A => IsWithin σ J ε x A (J x)) (isWithin_self hσ ε x _) _ p
      fun v k p => h₁ () v k p x
  · rw [splitFamily_branch_of_notMem h]
    exact partBranch_induction (P := fun A => IsWithin σ J ε x A (J x)) (isWithin_self hσ ε x _) _ p
      fun v k p => h₂ () v k p x

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A bare map is holomorphic if both parts are. -/
theorem isHolomorphic_partIn_iff (u : BareMap L) {U : Set X} (hU : IsClopen U)
    {J' : u.carrier → EndoField E X} : u.IsHolomorphic J' ↔
      (partIn u hU).IsHolomorphic (fun p => J' p.1) ∧
        (partIn u hU.compl).IsHolomorphic fun p => J' p.1 := by
  refine ⟨fun h => ⟨isHolomorphic_part h, isHolomorphic_part h⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  have h : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun := fun p => by
    by_cases hp : u.toFun p ∈ U
    · exact contMDiffAt_subtype_iff.1 (h₁.1 ⟨p, hp⟩)
    · exact contMDiffAt_subtype_iff.1 (h₂.1 ⟨p, hp⟩)
  refine ⟨h, fun p => ?_⟩
  by_cases hp : u.toFun p ∈ U
  · have h3 := mfderiv_part (U := ⟨u.toFun ⁻¹' U, hU.isOpen.preimage u.continuous_toFun⟩) h ⟨p, hp⟩
    rw [← h3]
    exact h₁.2 ⟨p, hp⟩
  · have h3 := mfderiv_part
      (U := ⟨u.toFun ⁻¹' Uᶜ, hU.compl.isOpen.preimage u.continuous_toFun⟩) h ⟨p, hp⟩
    rw [← h3]
    exact h₂.2 ⟨p, hp⟩

/-- The solutions of a product of perturbations. -/
theorem isHolomorphic_splitFamily_iff (k : Fin (splitFamily hJ hσ hU Λ₁ Λ₂).number) :
    u.IsHolomorphic ((splitFamily hJ hσ hU Λ₁ Λ₂).branch () u k) ↔
      (partIn u hU).IsHolomorphic (Λ₁.branch () (partIn u hU) (finProdFinEquiv.symm k).1) ∧
        (partIn u hU.compl).IsHolomorphic
          (Λ₂.branch () (partIn u hU.compl) (finProdFinEquiv.symm k).2) := by
  rw [isHolomorphic_partIn_iff u hU]
  refine and_congr (isHolomorphic_congr fun p => ?_) (isHolomorphic_congr fun p => ?_)
  · exact (splitFamily_branch_of_mem (k := k) (p := p.1) p.2).trans
      (partBranch_of_mem Λ₁ hU u p.2 p.2)
  · exact (splitFamily_branch_of_notMem (k := k) (p := p.1) p.2).trans
      (partBranch_of_mem Λ₂ hU.compl u p.2 p.2)

open Classical in
/-- Almost complex structures on an open and closed set and on the complement form one. -/
theorem isAlmostComplexStructure_piecewise (hU : IsClopen U) {J₁ J₂ : EndoField E X}
    (h₁ : IsAlmostComplexStructure J₁) (h₂ : IsAlmostComplexStructure J₂) :
    IsAlmostComplexStructure (U.piecewise J₁ J₂) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · by_cases h : x ∈ U
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact h₁.comp_self x
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact h₂.comp_self x
  · by_cases h : x ∈ U
    · refine (h₁.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [hU.isOpen.mem_nhds h] with y hy
      exact congrArg (Bundle.TotalSpace.mk' _ _) (piecewise_eq_of_mem _ _ _ hy)
    · refine (h₂.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [hU.compl.isOpen.mem_nhds h] with y hy
      exact congrArg (Bundle.TotalSpace.mk' _ _) (piecewise_eq_of_notMem _ _ _ hy)

open Classical in
/-- Near a solution with frozen branches on both parts the branches are frozen. -/
theorem isFrozenNear_splitFamily {J₁ : Fin Λ₁.number → Unit → EndoField E X}
    {J₂ : Fin Λ₂.number → Unit → EndoField E X} (h₁ : Λ₁.IsFrozenNear () (partIn u hU) J₁)
    (h₂ : Λ₂.IsFrozenNear () (partIn u hU.compl) J₂) :
    (splitFamily hJ hσ hU Λ₁ Λ₂).IsFrozenNear () u fun k t =>
      U.piecewise (J₁ (finProdFinEquiv.symm k).1 t) (J₂ (finProdFinEquiv.symm k).2 t) := by
  obtain ⟨g₁, O₁, hu₁, hO₁, h₁⟩ := isFrozenNear_iff.1 h₁
  obtain ⟨g₂, O₂, hu₂, hO₂, h₂⟩ := isFrozenNear_iff.1 h₂
  refine isFrozenNear_iff.2 ⟨fun k hk =>
    have hk := (isHolomorphic_splitFamily_iff k).1 hk
    isAlmostComplexStructure_piecewise hU (g₁ _ hk.1) (g₂ _ hk.2),
    {v | partIn v hU ∈ O₁ ∧ partIn v hU.compl ∈ O₂}, ⟨hu₁, hu₂⟩, fun v hv P => ?_, fun v hv => ?_⟩
  · filter_upwards [eventually_partIn hU (fun p => Finset.mem_preimage) (hO₁ _ hv.1 (P.preimage
      Subtype.val Subtype.val_injective.injOn)) isOpen_univ (subset_univ _),
      eventually_partIn hU.compl (fun p => Finset.mem_preimage) (hO₂ _ hv.2 (P.preimage
        Subtype.val Subtype.val_injective.injOn)) isOpen_univ (subset_univ _)]
      with q ⟨_, h3, _⟩ ⟨_, h4, _⟩ using ⟨h3, h4⟩
  obtain ⟨π₁, h5⟩ := h₁ _ hv.1
  obtain ⟨π₂, h6⟩ := h₂ _ hv.2
  let π : Equiv.Perm (Fin (Λ₁.number * Λ₂.number)) :=
    finProdFinEquiv.symm.trans ((π₁.prodCongr π₂).trans finProdFinEquiv)
  have hπ (k : Fin (Λ₁.number * Λ₂.number)) : finProdFinEquiv.symm (π k) =
      (π₁ (finProdFinEquiv.symm k).1, π₂ (finProdFinEquiv.symm k).2) :=
    finProdFinEquiv.symm_apply_apply _
  refine ⟨π, fun k hk p x hx => ?_⟩
  rw [isHolomorphic_splitFamily_iff] at hk
  by_cases hp : v.toFun p ∈ U
  · have hxU := hU.connectedComponent_subset hp hx
    rw [piecewise_eq_of_mem _ _ _ hxU, splitFamily_branch_of_mem hxU,
      partBranch_of_mem _ _ _ hp hxU]
    exact (congrArg (fun z : Fin Λ₁.number × Fin Λ₂.number => Λ₁.branch () (partIn v hU) z.1
      ⟨p, hp⟩ x) (hπ k)).trans (h5 _ hk.1 ⟨p, hp⟩ x hx)
  · have hxU := hU.compl.connectedComponent_subset hp hx
    rw [piecewise_eq_of_notMem _ _ _ hxU, splitFamily_branch_of_notMem hxU,
      partBranch_of_mem _ hU.compl _ hp hxU]
    exact (congrArg (fun z : Fin Λ₁.number × Fin Λ₂.number => Λ₂.branch () (partIn v hU.compl) z.2
      ⟨p, hp⟩ x) (hπ k)).trans (h6 _ hk.2 ⟨p, hp⟩ x hx)

end Solutions

end BareCurves
