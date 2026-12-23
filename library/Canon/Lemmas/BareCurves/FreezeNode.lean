/-
Structures for which a curve with a node is regular and its node is transversal.
-/
import Canon.Lemmas.BareCurves.Crossings
import Canon.Lemmas.BareCurves.GivenSign
import Canon.Lemmas.BareCurves.Linear.NodeCorrection
import Canon.Lemmas.BareCurves.Linear.SignExists

/-!
# Curves with a transversal node

A holomorphic curve with one node becomes regular, and its node transversal, for almost complex
structures near the given one, which differ from it in a small tube only.

## Main results

* `BareCurves.exists_structure_band`: curves with a hyperbolic node.
* `BareCurves.exists_structure_hole`: curves with an elliptic node.
-/

open Filter Manifold Metric Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Rigid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {J : EndoField E X} {i : M → X} {u : S → X} {s : ℤˣ}

/-- Curves with a sign are rigid. -/
theorem HasSignFor.isRigid (h : HasSignFor J i closes u s) (hu : IsBorderedCurve J i u) :
    IsRigid J i u := by
  obtain ⟨-, I, f, c, hI, -, -, -, -, ht⟩ := h
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI
  have hf := (ht.isFraming (Int.natAbs_ne_zero.1 (by simp))).1
  refine isRigid_of_forall_eq_zero hu hI (A := 0) (fun w _ => (formSpace hu _).zero_mem)
    (fun w hw hw0 => ?_) (by simp)
  obtain ⟨T0, hT0⟩ := exists_normalForms_eq (J := J) (I := I) hu.contMDiff
  obtain ⟨x, -, hx⟩ := hf.2.2.2.2 0 (hT0 ▸ T0.zero_mem) 0
  have h1 (w) (hw : w ∈ normalSections u i I)
      (hw0 : bundleOperator J u (fun p => -(I p).comp (I p)) 0 w = 0) : (w, 0) = x :=
    hx (w, 0) ⟨hw, Prod.ext ((add_zero _).trans ((normalOperator_zero_eq w).trans hw0))
      (funext fun k => k.elim0)⟩
  refine congrArg Prod.fst ((h1 w hw hw0).trans
    (h1 0 (hsec ▸ (sectionSpace hu _).zero_mem) ?_).symm)
  have h2 := funext (bundleOperator_add_smul (J := J) (π := fun p => -(I p).comp (I p)) (A := 0)
    hw.1 hw.1 (-1))
  rw [neg_one_smul, add_neg_cancel] at h2
  exact h2.trans (funext fun p => by rw [neg_one_smul, add_neg_cancel]; rfl)

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [IsManifold (𝓡 3) ∞ M] in
/-- A volume form along a curve is one for structures that are equal along the curve. -/
theorem IsRealVolume.congr {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolume J i u Ω)
    {J' : EndoField E X} (h : ∀ p, J' (u p) = J (u p)) : IsRealVolume J' i u Ω where
  contMDiff := hΩ.contMDiff
  map_structure p v := (congrArg (fun A : E →L[ℝ] E => Ω p (Function.update v 0 (A (v 0))))
    (h p)).trans (hΩ.map_structure p v)
  ne_zero := hΩ.ne_zero
  im_eq_zero := hΩ.im_eq_zero

variable {I : S → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [IsManifold (𝓡 3) ∞ M] in
/-- The normal part of a field that is tangent to the threefold at the boundary. -/
theorem normal_mem_normalSections (hI : IsNormalRotation J u I) {w : S → E} (hw : IsSmoothAlong u w)
    (hwb : ∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ ∃ v, w p = threefoldDeriv i m v) :
    (fun p => -I p (I p (w p))) ∈ normalSections u i I := by
  refine ⟨?_, fun q => by simp [(hI.2 q _).2.1], fun q hq => ?_⟩
  · simpa [IsSmoothAlong] using contMDiff_field_smul (-1) (hI.1 _ (hI.1 w hw))
  · obtain ⟨m, hm, v, hv⟩ := hwb q hq
    exact ⟨m, hm, v, congrArg (fun e => -I q (I q e)) hv⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Some section does not have one value at two boundary points. -/
theorem exists_section_of_boundary (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    {p q : S} (hp : p ∈ (𝓡∂ 2).boundary S) (hpq : p ≠ q) (huv : u p = u q) :
    ∃ w ∈ normalSections u i I, ¬∃ m v, ∀ r ∈ ({p, q} : Set S),
      i m = u r ∧ w r - threefoldDeriv i m v ∈ range (curveDeriv (E := E) u r) := by
  obtain ⟨m, hm⟩ := hu.mapsTo hp
  let R (r : S) : Submodule ℝ E := LinearMap.range (curveDeriv (E := E) u r).toLinearMap
  have h1 : R p ⊔ R q ≠ ⊤ := fun h => by
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (R p) (R q)
    have h3 (r) : Module.finrank ℝ (R r) ≤ 2 :=
      (LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace_fin
    rw [h, finrank_top, hu.finrank_eq] at h2
    linarith [h3 p, h3 q]
  have h2 : ∃ v, threefoldDeriv i m v ∉ R p ⊔ R q := by
    by_contra h
    push Not at h
    refine h1 (Submodule.eq_top_iff'.2 fun e => ?_)
    obtain ⟨v, w, rfl⟩ := hu.exists_add_structureAt_eq m e
    refine add_mem (h v) ?_
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.1 (h w)
    rw [← hab, map_add]
    exact add_mem
      (Submodule.mem_sup_left ⟨turn a, (hu.isHolomorphic p a).trans (by rw [← hm]; rfl)⟩)
      (Submodule.mem_sup_right ⟨turn b, (hu.isHolomorphic q b).trans (by rw [← huv, ← hm]; rfl)⟩)
  obtain ⟨v, hv⟩ := h2
  obtain ⟨w, hw, hwp, hwb⟩ := exists_field_eq hu fun _ => ⟨m, hm, v, rfl⟩
  obtain ⟨f, hf, hf0, hf'⟩ := exists_fieldCutoff hu.contMDiff (isClosed_singleton (x := q)) hpq
  refine ⟨_, normal_mem_normalSections hI (hf' w fun r _ => hw r) fun r hr => ?_, ?_⟩
  · obtain ⟨m, hm, v, hv⟩ := hwb r hr
    exact ⟨m, hm, f r • v, by rw [hv, map_smul]⟩
  rintro ⟨m', v', h⟩
  obtain ⟨hm', a, ha⟩ := h p (.inl rfl)
  obtain ⟨-, b, hb⟩ := h q (.inr rfl)
  obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (hm'.trans hm.symm)
  refine hv ?_
  obtain ⟨c, hc⟩ := (mem_range_curveDeriv_iff hI (p := p) (e := w p + I p (I p (w p)))).2
    (by simp [(hI.2 p _).2.1])
  have h3 : threefoldDeriv (E := E) i m' v = curveDeriv u p (a + c) - curveDeriv u q b := by
    rw [map_add, ha, hb, hc, hf.self_of_nhds, hf0 q rfl, ← hwp, zero_smul, map_zero, map_zero,
      Pi.one_apply, one_smul]
    abel
  rw [h3]
  exact sub_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ⟨_, rfl⟩)

omit [IsManifold (𝓡 3) ∞ M] in
/-- Some section does not have the value of a tangent vector of the threefold at a given interior
point. -/
theorem exists_section_of_interior (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    {p : S} (hp : p ∈ (𝓡∂ 2).interior S) :
    ∃ w ∈ normalSections u i I, ¬∃ m v, ∀ r ∈ ({p} : Set S),
      i m = u r ∧ w r - threefoldDeriv i m v ∈ range (curveDeriv (E := E) u r) := by
  by_cases h : ∃ m, i m = u p
  · obtain ⟨m, hm⟩ := h
    let R : Submodule ℝ E := LinearMap.range (curveDeriv (E := E) u p).toLinearMap
    let T : Submodule ℝ E := LinearMap.range (threefoldDeriv (E := E) i m).toLinearMap
    have h1 : R ⊔ T ≠ ⊤ := fun h => by
      have h2 := Submodule.finrank_add_le_finrank_add_finrank R T
      have h3 : Module.finrank ℝ R ≤ 2 :=
        (LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace_fin
      have h4 : Module.finrank ℝ T ≤ 3 :=
        (LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace_fin
      rw [h, finrank_top, hu.finrank_eq] at h2
      linarith
    obtain ⟨e, he⟩ : ∃ e, e ∉ R ⊔ T := by
      by_contra h
      push Not at h
      exact h1 (Submodule.eq_top_iff'.2 h)
    obtain ⟨w, hw, hwp, hwb⟩ := exists_field_eq hu (p₀ := p) (e := e) fun h =>
      absurd hp ((ModelWithCorners.disjoint_interior_boundary).notMem_of_mem_right h)
    refine ⟨_, normal_mem_normalSections hI hw hwb, ?_⟩
    rintro ⟨m', v', h⟩
    obtain ⟨hm', a, ha⟩ := h p rfl
    obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (hm'.trans hm.symm)
    obtain ⟨c, hc⟩ := (mem_range_curveDeriv_iff hI (p := p) (e := w p + I p (I p (w p)))).2
      (by simp [(hI.2 p _).2.1])
    refine he ?_
    have h3 : e = curveDeriv u p (a + c) + threefoldDeriv i m' v' := by
      rw [map_add, ha, hc, ← hwp]
      abel
    rw [h3]
    exact add_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ⟨_, rfl⟩)
  · exact ⟨0, (isSubbundle_normal hu hI).2.1 ▸ (sectionSpace hu _).zero_mem, fun ⟨m, _, hm⟩ =>
      h ⟨m, (hm p rfl).1⟩⟩

end Rigid

section Band

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {u : BareMap (range i)}

/-- The double point of a band. -/
theorem Band.left_zero_ne {J' : ℝ → EndoField E X} {t₀ : ℝ} (B : Band J' i t₀ u) :
    B.left 0 ≠ B.right 0 ∧ u.toFun (B.left 0) = u.toFun (B.right 0) := by
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, by simpa using B.radius_pos⟩
  have h1 : (0 : ℝ) ∈ ball 0 (B.radius ^ 2) := mem_ball_self (pow_pos B.radius_pos 2)
  have h2 := B.path_left 0 h1 0 h0 (by simp)
  have h3 := B.path_right 0 h1 0 h0 (by simp)
  rw [B.path_zero] at h2 h3
  refine ⟨fun h => B.disjoint.le_bot ⟨mem_image_of_mem _ h0, h ▸ mem_image_of_mem _ h0⟩,
    B.isFlatChart.injOn 0 h2.1 h3.1 (h2.2.trans (h3.2.trans ?_).symm)⟩
  simp

end Band

section Structures

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J J₀ : EndoField E X} {i : M → X} {u : BareMap (range i)}
  {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
  (hJ₀ : IsAlmostComplexStructure J₀) (hσ₀ : σ.IsTamed J₀)
  (hcl : IsSpinTest closes) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
  (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hΩ : IsRealVolumeForm J i Ω)
  (hu : u.IsHolomorphic fun _ => J)
  (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {U : Set X} (hU : IsOpen U)
  (hUu : ∀ p, ∃ q ∈ connectedComponent p, q ∈ (𝓡∂ 2).interior u.carrier ∧ u.toFun q ∈ U ∧
    ∀ q', u.toFun q' = u.toFun q → q' = q) {ε : ℝ} (hε : 0 < ε)

include hJ₀ hσ₀ hcl hi hJ hσ hΩ hu hu' hU hUu hε

/-- A curve whose double points lie in `P` is regular for structures near the given one, for which
there are no fields of velocities `V`. -/
private theorem exists_structure_of_node [Nonempty u.carrier] {P : Set u.carrier} (hP : P.Finite)
    {x₀ : X} (hP₀ : ∀ p, u.toFun p = x₀ → p ∈ P) (hPu : ∀ p ∉ P, ∀ q, u.toFun q = u.toFun p → q = p)
    (hw : ∀ I, IsNormalRotation J u.toFun I → ∃ w ∈ normalSections u.toFun i I, ¬∃ m v, ∀ p ∈ P,
      i m = u.toFun p ∧ w p - threefoldDeriv i m v ∈ range (curveDeriv (E := E) u.toFun p))
    {V : EndoField E X → (u.carrier → E) → Prop} (hV : ∀ J' n, IsBorderedCurve J' i u.toFun →
      V J' n → IsNodeField J' i u.toFun P n)
    (hVP : ∀ J₁ J₂ n₁ n₂, V J₁ n₁ → V J₂ n₂ → (∀ᶠ x in 𝓝 x₀, J₁ x = J₂ x) →
      HaveSamePoles i u.toFun P n₁ n₂) :
    ∃ J' : EndoField E X, IsAlmostComplexStructure J' ∧ σ.IsTamed J' ∧
      (∀ p, J' (u.toFun p) = J (u.toFun p)) ∧ (∀ x ∉ U, J' x = J x) ∧
      (∀ x, IsWithin σ J₀ ε x (J' x) (J x)) ∧ (∃ s, HasSignFor J' i closes u.toFun s) ∧
      ∀ n, ¬V J' n := by
  obtain ⟨J₁, hJ₁, hσ₁, hu₁, ⟨K, hKU, -, hK⟩, hε₁, hs⟩ := exists_structure_hasSignFor hcl hi hJ₀ hσ₀
    hJ hσ hΩ (half_pos hε) hu hu' hU hUu 1
  have hU₁ (x) (hx : x ∉ U) : J₁ x = J x := hK x fun h => hx (hKU h)
  by_cases hgood : ∀ n, ¬V J₁ n
  · exact ⟨J₁, hJ₁, hσ₁, hu₁, hU₁, fun x => isWithin_mono hσ₀ (half_pos hε).le (half_le_self hε.le)
      (hε₁ x), ⟨1, hs⟩, hgood⟩
  push Not at hgood
  obtain ⟨n₁, hn₁⟩ := hgood
  have hb {J' : EndoField E X} (hJ' : IsAlmostComplexStructure J') (hσ' : σ.IsTamed J')
      (h : ∀ p, J' (u.toFun p) = J (u.toFun p)) : IsBorderedCurve J' i u.toFun :=
    isBorderedCurve_of_isHolomorphic hi hJ' hσ' ⟨hu.1, fun p => (hu.2 p).trans
      (congrArg (fun A : E →L[ℝ] E => A _) (h p).symm)⟩ hu'
  have hb₁ := hb hJ₁ hσ₁ hu₁
  obtain ⟨-, I, -, -, hI, -⟩ := id hs
  obtain ⟨w, hw, hw'⟩ := hw I ⟨hI.1, fun p e => ⟨(hI.2 p e).1, (hI.2 p e).2.1, by
    have h := (hI.2 p e).2.2
    rwa [structureAt, hu₁] at h⟩⟩
  obtain ⟨A, hA, hAO, hcore⟩ := exists_potential_of_isNodeField hb₁ hI (hs.isRigid hb₁) hP
    (hV J₁ n₁ hb₁ hn₁) (hVP J₁ J₁ n₁ n₁ hn₁ hn₁ (.of_forall fun _ => rfl)).1
    (O := (𝓡∂ 2).interior u.carrier ∩ u.toFun ⁻¹' U)
    (((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).inter (hU.preimage hu.1.continuous))
    (fun p => by
      obtain ⟨q, hq, hqi, hqU, -⟩ := hUu p
      exact ⟨q, hq, hqi, hqU⟩) hw hw'
  have hx₀ : x₀ ∉ u.toFun '' tsupport A := by
    rintro ⟨p, hp, rfl⟩
    exact (hAO hp).2 (hP₀ p rfl)
  obtain ⟨W, W', hW, hW', hAW, hxW', hWW'⟩ :=
    ((isClosed_tsupport A).isCompact.image hu.1.continuous).separation_of_notMem hx₀
  obtain ⟨J₂, hJ₂, hσ₂, hu₂, hU₂, hε₂, hJA⟩ := exists_structure_of_potential hJ₀ hσ₀ hσ₁ hb₁ hI hA
    (hU.inter hW) (fun p hp => ⟨(hAO hp).1.1, ⟨(hAO hp).1.2, hAW (mem_image_of_mem _ hp)⟩,
      fun q hq => hPu p (hAO hp).2 q hq⟩) (half_pos hε)
  obtain ⟨hr, hn₂⟩ := hcore J₂ hJA
  have hu₃ (p) : J₂ (u.toFun p) = J (u.toFun p) := (hu₂ p).trans (hu₁ p)
  obtain ⟨s, hs⟩ := exists_hasSignFor (hb hJ₂ hσ₂ hu₃) hcl
    ((hΩ.isRealVolume hu.1).congr hu₃) hr
  refine ⟨J₂, hJ₂, hσ₂, hu₃, fun x hx => (hU₂ x fun h => hx h.1).trans (hU₁ x hx), fun x => ?_,
    ⟨s, hs⟩, fun n hn => hn₂ n (hV J₂ n (hb hJ₂ hσ₂ hu₃) hn) (hVP J₁ J₂ n₁ n hn₁ hn ?_)⟩
  · have h := isWithin_two_mul hσ₀ (isWithin_symm (hε₂ x)) (hε₁ x)
    rwa [mul_div_cancel₀ _ two_ne_zero] at h
  · filter_upwards [hW'.mem_nhds hxW'] with x hx
    exact (hU₂ x fun h => hWW'.le_bot ⟨h.2, hx⟩).symm

/-- **A curve with a hyperbolic node** is regular for structures near the given one, for which the
curves that branch off at the node do not stay at one time. -/
theorem exists_structure_band {p q : u.carrier} (hp : p ∈ (𝓡∂ 2).boundary u.carrier) (hpq : p ≠ q)
    (huv : u.toFun p = u.toFun q)
    (huu : ∀ x y, u.toFun x = u.toFun y → x = y ∨ s(x, y) = s(p, q)) :
    ∃ J' : EndoField E X, IsAlmostComplexStructure J' ∧ σ.IsTamed J' ∧
      (∀ p, J' (u.toFun p) = J (u.toFun p)) ∧ (∀ x ∉ U, J' x = J x) ∧
      (∀ x, IsWithin σ J₀ ε x (J' x) (J x)) ∧ (∃ s, HasSignFor J' i closes u.toFun s) ∧
      ∀ (J'' : ℝ → EndoField E X) (t₀ : ℝ), IsSmoothFamily J'' t₀ → J'' t₀ = J' →
        ∀ B : Band J'' i t₀ u, (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J'' (B.time r)) →
          deriv B.time 0 ≠ 0 := by
  have : Nonempty u.carrier := ⟨p⟩
  have hP {x y} (h : s(x, y) = s(p, q)) : x ∈ ({p, q} : Set u.carrier) ∧ ({x, y} : Set u.carrier) =
      {p, q} := by
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨.inl rfl, rfl⟩, ⟨.inr rfl, pair_comm _ _⟩]
  have hB {J' : ℝ → EndoField E X} {t₀ : ℝ} (B : Band J' i t₀ u) :
      ({B.left 0, B.right 0} : Set u.carrier) = {p, q} :=
    (hP ((huu _ _ B.left_zero_ne.2).resolve_left B.left_zero_ne.1)).2
  have h0 := exists_structure_of_node hJ₀ hσ₀ hcl hi hJ hσ hΩ hu hu'
    hU hUu hε (toFinite {p, q}) (x₀ := u.toFun p)
    (fun r hr => (huu r p hr).elim .inl fun h => (hP h).1)
    (fun r hr r' h => (huu r' r h).resolve_right fun h => hr (hP (Sym2.eq_swap.trans h)).1)
    (fun I hI => exists_section_of_boundary (isBorderedCurve_of_isHolomorphic hi hJ hσ hu hu') hI hp
      hpq huv)
    (V := fun J' n => ∃ (J'' : ℝ → EndoField E X) (t₀ : ℝ), IsSmoothFamily J'' t₀ ∧ J'' t₀ = J' ∧
      ∃ B : Band J'' i t₀ u, (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J'' (B.time r)) ∧
        deriv B.time 0 = 0 ∧ n = fun p => velocity E (fun r => B.path r p) 0) ?_ ?_
  · obtain ⟨J', h1, h2, h3, h4, h5, h6, h7⟩ := h0
    exact ⟨J', h1, h2, h3, h4, h5, h6, fun J'' t₀ h h' B hB ht =>
      h7 _ ⟨J'', t₀, h, h', B, hB, ht, rfl⟩⟩
  · rintro _ _ hb ⟨J'', t₀, h, rfl, B, hBh, ht, rfl⟩
    exact hB B ▸ B.isNodeField h hb hBh ht
  · rintro _ _ _ _ ⟨J₁, t₁, -, rfl, B₁, -, -, rfl⟩ ⟨J₂, t₂, -, rfl, B₂, -, -, rfl⟩ h
    refine hB B₁ ▸ B₁.haveSamePoles (isBorderedCurve_of_isHolomorphic hi hJ hσ hu hu') B₂ ?_
      ((hB B₁).trans (hB B₂).symm)
    have h8 : B₁.left 0 ∈ ({p, q} : Set u.carrier) := hB B₁ ▸ .inl rfl
    rcases h8 with h8 | h8
    exacts [h8 ▸ h, (h8 : B₁.left 0 = q) ▸ huv ▸ h]

/-- **A curve with an elliptic node** is regular for structures near the given one, for which the
curves that branch off at the node do not stay at one time. -/
theorem exists_structure_hole {p : u.carrier} (hp : p ∈ (𝓡∂ 2).interior u.carrier)
    (hui : Function.Injective u.toFun)
    (huL : ∀ x ∈ (𝓡∂ 2).interior u.carrier, u.toFun x ∈ range i → x = p) :
    ∃ J' : EndoField E X, IsAlmostComplexStructure J' ∧ σ.IsTamed J' ∧
      (∀ p, J' (u.toFun p) = J (u.toFun p)) ∧ (∀ x ∉ U, J' x = J x) ∧
      (∀ x, IsWithin σ J₀ ε x (J' x) (J x)) ∧ (∃ s, HasSignFor J' i closes u.toFun s) ∧
      ∀ (J'' : ℝ → EndoField E X) (t₀ : ℝ), IsSmoothFamily J'' t₀ → J'' t₀ = J' →
        ∀ B : Hole J'' i t₀ u, (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J'' (B.time r)) →
          deriv B.time 0 ≠ 0 := by
  have : Nonempty u.carrier := ⟨p⟩
  have hB {J' : ℝ → EndoField E X} {t₀ : ℝ} (B : Hole J' i t₀ u) : B.disc 0 = p := by
    have h0 : (0 : ℂ) ∈ ball 0 B.radius := mem_ball_self B.radius_pos
    have h2 := B.path_disc 0 (mem_ball_self (pow_pos B.radius_pos 2)) 0 h0 (by simp)
    rw [B.path_zero] at h2
    refine huL _ (B.disc_mem_interior 0 h0) ((B.isFlatChart.mem_range_iff _ h2.1).2 fun j => ?_)
    fin_cases j <;> simp [h2.2]
  have h0 := exists_structure_of_node hJ₀ hσ₀ hcl hi hJ hσ hΩ hu hu'
    hU hUu hε (toFinite {p}) (x₀ := u.toFun p) (fun r hr => hui hr) (fun r hr r' h => hui h)
    (fun I hI =>
      exists_section_of_interior (isBorderedCurve_of_isHolomorphic hi hJ hσ hu hu') hI hp)
    (V := fun J' n => ∃ (J'' : ℝ → EndoField E X) (t₀ : ℝ), IsSmoothFamily J'' t₀ ∧ J'' t₀ = J' ∧
      ∃ B : Hole J'' i t₀ u, (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J'' (B.time r)) ∧
        deriv B.time 0 = 0 ∧ n = fun p => velocity E (fun r => B.path r p) 0) ?_ ?_
  · obtain ⟨J', h1, h2, h3, h4, h5, h6, h7⟩ := h0
    exact ⟨J', h1, h2, h3, h4, h5, h6, fun J'' t₀ h h' B hB ht =>
      h7 _ ⟨J'', t₀, h, h', B, hB, ht, rfl⟩⟩
  · rintro _ _ hb ⟨J'', t₀, h, rfl, B, hBh, ht, rfl⟩
    exact hB B ▸ B.isNodeField h hb hBh ht
  · rintro _ _ _ _ ⟨J₁, t₁, -, rfl, B₁, -, -, rfl⟩ ⟨J₂, t₂, -, rfl, B₂, -, -, rfl⟩ h
    exact hB B₁ ▸ B₁.haveSamePoles (isBorderedCurve_of_isHolomorphic hi hJ hσ hu hu') B₂
      (hB B₁ ▸ h) ((hB B₁).trans (hB B₂).symm)

end Structures

end BareCurves
