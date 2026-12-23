/-
First cohomology, intersection forms and Lagrangian subspaces, part by part.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Inertia.Pi
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.Manifold.FundamentalCycleCover
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.NegativeDefiniteFilling.Components.AbsoluteCohomology
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.CupPairing
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.Parts

/-!
# Cohomology of parts

The first real cohomology of a surface or of a bordism is the product of those of its parts, the
intersection form of a surface is the orthogonal sum of those of its parts, and for subspaces
given part by part carrying through a bordism and the Maslov index are computed part by part.

## Main definitions

* `FieldTheoryResults.RTDefect.partRestrict`: restriction of classes to a part.
* `FieldTheoryResults.RTDefect.splitLagrangian`: the subspace with given parts.

## Main results

* `FieldTheoryResults.RTDefect.isCupPairing_apply_eq_sum`: the form is the sum over the parts.
* `FieldTheoryResults.RTDefect.isLagrangianB_splitLagrangian`.
* `FieldTheoryResults.RTDefect.pushLagrangian_splitLagrangian`, `pullLagrangian_splitLagrangian`.
* `FieldTheoryResults.RTDefect.maslovIndexB_splitLagrangian`: the Maslov index is the sum over the parts.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace BordismB AlgebraicTopology

noncomputable section

namespace FieldTheoryResults.RTDefect

section Maslov

open QuadraticMap LinearMap.BilinForm

variable {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {V' : ι → Type*} [∀ i, AddCommGroup (V' i)] [∀ i, Module ℝ (V' i)]
  [∀ i, FiniteDimensional ℝ (V' i)]

/-- The Maslov index is additive over jointly surjective projections to the summands of an
orthogonal sum. -/
theorem maslovIndexB_eq_sum_of_surjective (B : LinearMap.BilinForm ℝ V)
    (B' : ∀ i, LinearMap.BilinForm ℝ (V' i)) (p : ∀ i, V →ₗ[ℝ] V' i)
    (hp : Function.Surjective fun x i => p i x) (hB : ∀ x y, B x y = ∑ i, B' i (p i x) (p i y))
    {L₁ L₂ L₃ : Submodule ℝ V} {L₁' L₂' L₃' : ∀ i, Submodule ℝ (V' i)}
    (h₁ : ∀ x, x ∈ L₁ ↔ ∀ i, p i x ∈ L₁' i) (h₂ : ∀ x, x ∈ L₂ ↔ ∀ i, p i x ∈ L₂' i)
    (h₃ : ∀ x, x ∈ L₃ ↔ ∀ i, p i x ∈ L₃' i) :
    B.maslovIndexB L₁ L₂ L₃ = ∑ i, (B' i).maslovIndexB (L₁' i) (L₂' i) (L₃' i) := by
  have hmem : ∀ (x : maslovDomain L₁ L₂ L₃) (i : ι),
      ((p i).prodMap (p i)) x.1 ∈ maslovDomain (L₁' i) (L₂' i) (L₃' i) := by
    intro x i
    refine ⟨⟨(h₁ _).1 x.2.1.1 i, (h₂ _).1 x.2.1.2 i⟩, ?_⟩
    show p i x.1.1 + p i x.1.2 ∈ L₃' i
    rw [← map_add]
    exact (h₃ _).1 x.2.2 i
  refine QuadraticForm.sigPos_sub_sigNeg_eq_sum (fun i => maslovForm (B' i) (L₁' i) (L₂' i) (L₃' i))
    (M := maslovDomain L₁ L₂ L₃) (p := LinearMap.id)
    (r := fun i => (((p i).prodMap (p i)).comp (Submodule.subtype _)).codRestrict _
      fun x => hmem x i)
    Function.surjective_id ?_ fun x => ?_
  · intro y
    obtain ⟨a, ha⟩ := hp fun i => (y i).1.1
    obtain ⟨b, hb⟩ := hp fun i => (y i).1.2
    have ha' : ∀ i, p i a = (y i).1.1 := congrFun ha
    have hb' : ∀ i, p i b = (y i).1.2 := congrFun hb
    refine ⟨⟨(a, b), ⟨⟨(h₁ a).2 fun i => ?_, (h₂ b).2 fun i => ?_⟩, (h₃ (a + b)).2 fun i => ?_⟩⟩,
      funext fun i => Subtype.ext (Prod.ext (ha' i) (hb' i))⟩
    · rw [ha']; exact (y i).2.1.1
    · rw [hb']; exact (y i).2.1.2
    · rw [map_add, ha', hb']; exact (y i).2.2
  · show B x.1.2 (x.1.1 + x.1.2) = ∑ i, B' i (p i x.1.2) (p i x.1.1 + p i x.1.2)
    rw [hB]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add (p i)]

end Maslov

variable {K : Type*}

section Parts

variable {X : Type} [TopologicalSpace X] (c : LocallyConstant X K) {J : Finset K}
  (hJ : ∀ x, c x ∈ J)

include hJ in
/-- The first real cohomology of a space is the product of those of the fibres of a locally
constant function with values in a finite set. -/
theorem bijective_pi_map_fiber :
    Function.Bijective (LinearMap.pi fun r : J =>
      singularCohomologyB.map ℝ ℝ 1
        (⟨Subtype.val, continuous_subtype_val⟩ : C(fiberOpens c r.1, X))) :=
  FloerAnalysis.bijective_pieces_singularCohomologyB (U := fun r : J => fiberOpens c r.1)
    (fun _ _ hrs => disjoint_left.2 fun _ hr hs => hrs (Subtype.ext (hr.symm.trans hs)))
    (fun x => ⟨⟨c x, hJ x⟩, rfl⟩) 0

include hJ in
/-- The fibre of a value that is not taken is empty. -/
theorem isEmpty_fiberOpens {r : K} (hr : r ∉ J) : IsEmpty (fiberOpens c r) :=
  ⟨fun x => hr (x.2 ▸ hJ x.1)⟩

end Parts

variable (S : ClosedOrientedManifold 2) (c : LocallyConstant S.carrier K)

/-- Restriction of the first real cohomology of a surface to a part. -/
def partRestrict (r : K) :
    singularCohomologyB ℝ S.carrier ℝ 1 →ₗ[ℝ]
      singularCohomologyB ℝ (manifoldPart S c r).carrier ℝ 1 :=
  singularCohomologyB.map ℝ ℝ 1 (manifoldPartIncl S c r)

/-- The subspace of the classes whose restriction to every part lies in the given subspace. -/
def splitLagrangian
    (a : ∀ r, Submodule ℝ (singularCohomologyB ℝ (manifoldPart S c r).carrier ℝ 1)) :
    Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1) :=
  ⨅ r, (a r).comap (partRestrict S c r)

variable {S c} {J : Finset K}

/-- A part without points has no cohomology. -/
theorem subsingleton_part (hJ : ∀ x, c x ∈ J) {r : K} (hr : r ∉ J) :
    Subsingleton (singularCohomologyB ℝ (manifoldPart S c r).carrier ℝ 1) :=
  have : IsEmpty (manifoldPart S c r).carrier := isEmpty_fiberOpens c hJ hr
  singularCohomologyB.subsingleton_of_isEmpty _ _ _

/-- Membership in a split subspace is decided on the parts of the values taken. -/
theorem mem_splitLagrangian_iff (hJ : ∀ x, c x ∈ J)
    {a : ∀ r, Submodule ℝ (singularCohomologyB ℝ (manifoldPart S c r).carrier ℝ 1)}
    {x : singularCohomologyB ℝ S.carrier ℝ 1} :
    x ∈ splitLagrangian S c a ↔ ∀ r : J, partRestrict S c r.1 x ∈ a r.1 := by
  simp only [splitLagrangian, Submodule.mem_iInf, Submodule.mem_comap]
  refine ⟨fun h r => h r.1, fun h r => ?_⟩
  by_cases hr : r ∈ J
  · exact h ⟨r, hr⟩
  · have := subsingleton_part hJ hr
    rw [Subsingleton.elim (partRestrict S c r x) 0]
    exact (a r).zero_mem

/-- Classes of a surface are the families of classes of its parts. -/
theorem bijective_pi_partRestrict (hJ : ∀ x, c x ∈ J) :
    Function.Bijective (LinearMap.pi fun r : J => partRestrict S c r.1) :=
  bijective_pi_map_fiber c hJ

/-- The restrictions to the parts are jointly surjective. -/
theorem surjective_partRestrict (hJ : ∀ x, c x ∈ J) :
    Function.Surjective fun (x : singularCohomologyB ℝ S.carrier ℝ 1) (r : J) =>
      partRestrict S c r.1 x :=
  (bijective_pi_partRestrict hJ).2

/-- **The intersection form is the orthogonal sum of those of the parts.** -/
theorem isCupPairing_apply_eq_sum (hJ : ∀ x, c x ∈ J)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    {β' : ∀ r, LinearMap.BilinForm ℝ (singularCohomologyB ℝ (manifoldPart S c r).carrier ℝ 1)}
    (hβ' : ∀ r, (manifoldPart S c r).IsCupPairing (p := 1) (q := 1) ℝ (β' r))
    (a b : singularCohomologyB ℝ S.carrier ℝ 1) :
    β a b = ∑ r : J, β' r.1 (partRestrict S c r.1 a) (partRestrict S c r.1 b) := by
  choose z hz using fun r : J => (manifoldPart S c r.1).exists_isFundamentalCycle
  have hsum := Manifold.IsFundamentalCycle.sum_restrictOpens (o := S.orientation)
    (U := fun r : J => fiberOpens c r.1) (finrank_euclideanSpace_fin (n := 2))
    (fun _ _ hrs => disjoint_left.2 fun _ hr hs => hrs (Subtype.ext (hr.symm.trans hs)))
    (fun x => ⟨⟨c x, hJ x⟩, rfl⟩) hz
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  rw [hβ.apply_mk_mk (k := 1) hsum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine (linearCombination_singularChainPush _ _ _ _).trans ?_
  unfold partRestrict
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk,
    (hβ' r.1).apply_mk_mk (k := 1) (hz r)]
  rfl

/-- A subspace given by Lagrangian subspaces of the parts is Lagrangian. -/
theorem isLagrangianB_splitLagrangian (hJ : ∀ x, c x ∈ J)
    {a : ∀ r, Submodule ℝ (singularCohomologyB ℝ (manifoldPart S c r).carrier ℝ 1)}
    (ha : ∀ r, (manifoldPart S c r).IsLagrangianB (a r)) :
    S.IsLagrangianB (splitLagrangian S c a) := by
  classical
  obtain ⟨β, hβ⟩ := exists_isCupPairing S
  choose β' hβ' hL using ha
  refine ⟨β, hβ, LinearMap.BilinForm.isLagrangian_of_forall_mem_iff fun x => ?_⟩
  rw [mem_splitLagrangian_iff hJ]
  refine ⟨fun h y hy => ?_, fun h r => ?_⟩
  · rw [mem_splitLagrangian_iff hJ] at hy
    rw [isCupPairing_apply_eq_sum hJ hβ hβ']
    exact Finset.sum_eq_zero fun r _ => (hL r.1).apply_eq_zero (h r) (hy r)
  · refine ((hL r.1).mem_iff (hβ' r.1).isAlt _).2 fun v hv => ?_
    obtain ⟨y, hy⟩ := surjective_partRestrict hJ (Pi.single r v)
    have hy' : ∀ s : J, partRestrict S c s.1 y = (Pi.single r v :
        ∀ s : J, singularCohomologyB ℝ (manifoldPart S c s.1).carrier ℝ 1) s := congrFun hy
    have hmem : y ∈ splitLagrangian S c a := (mem_splitLagrangian_iff hJ).2 fun s => by
      rw [hy' s]
      rcases eq_or_ne s r with rfl | hs
      · rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hs]
        exact (a s.1).zero_mem
    have h0 := h y hmem
    rwa [isCupPairing_apply_eq_sum hJ hβ hβ', Finset.sum_eq_single r
      (fun s _ hs => by rw [hy' s, Pi.single_eq_of_ne hs, map_zero])
      (fun hr => absurd (Finset.mem_univ r) hr), hy' r, Pi.single_eq_same] at h0

/-- **The Maslov index of split subspaces is the sum over the parts.** -/
theorem maslovIndexB_splitLagrangian (hJ : ∀ x, c x ∈ J)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    {β' : ∀ r, LinearMap.BilinForm ℝ (singularCohomologyB ℝ (manifoldPart S c r).carrier ℝ 1)}
    (hβ' : ∀ r, (manifoldPart S c r).IsCupPairing (p := 1) (q := 1) ℝ (β' r))
    (L₁ L₂ L₃ : ∀ r, Submodule ℝ (singularCohomologyB ℝ (manifoldPart S c r).carrier ℝ 1)) :
    β.maslovIndexB (splitLagrangian S c L₁) (splitLagrangian S c L₂) (splitLagrangian S c L₃) =
      ∑ r : J, (β' r.1).maslovIndexB (L₁ r.1) (L₂ r.1) (L₃ r.1) := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : ∀ r : J, FiniteDimensional ℝ
      (singularCohomologyB ℝ (manifoldPart S c r.1).carrier ℝ 1) := fun r =>
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  exact maslovIndexB_eq_sum_of_surjective β (fun r : J => β' r.1)
    (fun r : J => partRestrict S c r.1) (surjective_partRestrict hJ)
    (isCupPairing_apply_eq_sum hJ hβ hβ') (fun _ => mem_splitLagrangian_iff hJ)
    (fun _ => mem_splitLagrangian_iff hJ) fun _ => mem_splitLagrangian_iff hJ

section Bordism

variable {M N : ClosedOrientedManifold 2} (W : BordismB M N) (cW : LocallyConstant W.carrier K)
  {cM : LocallyConstant M.carrier K} {cN : LocallyConstant N.carrier K}
  (hM : ∀ x, cW (W.inEnd x) = cM x) (hN : ∀ y, cW (W.outEnd y) = cN y)

/-- Restriction to the incoming end commutes with restriction to parts. -/
theorem partRestrict_map_inEnd (r : K) (w : singularCohomologyB ℝ W.carrier ℝ 1) :
    partRestrict M cM r (singularCohomologyB.map ℝ ℝ 1 W.inEnd w) =
      singularCohomologyB.map ℝ ℝ 1 (bordismPart W cW hM hN r).inEnd
        (singularCohomologyB.map ℝ ℝ 1 (bordismPartIncl W cW hM hN r) w) := by
  unfold partRestrict
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    ← singularCohomologyB.map_comp]
  rfl

/-- Restriction to the outgoing end commutes with restriction to parts. -/
theorem partRestrict_map_outEnd (r : K) (w : singularCohomologyB ℝ W.carrier ℝ 1) :
    partRestrict N cN r (singularCohomologyB.map ℝ ℝ 1 W.outEnd w) =
      singularCohomologyB.map ℝ ℝ 1 (bordismPart W cW hM hN r).outEnd
        (singularCohomologyB.map ℝ ℝ 1 (bordismPartIncl W cW hM hN r) w) := by
  unfold partRestrict
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    ← singularCohomologyB.map_comp]
  rfl

variable {cW} (hJ : ∀ w, cW w ∈ J)

include hJ in
/-- **Split subspaces are carried forwards part by part.** -/
theorem pushLagrangian_splitLagrangian
    (a : ∀ r, Submodule ℝ (singularCohomologyB ℝ (manifoldPart M cM r).carrier ℝ 1)) :
    W.pushLagrangian (splitLagrangian M cM a) =
      splitLagrangian N cN fun r => (bordismPart W cW hM hN r).pushLagrangian (a r) := by
  have hJM : ∀ x, cM x ∈ J := fun x => hM x ▸ hJ _
  have hJN : ∀ y, cN y ∈ J := fun y => hN y ▸ hJ _
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine (mem_splitLagrangian_iff hJN).2 fun r => ?_
    rw [partRestrict_map_outEnd W cW hM hN]
    refine ⟨_, ?_, rfl⟩
    show singularCohomologyB.map ℝ ℝ 1 _ _ ∈ a r.1
    rw [← partRestrict_map_inEnd W cW hM hN]
    exact (mem_splitLagrangian_iff hJM).1 hw r
  · intro hy
    choose u hu huy using (mem_splitLagrangian_iff hJN).1 hy
    obtain ⟨w, hw⟩ := (bijective_pi_map_fiber cW hJ).2 u
    have hw' : ∀ r : J, singularCohomologyB.map ℝ ℝ 1 (bordismPartIncl W cW hM hN r.1) w = u r :=
      congrFun hw
    refine ⟨w, (mem_splitLagrangian_iff hJM).2 fun r => ?_,
      (bijective_pi_partRestrict hJN).1 (funext fun r => ?_)⟩
    · rw [partRestrict_map_inEnd W cW hM hN, hw' r]
      exact hu r
    · show partRestrict N cN r.1 _ = partRestrict N cN r.1 y
      rw [partRestrict_map_outEnd W cW hM hN, hw' r]
      exact huy r

include hJ in
/-- **Split subspaces are carried backwards part by part.** -/
theorem pullLagrangian_splitLagrangian
    (b : ∀ r, Submodule ℝ (singularCohomologyB ℝ (manifoldPart N cN r).carrier ℝ 1)) :
    W.pullLagrangian (splitLagrangian N cN b) =
      splitLagrangian M cM fun r => (bordismPart W cW hM hN r).pullLagrangian (b r) := by
  have hJM : ∀ x, cM x ∈ J := fun x => hM x ▸ hJ _
  have hJN : ∀ y, cN y ∈ J := fun y => hN y ▸ hJ _
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine (mem_splitLagrangian_iff hJM).2 fun r => ?_
    rw [partRestrict_map_inEnd W cW hM hN]
    refine ⟨_, ?_, rfl⟩
    show singularCohomologyB.map ℝ ℝ 1 _ _ ∈ b r.1
    rw [← partRestrict_map_outEnd W cW hM hN]
    exact (mem_splitLagrangian_iff hJN).1 hw r
  · intro hx
    choose u hu hux using (mem_splitLagrangian_iff hJM).1 hx
    obtain ⟨w, hw⟩ := (bijective_pi_map_fiber cW hJ).2 u
    have hw' : ∀ r : J, singularCohomologyB.map ℝ ℝ 1 (bordismPartIncl W cW hM hN r.1) w = u r :=
      congrFun hw
    refine ⟨w, (mem_splitLagrangian_iff hJN).2 fun r => ?_,
      (bijective_pi_partRestrict hJM).1 (funext fun r => ?_)⟩
    · rw [partRestrict_map_outEnd W cW hM hN, hw' r]
      exact hu r
    · show partRestrict M cM r.1 _ = partRestrict M cM r.1 x
      rw [partRestrict_map_inEnd W cW hM hN, hw' r]
      exact hux r

end Bordism

end FieldTheoryResults.RTDefect

end
