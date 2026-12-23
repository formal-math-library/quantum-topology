/-
Averages of forms over a compact group and invariant primitives.
-/
import Canon.Lemmas.ChernSimons.Universal.InvariantForms
import Canon.Lemmas.Manifold.DifferentialForm.SliceIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Averages of forms over a compact group

A compact Lie group `G` acts smoothly from the right on a manifold `M` without boundary.  Weighted
integrals over `g` of the translates `R_g^* η` commute with the exterior derivative; with the
Haar measure they turn primitives into invariant, and families of primitives into equivariant,
ones.

## Main results

* `ChernSimons.Universal.exists_invariant_primitive`: an exact invariant form has an invariant
  primitive.
* `ChernSimons.Universal.exists_equivariant_primitive`: exact forms depending equivariantly on
  the Lie algebra have primitives depending linearly and equivariantly on it.
-/

open MulOpposite Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [MulAction Gᵐᵒᵖ M] {k : ℕ}

/-- The weighted integral of the right translates of a form. -/
def groupAverage [MeasurableSpace G] (μ : Measure G) (w : G → ℝ)
    (η : (p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ) :
    (p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ :=
  sliceIntegral IM I μ w (pullback (IM.prod I) IM (fun x : M × G => op x.2 • x.1) η)

variable {I IM} [IsManifold I ∞ G] [IsManifold IM ∞ M] [IM.Boundaryless]
  (hact : ContMDiff (IM.prod I) IM ∞ fun x : M × G => op x.2 • x.1)

include hact

omit [IsManifold I ∞ G] [IsManifold IM ∞ M] [IM.Boundaryless] in
/-- A slice of the form pulled back along the action is a translate. -/
theorem pullback_slice_pullback_act (η : (p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ) (g : G) :
    pullback IM (IM.prod I) (fun p : M => (p, g))
        (pullback (IM.prod I) IM (fun x : M × G => op x.2 • x.1) η) =
      pullback IM IM (fun p : M => op g • p) η := by
  have hs : MDifferentiable IM (IM.prod I) fun p : M => (p, g) :=
    ((contMDiff_id.prodMk contMDiff_const :
      ContMDiff IM (IM.prod I) ∞ fun p : M => (p, g))).mdifferentiable (by simp)
  rw [← pullback_comp (hact.mdifferentiable (by simp)) hs]
  rfl

omit hact [IsManifold I ∞ G] [IsManifold IM ∞ M] [IM.Boundaryless] [MulAction Gᵐᵒᵖ M] in
/-- The value of a finite sum of forms. -/
theorem sum_form_apply {ι : Type*} (s : Finset ι)
    (f : ι → (p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ) (p : M)
    (v : Fin k → TangentSpace IM p) : (∑ i ∈ s, f i) p v = ∑ i ∈ s, f i p v :=
  map_sum ({ toFun := fun η => η p v, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    ((p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ) →+ ℝ) f s

variable {η : (p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm IM η)

include hη

/-- The translates of a smooth form at a point depend continuously on the group element. -/
theorem continuous_translate_apply (p : M) (v : Fin k → TangentSpace IM p) :
    Continuous fun g : G => pullback IM IM (fun p : M => op g • p) η p v := by
  have h : Continuous fun g : G => pullback IM (IM.prod I) (fun p : M => (p, g))
      (pullback (IM.prod I) IM (fun x : M × G => op x.2 • x.1) η) p v :=
    (ContinuousAlternatingMap.apply ℝ EM ℝ (show Fin k → EM from v)).continuous.comp
      (continuous_slice (hη.pullback hact) p)
  simpa only [pullback_slice_pullback_act hact] using h

variable [FiniteDimensional ℝ EM] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [IsFiniteMeasure μ] {w : G → ℝ} (hw : Continuous w)

include hw

omit [FiniteDimensional ℝ EM] in
/-- The translates of a smooth form at a point are integrable. -/
theorem integrable_translate_apply (p : M) (v : Fin k → TangentSpace IM p) :
    Integrable (fun g : G => w g * pullback IM IM (fun p : M => op g • p) η p v) μ :=
  (hw.mul (continuous_translate_apply hact hη p v)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [FiniteDimensional ℝ EM] in
/-- The value of an average. -/
theorem groupAverage_apply (p : M) (v : Fin k → TangentSpace IM p) :
    groupAverage I IM μ w η p v =
      ∫ g, w g * pullback IM IM (fun p : M => op g • p) η p v ∂μ := by
  refine (sliceIntegral_apply (hη.pullback hact) hw p v).trans ?_
  simp only [pullback_slice_pullback_act hact, smul_eq_mul]

/-- The average of a smooth form is smooth. -/
theorem isSmoothForm_groupAverage : IsSmoothForm IM (groupAverage I IM μ w η) :=
  isSmoothForm_sliceIntegral (hη.pullback hact) hw

/-- The exterior derivative commutes with averages. -/
theorem extDeriv_groupAverage (hdη : IsSmoothForm IM (extDeriv IM η)) :
    extDeriv IM (groupAverage I IM μ w η) = groupAverage I IM μ w (extDeriv IM η) := by
  have h : IsSmoothForm (IM.prod I)
      (extDeriv (IM.prod I) (pullback (IM.prod I) IM (fun x : M × G => op x.2 • x.1) η)) := by
    rw [extDeriv_pullback hη hact]
    exact hdη.pullback hact
  refine (extDeriv_sliceIntegral (hη.pullback hact) h hw).trans ?_
  rw [extDeriv_pullback hη hact]
  rfl

end ChernSimons.Universal

namespace ChernSimons.Universal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction Gᵐᵒᵖ M] {k : ℕ}
  (hact : ContMDiff (IM.prod I) IM ∞ fun x : M × G => op x.2 • x.1)

include hact

section LeftInvariant

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
  [Measure.IsMulLeftInvariant μ]

omit [FiniteDimensional ℝ EM] in
/-- A translate of an average is the average for the shifted weight. -/
theorem pullback_groupAverage {η : (p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ}
    (hη : IsSmoothForm IM η) {w : G → ℝ} (hw : Continuous w) (h : G) :
    pullback IM IM (fun p : M => op h • p) (groupAverage I IM μ w η) =
      groupAverage I IM μ (fun g => w (h⁻¹ * g)) η := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have hw' : Continuous fun g => w (h⁻¹ * g) := hw.comp (continuous_const.mul continuous_id)
  funext p
  ext v
  rw [pullback_apply, groupAverage_apply hact hη hw, groupAverage_apply hact hη hw',
    ← integral_mul_left_eq_self (fun g => w (h⁻¹ * g) *
      pullback IM IM (fun p : M => op g • p) η p v) h]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [inv_mul_cancel_left]
  refine congrArg (w g * ·) ?_
  show pullback IM IM (fun p : M => op h • p) (pullback IM IM (fun p : M => op g • p) η) p v = _
  rw [← pullback_comp ((contMDiff_translate hact g).mdifferentiable (by simp))
      ((contMDiff_translate hact h).mdifferentiable (by simp)),
    show (fun p : M => op g • p) ∘ (fun p : M => op h • p) = fun p : M => op (h * g) • p from
      funext fun p => by simp [smul_smul, ← op_mul]]

end LeftInvariant

/-- **An exact invariant form has an invariant primitive.** -/
theorem exists_invariant_primitive {τ : (p : M) → TangentSpace IM p [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hτ : IsSmoothForm IM τ) (hinv : IsInvariantForm G IM τ)
    {β : (p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ} (hβ : IsSmoothForm IM β)
    (hdβ : extDeriv IM β = τ) :
    ∃ β' : (p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ,
      IsSmoothForm IM β' ∧ IsInvariantForm G IM β' ∧ extDeriv IM β' = τ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  set μ : Measure G := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ :
    TopologicalSpace.PositiveCompacts G))⟩
  have h1 : Continuous fun _ : G => (1 : ℝ) := continuous_const
  refine ⟨groupAverage I IM μ (fun _ => 1) β, isSmoothForm_groupAverage hact hβ h1,
    fun g => pullback_groupAverage hact hβ h1 g, ?_⟩
  rw [extDeriv_groupAverage hact hβ h1 (hdβ ▸ hτ), hdβ]
  funext p
  ext v
  rw [groupAverage_apply hact hτ h1]
  simp [hinv _]

/-- **Equivariant families of exact forms have equivariant families of primitives.** -/
theorem exists_equivariant_primitive [FiniteDimensional ℝ E]
    (α : GroupLieAlgebra I G →ₗ[ℝ] ((p : M) → TangentSpace IM p [⋀^Fin (k + 1)]→L[ℝ] ℝ))
    (hα : ∀ X, IsSmoothForm IM (α X))
    (heq : ∀ (g : G) (X : GroupLieAlgebra I G),
      pullback IM IM (fun p : M => op g • p) (α X) = α (LieGroup.adjoint I G g X))
    (hex : ∀ X, ∃ ν : (p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ,
      IsSmoothForm IM ν ∧ extDeriv IM ν = α X) :
    ∃ ν : GroupLieAlgebra I G →ₗ[ℝ] ((p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ),
      (∀ X, IsSmoothForm IM (ν X)) ∧
      (∀ (g : G) (X : GroupLieAlgebra I G),
        pullback IM IM (fun p : M => op g • p) (ν X) = ν (LieGroup.adjoint I G g X)) ∧
      ∀ X, extDeriv IM (ν X) = α X := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  set μ : Measure G := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ :
    TopologicalSpace.PositiveCompacts G))⟩
  let b := Module.finBasis ℝ E
  let b' : Fin (Module.finrank ℝ E) → GroupLieAlgebra I G := fun i => b i
  choose ν₀ hν₀ hdν₀ using fun i => hex (b' i)
  set c : GroupLieAlgebra I G → Fin (Module.finrank ℝ E) → G → ℝ := fun X i g =>
    b.coord i (@id E (LieGroup.adjoint I G g⁻¹ X))
  have hc : ∀ X i, Continuous (c X i) := fun X i =>
    (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp
      ((LieGroup.contMDiff_adjoint_apply I).continuous.comp (continuous_inv.prodMk continuous_const))
  set ν : GroupLieAlgebra I G → ((p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ) := fun X =>
    ∑ i, groupAverage I IM μ (c X i) (ν₀ i) with hνdef
  have hval : ∀ X p v, ν X p v =
      ∑ i, ∫ g, c X i g * pullback IM IM (fun p : M => op g • p) (ν₀ i) p v ∂μ := fun X p v => by
    simp only [hνdef, sum_form_apply, groupAverage_apply hact (hν₀ _) (hc X _)]
  have hlin : IsLinearMap ℝ ν := by
    refine ⟨fun X Y => ?_, fun r X => ?_⟩
    · funext p
      ext v
      refine (hval _ p v).trans (Eq.trans ?_ (congrArg₂ (· + ·) (hval X p v) (hval Y p v)).symm)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_add (integrable_translate_apply hact (hν₀ i) (hc X i) p v)
        (integrable_translate_apply hact (hν₀ i) (hc Y i) p v)]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      show b.coord i (LieGroup.adjoint I G g⁻¹ (X + Y) : E) * _ = _
      rw [map_add]
      exact (congrArg (· * _) (map_add (b.coord i) _ _)).trans (add_mul _ _ _)
    · funext p
      ext v
      refine (hval _ p v).trans (Eq.trans ?_ (congrArg (r * ·) (hval X p v)).symm)
      simp only [Finset.mul_sum, ← integral_const_mul]
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun g => ?_)
      show b.coord i (LieGroup.adjoint I G g⁻¹ (r • X) : E) * _ = r * (c X i g * _)
      rw [map_smul, ← mul_assoc]
      exact congrArg (· * _) ((map_smul (b.coord i) r _).trans (smul_eq_mul r _))
  have hsum : ∀ {q : ℕ} (f : Fin (Module.finrank ℝ E) → (p : M) → TangentSpace IM p [⋀^Fin q]→L[ℝ] ℝ),
      (∀ i, IsSmoothForm IM (f i)) → IsSmoothForm IM (∑ i, f i) ∧
        extDeriv IM (∑ i, f i) = ∑ i, extDeriv IM (f i) := by
    intro q f hf
    let f' : Fin (Module.finrank ℝ E) → smoothForms IM M q := fun i => ⟨f i, hf i⟩
    have h1 : (∑ i, f i) = ((∑ i, f' i : smoothForms IM M q) : _) :=
      (AddSubmonoidClass.coe_finsetSum f' Finset.univ).symm
    exact h1 ▸ ⟨(∑ i, f' i).2, map_sum (extDerivLinear IM M q) f' Finset.univ⟩
  refine ⟨hlin.mk' ν, fun X => (hsum _ fun i => isSmoothForm_groupAverage hact (hν₀ i) (hc X i)).1,
    fun h X => ?_, fun X => ?_⟩
  · show pullback IM IM (fun p : M => op h • p) (ν X) = ν (LieGroup.adjoint I G h X)
    funext p
    ext v
    rw [pullback_apply]
    simp only [hνdef, sum_form_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show pullback IM IM (fun p : M => op h • p) (groupAverage I IM μ (c X i) (ν₀ i)) p v = _
    rw [pullback_groupAverage hact (hν₀ i) (hc X i) h]
    congr 3
    funext g
    show b.coord i (LieGroup.adjoint I G (h⁻¹ * g)⁻¹ X : E) = b.coord i _
    rw [mul_inv_rev, inv_inv, LieGroup.adjoint_mul_apply]
    rfl
  · show extDeriv IM (ν X) = α X
    rw [hνdef, (hsum _ fun i => isSmoothForm_groupAverage hact (hν₀ i) (hc X i)).2]
    simp only [extDeriv_groupAverage hact (hν₀ _) (hc X _) ((hdν₀ _).symm ▸ hα _), hdν₀]
    funext p
    ext v
    rw [sum_form_apply]
    refine (Finset.sum_congr rfl fun i _ =>
      groupAverage_apply hact (hα (b' i)) (hc X i) p v).trans ?_
    rw [← integral_finsetSum _ fun i _ => integrable_translate_apply hact (hα (b' i)) (hc X i) p v]
    have hX : ∀ g : G, ∑ i, c X i g * pullback IM IM (fun p : M => op g • p) (α (b' i)) p v =
        α X p v := fun g => by
      let L : GroupLieAlgebra I G →ₗ[ℝ] ℝ :=
        { toFun := fun Y => pullback IM IM (fun p : M => op g • p) (α Y) p v
          map_add' := fun Y Z => by rw [map_add]; rfl
          map_smul' := fun r Y => by rw [map_smul]; rfl }
      let L' : E →ₗ[ℝ] ℝ :=
        { toFun := fun e => L e
          map_add' := fun e e' => L.map_add e e'
          map_smul' := fun r e => L.map_smul r e }
      have h1 := congrArg L' (b.sum_repr (@id E (LieGroup.adjoint I G g⁻¹ X)))
      rw [map_sum] at h1
      simp only [map_smul, smul_eq_mul] at h1
      refine h1.trans ?_
      show pullback IM IM (fun p : M => op g • p) (α (LieGroup.adjoint I G g⁻¹ X)) p v = _
      have h2 := adjoint_inv_adjoint_apply (I := I) g⁻¹ X
      rw [inv_inv] at h2
      rw [heq, h2]
    simp only [hX, integral_const, probReal_univ, one_smul]

end ChernSimons.Universal
