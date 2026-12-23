import Canon.Geometry.Manifold.Corners.CriticalPoint

open Set
open scoped Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The printed critical point: `b` is a critical point of `f` in the sense of the source, the
derivative of `f` vanishing at `b`, read as: the differential `mfderiv I 𝓘(ℝ, ℝ) f b` sends
every tangent vector at `b` to `0`.
See more: Lurie, On the classification of topological field theories, p. 71, prose. -/
def IsPrintedCriticalPoint (f : M → ℝ) (b : M) : Prop :=
  ∀ v : TangentSpace I b, mfderiv I 𝓘(ℝ, ℝ) f b v = 0

/-- The printed critical values: the values `f b` at the printed critical points `b`.
See more: Lurie, On the classification of topological field theories, p. 71, prose. -/
def printedCriticalValues (f : M → ℝ) : Set ℝ :=
  {c | ∃ b, IsPrintedCriticalPoint I f b ∧ f b = c}

/-- A point is printed-critical iff the differential of `f` there is the zero map. -/
theorem isPrintedCriticalPoint_iff_mfderiv_eq_zero (f : M → ℝ) (b : M) :
    IsPrintedCriticalPoint I f b ↔ mfderiv I 𝓘(ℝ, ℝ) f b = 0 := by
  constructor
  · intro h
    exact ContinuousLinearMap.ext h
  · intro h v
    rw [h]
    rfl

/-- The printed critical-point condition in the partial-derivative reading: for any basis `β`
of the model space, the derivatives of `f` at `b` along the basis vectors all vanish iff the
differential of `f` at `b` is zero. -/
theorem forall_mfderiv_basis_eq_zero_iff {ι : Type*} (β : Module.Basis ι ℝ E) (f : M → ℝ)
    (b : M) : (∀ i, mfderiv I 𝓘(ℝ, ℝ) f b (β i) = 0) ↔ mfderiv I 𝓘(ℝ, ℝ) f b = 0 := by
  constructor
  · intro h
    let L : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f b
    change L = 0
    apply ContinuousLinearMap.coe_injective
    exact β.ext fun i => h i
  · intro h i
    rw [h]
    rfl

/-- For a real-valued function, a point is critical (the differential is not surjective onto `ℝ`)
iff the differential vanishes there: a linear functional to `ℝ` that is nonzero is surjective,
and the zero map is not. -/
theorem mem_criticalSet_iff_mfderiv_eq_zero (f : M → ℝ) (x : M) :
    x ∈ criticalSet I 𝓘(ℝ, ℝ) f ↔ mfderiv I 𝓘(ℝ, ℝ) f x = 0 := by
  let L : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f x
  change ¬Function.Surjective L ↔ L = 0
  constructor
  · intro hs
    by_contra h0
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 (ContinuousLinearMap.ext hc)
    exact hs fun y => ⟨(y / L v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  · intro h0 hs
    obtain ⟨v, hv⟩ := hs 1
    rw [h0] at hv
    exact zero_ne_one hv

/-- The critical set of a real-valued function is the set of points where its differential
vanishes. -/
theorem criticalSet_eq_setOf_mfderiv_eq_zero (f : M → ℝ) :
    criticalSet I 𝓘(ℝ, ℝ) f = {x | mfderiv I 𝓘(ℝ, ℝ) f x = 0} :=
  Set.ext fun x => mem_criticalSet_iff_mfderiv_eq_zero I f x

/-- The critical set of a real-valued function is the set of printed critical points. -/
theorem criticalSet_eq_setOf_isPrintedCriticalPoint (f : M → ℝ) :
    criticalSet I 𝓘(ℝ, ℝ) f = {x | IsPrintedCriticalPoint I f x} :=
  Set.ext fun x => (mem_criticalSet_iff_mfderiv_eq_zero I f x).trans
    (isPrintedCriticalPoint_iff_mfderiv_eq_zero I f x).symm

/-- `c` is a critical value of `f` iff `c = f b` for a point `b` where the differential of `f`
vanishes. -/
theorem mem_criticalValues_iff (f : M → ℝ) (c : ℝ) :
    c ∈ criticalValues I f ↔ ∃ b, mfderiv I 𝓘(ℝ, ℝ) f b = 0 ∧ f b = c := by
  simp only [criticalValues, mem_image, mem_criticalSet_iff_mfderiv_eq_zero]

/-- The critical values of `f` are the printed critical values. -/
theorem criticalValues_eq_printedCriticalValues (f : M → ℝ) :
    criticalValues I f = printedCriticalValues I f := by
  ext c
  rw [mem_criticalValues_iff]
  exact exists_congr fun b =>
    and_congr_left' (isPrintedCriticalPoint_iff_mfderiv_eq_zero I f b).symm

end Manifold
