/-
Tests of `Manifold.IsDoublePoint`.
-/
import Canon.Geometry.Manifold.DoublePoint
import Canon.Lemmas.Manifold.DoublePointCurve
import Canon.Lemmas.Manifold.NodalCurves

/-!
# Tests of double points

For curves on the real line and for maps of the circle, `Manifold.IsDoublePoint` is the source's
condition on derivative vectors.  The origin is a double point of the nodal cubic, the only one;
it is not a double point of a curve that touches itself there, nor of a curve that passes three
times through it.  An injective map has no double point.
-/

namespace Manifold.DoublePointSanity

open scoped Manifold

/-- **The source's notion.**  For a curve `γ : ℝ → ℝ³`, the point `p` is a double point exactly
when its preimage consists of two parameters `s ≠ t` and the derivative vectors `γ′(s)`, `γ′(t)`
are linearly independent. -/
theorem isDoublePoint_line_iff (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    IsDoublePoint 𝓘(ℝ, ℝ) γ p ↔
      ∃ s t : ℝ, s ≠ t ∧ γ ⁻¹' {p} = {s, t} ∧ LinearIndependent ℝ ![deriv γ s, deriv γ t] :=
  isDoublePoint_real_iff γ p

/-- **Closed curves.**  For a differentiable map `f` of the circle to `ℝ³`, the point `p` is a
double point exactly when its preimage consists of two different points `exp (i s)`,
`exp (i t)` of the circle and the derivatives of `t ↦ f (exp (i t))` at `s` and `t` are linearly
independent. -/
theorem isDoublePoint_circle_iff_deriv {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (hf : MDifferentiable (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f) (p : EuclideanSpace ℝ (Fin 3)) :
    IsDoublePoint (𝓡 1) f p ↔
      ∃ s t : ℝ, Circle.exp s ≠ Circle.exp t ∧ f ⁻¹' {p} = {Circle.exp s, Circle.exp t} ∧
        LinearIndependent ℝ ![deriv (f ∘ Circle.exp) s, deriv (f ∘ Circle.exp) t] :=
  isDoublePoint_circle_iff hf p

/-- The origin is a double point of the nodal cubic `t ↦ (t² - 1, t (t² - 1), 0)`: its
preimages are `1` and `-1`, with velocities `(2, 2, 0)` and `(-2, 2, 0)`. -/
theorem isDoublePoint_nodalCubic : IsDoublePoint 𝓘(ℝ, ℝ) nodalCubic 0 :=
  (isDoublePoint_real_iff _ _).2
    ⟨1, -1, by norm_num, nodalCubic_preimage_zero, linearIndependent_deriv_nodalCubic⟩

/-- The origin is the only double point of the nodal cubic. -/
theorem isDoublePoint_nodalCubic_iff (p : EuclideanSpace ℝ (Fin 3)) :
    IsDoublePoint 𝓘(ℝ, ℝ) nodalCubic p ↔ p = 0 := by
  constructor
  · intro h
    obtain ⟨s, t, hst, hpre, -⟩ := (isDoublePoint_real_iff _ _).1 h
    have hs : nodalCubic s = p := by
      have : s ∈ nodalCubic ⁻¹' {p} := by rw [hpre]; exact Or.inl rfl
      exact this
    have ht : nodalCubic t = p := by
      have : t ∈ nodalCubic ⁻¹' {p} := by rw [hpre]; exact Or.inr rfl
      exact this
    rw [← hs]
    exact nodalCubic_eq_zero_of_eq (hs.trans ht.symm) hst
  · rintro rfl
    exact isDoublePoint_nodalCubic

/-- The origin is not a double point of the curve `t ↦ (t² - 1, t (t² - 1)², 0)`, although it
has exactly two preimages with nonzero velocities: the two velocities `(2, 0, 0)` and
`(-2, 0, 0)` are parallel, the curve touches itself. -/
theorem not_isDoublePoint_tacnodeCurve : ¬ IsDoublePoint 𝓘(ℝ, ℝ) tacnodeCurve 0 := by
  intro h
  obtain ⟨s, t, hst, hpre, hli⟩ := (isDoublePoint_real_iff _ _).1 h
  rw [tacnodeCurve_preimage_zero] at hpre
  have hs : s ∈ ({1, -1} : Set ℝ) := by rw [hpre]; exact Or.inl rfl
  have ht : t ∈ ({1, -1} : Set ℝ) := by rw [hpre]; exact Or.inr rfl
  rcases hs with rfl | hs <;> rcases ht with rfl | ht
  · exact hst rfl
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    exact not_linearIndependent_deriv_tacnodeCurve hli
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    apply not_linearIndependent_deriv_tacnodeCurve
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro a b hab
    have h2 := hli b a (by rw [add_comm]; exact hab)
    exact ⟨h2.2, h2.1⟩
  · rw [Set.mem_singleton_iff] at hs ht
    exact hst (hs.trans ht.symm)

/-- The origin is not a double point of the curve `t ↦ (t (t² - 1), t² (t² - 1), 0)`, which
passes through it three times, with pairwise independent velocities. -/
theorem not_isDoublePoint_tripleCurve : ¬ IsDoublePoint 𝓘(ℝ, ℝ) tripleCurve 0 := by
  rintro ⟨s, t, -, hpre, -⟩
  rw [tripleCurve_preimage_zero] at hpre
  have h0 : (0 : ℝ) ∈ ({s, t} : Set ℝ) := by rw [← hpre]; simp
  have h1 : (1 : ℝ) ∈ ({s, t} : Set ℝ) := by rw [← hpre]; simp
  have h2 : (-1 : ℝ) ∈ ({s, t} : Set ℝ) := by rw [← hpre]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1 h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

/-- An injective map has no double point. -/
theorem not_isDoublePoint_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (J : ModelWithCorners ℝ E H)
    {f : N → F} (hf : Function.Injective f) (p : F) : ¬ IsDoublePoint J f p := by
  rintro ⟨t₁, t₂, hne, hpre, -⟩
  have h1 : f t₁ = p := by
    have : t₁ ∈ f ⁻¹' {p} := by rw [hpre]; exact Or.inl rfl
    exact this
  have h2 : f t₂ = p := by
    have : t₂ ∈ f ⁻¹' {p} := by rw [hpre]; exact Or.inr rfl
    exact this
  exact hne (hf (h1.trans h2.symm))

/-- A double point lies in the image of the map. -/
theorem mem_range_of_isDoublePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {J : ModelWithCorners ℝ E H}
    {f : N → F} {p : F} (h : IsDoublePoint J f p) : p ∈ Set.range f := by
  obtain ⟨t₁, t₂, -, hpre, -⟩ := h
  have : t₁ ∈ f ⁻¹' {p} := by rw [hpre]; exact Or.inl rfl
  exact ⟨t₁, this⟩

/-- A point with a preimage at which the curve is not differentiable is not a double point. -/
theorem not_isDoublePoint_of_not_differentiableAt {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hs : ¬ DifferentiableAt ℝ γ s) : ¬ IsDoublePoint 𝓘(ℝ, ℝ) γ (γ s) := by
  intro h
  obtain ⟨a, b, -, hpre, hli⟩ := (isDoublePoint_real_iff _ _).1 h
  have hmem : s ∈ ({a, b} : Set ℝ) := by rw [← hpre]; exact rfl
  have h0 : deriv γ s = 0 := deriv_zero_of_not_differentiableAt hs
  have hne := ne_zero_of_linearIndependent_pair hli
  rcases hmem with rfl | hmem
  · exact hne.1 h0
  · rw [Set.mem_singleton_iff] at hmem
    subst hmem
    exact hne.2 h0

end Manifold.DoublePointSanity
