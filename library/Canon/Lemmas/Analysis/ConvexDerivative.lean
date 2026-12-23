/-
Smooth functions whose values and whose derivatives lie in given convex sets.
-/
import Canon.Lemmas.Manifold.ConvexDerivative

/-!
# Smooth functions with given values and derivatives

The case of a normed space of `Manifold.exists_contMDiff_forall_mem_convex_of_local`.

## Main result

* `exists_contDiff_forall_mem_convex_of_local`: the smooth function.
-/

open Set Topology
open scoped ContDiff Manifold

/-- **Smooth functions with given values and derivatives.**  If there are locally smooth functions
with values in the convex sets `t x`, whose derivatives at the points of `Z` lie in the convex sets
`d x`, then there is such a function on the whole space.  At the points of `Z` the only value is
`0`. -/
theorem exists_contDiff_forall_mem_convex_of_local {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : E → Set F} {d : E → Set (E →L[ℝ] F)} {Z : Set E} (ht : ∀ x, Convex ℝ (t x))
    (hd : ∀ x, Convex ℝ (d x)) (hZ : ∀ x ∈ Z, t x ⊆ {0})
    (h : ∀ x, ∃ g : E → F, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ g y ∈ t y ∧
      (y ∈ Z → fderiv ℝ g y ∈ d y)) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x, g x ∈ t x ∧ (x ∈ Z → fderiv ℝ g x ∈ d x) := by
  have hf : ∀ (g : E → F) x, mvfderiv 𝓘(ℝ, E) g x = fderiv ℝ g x := fun g x => mfderiv_eq_fderiv
  obtain ⟨g, hg, hgt⟩ := Manifold.exists_contMDiff_forall_mem_convex_of_local (I := 𝓘(ℝ, E))
    (d := d) ht hd hZ fun x => (h x).imp fun g hg => hg.mono fun y hy =>
      ⟨hy.1.contMDiffAt, hy.2.1, fun hyZ => (hf g y).symm ▸ hy.2.2 hyZ⟩
  exact ⟨g, hg.contDiff, fun x => ⟨(hgt x).1, fun hx => hf g x ▸ (hgt x).2 hx⟩⟩
