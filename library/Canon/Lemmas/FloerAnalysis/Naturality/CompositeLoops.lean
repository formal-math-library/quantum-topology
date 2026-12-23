/-
Uniqueness of the composites along paths of edges from that along loops at one vertex.
-/
import Canon.FloerAnalysis.Naturality.System

/-!
# Composites along loops

If the vertices of a based manifold are joined by paths of edges and every loop at one vertex has
the identity as composite, then so has every loop, and any two paths with the same ends have the
same composite.

## Main results

* `FloerAnalysis.IsMoveComposite.eq_refl_of_loops`: the loops at every vertex from those at one.
* `FloerAnalysis.IsMoveComposite.unique_of_loops`: uniqueness of composites from the loops at one
  vertex.
-/

open scoped Manifold Polynomial

noncomputable section

namespace FloerAnalysis

variable {X : BasedThreeManifold} {f : HeegaardFloer.Flavour} {s : X.SpinClass}

/-- If all loops at `n₀` have trivial composite and every vertex is joined to `n₀` in both
directions, then all loops have trivial composite. -/
theorem IsMoveComposite.eq_refl_of_loops {n₀ : FloerVertex X f s}
    (hjoin : ∀ n n' : FloerVertex X f s, ∃ m, IsMoveComposite n n' m)
    (hloop : ∀ m, IsMoveComposite n₀ n₀ m → m = LinearEquiv.refl _ _) {n : FloerVertex X f s}
    {ℓ : n.floerGroup ≃ₗ[(ZMod 2)[X]] n.floerGroup} (hℓ : IsMoveComposite n n ℓ) :
    ℓ = LinearEquiv.refl _ _ := by
  obtain ⟨a, ha⟩ := hjoin n₀ n
  obtain ⟨b, hb⟩ := hjoin n n₀
  have h₁ := hloop _ (ha.trans hb)
  have h₂ := hloop _ ((ha.trans hℓ).trans hb)
  ext x
  obtain ⟨y, rfl⟩ := a.surjective x
  apply b.injective
  have e₁ : b (a y) = y := LinearEquiv.congr_fun h₁ y
  have e₂ : b (ℓ (a y)) = y := LinearEquiv.congr_fun h₂ y
  simpa [e₁] using e₂

/-- If all loops at one vertex have trivial composite and any two vertices are joined, then any
two paths with the same ends have the same composite. -/
theorem IsMoveComposite.unique_of_loops {n₀ : FloerVertex X f s}
    (hjoin : ∀ n n' : FloerVertex X f s, ∃ m, IsMoveComposite n n' m)
    (hloop : ∀ m, IsMoveComposite n₀ n₀ m → m = LinearEquiv.refl _ _) {n n' : FloerVertex X f s}
    {m m' : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup} (h : IsMoveComposite n n' m)
    (h' : IsMoveComposite n n' m') : m = m' := by
  obtain ⟨r, hr⟩ := hjoin n' n
  have e := eq_refl_of_loops hjoin hloop (h.trans hr)
  have e' := eq_refl_of_loops hjoin hloop (h'.trans hr)
  ext x
  exact r.injective ((LinearEquiv.congr_fun e x).trans (LinearEquiv.congr_fun e' x).symm)

end FloerAnalysis

end
