/-
The Euler characteristic of a compact surface of finite type, in singular homology.
-/
import Canon.Bridge.Proofs.Surface.OrientableType
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.TypeCompact
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BorderedEuler

/-!
# The Euler characteristic of a surface of finite type

A compact surface of type `(g, n, 0)` is orientable in the other part of the library, has boundary exactly
when `n > 0`, and has first homology of rank fixed by `(g, n)`, so the classification there gives
it the Euler characteristic `2 - 2 g - n`.

## Main results

* `Surface.IsOfType.hasEulerChar`
-/

open Set

namespace Surface

/-- A compact surface of type `(g, n, 0)` has Euler characteristic `2 - 2 g - n`. -/
theorem IsOfType.hasEulerChar {S : Type} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0) : Canon.HasEulerChar S (2 - 2 * (g : ℤ) - n) := by
  have := h.compactSpace
  have := h.connectedSpace
  have hor := h.isOrientableManifold_other
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨r, ⟨a⟩, hpos, hzero⟩ := h.exists_addEquiv_abelianization x
  have key : ∀ {s : ℕ}, (Additive (Abelianization (FundamentalGroup S x)) ≃+ (Fin s → ℤ)) →
      s = r := fun b => by
    have e := (b.symm.trans a).toIntLinearEquiv.finrank_eq
    simpa using e
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hint : Canon.manifoldInterior 2 S = univ := eq_univ_of_forall fun y => by
      have h0 := h.topManifold_boundary_eq_empty_iff.2 rfl
      rw [h.topManifold_boundary_eq_setOf_not_isPlanarAt] at h0
      exact not_not.1 fun hy => (h0.le (hy : ¬ IsPlanarAt y) :)
    obtain ⟨g', hχ, hπ⟩ := hor.exists_surfaceGroup hint
    obtain ⟨d⟩ := hπ x
    obtain ⟨b⟩ := Canon.nonempty_abelianized_of_surfaceGroup d
    have := key b
    have := hzero rfl
    simpa [show g' = g by omega] using hχ
  · obtain ⟨g', b, hS, -, -⟩ := hor.exists_isSurfaceOfType x
    have hb : 0 < b := Nat.pos_of_ne_zero fun hb => by
      obtain ⟨σ⟩ := hS.boundaryComponents
      subst hb
      have hne : (TopManifold.boundary 2 S).Nonempty := nonempty_iff_ne_empty.2 fun he =>
        hn.ne' (h.topManifold_boundary_eq_empty_iff.1 he)
      rw [h.topManifold_boundary_eq_setOf_not_isPlanarAt] at hne
      obtain ⟨y, hy⟩ := hne
      exact (σ (ConnectedComponents.mk ⟨y, hy⟩)).elim0
    obtain ⟨d⟩ := hS.firstHomology x
    have := key d
    have := hpos hn
    have hχ := hS.hasEulerChar hb
    rw [Canon.surfaceEulerChar] at hχ
    convert hχ using 1
    omega

end Surface
