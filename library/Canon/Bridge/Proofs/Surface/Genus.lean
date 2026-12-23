/-
The genus of a closed oriented surface in the two parts of the library.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.Surface.ClosedHomology
import Canon.Lemmas.Surface.TypeCompact
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType

/-!
# The genus of a closed surface in the two parts of the library

A closed connected oriented surface of the other part of the library has the type of one of the standard
surfaces of that library.  Both parts of the library compute the abelianised fundamental group of a closed
surface of genus `g` to be free of rank `2 g`, so the genus is the same.

## Main results

* `Surface.IsOfType.isSurfaceOfType_other`: a closed surface of genus `g` is one of type `(g, 0)`
  in the other part of the library, provided it carries the structure of a closed oriented manifold.
-/

open scoped Manifold ContDiff

namespace Surface

/-- A closed oriented surface of the other part of the library which is of genus `g` in this library is of
type `(g, 0)` in the other. -/
theorem IsOfType.isSurfaceOfType_other {T : Canon.ClosedOrientedManifold 2} {g : ℕ}
    (h : IsOfType T.carrier g 0 0) : Canon.IsSurfaceOfType g 0 T.carrier := by
  have := h.connectedSpace
  obtain ⟨n, e, -⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface T
  have hn : Canon.IsSurfaceOfType n 0 T.carrier :=
    (Canon.StandardSurface.isSurfaceOfType n).of_homeomorph e.toHomeomorph.symm
  obtain ⟨x⟩ : Nonempty T.carrier := ConnectedSpace.toNonempty
  obtain ⟨a⟩ := h.nonempty_addEquiv_abelianization_of_closed x
  obtain ⟨b⟩ := hn.firstHomology x
  obtain rfl : n = g := by
    have := (a.symm.trans b).toIntLinearEquiv.finrank_eq
    simp only [Module.finrank_fin_fun] at this
    omega
  exact hn

end Surface
