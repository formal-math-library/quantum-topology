/-
Surfaces by genus and number of punctures in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.SymmetricBand
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.StandardSurface
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.Basic

/-!
# Surfaces by genus and number of punctures in the two parts of the library

`Surface.IsOfType F g 0 p` says that `F` is the standard closed surface of genus `g` in `ℝ³` with
`p` points removed.  `Canon.IsPuncturedClosedSurface g p F` says the same with any closed surface
of genus `g`, read through the first homology, and `Canon.IsFiniteTypeSurface` forgets the two
numbers.

## Main results

* `Surface.isSurfaceOfType_standard`: the standard surface has type `(g, 0)` in the other part of the library.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- The standard closed surface of genus `g` is a surface of type `(g, 0)` in the other part of the library:
compact, connected, orientable, without boundary, with first homology free of rank `2 g`. -/
theorem isSurfaceOfType_standard (g : ℕ) : Canon.IsSurfaceOfType g 0 (standard g) where
  orientable :=
    Canon.isOrientableManifold_of_manifoldOrientation (standardOrientation g).toOther
  compactSpace := isCompact_iff_compactSpace.1 (isCompact_standard g)
  connectedSpace := (isOfType_of_homeomorph_standard (Homeomorph.refl (standard g))).connectedSpace
  boundaryComponents := by
    have : IsEmpty (Canon.manifoldBoundary 2 (standard g)) :=
      Set.isEmpty_coe_sort.2 (Canon.manifoldBoundary_eq_empty_iff.2
        Canon.manifoldInterior_eq_univ_of_chartedSpace)
    have : IsEmpty (ConnectedComponents (Canon.manifoldBoundary 2 (standard g))) :=
      ⟨fun c => (ConnectedComponents.surjective_coe c).elim fun x _ => isEmptyElim x⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩
  firstHomology x := by
    exact
      (isOfType_of_homeomorph_standard
        (Homeomorph.refl (standard g))).nonempty_addEquiv_abelianization_of_closed x

end Surface
