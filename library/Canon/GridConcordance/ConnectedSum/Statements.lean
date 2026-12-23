/-
Connected sums, mirror images and reverses of knots and their filtered hat complexes: statement.
-/
import Canon.GridConcordance.HatComplex
import Canon.Knot.SphereConnectedSum
import Canon.Knot.SphereMirror

/-!
# The Künneth formula for the knot filtration

## Main statements

* `GridConcordance.isHatKnotComplex_connectedSum_mirror_reverse`
-/

namespace GridConcordance

open scoped Manifold
open Metric

/-- **The Künneth formula.**  Any two oriented knots of the three-sphere have a connected sum,
and every knot has a filtered hat complex.  The complex of a connected sum is filtered chain
homotopy equivalent to the tensor product of those of the summands, in which levels add; the
complex of the mirror image is filtered chain homotopy equivalent to the dual, with the filtration
negated; and the complex of the reversed knot is filtered chain homotopy equivalent to that of
the knot.

Catalogue: qt-thm-w-step-kunneth-formula-connected-sum

Convention: the filtered complex of a knot is read on its grid diagrams, as Theorem 3.3 of Manolescu–Ozsváth–Sarkar allows. -/
theorem isHatKnotComplex_connectedSum_mirror_reverse :
    (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        ∃ C, IsHatKnotComplex K C) ∧
      (∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∃ K, Knot.IsSphereConnectedSum K₁ K₂ K) ∧
          ∀ K C₁ C₂ C, Knot.IsSphereConnectedSum K₁ K₂ K → IsHatKnotComplex K₁ C₁ →
            IsHatKnotComplex K₂ C₂ → IsHatKnotComplex K C → C.Equivalent (C₁.tensor C₂)) ∧
      (∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) C C',
        IsHatKnotComplex K C → IsHatKnotComplex K.sphereMirror C' → C'.Equivalent C.dual) ∧
      ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) C C',
        IsHatKnotComplex K C → IsHatKnotComplex K.reverse C' → C'.Equivalent C :=
  sorry

end GridConcordance
