/-
Values of the LMO series of homology cylinders in diagrams coloured by the homology.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Transport
import Canon.FiniteTypeFoundations.SymplecticJacobi.Phi

/-!
# Values of `Z̃^Y` in diagrams coloured by the homology

The series `Z̃^Y` of a homology cylinder has the colours `i⁺`, `i⁻`.  The theorem on the Lie algebra
of homology cylinders reads it in the diagrams coloured by the homology of the surface, through the
isomorphism `χ⁻¹ ∘ s ∘ φ`.

## Main definitions

* `FiniteTypeFoundations.CylinderLie.homologyColours ω`: the map `χ⁻¹ ∘ s ∘ φ`, for the form `ω`.
* `FiniteTypeFoundations.CylinderLie.IsYValueImage F Φ x z`: `z` is the image of a value of `Z̃^Y`
  of the cylinder `x` under `F = χ⁻¹ ∘ s ∘ φ`.
-/

open StrandChord

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

/-- The map `χ⁻¹ ∘ s ∘ φ`: a leg of colour `i⁻` gets the class `α_i` of the meridian and a leg of
colour `i⁺` the class `β_i` of the parallel. -/
def homologyColours {g : ℕ} (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) :
    JacobiSeries ℚ (Fin g ⊕ Fin g) → SymplecticJacobi.Series (RationalHomology g) :=
  SymplecticJacobi.Series.chiInverseSPhi ω rationalMeridian rationalParallel

/-- Equal forms give equal maps. -/
theorem homologyColours_congr {g : ℕ} {ω ω' : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ}
    (h : ω = ω') : homologyColours ω = homologyColours ω' := congrArg _ h

/-- The series `z` of diagrams coloured by `H_ℚ` is the **image of a value of `Z̃^Y`** of the
homology cylinder `x`, for the associator `Φ`, under the map `F = χ⁻¹ ∘ s ∘ φ`, which gives the
legs classes of meridians and parallels of the surface.  `F` can be no other map; it is an argument
so that theorems can name it.

See more: chm-functorial-lmo-invariant p.47, Z̃^Y composed with a map, there φ ; chm-functorial-lmo-invariant p.43 ; chm-functorial-lmo-invariant p.45, φ
Convention: φ is followed by s and χ⁻¹, as Habiro and Massuyeau do, which takes the order off the legs; only χ⁻¹ uses the form ω, in the source the intersection form, here any bilinear form on H_ℚ: others lie outside its domain. A relation, as existence and uniqueness of values are theorems. -/
def IsYValueImage {g : ℕ} {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ}
    (F : JacobiSeries ℚ (Fin g ⊕ Fin g) → SymplecticJacobi.Series (RationalHomology g))
    (Φ : CompletedChordAlgebra ℚ (Fin 3)) (x : Cylinder g)
    (z : SymplecticJacobi.Series (RationalHomology g))
    (_hF : F = homologyColours ω := by exact homologyColours_congr rfl) : Prop :=
  ∃ u, IsYValue Φ x u ∧ z = F u

end FiniteTypeFoundations.CylinderLie

end
