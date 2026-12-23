/-
The cabling maps of the algebraic cables on the skein of the solid torus.
-/
import Canon.Homfly.FramedAnnulus
import Canon.Lemmas.FurtherTheory.AlgebraicCable.Gluing

/-!
# Algebraic cables in the skein of the solid torus

The algebraic `(m, n)` cable of a framed knot lies on a torus around the knot, winds `m` times along
the longitude of the framing and `n` times along the meridian, and is framed by the torus.  The
inclusion of a neighbourhood of the cable in one of the knot induces a linear map of the skein of
the solid torus, which turns a decoration of the cable into a decoration of the knot.

## Main definitions

* `FurtherTheory.algebraicCableInclusion γ`: the inclusion of the neighbourhood of the cable.
* `FurtherTheory.algebraicCableMap v s γ`: the cabling map of the cable with `(m, n) = γ (1, 0)`.
-/

noncomputable section

namespace FurtherTheory

open scoped Manifold ContDiff
open Skein Homfly Homfly.FramedAnnulus

variable {F : Type*} [Field F] (v s : Fˣ)

/-- The inclusion of a tubular neighbourhood of the algebraic `(m, n)` cable in one of the knot,
where `(m, n)` is the first column of `γ` and both neighbourhoods are read as thickened annuli by
the framings.  The annulus of the cable goes into the torus at the distance `1` from the core, along
the curve of class `(m, n)`, and its height points to the core. -/
def algebraicCableInclusion (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (Circle × ℝ) × ℝ → (Circle × ℝ) × ℝ :=
  AlgebraicCable.tube ∘ TorusPlacement.slopeEmbedding γ

/-- The cabling map `Γ` of the algebraic `(m, n)` cable of a framed knot, where `(m, n)` is the
first column of `γ`: the linear map of the skein `C` of the solid torus which the inclusion of a
neighbourhood of the cable in one of the knot induces.  On a torus around the knot the cable is
homologous to `m L + n M`, for the longitude `L` of the framing and the meridian `M` of linking
number `+1` with the knot, and its own framing is parallel to the torus.

See more: morton-samuelson-homflypt-skein-algebra p.31
See more: morton-samuelson-homflypt-skein-algebra p.29
Convention: M has linking number +1 with the knot, so that n > 0 gives the algebraic knots of p.29; the action of the torus with the eigenvalues of p.30 has -M at (0, 1); any s, δ = 0 where s² = 1.
-/
def algebraicCableMap (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    AnnulusAlgebra v s →ₗ[F] AnnulusAlgebra v s :=
  FramedSkein.map (o := thickenedOrientation annulusOrientation)
    (o' := thickenedOrientation annulusOrientation) (j := algebraicCableInclusion γ) _ _ _
    (AlgebraicCable.contMDiff_tube_slopeEmbedding γ)
    (AlgebraicCable.injective_tube_slopeEmbedding γ)
    (AlgebraicCable.preserves_tube_slopeEmbedding γ)

end FurtherTheory

end
