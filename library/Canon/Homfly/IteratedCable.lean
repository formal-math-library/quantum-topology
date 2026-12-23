/-
Cabling maps on the skein of the solid torus and the evaluation at the unknot.
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.FurtherTheory.Homfly.CableInclusion
import Canon.Lemmas.Homfly.FramedSkein.UnknotTube

/-!
# Cabling in the skein of the solid torus

The inclusion of a neighbourhood of a cable in the solid torus induces the cabling map of
Morton and Samuelson, which is also the gluing of a decorated curve of the boundary torus to the
empty link.  Composed with the evaluation at the 0-framed unknot it gives the coloured HOMFLYPT
invariants of the iterated cables of the unknot.

## Main definitions

* `Homfly.FramedAnnulus.cableInclusion γ`: the inclusion of the neighbourhood of the cable.
* `Homfly.FramedAnnulus.cableMap v s γ`: the cabling map along the curve of class `γ (1, 0)`.
* `Homfly.FramedAnnulus.IsUnknotEvaluation v s ev`: `ev` is the evaluation at the 0-framed unknot.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open scoped Manifold ContDiff
open Skein

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The inclusion of a tubular neighbourhood `N_(m,n)` of the cable in the neighbourhood `N_K` of
the knot, both read as thickened annuli by their framings: the core goes to the curve of class
`(m, n) = γ (1, 0)` on a torus parallel to the boundary, the annulus into that torus, the positive
height outwards. -/
def cableInclusion (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (Circle × ℝ) × ℝ → (Circle × ℝ) × ℝ :=
  Collar.outer Lens.shell ∘ TorusPlacement.slopeEmbedding γ

/-- The inclusion of the neighbourhood of the cable is smooth. -/
theorem contMDiff_cableInclusion (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (cableInclusion γ) :=
  FurtherTheory.contMDiff_outer_slopeEmbedding γ

/-- The inclusion of the neighbourhood of the cable is injective. -/
theorem injective_cableInclusion (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Function.Injective (cableInclusion γ) :=
  FurtherTheory.injective_outer_slopeEmbedding γ

/-- The inclusion of the neighbourhood of the cable preserves the orientations. -/
theorem preserves_cableInclusion (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (thickenedOrientation annulusOrientation).Preserves (thickenedOrientation annulusOrientation)
      (cableInclusion γ) :=
  FurtherTheory.preserves_outer_slopeEmbedding γ

/-- The cabling map `Γ` of the slope `(m, n) = γ (1, 0)`: the linear map of the skein `C` of the
solid torus induced by the inclusion `Homfly.FramedAnnulus.cableInclusion γ` of the neighbourhood
of the cable.  Its function is written out in the form of the cabling lemma, the element `f`
decorating the curve of the slope in the skein of the boundary torus and acting on the empty link,
with the proof that this is the induced map.

The axes are those in which the torus acts on `C` by the printed formulas: `(1, 0)` follows the
framing and `(0, 1)` is the meridian `M` which makes longitude, meridian and outward normal a
positive frame.  So in a right-handed space the cable of the core has linking number `-n` with it.

See more: morton-samuelson-homflypt-skein-algebra p.31
Convention: (0, 1) is M, the meridian by which H acts on C with the eigenvalues of p.30; it has linking number -1 with the core, so n > 0 gives mirror images of algebraic knots (against the aside of p.29); (1, 0) is the framing longitude, γ's first column the slope; any s, δ = 0 where s² = 1.
-/
def cableMap (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    AnnulusAlgebra v s →ₗ[K] AnnulusAlgebra v s :=
  (FramedSkein.map (o := thickenedOrientation annulusOrientation)
      (o' := thickenedOrientation annulusOrientation) (j := cableInclusion γ) _ _ _
      (contMDiff_cableInclusion γ) (injective_cableInclusion γ)
      (preserves_cableInclusion γ)).copy
    (fun f => boundaryAction v s (TorusAlgebra.decorate _ _ _ γ f) 1)
    (funext (FurtherTheory.boundaryAction_decorate_one_eq_map v s γ))

/-- The linear map `ev` is the evaluation at the 0-framed unknot, for parameters with `s - s⁻¹`
invertible: it is the map induced by the inclusion of the solid torus in space as a neighbourhood
of the unit circle of the horizontal plane, the annulus going into that plane, followed by a linear
functional on the skein of space which takes the empty link to `1`.

See more: morton-samuelson-homflypt-skein-algebra p.31
Convention: s² ≠ 1, as in the source's ring, so δ is no default; space is ℝ³ in place of S³ and the core runs counterclockwise; that the functional exists and is unique, the skein of space being one-dimensional, is not part of the definition.
-/
def IsUnknotEvaluation (ev : AnnulusAlgebra v s →ₗ[K] K) : Prop :=
  (s : K) ^ 2 ≠ 1 ∧
    ∃ e : StandardSkein (Manifold.Orientation.euclidean 3) v s →ₗ[K] K,
      e (FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _)) = 1 ∧
        ev = e.comp (FramedSkein.map _ _ _ contMDiff_unknotTube injective_unknotTube
          preserves_unknotTube)

end Homfly.FramedAnnulus
