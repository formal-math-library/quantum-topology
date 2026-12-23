/-
The colouring theory on the round disc and the pair of pants over the unit circle.
-/
import Canon.Lemmas.Bordism.ColouringConst
import Canon.Lemmas.Bordism.RoundDisc

/-!
# The colouring theory on the round disc and the round pair of pants

In dimension two the colouring theory gives the functions on the colourings of the circle `S¹`,
which are the functions on the colours, the pointwise multiplication (on the pair of pants), the
constant function `1` (on the disc) and the sum of the values (on the reversed disc).
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped TensorProduct

universe u

noncomputable section

namespace BordismB

namespace Colouring

variable {k : Type u} [CommRing k] {κ : Type} [Finite κ]

/-- The colouring theory on the pair of pants over `S¹` multiplies the values of two functions
at each colour. -/
theorem roundPants_apply_const
    (x y : LocallyConstant (ClosedOrientedManifold.sphere 1).carrier κ → k) (a : κ) :
    (μ (colouringTQFT k κ 1).toFunctor (ClosedOrientedManifold.sphere 1)
          (ClosedOrientedManifold.sphere 1) ≫ (colouringTQFT k κ 1).map roundPants).hom
        (x ⊗ₜ[k] y) (LocallyConstant.const (ClosedOrientedManifold.sphere 1).carrier a) =
      x (LocallyConstant.const (ClosedOrientedManifold.sphere 1).carrier a) *
        y (LocallyConstant.const (ClosedOrientedManifold.sphere 1).carrier a) := by
  have hp : ConnectedSpace pants.carrier := connectedSpace_pants
  have hc : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  exact map_tensorHom_comp_apply_const
    (keepsConst_ofDiffeo circleSphereDiffeo.symm preserves_circleSphereDiffeo.diffeomorph_symm)
    (keepsConst_ofDiffeo circleSphereDiffeo.symm preserves_circleSphereDiffeo.diffeomorph_symm)
    ((keepsConst_mk pants).comp (keepsConst_ofDiffeo circleSphereDiffeo
      preserves_circleSphereDiffeo)) x y a

/-- The colouring theory on the round disc sends the scalar `1` to the function with value `1`
at every colour. -/
theorem mk_roundDisc_apply_const (a : κ) :
    (ε (colouringTQFT k κ 1).toFunctor ≫ (colouringTQFT k κ 1).map
        (Hom.mk roundDisc : 𝟙_ (ClosedOrientedManifold 1) ⟶ ClosedOrientedManifold.sphere 1)).hom
        (1 : k) (LocallyConstant.const (ClosedOrientedManifold.sphere 1).carrier a) = 1 := by
  have hd : ConnectedSpace roundDisc.carrier := connectedSpace_disc
  exact map_unit_apply_const (keepsConst_mk roundDisc) a

/-- The colouring theory on the reversed round disc, read in the scalars, sums the values of a
function over the colours. -/
theorem mk_reverse_roundDisc_η_apply [Fintype κ]
    (x : LocallyConstant (ClosedOrientedManifold.sphere 1).carrier κ → k) :
    ((colouringTQFT k κ 1).map (Hom.mk roundDisc.reverse :
          ClosedOrientedManifold.sphere 1 ⟶ 𝟙_ (ClosedOrientedManifold 1)) ≫
        η (colouringTQFT k κ 1).toFunctor).hom x =
      ∑ a : κ, x (LocallyConstant.const (ClosedOrientedManifold.sphere 1).carrier a) := by
  have hd : ConnectedSpace roundDisc.reverse.carrier := connectedSpace_disc
  have h := map_comp_mk_η_apply (keepsConst_id (k := k) (κ := κ)
    (ClosedOrientedManifold.sphere 1)) roundDisc.reverse x
  rwa [Category.id_comp] at h

end Colouring

end BordismB
