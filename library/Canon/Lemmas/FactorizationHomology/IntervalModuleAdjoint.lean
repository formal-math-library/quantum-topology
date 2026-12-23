/-
The action on an object of the module category of a marked interval is a left adjoint.
-/
import Canon.FactorizationHomology.MarkedSurface
import Canon.Lemmas.PrOperad.ActionAdjoint

/-!
# The internal Hom of the module category of a marked interval

When a map from the ∞-category of surfaces sends the attachment of discs along a collar to the
right action of a monoidal category `A` on a category `M`, both locally presentable and
`k`-linear, the action is cocontinuous in each variable, and so the functor `a ↦ O ⊙ᵣ a` is a
left adjoint for every object `O` of `M`: the internal endomorphism algebra of `O` is defined.

## Main results

* `FactorizationHomology.IsIntervalModuleOf.isLeftAdjoint_actionLeft`: for the module category
  that a map from the ∞-category of surfaces gives through a collar, the functor `a ↦ O ⊙ᵣ a`
  is a left adjoint.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial

namespace FactorizationHomology

variable {k : Type w} [CommRing k]

/-- When the value of `𝔽` on the surface `S` is the right `A`-module category `M` through a
collar, the functor `a ↦ O ⊙ᵣ a` from `A` to `M` is a left adjoint, for every object `O` of
`M`: the internal endomorphism algebra of `O` is defined. -/
theorem IsIntervalModuleOf.isLeftAdjoint_actionLeft
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrTensor.PrOp.{w} k} {S : Surface.{w + 1} false}
    {c : Surface.plane.{w + 1} false ⟶ S}
    {A M : CategoryTheory.Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    [MonoidalRightAction A.carrier M.carrier] (h : IsIntervalModuleOf 𝔽 c A θ M)
    (O : M.carrier) : (MonoidalRightAction.actionLeft A.carrier O).IsLeftAdjoint :=
  let ⟨_, ⟨_, act, _⟩, _⟩ := h.2.1
  PrTensor.isLeftAdjoint_actionLeft A M act O

end FactorizationHomology
