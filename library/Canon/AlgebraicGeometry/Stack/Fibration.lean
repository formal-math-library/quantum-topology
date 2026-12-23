import Canon.AlgebraicTopology.SimplicialSet.HomotopyPullback
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

universe u v w w'

open CategoryTheory Bicategory Opposite

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {M N : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}

/-- A morphism of stacks `η : M → N`, i.e. a strong transformation of pseudofunctors
`LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` with groupoid fibres, is a *fibration* if for every object `S` of
the site (every commutative ring `R` when `C = CommRingCatᵒᵖ`) the component
`η_S : M(S) → N(S)` is a fibration of groupoids: every `φ : x ⟶ η_S(y)` in `N(S)` is the image
of a morphism `ψ : x' ⟶ y` of `M(S)` with `η_S(x') = x`. Only groupoid fibres are assumed, not
descent, so the notion applies to every groupoid-valued pseudofunctor (wider than the source).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 54, prose.
Catalogue: ht-def-fibration-of-stacks. -/
def IsFibration [hM : ∀ S : C, IsGroupoid (M.obj (.mk (op S)))]
    [hN : ∀ S : C, IsGroupoid (N.obj (.mk (op S)))] (η : StrongTrans M N) : Prop :=
  ∀ S : C,
    letI : Groupoid (M.obj (.mk (op S))) := @Groupoid.ofIsGroupoid _ _ (hM S)
    letI : Groupoid (N.obj (.mk (op S))) := @Groupoid.ofIsGroupoid _ _ (hN S)
    Groupoid.IsFibration (η.app (.mk (op S))).toFunctor

end CategoryTheory.Pseudofunctor.StrongTrans
