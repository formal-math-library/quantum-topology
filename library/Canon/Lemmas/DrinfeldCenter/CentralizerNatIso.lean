/-
Natural isomorphisms between functors to the centralizer of a dominant central functor.
-/
import Canon.Lemmas.DrinfeldCenter.CentralizerForget

/-!
# Natural isomorphisms with values in the centralizer of a dominant central functor

Let `α : A ⥤ DrinfeldCenter F` be a functor to the Drinfeld centre of a monoidal category `F`
such that every object of `F` is a retract of the underlying object of some `α X`.  A morphism
of `F` between the underlying objects of two objects of the centre that centralize the image
of `α` is a morphism of the centre
(`TensorCat.DrinfeldCenter.whiskerRight_comp_halfBraiding_of_centralizer_essImage`).  So, for
two functors `P` and `Q` to the centre with values in the centralizer of the image of `α`, a
natural isomorphism between the underlying functors `P ⋙ forget F` and `Q ⋙ forget F` lifts
to a natural isomorphism between `P` and `Q`
(`TensorCat.DrinfeldCenter.natIsoOfCentralizerEssImage`).
-/

universe v v₁ v₂ u u₁ u₂

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory

variable {F : Type u} [Category.{v} F] [MonoidalCategory F] {A : Type u₁} [Category.{v₁} A]
  (α : A ⥤ DrinfeldCenter F) {B : Type u₂} [Category.{v₂} B]

/-- Let every object of `F` be a retract of the underlying object of some `α X`, and let `P`
and `Q` be functors to the Drinfeld centre of `F` whose values centralize the image of `α`.
A natural isomorphism between the underlying functors of `P` and `Q` is the underlying
isomorphism of a natural isomorphism between `P` and `Q`. -/
noncomputable def natIsoOfCentralizerEssImage
    (hdom : ∀ U : F, ∃ X : A, Nonempty (Retract U ((forget F).obj (α.obj X))))
    {P Q : B ⥤ DrinfeldCenter F} (hP : ∀ d, centralizer α.essImage (P.obj d))
    (hQ : ∀ d, centralizer α.essImage (Q.obj d)) (e : P ⋙ forget F ≅ Q ⋙ forget F) : P ≅ Q :=
  NatIso.ofComponents
    (fun d =>
      { hom := homMk (e.hom.app d)
          (whiskerRight_comp_halfBraiding_of_centralizer_essImage α hdom (hP d) (hQ d) _)
        inv := homMk (e.inv.app d)
          (whiskerRight_comp_halfBraiding_of_centralizer_essImage α hdom (hQ d) (hP d) _)
        hom_inv_id := hom_ext (e.hom_inv_id_app d)
        inv_hom_id := hom_ext (e.inv_hom_id_app d) })
    (fun f => hom_ext (e.hom.naturality f))

end DrinfeldCenter

end TensorCat
