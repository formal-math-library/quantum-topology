import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric
import Canon.CategoryTheory.Monoidal.Center.Unitary

universe w v u v₁ u₁

namespace CategoryTheory

open MonoidalCategory

/-- A *fusion category over* `E`: a fusion category `A` over `k` equipped with a braided full
embedding `T : E → Z(A)` of the symmetric fusion category `E` into the Drinfeld centre of `A`.
`T` is a `CentralFunctor E A` (braided for the braiding of DGNO on `Z(A)`), full and faithful. `T` is
not asked additive or `k`-linear; `T` is data, so equality of terms is not the notion's identity;

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
structure FusionCatOver (k : Type w) [Field k] (E : Type u₁) [Category.{v₁} E]
    [Abelian E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
    [RigidCategory E] [IsFusionCategory k E] [SymmetricCategory E]
    extends FusionCat.{w, v, u} k where
  /-- The embedding `T : E ⥤ Z(A)`, braided for the braiding of DGNO on `Z(A)`. -/
  T : CentralFunctor E carrier
  /-- `T` is full. -/
  [full : T.toFunctor.Full]
  /-- `T` is faithful. -/
  [faithful : T.toFunctor.Faithful]

attribute [instance] FusionCatOver.full FusionCatOver.faithful

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
  [Abelian E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [RigidCategory E] [IsFusionCategory k E] [SymmetricCategory E]

variable (k E) in
/-- The symmetric fusion category `E` as a fusion category over itself: `A = E`, with
`T = Center.ofReverseBraided E : E ⥤ Z(E)`, `X ↦ (X, c̃(X, -))`, the canonical full embedding
(the half-braiding of `T X` at `Y` is the reversed braiding `c_{Y,X}⁻¹`). `T` is braided for the
braiding of DGNO on `Z(E)`; it is full and faithful because a morphism of `Z(E)` between such
objects is any morphism of `E` (naturality of the braiding).

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27;
Catalogue: qt-def-super-witt-group. -/
noncomputable def FusionCatOver.self : FusionCatOver.{w, v₁, u₁, v₁, u₁} k E where
  carrier := E
  T :=
    { toFunctor := Center.ofReverseBraided E
      braided :=
        let _inst : BraidedCategory (Center E) := reverseBraiding (Center E)
        have hβ : ∀ A B : Center E, (β_ A B).hom.f = (B.2.β A.1).inv := fun A B => by
          show inv (B.2.β A.1).hom = _
          simp
        { toMonoidal := inferInstance
          braided := fun X Y => by
            apply Center.ext
            simp only [Center.ofReverseBraided, Center.comp_f, Center.ofBraided_μ_f,
              Center.ofBraided_map_f, hβ]
            exact (Category.id_comp _).trans (Category.comp_id _).symm } }
  full := ⟨fun {_ _} g => ⟨g.f, Center.ext _ _ rfl⟩⟩
  faithful := ⟨fun {_ _} _ _ h => congrArg Center.Hom.f h⟩

end CategoryTheory
