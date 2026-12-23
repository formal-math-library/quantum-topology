import Canon.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
import Mathlib.CategoryTheory.Limits.Shapes.End

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

open MonoidalCategory Opposite Limits

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A commutator structure on a functor `F` from a monoidal category `A` to a category
`B`: isomorphisms `comm M N : F (M ⊗ N) ≅ F (N ⊗ M)`, natural in `M` and `N`, such that (up to
associators) the composite `F (M N K) ≅ F (K M N) ≅ F (N K M)` of two commutators is the
commutator `F (M (N K)) ≅ F ((N K) M)`. (For instance `Hom(1, -)` and the trace of a rigid
category carry such structures.) Compatibility with the unit in the second variable,
`comm M 𝟙 = F.map (ρ ≫ λ⁻¹)`, follows from these axioms; the first variable is not constrained
(`comm 𝟙 N = φ(deg N) • swap` on `Vec_G`, for a character `φ` of an abelian group `G`).

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.2, unnumbered (p. 19).
Catalogue: rt-def-commutator-functor-half-braiding. -/
structure Functor.CommutatorStructure {B : Type u₂} [Category.{v₂} B] (F : C ⥤ B) where
  /-- The commutator isomorphism `F (M ⊗ N) ≅ F (N ⊗ M)`. -/
  comm : ∀ M N : C, F.obj (M ⊗ N) ≅ F.obj (N ⊗ M)
  /-- Naturality of the commutator in both variables. -/
  naturality : ∀ {M M' N N' : C} (f : M ⟶ M') (g : N ⟶ N'),
    F.map (f ⊗ₘ g) ≫ (comm M' N').hom = (comm M N).hom ≫ F.map (g ⊗ₘ f)
  /-- Commuting past `N ⊗ K` is commuting past `K`, then past `N`. -/
  comm_tensor : ∀ M N K : C, (comm M (N ⊗ K)).hom =
    F.map (α_ M N K).inv ≫ (comm (M ⊗ N) K).hom ≫ F.map (α_ K M N).inv ≫
      (comm (K ⊗ M) N).hom ≫ F.map (α_ N K M).inv

variable (C)

/-- In a rigid monoidal category, taking the (Kassel left, Mathlib right) dual `N ↦ N*` is a
functor `Aᵒᵖ ⥤ A`, sending `f` to its adjoint mate `fᘁ`; this is the identification of `A` with
`Aᵒᵖ` used to make `A ⊗_C Aᵒᵖ` act on `A`. It is Mathlib's `rightDualFunctor : C ⥤ (Cᵒᵖ)ᴹᵒᵖ`,
composed with `unmopFunctor` and turned into a functor out of `Cᵒᵖ` by `Functor.leftOp`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.4, prose (p. 23).
Catalogue: rt-con-category-c-op-endofunctors-regular-bimodule-action. -/
@[simps!]
def opRightDualFunctor [RightRigidCategory C] : Cᵒᵖ ⥤ C :=
  (rightDualFunctor C ⋙ unmopFunctor _).leftOp

/-- The *regular bimodule action* `ρ` of `A ⊗_C Aᵒᵖ` on a rigid monoidal category `A`, on pure
tensors: `ρ(M ⊠ N)(X) = (M ⊗ X) ⊗ N*`, as a functor of `N ∈ Aᵒᵖ`, `M ∈ A` and `X ∈ A` (in that
order, so that its coend over `N = M` is `ρ(R_A)`). By the universal property of `⊠` this
bilinear functor determines `ρ`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.4, prose (p. 23).
Catalogue: rt-con-category-c-op-endofunctors-regular-bimodule-action. -/
def regularBimoduleActionFunctor [RightRigidCategory C] : Cᵒᵖ ⥤ C ⥤ C ⥤ C :=
  opRightDualFunctor C ⋙ tensoringRight C ⋙ Functor.whiskeringRight C C C ⋙
    (Functor.whiskeringLeft C (C ⥤ C) (C ⥤ C)).obj (tensoringLeft C)

/-- The functor `ρ(R_A) : A ⥤ A`, the regular bimodule action of the *regular object*
`R_A = Φ⁻¹(Id_A) = ∫^N N ⊠ N` of `A ⊗_C Aᵒᵖ`: `ρ(R_A)(X) = ∫^N N ⊗ X ⊗ N*`, the coend of
`regularBimoduleActionFunctor`. For `A` semisimple with simples `Lᵢ` it is `X ↦ ⊕ᵢ Lᵢ ⊗ X ⊗ Lᵢ*`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.4, prose (p. 23).
Catalogue: rt-con-regular-object-r-four-actions-1-4-induced-central-commutator. -/
noncomputable def regularObjectAction [RightRigidCategory C]
    [HasCoend (regularBimoduleActionFunctor C)] : C ⥤ C :=
  coend (regularBimoduleActionFunctor C)

/-- The action `α₁` of `A` on `A ⊗_C Aᵒᵖ`, transported along `Φ` to `End(A)`:
`Φ(α₁(M)(B)) = L(M) ∘ Φ(B)`, i.e. `E ↦ E ⋙ (M ⊗ -)`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.4, prose (p. 23).
Catalogue: rt-con-regular-object-r-four-actions-1-4-induced-central-commutator. -/
def endAction₁ : C ⥤ (C ⥤ C) ⥤ C ⥤ C :=
  tensoringLeft C ⋙ Functor.whiskeringRight C C C

/-- The action `α₂` of `Aᵒᵖ` on `A ⊗_C Aᵒᵖ`, transported along `Φ` to `End(A)`:
`Φ(α₂(M)(B)) = Φ(B) ∘ L(M*)`, i.e. `E ↦ (M* ⊗ -) ⋙ E`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.4, prose (p. 23).
Catalogue: rt-con-regular-object-r-four-actions-1-4-induced-central-commutator. -/
def endAction₂ [RightRigidCategory C] : Cᵒᵖ ⥤ (C ⥤ C) ⥤ C ⥤ C :=
  opRightDualFunctor C ⋙ tensoringLeft C ⋙ Functor.whiskeringLeft C C C

/-- The action `α₃` of `Aᵒᵖ` on `A ⊗_C Aᵒᵖ`, transported along `Φ` to `End(A)`:
`Φ(α₃(M)(B)) = R(M*) ∘ Φ(B)`, i.e. `E ↦ E ⋙ (- ⊗ M*)`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.4, prose (p. 23).
Catalogue: rt-con-regular-object-r-four-actions-1-4-induced-central-commutator. -/
def endAction₃ [RightRigidCategory C] : Cᵒᵖ ⥤ (C ⥤ C) ⥤ C ⥤ C :=
  opRightDualFunctor C ⋙ tensoringRight C ⋙ Functor.whiskeringRight C C C

/-- The action `α₄` of `A` on `A ⊗_C Aᵒᵖ`, transported along `Φ` to `End(A)`:
`Φ(α₄(M)(B)) = Φ(B) ∘ R(M)`, i.e. `E ↦ (- ⊗ M) ⋙ E`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.4, prose (p. 23).
Catalogue: rt-con-regular-object-r-four-actions-1-4-induced-central-commutator. -/
def endAction₄ : C ⥤ (C ⥤ C) ⥤ C ⥤ C :=
  tensoringRight C ⋙ Functor.whiskeringLeft C C C

end CategoryTheory
