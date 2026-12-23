import Canon.CategoryTheory.Abelian.SerreSubcategory
import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring

noncomputable section

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits

/-- A *semigroup category* `(C, ⊗, a)`: a category `C` with a bifunctor `⊗ : C × C → C` and a
natural isomorphism `a_{X,Y,Z} : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` satisfying the pentagon axiom, with no
unit object or unit constraints; it categorifies a semigroup.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 2.2.9, unnumbered.
Catalogue: qt-def-semigroup-category. -/
class SemigroupCategory (C : Type u) [Category.{v} C] where
  /-- The tensor product bifunctor `⊗ : C × C ⥤ C`. -/
  tensor : C × C ⥤ C
  /-- The associativity constraint `a_{X,Y,Z} : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`. -/
  associator : ∀ X Y Z : C,
    tensor.obj (tensor.obj (X, Y), Z) ≅ tensor.obj (X, tensor.obj (Y, Z))
  /-- Naturality of `a` in all three variables. -/
  associator_naturality : ∀ {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
    tensor.map (Prod.mkHom (tensor.map (Prod.mkHom f g)) h) ≫ (associator X' Y' Z').hom =
      (associator X Y Z).hom ≫ tensor.map (Prod.mkHom f (tensor.map (Prod.mkHom g h)))
  /-- The pentagon axiom (EGNO (2.2)). -/
  pentagon : ∀ W X Y Z : C,
    tensor.map (Prod.mkHom (associator W X Y).hom (𝟙 Z)) ≫
        (associator W (tensor.obj (X, Y)) Z).hom ≫
          tensor.map (Prod.mkHom (𝟙 W) (associator X Y Z).hom) =
      (associator (tensor.obj (W, X)) Y Z).hom ≫ (associator W X (tensor.obj (Y, Z))).hom

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left-dual index map `[X] ↦ [*X]` on isomorphism classes (Mathlib's left duals `ᘁX`); on
the simple classes `{X_i}` of a multitensor category it is `i ↦ *i` with `*X_i ≅ X_{*i}`.
Dictionary: Mathlib's ⸤left dual⸥ `ᘁX` (`ε : X ⊗ ᘁX → 𝟙`, `η : 𝟙 → ᘁX ⊗ X`) is EGNO's `*X`,
which EGNO Definition 2.10.2 calls the *right* dual; EGNO's left dual `X*` (Definition 2.10.1) is
Mathlib's right dual `Xᘁ`. The map is defined on all isomorphism classes; EGNO's `*i` is its
restriction to the simple classes (`SimpleClass C`), which it preserves in an abelian rigid
category, hence in a multitensor category: statements in EGNO's index notation quantify over
`SimpleClass C`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §6.1, p. 119 prose.
Catalogue: qt-not-dual-object-index-notation-i-i. -/
def leftDualClass [LeftRigidCategory C] :
    _root_.Quotient (isIsomorphicSetoid C) → _root_.Quotient (isIsomorphicSetoid C) :=
  _root_.Quotient.map (fun X : C => ᘁX) fun X Y h => Nonempty.intro
    { hom := ᘁ(Nonempty.some (α := X ≅ Y) h).inv
      inv := ᘁ(Nonempty.some (α := X ≅ Y) h).hom
      hom_inv_id := by rw [← comp_leftAdjointMate, Iso.hom_inv_id, leftAdjointMate_id]
      inv_hom_id := by rw [← comp_leftAdjointMate, Iso.inv_hom_id, leftAdjointMate_id] }

end MonoidalCategory

section LeftExact

variable (k : Type w) [Field k]

/-- The `k`-linear left exact functors `C ⥤ D` (preserving finite limits), as a property of
objects of `C ⥤ D`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, p. 135, prose before Proposition 7.3.3.
Catalogue: qt-con-category-of-left-exact-endofunctors. -/
def linearLeftExactFunctor (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    (D : Type*) [Category D] [Preadditive D] [Linear k D] : ObjectProperty (C ⥤ D) :=
  fun F => PreservesFiniteLimits F ∧ F.Linear k

/-- `End_l(M)`: the category of `k`-linear left exact functors `M ⥤ M`, a full subcategory of the
endofunctor category (abelian for `M` locally finite abelian).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, p. 135, prose before Proposition 7.3.3.
Catalogue: qt-con-category-of-left-exact-endofunctors. -/
abbrev LeftExactEnd (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M] :=
  (linearLeftExactFunctor k M M).FullSubcategory

end LeftExact

namespace RibbonCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- The natural endomorphism `h(Y) = (id ⊗ Tr)(c_{Y,-} ∘ c_{-,Y}) ∈ End(𝟭 C)`: at `X` the partial
trace over `Y` (with the canonical pivotal structure `a_Y`) of the monodromy
`c_{Y,X} ∘ c_{X,Y} : X ⊗ Y → X ⊗ Y`,
`X ≅ X ⊗ 𝟙 → X ⊗ (Y ⊗ Y*) → (X ⊗ Y) ⊗ Y* → (X ⊗ Y) ⊗ Y* → X ⊗ (Y ⊗ Y*) → X ⊗ (Y** ⊗ Y*) → X`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 8.13.12, unnumbered.
Catalogue: qt-con-trace-homomorphism-k0-c-end-id-c. -/
def monodromyPartialTrace (Y : C) : 𝟭 C ⟶ 𝟭 C where
  app X := (ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ Yᘁ ≫
    (α_ X Y Yᘁ).hom ≫ X ◁ (canonicalPivotal Y ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ) ≫ (ρ_ X).hom
  naturality X X' f := by
    have hm : f ▷ Y ≫ ((β_ X' Y).hom ≫ (β_ Y X').hom) =
        ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ f ▷ Y := by
      simp only [Category.assoc,
        BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right]
    simp only [Functor.id_obj, Functor.id_map, Category.assoc]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hm,
      comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      rightUnitor_naturality]

end RibbonCategory

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

attribute [local instance] Abelian.hasFiniteBiproducts

open Classical in
/-- The projectivity defect `p(X)`: for a decomposition `X ≅ ⨁ⱼ Zⱼ` into indecomposable objects
(unique up to isomorphism and permutation by Krull–Schmidt; a chosen one), the sum of the
Frobenius–Perron dimensions `FPdim(Zⱼ) = Σₗ [Zⱼ : X_l] FPdim(X_l)` of the non-projective summands;
`0` if `X` has no such decomposition.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 6.1.16, p. 122 prose.
Catalogue: qt-def-projectivity-defect. -/
def projectivityDefect (X : C) : ℝ :=
  if h : ∃ (n : ℕ) (Z : Fin n → C), (∀ j, Indecomposable (Z j)) ∧ Nonempty (X ≅ ⨁ Z) then
    ∑ j with ¬Projective (h.choose_spec.choose j), ∑ᶠ l : SimpleClass C,
      (jordanHolderMultiplicity (h.choose_spec.choose j) l.1.out : ℝ) * frobeniusPerronDimSimple l
  else 0

end MonoidalCategory

end CategoryTheory
