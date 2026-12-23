import Canon.CategoryTheory.Monoidal.Symmetric.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for `CategoryTheory.SymmetricMonoidalCategory`

* The axioms: the braiding is natural, satisfies the two hexagon identities, and
  `c_{V,W} ∘ c_{W,V} = id`; a braided monoidal category is symmetric exactly when its braiding has
  this property.
* Consequences: the inverse of `c_{V,W}` is `c_{W,V}`, and the two hexagon identities are
  equivalent for a symmetric braiding.
* Examples: sets with the cartesian product and the exchange of factors; modules over a
  commutative ring with the tensor product and the flip `m ⊗ n ↦ n ⊗ m`.
* A monoidal category with no symmetric structure: a non-commutative group as a discrete monoidal
  category.
-/

namespace CategoryTheory

universe v u

open MonoidalCategory BraidedCategory

/-! ### The axioms -/

section Axioms

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- Property. The braiding of a symmetric monoidal category is natural in both variables. -/
theorem SymmetricMonoidalCategory.naturality [SymmetricMonoidalCategory C] {V V' W W' : C}
    (f : V ⟶ V') (g : W ⟶ W') :
    (f ⊗ₘ g) ≫ (β_ V' W').hom = (β_ V W).hom ≫ (g ⊗ₘ f) :=
  braiding_naturality f g

/-- Property. The first hexagon identity, relating `c_{U, V ⊗ W}` to `c_{U,V}` and `c_{U,W}`
through the associativity constraint. -/
theorem SymmetricMonoidalCategory.hexagon_forward [SymmetricMonoidalCategory C] (U V W : C) :
    (α_ U V W).hom ≫ (β_ U (V ⊗ W)).hom ≫ (α_ V W U).hom =
      (β_ U V).hom ▷ W ≫ (α_ V U W).hom ≫ V ◁ (β_ U W).hom :=
  BraidedCategory.hexagon_forward U V W

/-- Property. The second hexagon identity, relating `c_{U ⊗ V, W}` to `c_{U,W}` and `c_{V,W}`
through the associativity constraint. -/
theorem SymmetricMonoidalCategory.hexagon_reverse [SymmetricMonoidalCategory C] (U V W : C) :
    (α_ U V W).inv ≫ (β_ (U ⊗ V) W).hom ≫ (α_ W U V).inv =
      U ◁ (β_ V W).hom ≫ (α_ U W V).inv ≫ (β_ U W).hom ▷ V :=
  BraidedCategory.hexagon_reverse U V W

/-- Property. In a symmetric monoidal category `c_{V,W} ∘ c_{W,V}` is the identity of
`W ⊗ V`. -/
theorem SymmetricMonoidalCategory.braiding_comp_braiding [SymmetricMonoidalCategory C]
    (V W : C) : (β_ W V).hom ≫ (β_ V W).hom = 𝟙 (W ⊗ V) :=
  SymmetricCategory.symmetry W V

/-- Property. In a symmetric monoidal category the inverse of `c_{V,W}` is `c_{W,V}`. -/
theorem SymmetricMonoidalCategory.braiding_inv [SymmetricMonoidalCategory C] (V W : C) :
    (β_ V W).inv = (β_ W V).hom :=
  (SymmetricCategory.braiding_swap_eq_inv_braiding V W).symm

/-- The symmetric monoidal structure on a braided monoidal category whose braiding satisfies
`c_{V,W} ∘ c_{W,V} = id`. -/
abbrev SymmetricMonoidalCategory.ofBraided (b : BraidedCategory C)
    (h : ∀ V W : C, (b.braiding W V).hom ≫ (b.braiding V W).hom = 𝟙 (W ⊗ V)) :
    SymmetricMonoidalCategory C :=
  { b with symmetry := fun X Y => h Y X }

/-- Property. A braided monoidal category is symmetric exactly when its braiding satisfies
`c_{V,W} ∘ c_{W,V} = id` for all objects `V`, `W`. -/
theorem SymmetricMonoidalCategory.exists_iff (b : BraidedCategory C) :
    (∃ s : SymmetricMonoidalCategory C, s.toBraidedCategory = b) ↔
      ∀ V W : C, (b.braiding W V).hom ≫ (b.braiding V W).hom = 𝟙 (W ⊗ V) := by
  constructor
  · rintro ⟨s, rfl⟩ V W
    exact s.symmetry W V
  · intro h
    exact ⟨SymmetricMonoidalCategory.ofBraided C b h, rfl⟩

/-- Property. For a symmetric braiding the second hexagon identity follows from the first: the
braiding with a tensor product on the left is determined by the braidings with the factors. -/
theorem SymmetricMonoidalCategory.braiding_tensor_left [SymmetricMonoidalCategory C]
    (U V W : C) :
    (β_ (U ⊗ V) W).hom =
      (α_ U V W).hom ≫ U ◁ (β_ V W).hom ≫ (α_ U W V).inv ≫ (β_ U W).hom ▷ V ≫
        (α_ W U V).hom :=
  braiding_tensor_left_hom U V W

end Axioms

/-! ### Examples -/

section Examples

/-- Example. Sets with the cartesian product form a symmetric monoidal category. -/
abbrev SymmetricMonoidalCategory.types : SymmetricMonoidalCategory (Type u) :=
  inferInstance

/-- Value. On sets the symmetry exchanges the two factors: `c (x, y) = (y, x)`. -/
theorem SymmetricMonoidalCategory.types_braiding_apply (X Y : Type u) (x : X) (y : Y) :
    (β_ X Y).hom (x, y) = (y, x) :=
  rfl

/-- Example. Modules over a commutative ring with the tensor product form a symmetric monoidal
category. -/
abbrev SymmetricMonoidalCategory.moduleCat (R : Type u) [CommRing R] :
    SymmetricMonoidalCategory (ModuleCat.{u} R) :=
  inferInstance

/-- Value. On modules the symmetry is the flip of tensors: `c (m ⊗ n) = n ⊗ m`. -/
theorem SymmetricMonoidalCategory.moduleCat_braiding_apply (R : Type u) [CommRing R]
    (M N : ModuleCat.{u} R) (m : M) (n : N) :
    ((β_ M N).hom : M ⊗ N ⟶ N ⊗ M) (m ⊗ₜ n) = n ⊗ₜ m :=
  ModuleCat.MonoidalCategory.braiding_hom_apply m n

end Examples

/-! ### A monoidal category without a symmetric structure -/

section NonExamples

/-- Non-example. The discrete monoidal category of a non-commutative group, here the
permutations of three points, has no symmetric monoidal structure: a braiding would give an
isomorphism, hence an equality, between `σ τ` and `τ σ`. -/
theorem SymmetricMonoidalCategory.isEmpty_discrete_perm :
    IsEmpty (SymmetricMonoidalCategory (Discrete (Equiv.Perm (Fin 3)))) := by
  refine ⟨fun s => ?_⟩
  have h := Discrete.eq_of_hom
    (s.braiding (Discrete.mk (Equiv.swap (0 : Fin 3) 1))
      (Discrete.mk (Equiv.swap (1 : Fin 3) 2))).hom
  have h' := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
  revert h'
  decide

end NonExamples

end CategoryTheory
