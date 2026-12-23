import Canon.HigherCat.MappingSpace
import Canon.HigherCat.ArrowSpace.Sanity
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Tests for the mapping space between two objects

* The mapping space from `x` to `y` is the space of arrows `homSpace`, and each of its levels is
  the homotopy fibre product `{x} ×ʰ X_{1, k} ×ʰ {y}` over `X_{0, k}`: the space of arrows of
  the simplicial space `X_{•, k}` from `x` to `y`.
* The objects of the mapping spaces of the nerve of a category are its morphisms: in the order
  `0 < 1` there is an arrow from `0` to `1` and none from `1` to `0`, so that the source comes
  first and the target second.
* With two directions the arrows are those of the first one.
* With discrete levels, every level of the mapping space is the set of the arrows whose source
  is the degenerate image of `x` and whose target is that of `y`.
* The mapping spaces of the (n+1)-fold delooping of a commutative monoid are its n-fold
  delooping.
* For a Kan complex, as a constant diagram, the mapping space from `x` to `y` is the space of
  paths from `x` to `y`, which is empty unless the two lie in one path component.
* The mapping spaces of an (n+1)-fold Segal space are n-fold Segal spaces, and complete if the
  space is.
-/

namespace HigherCat

namespace MappingSpaceSanity

universe v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### The mapping space is the space of arrows -/

section Link

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj)

/-- The mapping space from `x` to `y` is the space of arrows from `x` to `y`. -/
theorem mappingSpace_eq_homSpace : X.mappingSpace x y = X.homSpace x y :=
  rfl

/-- The level `k` of the mapping space from `x` to `y` is the homotopy fibre product
`{x} ×ʰ X_{1, k} ×ʰ {y}` over `X_{0, k}`: the space of arrows of the simplicial space
`X_{•, k}` from the degenerate image of `x` in `X_{0, k}` to that of `y`. -/
theorem mappingSpace_obj_eq_mapSpace (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (X.mappingSpace x y).obj k =
      mapSpace (X.curry.flip.obj k)
        ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) x)
        ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) y) :=
  homSpace_obj_eq_mapSpace X x y k

end Link

/-! ### The mapping spaces of the nerve of a category -/

/-- The objects of the mapping space from `x` to `y` of the nerve of a category are the
morphisms from `x` to `y`. -/
theorem nonempty_obj_mappingSpace_nerveSpace_equiv (C : Type u) [Category.{v} C] (x y : C) :
    Nonempty (((nerveSpace C).mappingSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj ≃
      (x ⟶ y)) :=
  nonempty_obj_homSpace_nerveSpace_equiv C x y

/-- In the nerve of the order `0 < 1` there is an arrow from `0` to `1`. -/
theorem nonempty_obj_mappingSpace_nerve_fin_two :
    Nonempty ((discreteSpace.obj (nerve (Fin 2))).mappingSpace (n := 0) (nerveEquiv.symm 0)
      (nerveEquiv.symm 1)).Obj :=
  ⟨(discreteSpace.nerveHomEquiv (0 : Fin 2) 1).symm (homOfLE (by decide))⟩

/-- In the nerve of the order `0 < 1` there is no arrow from `1` to `0`: the first object is the
source and the second the target. -/
theorem isEmpty_obj_mappingSpace_nerve_fin_two :
    IsEmpty ((discreteSpace.obj (nerve (Fin 2))).mappingSpace (n := 0) (nerveEquiv.symm 1)
      (nerveEquiv.symm 0)).Obj :=
  ⟨fun u => absurd (leOfHom (discreteSpace.nerveHomEquiv (1 : Fin 2) 0 u)) (by decide)⟩

/-- The objects of the mapping space from `x` to `x` of the nerve of the group `ℤˣ`, a category
with one object, are the two elements of the group. -/
theorem card_obj_mappingSpace_nerve_units :
    Nat.card ((discreteSpace.obj (nerve (SingleObj ℤˣ))).mappingSpace (n := 0)
      (nerveEquiv.symm (SingleObj.star ℤˣ)) (nerveEquiv.symm (SingleObj.star ℤˣ))).Obj = 2 :=
  (Nat.card_congr (discreteSpace.nerveHomEquiv (SingleObj.star ℤˣ) (SingleObj.star ℤˣ))).trans
    ((Nat.card_eq_fintype_card (α := ℤˣ)).trans Fintype.card_units_int)

/-- The mapping space of the nerve of a small category from `x` to `y` is the discrete space on
the set of morphisms from `x` to `y`. -/
theorem nonempty_mappingSpace_nerveSpace_obj_iso (C : Type u) [SmallCategory C] (x y : C)
    (K : Fin 0 → SimplexCategory) :
    Nonempty (((nerveSpace C).mappingSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).obj (op K) ≅
      (SimplicialObject.const (Type u)).obj (x ⟶ y)) :=
  nonempty_homSpace_nerveSpace_obj_iso C x y K

/-! ### The direction of the arrows -/

/-- The nerve of a category put in the first of two directions: the objects of the mapping
space from `x` to `y` are the morphisms from `x` to `y`. -/
theorem nonempty_obj_mappingSpace_nerveInDirection_zero_equiv (C : Type u) [Category.{v} C]
    (x y : C) :
    Nonempty (((nerveInDirection 0 C).mappingSpace (nerveEquiv.symm x)
      (nerveEquiv.symm y)).Obj ≃ (x ⟶ y)) :=
  nonempty_obj_homSpace_nerveInDirection_zero_equiv C x y

/-- The nerve of a category put in the second of two directions has an arrow from `x` to `y`
only when `x = y`: the mapping space is taken in the first direction. -/
theorem nonempty_obj_mappingSpace_nerveInDirection_one_iff (C : Type u) [Category.{v} C]
    (x y : C) :
    Nonempty ((nerveInDirection 1 C).mappingSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj ↔
      x = y :=
  nonempty_obj_homSpace_nerveInDirection_one_iff C x y

/-! ### Discrete levels: arrows with given source and target -/

/-- Every level of the mapping space of an (n+1)-uple simplicial space with discrete levels is a
discrete space: the level `K` of the mapping space from `x` to `y` is the set of the elements of
the level `(1, K)` whose image under the source map to the level `(0, K)` is the degenerate
image of `x` and whose image under the target map is that of `y`. -/
theorem nonempty_mappingSpace_comp_discrete_obj_iso {n : ℕ}
    (S : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u) (x y : S.obj (op (zeroIndex (n + 1))))
    (K : Fin n → SimplexCategory) :
    Nonempty ((mappingSpace (S ⋙ discrete) x y).obj (op K) ≅
      discrete.obj {e : S.obj (op ((consFunctor n).obj (⦋1⦌, K))) //
        S.map ((consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 K) :
            ((⦋0⦌, K) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K))).op e =
          S.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op x ∧
        S.map ((consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 K) :
            ((⦋0⦌, K) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K))).op e =
          S.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op y}) :=
  nonempty_homSpace_comp_discrete_obj_iso S x y K

/-! ### The mapping spaces of a delooping -/

section Bar

variable {n : ℕ} (A : Type u) [AddCommMonoid A]

/-- The mapping space between two objects of the (n+1)-fold bar construction of a commutative
monoid `A`, its (n+1)-fold delooping, is the n-fold bar construction. -/
theorem nonempty_mappingSpace_bar_iso (x y : (bar (n + 1) A).Obj) :
    Nonempty ((bar (n + 1) A).mappingSpace x y ≅ bar n A) :=
  nonempty_homSpace_bar_iso A x y

/-- The mapping spaces of the double delooping of the cyclic group of order `3` are its
delooping: their level `(1)` has exactly three vertices. -/
theorem card_mappingSpace_bar_two_zmod_three (x y : (bar 2 (ZMod 3)).Obj) :
    Nat.card ((((bar 2 (ZMod 3)).mappingSpace x y).obj (op fun _ => ⦋1⦌)) _⦋0⦌) = 3 :=
  card_homSpace_bar_two_zmod_three x y

end Bar

/-! ### The mapping spaces of a space are its spaces of paths -/

/-- The constant diagram on a Kan complex `K` has an arrow from `x` to `y` exactly when `x` and
`y` lie in the same path component of `K`. -/
theorem nonempty_obj_mappingSpace_const_iff_π₀_mk_eq (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K]
    (x y : K _⦋0⦌) :
    Nonempty (mappingSpace (n := n) (NUpleSimplicialSpace.const (n + 1) K) x y).Obj ↔
      SSet.π₀.mk x = SSet.π₀.mk y :=
  nonempty_obj_homSpace_const_iff_π₀_mk_eq n K x y

/-- The constant diagram on a set, in `n + 1` directions, has an arrow from `x` to `y` only when
`x = y`. -/
theorem nonempty_obj_mappingSpace_const_discrete_iff (n : ℕ) (S : Type u) (x y : S) :
    Nonempty (mappingSpace (n := n)
      (NUpleSimplicialSpace.const (n + 1) ((SimplicialObject.const (Type u)).obj S)) x y).Obj ↔
      x = y :=
  nonempty_obj_homSpace_const_discrete_iff n S x y

/-- For a Kan complex `K`, viewed as the constant diagram in `n + 1` directions, the mapping
space from `x` to `y` is the space of paths from `x` to `y` in `K`, the homotopy fibre product
of the two points: there is a map from the constant diagram on that space to the mapping space
that is a weak homotopy equivalence in every level. -/
theorem exists_isWeakEquivalence_paths_to_mappingSpace_const (n : ℕ) (K : SSet.{u})
    [SSet.KanComplex K] (x y : K _⦋0⦌) :
    ∃ φ : NUpleSimplicialSpace.const n
          (hoPullback (SSet.const x : Δ[0] ⟶ K) (SSet.const y : Δ[0] ⟶ K)) ⟶
        (NUpleSimplicialSpace.const (n + 1) K).mappingSpace x y,
      ∀ k : Fin n → SimplexCategory, IsWeakEquivalence (φ.app (op k)) :=
  ⟨pathToHomSpaceConst n K x y, fun k =>
    isWeakEquivalence_pathToHomSpaceConst_app_of_kanComplex n K x y k⟩

/-! ### The mapping spaces of a fold Segal space -/

section Segal

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The mapping space between two objects of an (n+1)-fold Segal space is an n-fold Segal
space. -/
theorem isNFoldSegal_mappingSpace (hX : IsNFoldSegal X) (x y : X.Obj) :
    IsNFoldSegal (X.mappingSpace x y) :=
  isNFoldSegal_homSpace hX x y

/-- The mapping space between two objects of a complete (n+1)-fold Segal space is a complete
n-fold Segal space. -/
theorem isCompleteNFoldSegal_mappingSpace (hX : IsCompleteNFoldSegal X) (x y : X.Obj) :
    IsCompleteNFoldSegal (X.mappingSpace x y) :=
  isCompleteNFoldSegal_homSpace hX x y

end Segal

end MappingSpaceSanity

end HigherCat
