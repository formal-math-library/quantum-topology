/-
The shifted copies of a commutative ring, as a small bicategory used as a test case.
-/
import Canon.Bicategory.Preadditive
import Canon.Lemmas.GradedModule.Internal
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The bicategory of shifted copies of a commutative ring

`ShiftBicat R c`, for a commutative ring `R` and an integer `c`, has one object, the integers
as 1-morphisms and the elements of `R` as 2-morphisms between any two 1-morphisms.  Vertical
composition is the multiplication of `R`, the 1-morphisms `m` and `n` compose to `m + n + c`,
the identity 1-morphism is `0`, whiskering does nothing and all constraints are `1`.

For `c = 0` and a graded ring `R` this is the bicategory of the shifted copies `R{n}` of `R`,
as graded bimodules over `R`, with all bimodule maps: a 2-morphism `r : m ⟶ n` in `R_j` raises
degrees by `j + n - m`.  For `c ≠ 0` the identity 1-morphism is not a strict unit.  The
bicategory serves as a test case for gradings of bicategories.
-/

namespace CategoryTheory.Bicategory

universe u

/-- The type with one element, the object of the bicategory `ShiftBicat R c`. -/
structure ShiftBicat (R : Type u) (c : ℤ) : Type where

namespace ShiftBicat

variable {R : Type u} {c : ℤ}

/-- The 1-morphisms of `ShiftBicat R c`: integers. -/
structure Hom (a b : ShiftBicat R c) : Type where
  /-- The integer. -/
  n : ℤ

variable [CommRing R]

/-- The category of 1-morphisms of `ShiftBicat R c`: the morphisms between any two integers
are the elements of `R`, composed by multiplication. -/
instance homCategory (a b : ShiftBicat R c) : Category.{u} (Hom a b) where
  Hom _ _ := R
  id _ := (1 : R)
  comp x y := (x * y : R)
  id_comp x := one_mul (x : R)
  comp_id x := mul_one (x : R)
  assoc x y z := mul_assoc (x : R) y z

/-- The element `1` as an isomorphism between two 1-morphisms of `ShiftBicat R c`. -/
def oneIso {a b : ShiftBicat R c} (f g : Hom a b) : f ≅ g where
  hom := (1 : R)
  inv := (1 : R)
  hom_inv_id := mul_one (1 : R)
  inv_hom_id := mul_one (1 : R)

/-- The bicategory `ShiftBicat R c`: the 1-morphisms `m` and `n` compose to `m + n + c`,
whiskering does nothing, and the associativity and unit constraints are `1`. -/
instance bicategory : Bicategory.{u, 0} (ShiftBicat R c) where
  Hom a b := Hom a b
  id _ := ⟨0⟩
  comp f g := ⟨f.n + g.n + c⟩
  homCategory a b := ShiftBicat.homCategory a b
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := oneIso _ _
  leftUnitor _ := oneIso _ _
  rightUnitor _ := oneIso _ _
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  comp_whiskerLeft _ _ _ _ η := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  whiskerRight_comp η _ _ := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  whisker_assoc _ _ _ η _ := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  whisker_exchange η θ := mul_comm (θ : R) η
  pentagon _ _ _ _ := congrArg (fun x : R => 1 * x) (mul_one (1 : R))
  triangle _ _ := mul_one (1 : R)

/-- The object of `ShiftBicat R c`. -/
def star (R : Type u) (c : ℤ) : ShiftBicat R c :=
  ⟨⟩

/-- The integer `n` as a 1-morphism of `ShiftBicat R c`. -/
def mor (R : Type u) [CommRing R] (c n : ℤ) : star R c ⟶ star R c :=
  ⟨n⟩

/-- An element of `R` as a 2-morphism of `ShiftBicat R c` from the integer `m` to the
integer `n`. -/
def cell {c : ℤ} (m n : ℤ) (r : R) : mor R c m ⟶ mor R c n :=
  r

/-- The 2-morphisms between two 1-morphisms of `ShiftBicat R c` form the additive group of
`R`. -/
instance homGroup {a b : ShiftBicat R c} (f g : a ⟶ b) : AddCommGroup (f ⟶ g) :=
  (inferInstance : AddCommGroup R)

/-- The categories of 1-morphisms of `ShiftBicat R c` are preadditive. -/
instance homPreadditive (a b : ShiftBicat R c) : Preadditive (a ⟶ b) where
  homGroup f g := homGroup f g
  add_comp _ _ _ x y z := add_mul (x : R) y z
  comp_add _ _ _ x y z := mul_add (x : R) y z

/-- `ShiftBicat R c` is locally preadditive: whiskering does nothing. -/
instance locallyPreadditive : LocallyPreadditive (ShiftBicat R c) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

end ShiftBicat

end CategoryTheory.Bicategory

namespace GradedModule

/-- The pieces of a decomposition of an abelian group, reindexed by an equivalence of the
index type and read as additive subgroups, form an internal direct sum. -/
theorem isInternal_ofClass_comp_equiv {ι κ M σ : Type*} [DecidableEq ι] [DecidableEq κ]
    [AddCommGroup M] [SetLike σ M] [AddSubgroupClass σ M] (𝒜 : ι → σ)
    [DirectSum.Decomposition 𝒜] (e : κ ≃ ι) :
    DirectSum.IsInternal fun k => AddSubgroup.ofClass (𝒜 (e k)) :=
  isInternal_of_coe_eq (fun _ => rfl)
    (isInternal_comp_equiv e (DirectSum.Decomposition.isInternal 𝒜))

end GradedModule

namespace LaurentPolynomial

/-- The Laurent monomial `T ^ j` lies in the piece of degree `k` of `ℤ[T, T⁻¹]` only for
`k = j`. -/
theorem T_mem_grade_iff (j k : ℤ) :
    (T j : LaurentPolynomial ℤ) ∈ AddMonoidAlgebra.grade ℤ k ↔ j = k := by
  constructor
  · intro h
    have h' : (T j : LaurentPolynomial ℤ).coeff.support ⊆ {k} :=
      (AddMonoidAlgebra.mem_grade_iff ℤ k _).1 h
    have hT : (T j : LaurentPolynomial ℤ) = AddMonoidAlgebra.single j 1 := rfl
    have cj : (T j : LaurentPolynomial ℤ).coeff j = 1 := by
      rw [hT, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    have mj : j ∈ ({k} : Finset ℤ) :=
      h' (Finsupp.mem_support_iff.2 (by rw [cj]; exact one_ne_zero))
    exact Finset.mem_singleton.1 mj
  · rintro rfl
    exact AddMonoidAlgebra.single_mem_grade j 1

end LaurentPolynomial
