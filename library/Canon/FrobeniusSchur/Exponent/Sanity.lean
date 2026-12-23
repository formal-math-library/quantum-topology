/-
Tests for the Frobenius–Schur exponent.
-/
import Canon.FrobeniusSchur.Exponent
import Canon.FrobeniusSchur.Indicator.Sanity

/-!
# Tests for `FrobeniusSchur.fsExp`

* `fsExp` is `FrobeniusSchur.exponent`, the notion of the exponent that the theorems on
  Frobenius–Schur indicators use.
* In terms of representatives `X_a` of the classes of simple objects and their scalar dimensions
  `d_a`: the least positive `N` with `ν_N(X_a) = d_a` for all `a`.
* For a modular category over `ℂ`, where the indicators are given by the fusion rules, the
  dimensions and the twists, `ν_N(V) = dim V` holds for all simple `V` exactly when `FSexp`
  divides `N`, and `FSexp` is the order of the T-matrix.
* Values: the group exponent in the pointed category of an abelian group, so `m` for `ℤ/m`; `0`
  for the infinite cyclic group, where no positive integer qualifies; `4` for the semion
  category, whose group of simple objects has exponent `2`; the exponent of `A` for the
  characters of a finite abelian group `A` over `ℂ`.
-/

namespace FrobeniusSchur

namespace Sanity

open CategoryTheory MonoidalCategory BraidRep

universe w v u

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- `fsExp` is the Frobenius–Schur exponent `FrobeniusSchur.exponent`. -/
theorem fsExp_eq_exponent : fsExp k C = exponent k C :=
  rfl

open TensorCat in
/-- When the endomorphisms of the unit object are the scalars, as in a fusion category, `FSexp`
is the least positive integer `N` such that `ν_N(X_a) = d_a` for the chosen representative `X_a`
of every class `a` of simple objects, where `d_a` is the dimension of `X_a` as a scalar. -/
theorem fsExp_eq_sInf_simpleClass (hU : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    fsExp k C = sInf {N : ℕ | 0 < N ∧
      ∀ a : SimpleClass C, indicator k N a.out = PivotalCategoryB.scalarDim k a.out} :=
  exponent_eq_sInf_simpleClass k hU

end General

section Pointed

open TensorCat TensorCat.Pointed

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {k : Type v} [Field k]
  {b : Bicharacter G k} [PivotalCategoryB (Pointed b)]

/-- `FSexp` of the pointed category of a bicharacter on `G`, for any pivotal structure, is the
exponent of the group `G`. -/
theorem fsExp_pointed : fsExp k (Pointed b) = AddMonoid.exponent G :=
  exponent_pointed

end Pointed

section Examples

open TensorCat TensorCat.Pointed

variable (k : Type v) [Field k]

/-- `FSexp` of the pointed category of the cyclic group `ℤ/m`, with the pivotal structure whose
isomorphisms have scalar one, is `m`. -/
theorem fsExp_zmod (m : ℕ) :
    letI := pivotalOfCharacter (b := trivialBicharacter k (ZMod m)) (fun _ => 1)
      (fun _ _ => (mul_one 1).symm)
    fsExp k (Pointed (trivialBicharacter k (ZMod m))) = m :=
  exponent_zmod k m

/-- `FSexp` of the pointed category of the infinite cyclic group is `0`: no positive integer `N`
has `ν_N(x)` equal to the dimension of `x` for all simple objects `x`. -/
theorem fsExp_int :
    letI := pivotalOfCharacter (b := trivialBicharacter k ℤ) (fun _ => 1)
      (fun _ _ => (mul_one 1).symm)
    fsExp k (Pointed (trivialBicharacter k ℤ)) = 0 :=
  exponent_int k

end Examples

section Characters

open TensorCat TensorCat.Pointed

variable (A : Type u) [CommGroup A] [Fintype A]

open Classical in
/-- Over `ℂ`, `FSexp` of the pointed category of the characters of a finite abelian group `A`,
the one-dimensional representations of `A`, is the exponent of `A`. -/
theorem fsExp_character_complex :
    letI := pivotalOfCharacter (b := trivialBicharacter ℂ (Additive (A →* ℂˣ))) (fun _ => 1)
      (fun _ _ => (mul_one 1).symm)
    fsExp ℂ (Pointed (trivialBicharacter ℂ (Additive (A →* ℂˣ)))) = Monoid.exponent A :=
  exponent_character_complex A

end Characters

section Modular

open TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)]

/-- `FSexp` of a modular category over `ℂ`, for the pivotal structure of its twist, is the order
of its T-matrix, the diagonal matrix of the twists of the simple objects. -/
theorem fsExp_eq_orderOf_of_isModular [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular ℂ θ) :
    letI : PivotalCategoryB C := twistPivotal θ h.1.2.1
    fsExp ℂ C = orderOf (twistMatrix ℂ θ) :=
  exponent_eq_orderOf_of_isModular h

/-- In a modular category over `ℂ`, with the pivotal structure of its twist, the positive
integers `N` with `ν_N(V) = dim V` for all simple objects `V` are the multiples of `FSexp`. -/
theorem indicator_eq_dim_iff_fsExp_dvd [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular ℂ θ) (n : ℕ) :
    letI : PivotalCategoryB C := twistPivotal θ h.1.2.1
    (∀ V : C, Simple V → indicator ℂ (n + 1) V • 𝟙 (𝟙_ C) = PivotalCategoryB.dim V) ↔
      fsExp ℂ C ∣ n + 1 := by
  let _ : PivotalCategoryB C := twistPivotal θ h.1.2.1
  rw [fsExp_eq_orderOf_of_isModular h, orderOf_dvd_iff_pow_eq_one, twistMatrix_pow_eq_one_iff]
  exact indicator_eq_dim_iff_of_isModular h n

end Modular

section Semion

open TensorCat groupCohomology groupCohomology.mulAbelianCocycles₃

/-- `FSexp` of the semion category is `4`, the order of its T-matrix with diagonal entries `1`
and `i`, and not the exponent `2` of its group of simple objects. -/
theorem fsExp_semion :
    letI := twistPivotal (VecG.twist semion) (VecG.isRibbon_twist semion).1
    fsExp ℂ (VecG ℂ (toCocycle semion)) = 4 :=
  exponent_semion

end Semion

end Sanity

end FrobeniusSchur
