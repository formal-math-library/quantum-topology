import Canon.FrobeniusSchur.HigherIndicator
import Canon.FrobeniusSchur.Indicator.Sanity
import Canon.Lemmas.FrobeniusSchur.PointedThirteen

/-!
# Tests for the higher Frobenius–Schur indicators

* The operator: `higherIndicator.firstToLast` is the composite of the two duality bijections
  `Hom(𝟙, X ⊗ W) ≅ Hom(Xᘁ, W) ≅ Hom(𝟙, W ⊗ Xᘁᘁ)` with the inverse of the pivotal isomorphism,
  and it is the rotation `FrobeniusSchur.rotate`; the operator `E_X^{(n)}` is
  `FrobeniusSchur.rotation k X n` and its `n`-th power is the identity, so that the rotation
  generates an action of the cyclic group of order `n`; `higherIndicator` is
  `FrobeniusSchur.indicator`, the notion of the indicators that the theorems on Frobenius–Schur
  indicators use.
* First properties: isomorphic objects have the same indicators; `ν_1(X)` is the dimension of
  `Hom(𝟙, X)`; `ν_n(X)` is a sum of `n`-th roots of unity, as many as the dimension of
  `Hom(𝟙, X^{⊗n})`; the theorem of Frobenius and Schur, `ν_2(X) = 0` for a simple object that
  is not isomorphic to its dual and `ν_2(X) = ±1` for one that is; `ν_n(X)` is the generalized
  indicator of `X` at the unit object of the centre and `(n, 1)`.
* Values: in a modular category over `ℂ`, a spherical fusion category, the formula of Bantay,
  Ng and Schauenburg in terms of fusion rules, dimensions and twists; in the semion category
  the non-trivial simple object has `ν_2 = -1` and `ν_4 = 1`; for vector spaces
  `ν_n(V) = dim V`; in the pointed category of a group, `firstToLast` multiplies scalars by the
  inverse of the pivotal scalar, and `ν_n(x)` is the inverse of the pivotal scalar of `x` when
  `n • deg x = 0` and zero otherwise; for `ℤ/2` the values `0`, `1` and, with the pivotal
  structure of the sign character, `-1`; and values in the pointed category of `ℤ/12` over the
  field with thirteen elements that tell the index, the object and the direction of the
  rotation apart.
-/

namespace FrobeniusSchur

universe w v u

open CategoryTheory MonoidalCategory BraidRep

namespace higherIndicator

section FirstToLast

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- `firstToLast` is the rotation `FrobeniusSchur.rotate` of the Frobenius–Schur indicators:
the inverse of the pivotal isomorphism may be applied before the evaluation. -/
theorem firstToLast_eq_rotate {X W : C} (f : 𝟙_ C ⟶ X ⊗ W) : firstToLast f = rotate f := by
  rw [firstToLast, rotate, tensorHom_def, ← comp_whiskerRight_assoc, ← whisker_exchange]
  simp

/-- `firstToLast` through the bijections of duality: a morphism `f : 𝟙 ⟶ X ⊗ W` corresponds to
a morphism `Xᘁ ⟶ W`, which corresponds to a morphism `𝟙 ⟶ W ⊗ Xᘁᘁ`; `firstToLast f` is the
latter followed by the inverse of the pivotal isomorphism on the last factor. -/
theorem firstToLast_eq_tensorRightHomEquiv {X W : C} (f : 𝟙_ C ⟶ X ⊗ W) :
    firstToLast f =
      tensorRightHomEquiv (𝟙_ C) (Xᘁ : C) ((Xᘁ : C)ᘁ : C) W
          ((λ_ (Xᘁ : C)).hom ≫ (ρ_ (Xᘁ : C)).inv ≫
            (tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) W).symm f) ≫
        W ◁ (PivotalCategoryB.pivotalIso X).inv := by
  rw [firstToLast, tensorHom_def, ← comp_whiskerRight_assoc]
  simp only [Category.assoc, comp_whiskerRight, whisker_assoc, leftUnitor_whiskerRight,
    triangle_assoc_comp_right_inv_assoc, tensorRightHomEquiv, id_whiskerLeft, tensorLeftHomEquiv,
    whiskerRight_id, Equiv.symm_mk, Equiv.coe_fn_mk, Iso.inv_hom_id_assoc]
  monoidal

end FirstToLast

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The operator `E_X^{(n)}` is the rotation operator `FrobeniusSchur.rotation k X n`. -/
theorem operator_eq_rotation (X : C) (n : ℕ) : operator k X n = rotation k X n := by
  cases n with
  | zero => rfl
  | succ n =>
    exact LinearMap.ext fun f => congrArg (· ≫ (tensorPowShift X n).hom)
      (firstToLast_eq_rotate (X := X) (W := tensorPow X n) f)

/-- The `n`-th power of the operator `E_X^{(n)}` is the identity: the operator generates an
action of the cyclic group of order `n` on `Hom(𝟙, X^{⊗n})`. -/
theorem operator_pow_self (X : C) (n : ℕ) : operator k X n ^ n = 1 := by
  rw [operator_eq_rotation]
  exact Sanity.rotation_pow_self k X n

/-- On `Hom(𝟙, X ⊗ 𝟙)` the operator `E_X^{(1)}` is the identity. -/
theorem operator_one (X : C) : operator k X 1 = 1 :=
  (pow_one (operator k X 1)).symm.trans (operator_pow_self k X 1)

end higherIndicator

section Forms

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- `higherIndicator` is the Frobenius–Schur indicator `FrobeniusSchur.indicator`. -/
theorem higherIndicator_eq_indicator (n : ℕ) (X : C) :
    higherIndicator k n X = indicator k n X :=
  congrArg (LinearMap.trace k (𝟙_ C ⟶ tensorPow X n)) (higherIndicator.operator_eq_rotation k X n)

end Forms

section Rules

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Isomorphic objects have the same higher indicators. -/
theorem higherIndicator_eq_of_iso {X Y : C} (e : X ≅ Y) (n : ℕ) :
    higherIndicator k n X = higherIndicator k n Y := by
  simpa only [higherIndicator_eq_indicator] using Sanity.indicator_eq_of_iso k e n

/-- The first indicator is the dimension of the space of morphisms from the unit object:
`ν_1(X) = dim Hom(𝟙, X)`. -/
theorem higherIndicator_one (X : C) :
    higherIndicator k 1 X = (Module.finrank k (𝟙_ C ⟶ X) : k) :=
  (higherIndicator_eq_indicator k 1 X).trans (Sanity.indicator_one k X)

/-- Over an algebraically closed field, when `Hom(𝟙, X^{⊗n})` has finite dimension `d`, the
indicator `ν_n(X)` is the sum of `d` elements of `k` whose `n`-th powers are `1`. -/
theorem higherIndicator_eq_sum_of_pow_eq_one [IsAlgClosed k] (X : C) (n : ℕ)
    [Module.Finite k (𝟙_ C ⟶ tensorPow X n)] :
    ∃ s : Multiset k, Multiset.card s = Module.finrank k (𝟙_ C ⟶ tensorPow X n) ∧
      (∀ ζ ∈ s, ζ ^ n = 1) ∧ higherIndicator k n X = s.sum := by
  simpa only [higherIndicator_eq_indicator] using Sanity.indicator_eq_sum_of_pow_eq_one k X n

open TensorCat in
/-- The theorem of Frobenius and Schur for a simple object `X` of a pivotal multitensor
category over an algebraically closed field: `ν_2(X)` is `0` when `X` is not isomorphic to its
dual, and it is `1` or `-1` when `X` is isomorphic to its dual. -/
theorem higherIndicator_two_of_simple [IsAlgClosed k] [IsMultitensor k C] (X : C) [Simple X] :
    (IsEmpty (X ≅ (Xᘁ : C)) ∧ higherIndicator k 2 X = 0) ∨
      (Nonempty (X ≅ (Xᘁ : C)) ∧ (higherIndicator k 2 X = 1 ∨ higherIndicator k 2 X = -1)) := by
  simpa only [higherIndicator_eq_indicator] using Sanity.indicator_two_of_simple k X

/-- For `n ≥ 1` the indicator `ν_n(X)` is the generalized Frobenius–Schur indicator of `X` at
the unit object of the Drinfeld centre and the pair `(n, 1)`. -/
theorem higherIndicator_eq_genIndicator_unit (X : C) (n : ℕ) :
    higherIndicator k (n + 1) X = genIndicator k (𝟙_ (Center C)) X ((n + 1 : ℕ) : ℤ) 1 :=
  (higherIndicator_eq_indicator k (n + 1) X).trans (genIndicator_unit_one k X n).symm

end Rules

section Modular

open TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)]

/-- In a modular category over `ℂ`, with the pivotal structure of its twist `θ`, the indicators
of the simple objects are given by the formula of Bantay, Ng and Schauenburg: for `n ≥ 1`,
`ν_n(X_c) = (1 / dim C) ∑_{x,y} N_{x,y}^c d_x d_y (θ_x / θ_y)^n`. -/
theorem higherIndicator_eq_sum_of_isModular {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ)
    (c : SimpleClass C) (n : ℕ) :
    letI : PivotalCategoryB C := twistPivotal θ h.1.2.1
    higherIndicator ℂ (n + 1) c.out =
      (premodularDim ℂ θ)⁻¹ * ∑ x : SimpleClass C, ∑ y : SimpleClass C,
        (fusionCoeff ℂ x.out y.out c.out : ℂ) *
          (ribbonScalarDim ℂ θ x.out * ribbonScalarDim ℂ θ y.out) *
            (twistScalar ℂ θ x.out / twistScalar ℂ θ y.out) ^ (n + 1) := by
  simpa only [higherIndicator_eq_indicator] using Sanity.indicator_eq_sum_of_isModular h c n

end Modular

section Semion

open TensorCat groupCohomology groupCohomology.mulAbelianCocycles₃

/-- In the semion category, a modular category over `ℂ` with two simple objects, with the
pivotal structure of its twist, the non-trivial simple object has dimension `1`, second
indicator `ν_2 = -1` and fourth indicator `ν_4 = 1`. -/
theorem higherIndicator_semion :
    letI := twistPivotal (VecG.twist Sanity.semion) (VecG.isRibbon_twist Sanity.semion).1
    PivotalCategoryB.scalarDim ℂ
        (VecG.single ℂ (toCocycle Sanity.semion) (Multiplicative.ofAdd 1)) = 1 ∧
      higherIndicator ℂ 2
        (VecG.single ℂ (toCocycle Sanity.semion) (Multiplicative.ofAdd 1)) = -1 ∧
      higherIndicator ℂ 4
        (VecG.single ℂ (toCocycle Sanity.semion) (Multiplicative.ofAdd 1)) = 1 := by
  simpa only [higherIndicator_eq_indicator] using Sanity.indicator_semion

end Semion

section Vec

open TensorCat

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- In the category of finite-dimensional vector spaces over an algebraically closed field,
with the pivotal structure of the trivial twist, `ν_n(V) = dim V` for every `n ≥ 1`, while the
space `Hom(k, V^{⊗n})` on which the rotation acts has dimension `(dim V)^n`. -/
theorem higherIndicator_fgModuleCat (V : FGModuleCat.{u} k) (n : ℕ) :
    letI := twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} k))) (fgModuleCat_isModular_refl k).1.2.1
    higherIndicator k (n + 1) V = (Module.finrank k V : k) ∧
      Module.finrank k (𝟙_ (FGModuleCat.{u} k) ⟶ tensorPow V (n + 1)) =
        Module.finrank k V ^ (n + 1) := by
  simpa only [higherIndicator_eq_indicator] using Sanity.indicator_fgModuleCat k V n

end Vec

section Pointed

open TensorCat TensorCat.Pointed

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {k : Type v} [Field k]
  {b : Bicharacter G k} [PivotalCategoryB (Pointed b)]

omit [DecidableEq G] in
/-- In the pointed category of a group `G` over a field, with any pivotal structure,
`firstToLast` multiplies the scalar of a morphism `𝟙 ⟶ y ⊗ z` by the scalar of the inverse of
the pivotal isomorphism of `y`, the factor that is moved. -/
theorem higherIndicator.scalar_firstToLast (y z : Pointed b) (g : 𝟙_ (Pointed b) ⟶ y ⊗ z) :
    scalar (higherIndicator.firstToLast g) =
      scalar (PivotalCategoryB.pivotalIso y).inv * scalar g := by
  simp [higherIndicator.firstToLast, mul_comm]

/-- In the pointed category of a group `G` over a field, with any pivotal structure: for
`n ≥ 1`, `ν_n(x)` is the inverse of the scalar of the pivotal isomorphism of `x` when `n` times
the degree of `x` is zero, and `ν_n(x) = 0` otherwise. -/
theorem higherIndicator_pointed (x : Pointed b) (n : ℕ) :
    higherIndicator k (n + 1) x =
      if (n + 1) • x.deg = 0 then (scalar (PivotalCategoryB.pivotalIso x).hom)⁻¹ else 0 :=
  (higherIndicator_eq_indicator k (n + 1) x).trans (indicator_succ_pointed x n)

/-- The zeroth indicator of an object of the pointed category is `1`, the dimension of the
space of endomorphisms of the unit object. -/
theorem higherIndicator_zero_pointed (x : Pointed b) : higherIndicator k 0 x = 1 :=
  (higherIndicator_eq_indicator k 0 x).trans (Sanity.indicator_zero_pointed x)

end Pointed

section Examples

open TensorCat TensorCat.Pointed

/-- In the pointed category of `ℤ/2` over a field `k`, with the pivotal structure whose
isomorphisms have scalar one, the non-trivial object `s` has `ν_1(s) = 0` and `ν_2(s) = 1`. -/
theorem higherIndicator_zmod_two (k : Type v) [Field k] :
    letI := pivotalOfCharacter (b := trivialBicharacter k (ZMod 2)) (fun _ => 1)
      (fun _ _ => (mul_one 1).symm)
    higherIndicator k 1 (⟨1⟩ : Pointed (trivialBicharacter k (ZMod 2))) = 0 ∧
      higherIndicator k 2 (⟨1⟩ : Pointed (trivialBicharacter k (ZMod 2))) = 1 := by
  simpa only [higherIndicator_eq_indicator] using
    And.intro (Sanity.indicator_zmod_two k).1 (Sanity.indicator_zmod_two k).2.1

/-- In the pointed category of `ℤ/2` over `ℚ`, with the pivotal structure of the character of
order two, the non-trivial object `s` has `ν_2(s) = -1`. -/
theorem higherIndicator_zmod_two_sign :
    letI := pivotalOfCharacter (b := trivialBicharacter ℚ (ZMod 2)) signCharacter
      signCharacter_add
    higherIndicator ℚ 2 (⟨1⟩ : Pointed (trivialBicharacter ℚ (ZMod 2))) = -1 := by
  simpa only [higherIndicator_eq_indicator] using Sanity.indicator_zmod_two_sign.1

end Examples

section Closed

open TensorCat TensorCat.Pointed

attribute [local instance] Thirteen.fact_prime Thirteen.pivotal

/-- In the pointed category of `ℤ/12` over `ℤ/13`, with the pivotal structure of the character
`3^x`: the object `x` of degree `1` has `ν_12(x) = 3⁻¹ = 9` and `ν_2(x) = 0`. -/
theorem higherIndicator_closed_one :
    higherIndicator (ZMod 13) 12 (Thirteen.obj 1) = 9 ∧
      higherIndicator (ZMod 13) 2 (Thirteen.obj 1) = 0 :=
  ⟨(higherIndicator_eq_indicator _ _ _).trans ((Thirteen.indicator_obj 1 11).trans (by decide)),
    (higherIndicator_eq_indicator _ _ _).trans ((Thirteen.indicator_obj 1 1).trans (by decide))⟩

/-- In the same example the object of degree `6` has `ν_2(x) = (3^6)⁻¹ = 1` and
`ν_3(x) = 0`, and the object of degree `11`, the dual of the object of degree `1`, has
`ν_12(x) = (3^11)⁻¹ = 3`. -/
theorem higherIndicator_closed_six :
    higherIndicator (ZMod 13) 2 (Thirteen.obj 6) = 1 ∧
      higherIndicator (ZMod 13) 3 (Thirteen.obj 6) = 0 ∧
      higherIndicator (ZMod 13) 12 (Thirteen.obj 11) = 3 :=
  ⟨(higherIndicator_eq_indicator _ _ _).trans ((Thirteen.indicator_obj 6 1).trans (by decide)),
    (higherIndicator_eq_indicator _ _ _).trans ((Thirteen.indicator_obj 6 2).trans (by decide)),
    (higherIndicator_eq_indicator _ _ _).trans ((Thirteen.indicator_obj 11 11).trans (by decide))⟩

end Closed

end FrobeniusSchur
