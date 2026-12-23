import Canon.FrobeniusSchur.GeneralizedIndicator
import Canon.FrobeniusSchur.Generalized.Sanity
import Canon.Lemmas.Center.Rotate
import Canon.Lemmas.FrobeniusSchur.PointedThirteen

/-!
# Tests for the generalized Frobenius–Schur indicator

* The operators.  `turn` is the rotation `FrobeniusSchur.genIndicator.rotation`, in which the
  coevaluation `𝟙 ⟶ Vᘁ ⊗ V` stands on the left of `X` and `V` is carried to the right of `X` by
  the inverse half-braiding, and `turnBack` is the reverse rotation; with at least one tensor
  factor they are inverse to each other and `E^{(m,l+l')} = E^{(m,l)} E^{(m,l')}`; with no
  tensor factor and the unit object of the centre they send the identity to the dimension of
  `V` and to the right trace of the identity of `V`; `E^{(m,0)}` is the identity, `E^{(m,1)}`
  is `turn` and `E^{(m,-1)}` is `turnBack`.
* `generalizedIndicator` is `FrobeniusSchur.genIndicator`, the notion that the theorems on
  generalized indicators use.
* The trace is zero when `Hom(X, V^m)` is not finite-dimensional.
* First properties: `ν^X_{m,0}(V)` is the dimension of `Hom(X, V^{⊗m})`; the indicator at
  `(-m, l)` is the indicator of the dual at `(m, -l)`; for the unit object of the centre and
  `l = 1` the indicator is the Frobenius–Schur indicator `ν_m(V)`; a full turn multiplies by the
  inverse of the twist of `X`; the second indicator of a simple object is `0`, `1` or `-1`;
  in a modular category the formula of Bantay, Ng and Schauenburg holds.
* Values: vector spaces; the pointed category of a group, where `turn` multiplies scalars by
  `(j χ(h))⁻¹` and `turnBack` by `j χ(h)`, and `ν^{(g,χ)}_{m,l}(x)` is `(j χ(h))^{-l}` when
  `g = m • h` and zero otherwise; over the complex numbers for `ℤ/4` the values `-i`, `i`, `0`
  and `1`; for `ℤ/2` with the pivotal structure of the sign character the value `-1`; and values
  in the pointed category of `ℤ/12` over the field with thirteen elements, which tell the two
  indices, their signs, the object of the centre and the object apart.
-/

namespace FrobeniusSchur

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed BraidRep

namespace generalizedIndicator

section Operators

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- `turn` is the rotation `FrobeniusSchur.genIndicator.rotation`: carrying the dual `Vᘁ` from
the right of `X` to its left by the half-braiding is the same as putting the coevaluation
`𝟙 ⟶ Vᘁ ⊗ V` on the left of `X` and carrying `V` to the right of `X` by the inverse
half-braiding. -/
theorem turn_eq_rotation (X : Center C) (V : C) (m : ℕ) :
    turn k X V m = genIndicator.rotation k X V m := by
  refine LinearMap.ext fun f => ?_
  show around X _ f ≫ _ = genIndicator.rotate X V m f
  rw [around, genIndicator.rotate]
  have h := HalfBraiding.whiskerLeft_comp_β X.2
    (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (PivotalCategoryB.pivotalIso V).inv)
  simp only [Category.assoc] at h ⊢
  rw [reassoc_of% h]
  simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- `turnBack` is the reverse rotation `FrobeniusSchur.genIndicator.rotationInv`. -/
theorem turnBack_eq_rotationInv (X : Center C) (V : C) (m : ℕ) :
    turnBack k X V m = genIndicator.rotationInv k X V m := by
  refine LinearMap.ext fun f => ?_
  show around X _ f ≫ _ = genIndicator.rotateInv X V m f
  simp only [around, genIndicator.rotateInv, comp_whiskerRight, whisker_assoc, Category.assoc]

/-- With at least one tensor factor, `turnBack` undoes `turn`. -/
theorem turnBack_mul_turn_succ (X : Center C) (V : C) (m : ℕ) :
    turnBack k X V (m + 1) * turn k X V (m + 1) = 1 := by
  rw [turn_eq_rotation, turnBack_eq_rotationInv]
  exact genIndicator.rotationInv_mul_rotation_succ k X V m

/-- With at least one tensor factor, `turn` undoes `turnBack`. -/
theorem turn_mul_turnBack_succ (X : Center C) (V : C) (m : ℕ) :
    turn k X V (m + 1) * turnBack k X V (m + 1) = 1 := by
  rw [turn_eq_rotation, turnBack_eq_rotationInv]
  exact genIndicator.rotation_mul_rotationInv_succ k X V m

/-- With no tensor factor and the unit object of the centre, `turn` sends the identity of the
unit object to the dimension of `V`: the loop labelled `V`. -/
theorem turn_unit_zero (V : C) :
    turn k (𝟙_ (Center C)) V 0 (𝟙 (𝟙_ C)) = PivotalCategoryB.dim V := by
  rw [turn_eq_rotation]
  exact genIndicator.rotate_unit_zero_eq_dim V

/-- With no tensor factor and the unit object of the centre, `turnBack` sends the identity of
the unit object to the right trace of the identity of `V`: the loop closed on the other
side. -/
theorem turnBack_unit_zero (V : C) :
    turnBack k (𝟙_ (Center C)) V 0 (𝟙 (𝟙_ C)) = PivotalCategoryB.rightTrace (𝟙 V) := by
  rw [turnBack_eq_rotationInv]
  exact genIndicator.rotateInv_unit_zero_eq_rightTrace V

/-- The operator `E^{(m,l)}` for `m ≥ 0` is the operator `genIndicator.rotationPow`. -/
theorem operatorNat_eq_rotationPow (X : Center C) (V : C) (m : ℕ) (l : ℤ) :
    operatorNat k X V m l = genIndicator.rotationPow k X V m l := by
  rw [operatorNat, genIndicator.rotationPow, turn_eq_rotation, turnBack_eq_rotationInv]

/-- `E^{(m,0)}` is the identity. -/
theorem operatorNat_zero (X : Center C) (V : C) (m : ℕ) : operatorNat k X V m 0 = 1 := by
  simp [operatorNat]

/-- `E^{(m,1)}` is `turn`. -/
theorem operatorNat_one (X : Center C) (V : C) (m : ℕ) :
    operatorNat k X V m 1 = turn k X V m := by
  simp [operatorNat]

/-- `E^{(m,-1)}` is `turnBack`. -/
theorem operatorNat_neg_one (X : Center C) (V : C) (m : ℕ) :
    operatorNat k X V m (-1) = turnBack k X V m := by
  simp [operatorNat]

/-- With at least one tensor factor, `E^{(m,l+l')} = E^{(m,l)} E^{(m,l')}` for all integers `l`
and `l'`: the operators are the integer powers of `turn`. -/
theorem operatorNat_succ_add (X : Center C) (V : C) (m : ℕ) (l l' : ℤ) :
    operatorNat k X V (m + 1) (l + l') =
      operatorNat k X V (m + 1) l * operatorNat k X V (m + 1) l' := by
  simp only [operatorNat_eq_rotationPow]
  exact genIndicator.rotationPow_succ_add k X V m l l'

/-- For `m < 0` the operator `E^{(m,l)}` of `V` is the operator `E^{(-m,-l)}` of the dual of
`V`, on the morphisms to the `(-m)`-th tensor power of the dual. -/
theorem operator_negSucc (X : Center C) (V : C) (m : ℕ) (l : ℤ) :
    operator k X V (Int.negSucc m) l = operatorNat k X (Vᘁ : C) (m + 1) (-l) :=
  rfl

end Operators

end generalizedIndicator

section Forms

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- `generalizedIndicator` is the generalized indicator `FrobeniusSchur.genIndicator`. -/
theorem generalizedIndicator_eq_genIndicator (X : Center C) (V : C) (m l : ℤ) :
    generalizedIndicator k X V m l = genIndicator k X V m l := by
  cases m with
  | ofNat m =>
    exact congrArg (LinearMap.trace k (X.1 ⟶ tensorPow V m))
      (generalizedIndicator.operatorNat_eq_rotationPow k X V m l)
  | negSucc m =>
    exact congrArg (LinearMap.trace k (X.1 ⟶ tensorPow (Vᘁ : C) (m + 1)))
      (generalizedIndicator.operatorNat_eq_rotationPow k X (Vᘁ : C) (m + 1) (-l))

/-- For `m ≥ 0` the indicator `ν^X_{m,1}(V)` is the trace of `turn`, and `ν^X_{m,-1}(V)` is
the trace of `turnBack`. -/
theorem generalizedIndicator_natCast_one (X : Center C) (V : C) (m : ℕ) :
    generalizedIndicator k X V m 1 = LinearMap.trace k _ (generalizedIndicator.turn k X V m) ∧
      generalizedIndicator k X V m (-1) =
        LinearMap.trace k _ (generalizedIndicator.turnBack k X V m) :=
  ⟨congrArg (LinearMap.trace k (X.1 ⟶ tensorPow V m))
      (generalizedIndicator.operatorNat_one k X V m),
    congrArg (LinearMap.trace k (X.1 ⟶ tensorPow V m))
      (generalizedIndicator.operatorNat_neg_one k X V m)⟩

/-- The trace of an operator on a space that is not finite-dimensional is zero: the indicator
`ν^X_{m,l}(V)` is zero when `Hom(X, V^{⊗m})` is not finite-dimensional. -/
theorem generalizedIndicator_eq_zero_of_not_finite (X : Center C) (V : C) (m : ℕ) (l : ℤ)
    (h : ¬ Module.Finite k (X.1 ⟶ tensorPow V m)) :
    generalizedIndicator k X V m l = 0 := by
  rw [generalizedIndicator_eq_genIndicator, genIndicator_natCast, LinearMap.trace, dif_neg]
  · rfl
  · rintro ⟨s, ⟨bs⟩⟩
    exact h (Module.Finite.of_basis bs)

end Forms

section Rules

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- `ν^X_{m,0}(V)` is the dimension of the space of morphisms from `X` to `V^{⊗m}`. -/
theorem generalizedIndicator_natCast_zero (X : Center C) (V : C) (m : ℕ) :
    generalizedIndicator k X V m 0 = (Module.finrank k (X.1 ⟶ tensorPow V m) : k) := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_natCast_zero k X V m

/-- For `m < 0` the indicator of `V` at `(m, l)` is the indicator of the dual of `V` at
`(-m, -l)`. -/
theorem generalizedIndicator_neg_succ (X : Center C) (V : C) (m : ℕ) (l : ℤ) :
    generalizedIndicator k X V (-((m + 1 : ℕ) : ℤ)) l =
      generalizedIndicator k X (Vᘁ : C) ((m + 1 : ℕ) : ℤ) (-l) := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_neg_succ k X V m l

/-- For `m = 0` the indicator of `V` at `-n` is the indicator of the dual of `V` at `n`. -/
theorem generalizedIndicator_zero_neg (X : Center C) (V : C) (n : ℕ) :
    generalizedIndicator k X V 0 (-(n : ℤ)) = generalizedIndicator k X (Vᘁ : C) 0 n := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_zero_neg_natCast k X V n

/-- For the unit object of the centre, with its trivial half-braiding, `ν^𝟙_{n,1}(V)` is the
`n`-th Frobenius–Schur indicator `ν_n(V)`, for `n ≥ 1`. -/
theorem generalizedIndicator_unit_one (V : C) (n : ℕ) :
    generalizedIndicator k (𝟙_ (Center C)) V ((n + 1 : ℕ) : ℤ) 1 = indicator k (n + 1) V := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_unit_one k V n

end Rules

section FullTurn

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]

/-- A full turn of the `m` tensor factors multiplies the indicator by the inverse of the twist
of `X`: if that inverse is the scalar `c`, then `ν^X_{m,l+m}(V) = c · ν^X_{m,l}(V)` for `m ≥ 1`
and every integer `l`. -/
theorem generalizedIndicator_add_self (X : DrinfeldCenter C) (V : C) (m : ℕ) (l : ℤ) (c : k)
    (hc : (DrinfeldCenter.forget C).map ((pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality).inv.app X) =
      c • 𝟙 ((DrinfeldCenter.forget C).obj X)) :
    generalizedIndicator k X V ((m + 1 : ℕ) : ℤ) (l + ((m + 1 : ℕ) : ℤ)) =
      c * generalizedIndicator k X V ((m + 1 : ℕ) : ℤ) l :=
  (generalizedIndicator_eq_genIndicator k _ V _ _).trans
    ((genIndicator_add_self k X V m l c hc).trans
      (congrArg (c * ·) (generalizedIndicator_eq_genIndicator k _ V _ _).symm))

end FullTurn

section Second

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsMultitensor k C]

/-- In a pivotal multitensor category over an algebraically closed field, a simple object `V`
that is not isomorphic to its dual has `ν^𝟙_{2,1}(V) = 0`. -/
theorem generalizedIndicator_unit_two_eq_zero (V : C) [Simple V]
    (h : IsEmpty (V ≅ (Vᘁ : C))) :
    generalizedIndicator k (𝟙_ (Center C)) V 2 1 = 0 := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_unit_two_eq_zero k V h

/-- In a pivotal multitensor category over an algebraically closed field, a simple object `V`
that is isomorphic to its dual has `ν^𝟙_{2,1}(V) = 1` or `ν^𝟙_{2,1}(V) = -1`. -/
theorem generalizedIndicator_unit_two_eq_one_or_neg_one (V : C) [Simple V]
    (e : V ≅ (Vᘁ : C)) :
    generalizedIndicator k (𝟙_ (Center C)) V 2 1 = 1 ∨
      generalizedIndicator k (𝟙_ (Center C)) V 2 1 = -1 := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_unit_two_eq_one_or_neg_one k V e

end Second

section Modular

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]

/-- In a modular category, with the pivotal structure of its twist `θ`, the indicators at the
unit object of the centre are `dim C · ν^𝟙_{n,1}(V) = ∑_{a,b} N_{a,V}^b d_a d_b (θ_b / θ_a)^n`
for `n ≥ 1`: the formula of Bantay, Ng and Schauenburg. -/
theorem premodularDim_mul_generalizedIndicator_unit_one {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (V : C) (n : ℕ) :
    letI : PivotalCategoryB C := twistPivotal θ h.1.2.1
    premodularDim k θ * generalizedIndicator k (𝟙_ (Center C)) V ((n + 1 : ℕ) : ℤ) 1 =
      ∑ a : SimpleClass C, ∑ b : SimpleClass C, ribbonScalarDim k θ a.out *
        ((fusionCoeff k a.out V b.out : k) *
          ((twistScalar k θ b.out / twistScalar k θ a.out) ^ (n + 1) *
            ribbonScalarDim k θ b.out)) := by
  simpa only [generalizedIndicator_eq_genIndicator] using premodularDim_mul_genIndicator_unit_one k h V n

end Modular

section Vec

variable {K : Type u} [Field K] [PivotalCategoryB (FGModuleCat.{u} K)]

/-- In the category of finite-dimensional vector spaces, with any pivotal structure and an
object `W` seen in the centre through the symmetry: `ν^W_{0,n}(V) = dim W · (dim V)^n`. -/
theorem generalizedIndicator_vec_zero (W V : FGModuleCat.{u} K) (n : ℕ) :
    generalizedIndicator K ((Center.ofBraided (FGModuleCat.{u} K)).obj W) V 0 n =
      (Module.finrank K W : K) * (Module.finrank K V : K) ^ n := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_vec_zero W V n

/-- In the category of finite-dimensional vector spaces, with any pivotal structure and an
object `W` seen in the centre through the symmetry: `ν^W_{1,l}(V) = dim W · dim V` for every
integer `l`. -/
theorem generalizedIndicator_vec_one (W V : FGModuleCat.{u} K) (l : ℤ) :
    generalizedIndicator K ((Center.ofBraided (FGModuleCat.{u} K)).obj W) V 1 l =
      (Module.finrank K W : K) * (Module.finrank K V : K) := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_vec_one W V l

end Vec

section PointedValues

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}
  [PivotalCategoryB (Pointed b)]

/-- In the pointed category of a group `G` over a field, with any pivotal structure, `turn`
around the object `(g, χ)` of the centre multiplies the scalar of a morphism to a tensor power
of `x` by the inverse of the pivotal scalar of `x` and the inverse of the value of `χ` at the
degree of `x`: the half-braiding with the dual of `x` has scalar `χ(-deg x)`. -/
theorem generalizedIndicator.scalar_turn_pointed (χ : G → kˣ)
    (hχ : ∀ u v, χ (u + v) = χ u * χ v) (g : G) (x : Pointed b) (m : ℕ)
    (f : (centerObj (b := b) g χ hχ).1 ⟶ tensorPow x m) :
    scalar (generalizedIndicator.turn k (centerObj g χ hχ) x m f) =
      scalar (PivotalCategoryB.pivotalIso x).inv * ↑(χ x.deg)⁻¹ * scalar f := by
  simp [generalizedIndicator.turn, generalizedIndicator.around, scalar_tensorPowShift_hom,
    map_neg_of_map_add χ hχ]
  ring

/-- In the pointed category of a group `G` over a field, with any pivotal structure,
`turnBack` around the object `(g, χ)` of the centre multiplies the scalar of a morphism to a
tensor power of `x` by the pivotal scalar of `x` and the value of `χ` at the degree of `x`. -/
theorem generalizedIndicator.scalar_turnBack_pointed (χ : G → kˣ)
    (hχ : ∀ u v, χ (u + v) = χ u * χ v) (g : G) (x : Pointed b) (m : ℕ)
    (f : (centerObj (b := b) g χ hχ).1 ⟶ tensorPow x m) :
    scalar (generalizedIndicator.turnBack k (centerObj g χ hχ) x m f) =
      scalar (PivotalCategoryB.pivotalIso x).hom * χ x.deg * scalar f := by
  simp [generalizedIndicator.turnBack, generalizedIndicator.around, scalar_tensorPowShift_inv]
  ring

/-- In the pointed category of a group `G` over a field, with any pivotal structure, for the
object `(g, χ)` of the centre and an object `x`: `ν^{(g,χ)}_{m,l}(x)` is the `(-l)`-th power of
the pivotal scalar of `x` times the value of `χ` at the degree of `x` when `g` is `m` times
that degree, and zero otherwise. -/
theorem generalizedIndicator_pointed [DecidableEq G] (χ : G → kˣ)
    (hχ : ∀ u v, χ (u + v) = χ u * χ v) (g : G) (x : Pointed b) (m l : ℤ) :
    generalizedIndicator k (centerObj g χ hχ) x m l =
      if g = m • x.deg then (scalar (PivotalCategoryB.pivotalIso x).hom * χ x.deg)⁻¹ ^ l
      else 0 := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_centerObj χ hχ g x m l

/-- In the pointed category of a group `G` at the unit object of the centre: `ν^𝟙_{m,l}(x)` is
the `(-l)`-th power of the pivotal scalar of `x` when `m` times the degree of `x` is zero, and
zero otherwise. -/
theorem generalizedIndicator_pointed_unit [DecidableEq G] (x : Pointed b) (m l : ℤ) :
    generalizedIndicator k (𝟙_ (Center (Pointed b))) x m l =
      if m • x.deg = 0 then (scalar (PivotalCategoryB.pivotalIso x).hom)⁻¹ ^ l else 0 := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_tensorUnit_pointed x m l

end PointedValues

section Complex

attribute [local instance] genPivotalC

/-- Over the complex numbers, for `G = ℤ/4`, the object `(2, χ)` of the centre with
`χ(x) = i^x` and the object `x` of degree `1`: `ν^{(2,χ)}_{2,1}(x) = -i`. -/
theorem generalizedIndicator_complex_two_one :
    generalizedIndicator ℂ (centerObj (b := genBicharacterC) 2 genCharacterC genCharacterC_add)
      ⟨1⟩ 2 1 = -Complex.I := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_complex_two_one

/-- In the same example `ν^{(2,χ)}_{2,3}(x) = i`. -/
theorem generalizedIndicator_complex_two_three :
    generalizedIndicator ℂ (centerObj (b := genBicharacterC) 2 genCharacterC genCharacterC_add)
      ⟨1⟩ 2 3 = Complex.I := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_complex_two_three

/-- In the same example `ν^{(2,χ)}_{-2,1}(x) = -i`: the power `x^{-2}` has degree `-2 = 2`. -/
theorem generalizedIndicator_complex_neg_two_one :
    generalizedIndicator ℂ (centerObj (b := genBicharacterC) 2 genCharacterC genCharacterC_add)
      ⟨1⟩ (-2) 1 = -Complex.I := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_complex_neg_two_one

/-- In the same example `ν^{(1,χ)}_{2,1}(x) = 0`: there is no non-zero morphism from the object
of degree `1` to `x ⊗ x`. -/
theorem generalizedIndicator_complex_one_two_one :
    generalizedIndicator ℂ (centerObj (b := genBicharacterC) 1 genCharacterC genCharacterC_add)
      ⟨1⟩ 2 1 = 0 := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_complex_one_two_one

/-- In the same example the object of degree `2` has `ν^𝟙_{2,1}(x) = 1`, and the object of
degree `1` has `ν^𝟙_{2,1}(x) = 0`. -/
theorem generalizedIndicator_complex_unit_two :
    generalizedIndicator ℂ (𝟙_ (Center (Pointed genBicharacterC))) ⟨2⟩ 2 1 = 1 ∧
      generalizedIndicator ℂ (𝟙_ (Center (Pointed genBicharacterC))) ⟨1⟩ 2 1 = 0 := by
  simpa only [generalizedIndicator_eq_genIndicator] using
    And.intro genIndicator_complex_unit_two_one genIndicator_complex_unit_two_zero

end Complex

section Sign

attribute [local instance] genPivotalSign

/-- In the pointed category of `ℤ/2` over the rational numbers, with the pivotal structure of
the character `(-1)^x`, the object of degree `1` has `ν^𝟙_{2,1}(x) = -1`. -/
theorem generalizedIndicator_sign_unit_two :
    generalizedIndicator ℚ (𝟙_ (Center (Pointed (trivialBicharacter ℚ (ZMod 2))))) ⟨1⟩ 2 1 =
      -1 := by
  simpa only [generalizedIndicator_eq_genIndicator] using genIndicator_sign_unit_two

end Sign

section Closed

attribute [local instance] Thirteen.fact_prime Thirteen.pivotal

/-- In the pointed category of `ℤ/12` over `ℤ/13`, with the pivotal structure of the character
`3^x`, the object `(2, χ)` of the centre with `χ(x) = 2^x` and the object `x` of degree `1`:
`ν^{(2,χ)}_{2,1}(x) = (3 · 2)⁻¹ = 11`. -/
theorem generalizedIndicator_closed_two_one :
    generalizedIndicator (ZMod 13) (Thirteen.centerObj 2) (Thirteen.obj 1) 2 1 = 11 := by
  rw [generalizedIndicator_eq_genIndicator, Thirteen.genIndicator_centerObj_obj]
  decide

/-- In the same example `ν^{(2,χ)}_{2,-1}(x) = 3 · 2 = 6`. -/
theorem generalizedIndicator_closed_two_neg_one :
    generalizedIndicator (ZMod 13) (Thirteen.centerObj 2) (Thirteen.obj 1) 2 (-1) = 6 := by
  rw [generalizedIndicator_eq_genIndicator, Thirteen.genIndicator_centerObj_obj]
  decide

/-- In the same example `ν^{(2,χ)}_{1,2}(x) = 0`: the two indices do not play the same part. -/
theorem generalizedIndicator_closed_one_two :
    generalizedIndicator (ZMod 13) (Thirteen.centerObj 2) (Thirteen.obj 1) 1 2 = 0 := by
  rw [generalizedIndicator_eq_genIndicator, Thirteen.genIndicator_centerObj_obj]
  decide

/-- In the same example `ν^{(1,χ)}_{1,2}(x) = 11² = 4`, while `ν^{(1,χ)}_{2,1}(x) = 0`. -/
theorem generalizedIndicator_closed_center_one :
    generalizedIndicator (ZMod 13) (Thirteen.centerObj 1) (Thirteen.obj 1) 1 2 = 4 ∧
      generalizedIndicator (ZMod 13) (Thirteen.centerObj 1) (Thirteen.obj 1) 2 1 = 0 := by
  rw [generalizedIndicator_eq_genIndicator, generalizedIndicator_eq_genIndicator, Thirteen.genIndicator_centerObj_obj,
    Thirteen.genIndicator_centerObj_obj]
  decide

/-- In the same example, at the unit object of the centre: `ν^𝟙_{12,1}(x) = 3⁻¹ = 9` and
`ν^𝟙_{2,1}(x) = 0`. -/
theorem generalizedIndicator_closed_unit :
    generalizedIndicator (ZMod 13) (𝟙_ (Center (Pointed Thirteen.bicharacter)))
        (Thirteen.obj 1) 12 1 = 9 ∧
      generalizedIndicator (ZMod 13) (𝟙_ (Center (Pointed Thirteen.bicharacter)))
        (Thirteen.obj 1) 2 1 = 0 := by
  rw [generalizedIndicator_eq_genIndicator, generalizedIndicator_eq_genIndicator, Thirteen.genIndicator_tensorUnit_obj,
    Thirteen.genIndicator_tensorUnit_obj]
  decide

/-- In the same example `ν^{(10,χ)}_{-2,1}(x) = 11`: the power `x^{-2}` has degree `10`, and
the indicator is that of the dual of `x`, of degree `11`, at `(2, -1)`. -/
theorem generalizedIndicator_closed_neg_two_one :
    generalizedIndicator (ZMod 13) (Thirteen.centerObj 10) (Thirteen.obj 1) (-2) 1 = 11 ∧
      generalizedIndicator (ZMod 13) (Thirteen.centerObj 10) (Thirteen.obj 11) 2 (-1) = 11 := by
  rw [generalizedIndicator_eq_genIndicator, generalizedIndicator_eq_genIndicator, Thirteen.genIndicator_centerObj_obj,
    Thirteen.genIndicator_centerObj_obj]
  decide

/-- In the same example the object of degree `6` has second indicator
`ν^𝟙_{2,1}(x) = (3^6)⁻¹ = 1`, and the object of degree `3` has
`ν^𝟙_{4,1}(x) = (3^3)⁻¹ = 1`. -/
theorem generalizedIndicator_closed_unit_six :
    generalizedIndicator (ZMod 13) (𝟙_ (Center (Pointed Thirteen.bicharacter)))
        (Thirteen.obj 6) 2 1 = 1 ∧
      generalizedIndicator (ZMod 13) (𝟙_ (Center (Pointed Thirteen.bicharacter)))
        (Thirteen.obj 3) 4 1 = 1 := by
  rw [generalizedIndicator_eq_genIndicator, generalizedIndicator_eq_genIndicator, Thirteen.genIndicator_tensorUnit_obj,
    Thirteen.genIndicator_tensorUnit_obj]
  decide

end Closed

end FrobeniusSchur
