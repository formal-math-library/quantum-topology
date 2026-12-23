import Canon.Bordism.TwoDim.FrobeniusStructure
import Canon.Bordism.TwoDim.CircleAlgebra.Sanity

namespace BordismB.TQFT.frobeniusStructure.Tests

universe u

open scoped TensorProduct

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal BordismB.TQFT
  BordismB.Colouring

/-! ### The three maps and the structure maps of the circle algebra -/

/-- The triple consists of the product, the unit and the counit that the library attaches to
the value of the theory on the circle. -/
theorem eq_circleMul_circleUnit_circleCounit {k : Type u} [CommRing k]
    (Z : TQFT 1 (ModuleCat.{u} k)) :
    Z.frobeniusStructure = (Z.circleMul, Z.circleUnit, Z.circleCounit) :=
  rfl

/-! ### The laws of a commutative Frobenius algebra -/

/-- The image of `1` under the unit is a left identity element for the multiplication. -/
theorem mul_unit_one_tmul {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (a : Z.obj circle) :
    Z.frobeniusStructure.1 (Z.frobeniusStructure.2.1 1 ⊗ₜ a) = a :=
  (CircleAlgebraSanity.circleMul_circleUnit_tmul Z 1 a).trans (one_smul k a)

/-- The image of `1` under the unit is a right identity element for the multiplication. -/
theorem mul_tmul_unit_one {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (a : Z.obj circle) :
    Z.frobeniusStructure.1 (a ⊗ₜ Z.frobeniusStructure.2.1 1) = a :=
  (CircleAlgebraSanity.circleMul_tmul_circleUnit Z a 1).trans (one_smul k a)

/-- The multiplication is associative. -/
theorem mul_assoc {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (a b c : Z.obj circle) :
    Z.frobeniusStructure.1 (Z.frobeniusStructure.1 (a ⊗ₜ b) ⊗ₜ c) =
      Z.frobeniusStructure.1 (a ⊗ₜ Z.frobeniusStructure.1 (b ⊗ₜ c)) :=
  CircleAlgebraSanity.circleMul_assoc Z a b c

/-- The multiplication is commutative. -/
theorem mul_comm {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (a b : Z.obj circle) :
    Z.frobeniusStructure.1 (a ⊗ₜ b) = Z.frobeniusStructure.1 (b ⊗ₜ a) :=
  CircleAlgebraSanity.circleMul_comm Z a b

/-- The trace is non-degenerate: a state `a` with `τ (m (a ⊗ b)) = 0` for every state `b` is
zero. -/
theorem eq_zero_of_trace_mul_eq_zero {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (a : Z.obj circle)
    (h : ∀ b : Z.obj circle, Z.frobeniusStructure.2.2 (Z.frobeniusStructure.1 (a ⊗ₜ b)) = 0) :
    a = 0 :=
  CircleAlgebraSanity.eq_zero_of_circleCounit_circleMul_eq_zero Z a h

/-- The pairing `(a, b) ↦ τ (m (a ⊗ b))` is invariant: `τ ((a b) c) = τ (a (b c))`. -/
theorem trace_mul_mul {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (a b c : Z.obj circle) :
    Z.frobeniusStructure.2.2 (Z.frobeniusStructure.1 (Z.frobeniusStructure.1 (a ⊗ₜ b) ⊗ₜ c)) =
      Z.frobeniusStructure.2.2
        (Z.frobeniusStructure.1 (a ⊗ₜ Z.frobeniusStructure.1 (b ⊗ₜ c))) :=
  congrArg _ (mul_assoc Z a b c)

/-! ### Morphisms of theories -/

/-- The component at the circle of a morphism of theories carries the multiplication, the unit
and the trace of the first theory to those of the second. -/
theorem app_circle_comp {k : Type u} [CommRing k] {Z Z' : TQFT 1 (ModuleCat.{u} k)}
    (f : Z ⟶ Z') :
    (f.hom.hom.app circle).hom ∘ₗ Z.frobeniusStructure.1 =
        Z'.frobeniusStructure.1 ∘ₗ
          TensorProduct.map (f.hom.hom.app circle).hom (f.hom.hom.app circle).hom ∧
      (f.hom.hom.app circle).hom ∘ₗ Z.frobeniusStructure.2.1 = Z'.frobeniusStructure.2.1 ∧
      Z'.frobeniusStructure.2.2 ∘ₗ (f.hom.hom.app circle).hom = Z.frobeniusStructure.2.2 :=
  ⟨CircleAlgebraSanity.app_circle_comp_circleMul f,
    CircleAlgebraSanity.app_circle_comp_circleUnit f,
    CircleAlgebraSanity.circleCounit_comp_app_circle f⟩

/-! ### The theory of colourings -/

/-- In the theory that counts colourings with colours in `κ`, a state of the circle is a
function on the colourings of the circle, and the multiplication is the pointwise product of
functions. -/
theorem mul_colouringTQFT_apply (k : Type u) [CommRing k] (κ : Type) [Finite κ]
    (f g : LocallyConstant circle.carrier κ → k) (ψ : LocallyConstant circle.carrier κ) :
    (colouringTQFT k κ 1).frobeniusStructure.1 (f ⊗ₜ g) ψ = f ψ * g ψ :=
  CircleAlgebraSanity.circleMul_colouringTQFT_apply k κ f g ψ

/-- In the theory of colourings the unit sends a scalar `r` to the constant function `r`. -/
theorem unit_colouringTQFT_apply (k : Type u) [CommRing k] (κ : Type) [Finite κ] (r : k)
    (ψ : LocallyConstant circle.carrier κ) :
    (colouringTQFT k κ 1).frobeniusStructure.2.1 r ψ = r :=
  CircleAlgebraSanity.circleUnit_colouringTQFT_apply k κ r ψ

/-- In the theory of colourings the trace of a function is the sum of its values at the constant
colourings of the circle. -/
theorem trace_colouringTQFT_apply (k : Type u) [CommRing k] (κ : Type) [Fintype κ]
    (f : LocallyConstant circle.carrier κ → k) :
    (colouringTQFT k κ 1).frobeniusStructure.2.2 f =
      ∑ a : κ, f (LocallyConstant.const circle.carrier a) :=
  CircleAlgebraSanity.circleCounit_colouringTQFT_apply k κ f

/-- Rational coefficients and two colours: the multiplication is the pointwise product. -/
theorem mul_colouringTQFT_rat (f g : LocallyConstant circle.carrier Bool → ℚ)
    (ψ : LocallyConstant circle.carrier Bool) :
    (colouringTQFT ℚ Bool 1).frobeniusStructure.1 (f ⊗ₜ g) ψ = f ψ * g ψ :=
  mul_colouringTQFT_apply ℚ Bool f g ψ

/-- Rational coefficients and two colours: the unit sends `r` to the constant function `r`. -/
theorem unit_colouringTQFT_rat (r : ℚ) (ψ : LocallyConstant circle.carrier Bool) :
    (colouringTQFT ℚ Bool 1).frobeniusStructure.2.1 r ψ = r :=
  unit_colouringTQFT_apply ℚ Bool r ψ

/-- Rational coefficients and two colours: the trace of a function is the sum of its values at
the two constant colourings of the circle. -/
theorem trace_colouringTQFT_rat (f : LocallyConstant circle.carrier Bool → ℚ) :
    (colouringTQFT ℚ Bool 1).frobeniusStructure.2.2 f =
      f (LocallyConstant.const circle.carrier true) +
        f (LocallyConstant.const circle.carrier false) :=
  (trace_colouringTQFT_apply ℚ Bool f).trans (Fintype.sum_bool _)

/-- The source's case of complex coefficients: in the complex theory of colourings the trace of
the image of `1` under the unit is the number of colours, the value of the theory on the
sphere. -/
theorem trace_unit_one_colouringTQFT_complex (κ : Type) [Fintype κ] :
    (colouringTQFT ℂ κ 1).frobeniusStructure.2.2
        ((colouringTQFT ℂ κ 1).frobeniusStructure.2.1 1) = (Fintype.card κ : ℂ) :=
  CircleAlgebraSanity.circleCounit_circleUnit_colouringTQFT ℂ κ

/-! ### The state sum theory of a commutative Frobenius algebra -/

/-- In the state sum theory of a commutative Frobenius algebra `A`, whose state space of the
circle is identified with `A`, the multiplication is the product of `A`. -/
theorem mul_stateSumTQFT (G : GenusData) (k : Type) [CommRing k] (A : Type) [CommRing A]
    [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] (x y : (stateSumTQFT G k A).obj circle) :
    stateSumCircleEquiv k A ((stateSumTQFT G k A).frobeniusStructure.1 (x ⊗ₜ y)) =
      stateSumCircleEquiv k A x * stateSumCircleEquiv k A y :=
  CircleAlgebraSanity.circleMul_stateSumTQFT G k A x y

/-- In the state sum theory of a commutative Frobenius algebra `A` the unit is the map `k → A`
that makes `A` an algebra. -/
theorem unit_stateSumTQFT (G : GenusData) (k : Type) [CommRing k] (A : Type) [CommRing A]
    [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] (r : k) :
    stateSumCircleEquiv k A ((stateSumTQFT G k A).frobeniusStructure.2.1 r) = algebraMap k A r :=
  CircleAlgebraSanity.circleUnit_stateSumTQFT G k A r

/-- In the state sum theory of a commutative Frobenius algebra `A` the trace is the counit
of `A`. -/
theorem trace_stateSumTQFT (G : GenusData) (k : Type) [CommRing k] (A : Type) [CommRing A]
    [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] (x : (stateSumTQFT G k A).obj circle) :
    (stateSumTQFT G k A).frobeniusStructure.2.2 x = Coalgebra.counit (stateSumCircleEquiv k A x) :=
  CircleAlgebraSanity.circleCounit_stateSumTQFT G k A x

/-- There is a rational theory whose state space of the circle is the algebra `ℚ[X]/(X²)` of
dual numbers, with `X` written `ε`, whose multiplication is the product of dual numbers, whose
unit sends `1` to `1` and whose trace reads off the coefficient of `X`: the trace of `1` is `0`
and the trace of `X` is `1`. -/
theorem exists_tqft_dualNumber :
    ∃ (Z : TQFT 1 (ModuleCat.{0} ℚ)) (φ : Z.obj circle ≃ₗ[ℚ] DualNumber ℚ),
      (∀ x y, φ (Z.frobeniusStructure.1 (x ⊗ₜ y)) = φ x * φ y) ∧
      φ (Z.frobeniusStructure.2.1 1) = 1 ∧
      (∀ x, Z.frobeniusStructure.2.2 x = (φ x).snd) ∧
      Z.frobeniusStructure.2.2 (φ.symm 1) = 0 ∧
      Z.frobeniusStructure.2.2 (φ.symm DualNumber.eps) = 1 := by
  obtain ⟨Z, φ, h1, h2, h3, -⟩ := CircleAlgebraSanity.exists_tqft_dualNumber ℚ
  refine ⟨Z, φ, h1, h2, h3, ?_, ?_⟩
  · exact (h3 _).trans (by rw [LinearEquiv.apply_symm_apply]; rfl)
  · exact (h3 _).trans (by rw [LinearEquiv.apply_symm_apply]; rfl)

/-! ### Triples that are not the structure of a theory -/

/-- The unit is not the zero map: in the rational theory of colourings with two colours the
image of `1` under the unit is not zero. -/
theorem unit_one_colouringTQFT_rat_ne_zero :
    (colouringTQFT ℚ Bool 1).frobeniusStructure.2.1 1 ≠ 0 := fun h =>
  one_ne_zero ((unit_colouringTQFT_rat 1 (LocallyConstant.const _ true)).symm.trans
    (congrFun h (LocallyConstant.const _ true)))

/-- The multiplication is not the zero map: in the rational theory of colourings with two
colours the square of the constant function `1` takes the value `1`. -/
theorem mul_colouringTQFT_rat_one (ψ : LocallyConstant circle.carrier Bool) :
    (colouringTQFT ℚ Bool 1).frobeniusStructure.1 ((fun _ => 1) ⊗ₜ (fun _ => 1)) ψ = 1 :=
  (mul_colouringTQFT_rat _ _ ψ).trans (mul_one 1)

/-- The trace is not the evaluation at one colouring: in the rational theory of colourings with
two colours the trace of the constant function `1` is `2`, not `1`. -/
theorem trace_colouringTQFT_rat_one :
    (colouringTQFT ℚ Bool 1).frobeniusStructure.2.2 (fun _ => 1) = 2 :=
  (trace_colouringTQFT_rat _).trans (by norm_num)

end BordismB.TQFT.frobeniusStructure.Tests
