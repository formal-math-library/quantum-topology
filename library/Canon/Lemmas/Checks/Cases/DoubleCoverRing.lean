/-
The affine curve y² = f(x): a smooth integral double cover of the line.
-/
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.RingHom.StandardSmooth

/-!
# The affine double cover of the line

Let `f` be a polynomial over a field.  The ring of functions on the curve `y² = f(x)` is free over
the polynomials in `x` with basis `1`, `y`.  It is smooth of relative dimension one when `f` is
separable and `2` is invertible, and a domain when `f` has a simple root.

## Main results

* `Checks.DoubleCover.isStandardSmooth_locally`: the curve is smooth.
* `Checks.DoubleCover.finite_aeval_coordX`: the curve is finite over the line.
* `Checks.DoubleCover.isDomain`: the curve is integral.
-/

universe u

open Polynomial

noncomputable section

namespace Checks.DoubleCover

/-- The localisation at the Jacobian of a presentation is smooth. -/
theorem isStandardSmooth_away_jacobian {R S : Type u} {ι σ : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Finite ι] [Finite σ] (P : Algebra.PreSubmersivePresentation R S ι σ)
    (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [IsLocalization.Away P.jacobian T] :
    RingHom.IsStandardSmoothOfRelativeDimension P.dimension (algebraMap R T) := by
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  let L := Algebra.PreSubmersivePresentation.localizationAway T P.jacobian
  let Q : Algebra.SubmersivePresentation R T (Unit ⊕ ι) (Unit ⊕ σ) :=
    { toPreSubmersivePresentation := L.comp P
      jacobian_isUnit := by
        have h := IsLocalization.Away.algebraMap_isUnit (S := T) P.jacobian
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
        exact h.mul h }
  refine Q.isStandardSmoothOfRelativeDimension ?_
  change (L.comp P).dimension = _
  rw [Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
  simp [Algebra.Presentation.dimension]

variable {k : Type u} [Field k]

/-- The equation `y² = f(x)`. -/
def equation (f : k[X]) : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 1 ^ 2 - aeval (MvPolynomial.X 0) f

/-- The ideal of the equation. -/
abbrev ideal (f : k[X]) : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span (Set.range fun _ : Unit => equation f)

/-- The coordinate ring of `y² = f(x)`. -/
abbrev coordRing (f : k[X]) : Type u := MvPolynomial (Fin 2) k ⧸ ideal f

/-- The coordinate `x`. -/
def coordX (f : k[X]) : coordRing f := Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The coordinate `y`. -/
def coordY (f : k[X]) : coordRing f := Ideal.Quotient.mk _ (MvPolynomial.X 1)

/-- A polynomial in the first variable, in the coordinate ring. -/
theorem mk_aeval (f p : k[X]) :
    Ideal.Quotient.mk (ideal f) (aeval (MvPolynomial.X 0) p) = aeval (coordX f) p :=
  (aeval_algHom_apply (Ideal.Quotient.mkₐ k (ideal f)) (MvPolynomial.X 0) p).symm

/-- The equation of the curve. -/
theorem coordY_sq (f : k[X]) : coordY f ^ 2 = aeval (coordX f) f := by
  have h : Ideal.Quotient.mk (ideal f) (equation f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨(), rfl⟩)
  rw [equation, map_sub, sub_eq_zero, map_pow, mk_aeval] at h
  exact h

section Lift

variable {S : Type*} [CommRing S] [Algebra k S]

/-- The homomorphism given by a solution of the equation. -/
def lift (f : k[X]) (a b : S) (h : b ^ 2 = aeval a f) : coordRing f →ₐ[k] S :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![a, b]) fun z hz => by
    refine (Ideal.span_le.2 ?_ : ideal f ≤ RingHom.ker (MvPolynomial.aeval (R := k) ![a, b])) hz
    rintro _ ⟨-, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, equation, map_sub, map_pow, MvPolynomial.aeval_X,
      ← aeval_algHom_apply, MvPolynomial.aeval_X]
    simp [h]

/-- The value of `x`. -/
theorem lift_coordX (f : k[X]) (a b : S) (h : b ^ 2 = aeval a f) : lift f a b h (coordX f) = a :=
  (MvPolynomial.aeval_X _ _).trans rfl

/-- The value of `y`. -/
theorem lift_coordY (f : k[X]) (a b : S) (h : b ^ 2 = aeval a f) : lift f a b h (coordY f) = b :=
  (MvPolynomial.aeval_X _ _).trans rfl

/-- Homomorphisms are determined by the values of `x` and `y`. -/
theorem algHom_ext {f : k[X]} {φ ψ : coordRing f →ₐ[k] S} (hx : φ (coordX f) = ψ (coordX f))
    (hy : φ (coordY f) = ψ (coordY f)) : φ = ψ := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
  fin_cases i
  · exact hx
  · exact hy

end Lift

/-- The affine double cover is smooth when `f` is separable. -/
theorem isStandardSmooth_locally {f : k[X]} (hf : f.Separable) (h2 : (2 : k) ≠ 0) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap k (coordRing f)) := by
  have key : ∀ i : Fin 2, ∀ r : coordRing f,
      r = Ideal.Quotient.mk (ideal f) (MvPolynomial.pderiv i (equation f)) →
      RingHom.IsStandardSmoothOfRelativeDimension 1
        ((algebraMap (coordRing f) (Localization.Away r)).comp (algebraMap k (coordRing f))) := by
    rintro i r hr
    let P : Algebra.PreSubmersivePresentation k (coordRing f) (Fin 2) Unit :=
      .naive (fun _ => i) (fun _ _ _ => rfl)
    have hJ : P.jacobian = r := by
      have hP : ∀ z : MvPolynomial (Fin 2) k, algebraMap P.Ring (coordRing f) z =
          Ideal.Quotient.mk (ideal f) z := fun z => by
        rw [Algebra.Generators.algebraMap_apply]
        exact congr($(MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ k (ideal f))) z).symm
      rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
        Algebra.PreSubmersivePresentation.jacobiMatrix_apply, hr]
      exact hP _
    have : IsLocalization.Away P.jacobian (Localization.Away r) := hJ ▸ inferInstance
    have h := isStandardSmooth_away_jacobian P (Localization.Away r)
    rw [← IsScalarTower.algebraMap_eq]
    convert h
    simp [Algebra.Presentation.dimension]
  obtain ⟨a, b, hab⟩ := hf
  refine ⟨{2 * coordY f, -aeval (coordX f) (derivative f)}, ?_, ?_⟩
  · rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
    refine ⟨aeval (coordX f) a * coordY f * algebraMap k _ 2⁻¹, -aeval (coordX f) b, ?_⟩
    have h := congrArg (aeval (coordX f)) hab
    have h2' : (2 : coordRing f) * algebraMap k _ 2⁻¹ = 1 := by
      rw [show (2 : coordRing f) = algebraMap k _ 2 from (map_ofNat _ 2).symm, ← map_mul,
        mul_inv_cancel₀ h2, map_one]
    rw [map_add, map_mul, map_mul, map_one, ← coordY_sq] at h
    linear_combination h + aeval (coordX f) a * coordY f ^ 2 * h2'
  · rintro r (rfl | rfl)
    · refine key 1 _ ?_
      rw [equation, map_sub, Derivation.map_aeval, MvPolynomial.pderiv_X_of_ne (by decide),
        smul_zero, sub_zero, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self]
      simp [coordY, map_ofNat]
    · refine key 0 _ ?_
      rw [equation, map_sub, Derivation.map_aeval, Derivation.leibniz_pow,
        MvPolynomial.pderiv_X_of_ne (by decide), MvPolynomial.pderiv_X_self]
      simp [mk_aeval]

/-- A polynomial in `x`, in the quadratic algebra. -/
theorem aeval_quadratic (f p : k[X]) : aeval (⟨X, 0⟩ : QuadraticAlgebra k[X] f 0) p = ⟨p, 0⟩ := by
  rw [show (⟨X, 0⟩ : QuadraticAlgebra k[X] f 0) = algebraMap k[X] _ X from rfl,
    aeval_algebraMap_apply, aeval_X_left_apply]
  rfl

/-- The functions as pairs of polynomials in `x`. -/
def toQuadratic (f : k[X]) : coordRing f →ₐ[k] QuadraticAlgebra k[X] f 0 :=
  lift f ⟨X, 0⟩ ⟨0, 1⟩ (by rw [aeval_quadratic]; ext1 <;> simp [pow_two])

/-- The image of `x`. -/
theorem toQuadratic_coordX (f : k[X]) : toQuadratic f (coordX f) = ⟨X, 0⟩ := lift_coordX ..

/-- The image of `y`. -/
theorem toQuadratic_coordY (f : k[X]) : toQuadratic f (coordY f) = ⟨0, 1⟩ := lift_coordY ..

/-- The coordinate `x` is not zero. -/
theorem coordX_ne_zero (f : k[X]) : coordX f ≠ 0 := fun h => by
  have h' := congrArg QuadraticAlgebra.re (congrArg (toQuadratic f) h)
  rw [toQuadratic_coordX, map_zero] at h'
  exact X_ne_zero h'

/-- The coordinate ring is free over the polynomials in `x`, with basis `1`, `y`. -/
def equivQuadratic (f : k[X]) : coordRing f ≃ₐ[k] QuadraticAlgebra k[X] f 0 :=
  let ψ : QuadraticAlgebra k[X] f 0 →ₐ[k] coordRing f :=
    { toFun := fun z => aeval (coordX f) z.re + aeval (coordX f) z.im * coordY f
      map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_zero' := by simp
      map_add' := fun z w => by simp [add_mul]; ring
      map_mul' := fun z w => by
        have hc := coordY_sq f
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero, map_add,
          map_mul, ← hc]
        ring
      commutes' := fun c => by
        have : algebraMap k (QuadraticAlgebra k[X] f 0) c = ⟨C c, 0⟩ := rfl
        simp [this] }
  AlgEquiv.ofAlgHom (toQuadratic f) ψ
    (AlgHom.ext fun z => by
      change toQuadratic f (aeval (coordX f) z.re + aeval (coordX f) z.im * coordY f) = z
      rw [map_add, map_mul, ← aeval_algHom_apply, ← aeval_algHom_apply, toQuadratic_coordX,
        toQuadratic_coordY, aeval_quadratic, aeval_quadratic]
      ext1 <;> simp)
    (algHom_ext (by
        change ψ (toQuadratic f (coordX f)) = coordX f
        rw [toQuadratic_coordX]
        change aeval (coordX f) X + aeval (coordX f) 0 * coordY f = _
        simp)
      (by
        change ψ (toQuadratic f (coordY f)) = coordY f
        rw [toQuadratic_coordY]
        change aeval (coordX f) 0 + aeval (coordX f) 1 * coordY f = _
        simp))

/-- The double cover is finite over the line. -/
theorem finite_aeval_coordX (f : k[X]) : (aeval (R := k) (coordX f)).toRingHom.Finite := by
  have h : (aeval (R := k) (coordX f)).toRingHom =
      (equivQuadratic f).symm.toRingEquiv.toRingHom.comp
        (algebraMap k[X] (QuadraticAlgebra k[X] f 0)) := by
    refine RingHom.ext fun p => ?_
    change _ = aeval (coordX f) p + aeval (coordX f) 0 * coordY f
    simp
  rw [h]
  exact .comp (.of_surjective _ (equivQuadratic f).symm.surjective)
    (RingHom.finite_algebraMap.2 inferInstance)

/-- The affine double cover is integral when `f` has a simple root. -/
theorem isDomain {f : k[X]} {c : k} (h0 : f.eval c = 0) (h1 : (derivative f).eval c ≠ 0) :
    IsDomain (coordRing f) := by
  have hf : f ≠ 0 := by rintro rfl; simp at h1
  have hm : f.rootMultiplicity c = 1 :=
    le_antisymm (not_lt.1 fun h => h1 ((one_lt_rootMultiplicity_iff_isRoot hf).1 h).2)
      ((rootMultiplicity_pos hf).2 h0)
  have hN : ∀ z : QuadraticAlgebra k[X] f 0, z.norm = 0 → z = 0 := by
    intro z hz
    rw [QuadraticAlgebra.norm_def] at hz
    have hz' : z.re * z.re = f * (z.im * z.im) := by linear_combination hz
    by_cases him : z.im = 0
    · rw [him, mul_zero, mul_zero, mul_self_eq_zero] at hz'
      exact QuadraticAlgebra.ext hz' him
    · have h2 := mul_ne_zero him him
      have h3 : z.re * z.re ≠ 0 := hz' ▸ mul_ne_zero hf h2
      have h := congrArg (rootMultiplicity c) hz'
      rw [rootMultiplicity_mul h3, rootMultiplicity_mul (mul_ne_zero hf h2),
        rootMultiplicity_mul h2, hm] at h
      omega
  have : NoZeroDivisors (QuadraticAlgebra k[X] f 0) := ⟨fun {z w} h => by
    have h' := congrArg QuadraticAlgebra.norm h
    rw [map_mul, QuadraticAlgebra.norm_zero] at h'
    exact (mul_eq_zero.1 h').imp (hN z) (hN w)⟩
  have : IsDomain (QuadraticAlgebra k[X] f 0) := NoZeroDivisors.to_isDomain _
  exact (equivQuadratic f).toMulEquiv.isDomain _

end Checks.DoubleCover
