/-
Polynomials and coordinates as formal functions.
-/
import Canon.FieldTheory.BVBFV.BVPushforward
import Canon.Lemmas.Links3.Algebra.FormalGaussian
import Canon.Lemmas.FurtherNotions.BVBFV.WickParts

/-!
# Polynomials and coordinates as formal functions

* `taylor deg p`: the Taylor coefficients of a polynomial in even coordinates.
* `coordinate deg W r`: a coordinate of any degree, beside parameters.
-/

noncomputable section

namespace BVBFV.BVPushforwardSanity

/-- No parameters. -/
@[reducible] def noParameters : GradedSpace.{0} := lineSpace (Empty.elim : Empty → ℤ)

/-- The coordinate of a point on the lines, and its value. -/
def line {m : ℕ} {deg : Fin m → ℤ} : (noParameters.prod (lineSpace deg)).Point → Fin m × ℝ
  | ⟨Sum.inr r, t⟩ => (r, t)
  | ⟨Sum.inl i, _⟩ => (show Empty from i).elim

section Polynomials

open Published3.Links

variable {F : Type*} [Field F] [Algebra ℂ F] {m : ℕ}

/-- The Taylor coefficients of a polynomial in even coordinates: the derivatives at the origin. -/
def taylor (deg : Fin m → ℤ) (p : MvPolynomial (Fin m) F)
    (l : List (noParameters.prod (lineSpace deg)).Point) : F :=
  (l.map fun x => algebraMap ℝ F (line x).2).prod *
    MvPolynomial.constantCoeff (l.foldr (fun x f => MvPolynomial.pderiv (line x).1 f) p)

/-- The iterated contractions of a polynomial. -/
theorem iterate_wickContraction_taylor {S : Type*} [CommRing S] [Algebra S F] (deg : Fin m → ℤ)
    (q : Matrix (Fin m) (Fin m) S) (p : MvPolynomial (Fin m) F) (k : ℕ)
    (l : List (noParameters.prod (lineSpace deg)).Point) :
    (wickContraction deg q noParameters)^[k] (taylor deg p) l =
      (l.map fun x => algebraMap ℝ F (line x).2).prod * MvPolynomial.constantCoeff
        ((FormalGaussian.contraction (q⁻¹.map (algebraMap S F)) ^ k)
          (l.foldr (fun x f => MvPolynomial.pderiv (line x).1 f) p)) := by
  induction k generalizing l with
  | zero => simp [taylor]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [wickContraction, ih, List.map_cons, List.prod_cons, List.foldr_cons]
    rw [pow_succ, Module.End.mul_apply, FormalGaussian.contraction_apply, map_sum, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.C_mul', map_smul, MvPolynomial.constantCoeff_smul, Algebra.smul_def]
    simp [line]
    ring

omit [Algebra ℂ F] in
/-- The contraction of a multiple of a matrix. -/
theorem contraction_smul_pow (c : F) (P : Matrix (Fin m) (Fin m) F) (k : ℕ) :
    FormalGaussian.contraction (c • P) ^ k = c ^ k • FormalGaussian.contraction P ^ k := by
  rw [← smul_pow]
  congr 1
  simp only [FormalGaussian.contraction, Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul]

end Polynomials

end BVBFV.BVPushforwardSanity

namespace Supplements.BVPushforwardSanity

open BVBFV
open FurtherNotions.WickParts (source)

/-- The coordinate `t r` on the lines. -/
def coordinate {m : ℕ} (deg : Fin m → ℤ) (W : GradedSpace.{0}) (r : Fin m) :
    List (W.prod (lineSpace deg)).Point → ℂ
  | [⟨Sum.inr s, x⟩] => if r = (show Fin m from s) then ((show ℝ from x : ℝ) : ℂ) else 0
  | _ => 0

/-- A coordinate is a combination of the derivatives of the quadratic form. -/
theorem coordinate_eq_sum {m : ℕ} (deg : Fin m → ℤ) (q : GL (Fin m) ℝ) (W : GradedSpace.{0})
    (r : Fin m) : coordinate deg W r = ∑ t, ((q : Matrix (Fin m) (Fin m) ℝ)⁻¹ r t : ℂ) •
      source (deg := deg) (q : Matrix (Fin m) (Fin m) ℝ) 1 W t := by
  funext l
  rw [Finset.sum_apply]
  match l with
  | [] | ⟨Sum.inr _, _⟩ :: _ :: _ | [⟨Sum.inl _, _⟩] | ⟨Sum.inl _, _⟩ :: _ :: _ =>
    exact (Finset.sum_eq_zero fun t _ => mul_zero ((q : Matrix (Fin m) (Fin m) ℝ)⁻¹ r t : ℂ)).symm
  | [⟨Sum.inr s, x⟩] =>
    have h (s : Fin m) (x : ℝ) : (if r = s then (x : ℂ) else 0) =
        ∑ t, ((q : Matrix (Fin m) (Fin m) ℝ)⁻¹ r t : ℂ) * (1 * (1 * x * q t s : ℝ)) := by
      have h := congrFun (congrFun (Matrix.nonsing_inv_mul (q : Matrix (Fin m) (Fin m) ℝ)
        ((Matrix.isUnit_iff_isUnit_det _).1 q.isUnit)) r) s
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      trans ((∑ t, (q : Matrix (Fin m) (Fin m) ℝ)⁻¹ r t * q t s : ℝ) : ℂ) * x
      · rw [h]
        split_ifs <;> simp
      · rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        push_cast
        ring
    exact h s x

end Supplements.BVPushforwardSanity
