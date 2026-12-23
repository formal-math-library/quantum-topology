/-
The comparison of the two constructions of the Habiro ring.
-/
import Canon.HabiroRing.Taylor
import Canon.Lemmas.HabiroRing.AdicValue
import Canon.Lemmas.HabiroRing.Basic
import Canon.Other.Proofs.QuantumInvariant.HabiroRing.Evaluation
import Canon.Other.Proofs.QuantumInvariant.PAdicEvaluation

/-!
# The two Habiro rings

`HabiroRingB` and `Canon.HabiroRing ℤ` are both the subring of the compatible families in the
product of the rings `ℤ[q]/((q)_n)`, so they are identified by the identity on families.

* `HabiroRingB.toOther`: the isomorphism.
* `HabiroRingB.eval_toOther`: it respects the evaluations at roots of unity.
* `HabiroRingB.taylorOne_toOther`: it respects the expansions at `q = 1`.
* `CyclotomicAdic.hasPAdicValueAt_iff`: convergence along the powers of `ζ - 1` is `p`-adic
  convergence, for `ζ` of order a positive power of `p`.
-/

open Polynomial

namespace HabiroRingB

/-- The polynomials `(q)_n` of the two constructions are the same product. -/
theorem qPochhammer_eq_other (n : ℕ) :
    qPochhammer n = Canon.qPochhammer (X : ℤ[X]) n :=
  rfl

/-- The identity on compatible families, as an isomorphism of the two Habiro rings. -/
noncomputable def toOther : HabiroRingB ≃+* Canon.HabiroRing ℤ where
  toFun f := ⟨f.1, fun m n h => f.2 m n h⟩
  invFun f := ⟨f.1, fun _ _ h => f.2 h⟩
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The isomorphism does not change the residues modulo `(q)_n`. -/
theorem proj_toOther (n : ℕ) (f : HabiroRingB) :
    Canon.HabiroRing.proj n (toOther f) = proj n f :=
  rfl

/-- The isomorphism carries the class of a polynomial to the class of the same polynomial. -/
theorem toOther_ofPolynomial (p : ℤ[X]) :
    toOther (ofPolynomial p) = Canon.HabiroRing.ofPolynomial p :=
  rfl

/-- The isomorphism respects evaluation at elements of finite order. -/
theorem eval_toOther {A : Type*} [CommRing A] (ζ : A) (hζ : IsOfFinOrder ζ) (f : HabiroRingB) :
    Canon.HabiroRing.eval ζ hζ (toOther f) = eval ζ hζ f :=
  rfl

/-- Evaluation of the inverse image, in the form used to carry results over. -/
theorem eval_toOther_symm {A : Type*} [CommRing A] (ζ : A) (hζ : IsOfFinOrder ζ)
    (f : Canon.HabiroRing ℤ) :
    eval ζ hζ (toOther.symm f) = Canon.HabiroRing.eval ζ hζ f :=
  rfl

/-- The isomorphism respects the expansions in powers of `q - 1`. -/
theorem taylorOne_toOther (f : HabiroRingB) :
    Canon.HabiroRing.taylorOne (toOther f) = taylor (1 : ℤ) IsOfFinOrder.one f := by
  ext k
  obtain ⟨p, hp⟩ := exists_proj_eq_mk f (k + 1)
  rw [coeff_taylor_eq IsOfFinOrder.one (by simp) hp]
  simp only [Canon.HabiroRing.taylorOne, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]
  rw [Canon.HabiroRing.taylorCoeff_proj (toOther f) k.lt_succ_self (p := p) hp]
  simp

end HabiroRingB

namespace CyclotomicAdic

/-- For a primitive `p ^ e`-th root of unity `ζ`, `e ≠ 0`, a series has the value `t` along the
powers of `ζ - 1` exactly when it converges `p`-adically to `t`. -/
theorem hasPAdicValueAt_iff {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ e)) (x : PowerSeries ℤ) (t : ℂ) :
    (∀ n : ℕ, ∃ c ∈ Algebra.adjoin ℤ {ζ},
        t - ∑ k ∈ Finset.range n, ((PowerSeries.coeff k x : ℤ) : ℂ) * (ζ - 1) ^ k =
          (ζ - 1) ^ n * c) ↔
      Canon.HasPAdicValueAt x p ζ t :=
  forall_sub_one_pow_iff_forall_natCast_pow hp he hζ _ t

end CyclotomicAdic
