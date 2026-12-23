/-
Von Neumann regular algebras of finite dimension in characteristic zero stay regular under
extension of scalars.
-/
import Canon.Lemmas.TensorCat.EndRing
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Regular algebras and extension of scalars

A ring is (von Neumann) regular when every element `a` has a quasi-inverse `b`, with
`a * b * a = a`.  Let `A` be a regular algebra of finite dimension over a field `k` of
characteristic zero.

* The trace form `(a, b) ↦ tr (x ↦ a * b * x)` of `A` is non-degenerate
  (`Algebra.eq_zero_of_trace_mulLeft_mul_eq_zero`): if `a` is in its kernel and `a * b * a = a`,
  then `a * b` is an idempotent and the trace of the left multiplication by it is its rank, which
  is zero only if `a * b = 0`.  Hence every linear form on `A` is `a ↦ tr (x ↦ a * d * x)` for
  some `d` (`Algebra.exists_trace_mulLeft_mul_eq`).
* For every field `L` over `k` the trace form of the `L`-algebra `L ⊗[k] A` is the extension
  of that of `A`, so it is non-degenerate as well
  (`Algebra.TensorProduct.eq_zero_of_trace_mulLeft_mul_eq_zero`).
* The Jacobson radical of `L ⊗[k] A` is nilpotent and therefore lies in the kernel of the trace
  form: it is zero, `L ⊗[k] A` is a semisimple ring
  (`Algebra.TensorProduct.isSemisimpleRing_of_charZero`), and so it is regular
  (`Algebra.TensorProduct.exists_mul_mul_eq_of_charZero`).

The characteristic matters: for `k = 𝔽_p(t)` the field `A = k(t^(1/p))` is regular, and
`A ⊗[k] A` has the nilpotent element `t^(1/p) ⊗ 1 - 1 ⊗ t^(1/p)`, which has no quasi-inverse.
-/

open scoped TensorProduct

namespace Algebra

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] [Module.Finite k A]

/-- The trace form `(a, b) ↦ tr (x ↦ a * b * x)` of a regular algebra of finite dimension over
a field of characteristic zero is non-degenerate: an element `a` with `tr (x ↦ a * b * x) = 0`
for all `b` is zero. -/
theorem eq_zero_of_trace_mulLeft_mul_eq_zero [CharZero k] (hA : ∀ a : A, ∃ b : A, a * b * a = a)
    {a : A} (h : ∀ b : A, LinearMap.trace k A (LinearMap.mulLeft k (a * b)) = 0) : a = 0 := by
  obtain ⟨b, hb⟩ := hA a
  have he : IsIdempotentElem (LinearMap.mulLeft k (a * b)) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← LinearMap.mulLeft_mul, ← mul_assoc, hb]
  have h0 : a * b = 0 := (LinearMap.mulLeft_eq_zero_iff k A (a * b)).1
    (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero he (h b))
  rw [← hb, h0, zero_mul]

/-- In a regular algebra of finite dimension over a field of characteristic zero every linear
form is `a ↦ tr (x ↦ a * d * x)` for some element `d`. -/
theorem exists_trace_mulLeft_mul_eq [CharZero k] (hA : ∀ a : A, ∃ b : A, a * b * a = a)
    (φ : Module.Dual k A) :
    ∃ d : A, ∀ a : A, LinearMap.trace k A (LinearMap.mulLeft k (a * d)) = φ a := by
  let T : A →ₗ[k] Module.Dual k A := ((LinearMap.mul k A).compr₂
    ((LinearMap.trace k A).comp (Algebra.lmul k A).toLinearMap)).flip
  have hT : ∀ d a : A, T d a = LinearMap.trace k A (LinearMap.mulLeft k (a * d)) := fun d a => rfl
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    refine eq_zero_of_trace_mulLeft_mul_eq_zero (k := k) hA fun a => ?_
    have := LinearMap.congr_fun hd a
    rw [hT] at this
    rw [LinearMap.mulLeft_mul, ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm,
      Module.End.mul_eq_comp, ← LinearMap.mulLeft_mul]
    exact this
  obtain ⟨d, hd⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := k) (V := A)).symm).1 hinj φ
  exact ⟨d, fun a => by rw [← hT, hd]⟩

namespace TensorProduct

variable (L : Type*) [Field L] [Algebra k L]

/-- The trace of the left multiplication by `1 ⊗ a` on `L ⊗[k] A`, over `L`, is the image of the
trace of the left multiplication by `a` on `A`. -/
theorem trace_mulLeft_one_tmul (a : A) :
    LinearMap.trace L (L ⊗[k] A) (LinearMap.mulLeft L ((1 : L) ⊗ₜ[k] a)) =
      algebraMap k L (LinearMap.trace k A (LinearMap.mulLeft k a)) := by
  have h : LinearMap.mulLeft L ((1 : L) ⊗ₜ[k] a) = (LinearMap.mulLeft k a).baseChange L := by
    ext x
    simp
  rw [h, LinearMap.trace_baseChange]

/-- The trace form of `L ⊗[k] A` over `L` is non-degenerate when `A` is a regular algebra of
finite dimension over a field `k` of characteristic zero. -/
theorem eq_zero_of_trace_mulLeft_mul_eq_zero [CharZero k]
    (hA : ∀ a : A, ∃ b : A, a * b * a = a) {z : L ⊗[k] A}
    (h : ∀ w : L ⊗[k] A, LinearMap.trace L (L ⊗[k] A) (LinearMap.mulLeft L (z * w)) = 0) :
    z = 0 := by
  classical
  let b := Module.finBasis k A
  let B := Algebra.TensorProduct.basis L b
  rw [← B.sum_repr z]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨d, hd⟩ := exists_trace_mulLeft_mul_eq hA (b.coord j)
  let τ : L ⊗[k] A →ₗ[L] L :=
    (LinearMap.trace L (L ⊗[k] A)).comp (Algebra.lmul L (L ⊗[k] A)).toLinearMap
  have key : ∀ i, τ (B.repr z i • B i * (1 : L) ⊗ₜ[k] d) =
      B.repr z i * algebraMap k L (b.coord j (b i)) := fun i => by
    rw [Algebra.TensorProduct.basis_apply, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, map_smul, smul_eq_mul, ← hd]
    exact congrArg _ (trace_mulLeft_one_tmul L (b i * d))
  have hj : τ (z * (1 : L) ⊗ₜ[k] d) = 0 := h _
  rw [← B.sum_repr z, Finset.sum_mul, map_sum, Finset.sum_congr rfl fun i _ => key i,
    Finset.sum_eq_single j] at hj
  · rw [b.coord_apply, b.repr_self, Finsupp.single_eq_same, map_one, mul_one] at hj
    rw [hj, zero_smul]
  · intro i _ hij
    rw [b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hij.symm, map_zero, mul_zero]
  · intro hj'
    exact absurd (Finset.mem_univ j) hj'

/-- The extension of scalars of a regular algebra of finite dimension over a field of
characteristic zero is a semisimple ring. -/
theorem isSemisimpleRing_of_charZero [CharZero k] (hA : ∀ a : A, ∃ b : A, a * b * a = a) :
    IsSemisimpleRing (L ⊗[k] A) := by
  have : IsArtinianRing (L ⊗[k] A) := IsArtinianRing.of_finite L (L ⊗[k] A)
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro z hz
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := L ⊗[k] A)
  rw [Ideal.mem_bot]
  refine eq_zero_of_trace_mulLeft_mul_eq_zero L hA fun w => ?_
  have hzw : (z * w) ^ n = 0 := by
    have := Ideal.pow_mem_pow (Ideal.mul_mem_right w _ hz) n
    rwa [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at this
  have hnil : IsNilpotent (LinearMap.mulLeft L (z * w)) :=
    ⟨n, by rw [LinearMap.pow_mulLeft, hzw, LinearMap.mulLeft_zero_eq_zero]⟩
  exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero

/-- **Regularity and extension of scalars.**  Let `A` be an algebra of finite dimension over a
field `k` of characteristic zero in which every element has a quasi-inverse.  Then for every
field `L` over `k` every element of `L ⊗[k] A` has a quasi-inverse. -/
theorem exists_mul_mul_eq_of_charZero [CharZero k] (hA : ∀ a : A, ∃ b : A, a * b * a = a)
    (x : L ⊗[k] A) : ∃ y : L ⊗[k] A, x * y * x = x :=
  have : IsSemisimpleRing (L ⊗[k] A) := isSemisimpleRing_of_charZero L hA
  TensorCat.exists_mul_mul_eq_of_isSemisimpleRing x

end TensorProduct

end Algebra
