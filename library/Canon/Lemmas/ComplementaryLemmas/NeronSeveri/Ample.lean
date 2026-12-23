import Canon.AlgebraicGeometry.AbelianVariety.Polarization
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Basic

/-!
# Multiples of ample classes and of polarizations

The class in `NS(A)` of a tensor power is the multiple of the class, so positive multiples of ample
classes are ample and positive rational multiples of polarizations are polarizations.

## Main results

* `ComplementaryLemmas.NeronSeveriAmple.nsmul_mem`: positive multiples of ample classes are ample.
* `ComplementaryLemmas.NeronSeveriAmple.isPolarization_smul`: positive multiples of polarizations.
-/

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped TensorProduct

namespace ComplementaryLemmas.NeronSeveriAmple

variable {K : Type u} [Field K] {A : IsogenyCategory K ℚ} (N : NeronSeveri A)

/-- The class of a tensor power is the multiple of the class. -/
theorem exists_classOf_tensorPower {L : A.toOver.left.Modules} (hL : L.IsInvertible) :
    ∀ n, ∃ h : (tensorPower L n).IsInvertible,
      N.classOf (.mk _ h) = n • N.classOf (.mk L hL)
  | 0 => by
    have h := StatementNotions.isInvertible_tensorPower hL 0
    have h' := h.tensorObj h
    obtain ⟨e⟩ := Scheme.LineClass.mk_eq_mk_iff.1
      (mul_one (1 : A.toOver.left.LineClass) : Scheme.LineClass.mk _ h' = .mk _ h)
    have he : Scheme.Pic.mk _ h' = .mk _ h := Quotient.sound ⟨ObjectProperty.isoMk _ e⟩
    refine ⟨h, ?_⟩
    rw [zero_smul]
    exact left_eq_add.1 ((congrArg N.classOf he).symm.trans (N.classOf_tensorObj _ _ h h h'))
  | n + 1 => by
    obtain ⟨h, e⟩ := exists_classOf_tensorPower hL n
    exact ⟨h.tensorObj hL, by rw [succ_nsmul, ← e]; exact N.classOf_tensorObj _ _ h hL _⟩

/-- Positive multiples of ample classes are ample. -/
theorem nsmul_mem {x : N.carrier} (hx : x ∈ N.ample) {n : ℕ} (hn : 0 < n) : n • x ∈ N.ample := by
  obtain ⟨L, hL, h, rfl⟩ := hx
  obtain ⟨h', e⟩ := exists_classOf_tensorPower N hL n
  exact ⟨_, h', (StatementNotions.isAmple_tensorPower_iff hL hn).2 h, e⟩

/-- Positive rational multiples of polarizations are polarizations. -/
theorem isPolarization_smul {p : ℚ ⊗[ℤ] N.carrier} (hp : N.IsPolarization p) {q : ℚ} (hq : 0 < q) :
    N.IsPolarization (q • p) := by
  obtain ⟨n, hn, x, hx, h⟩ := hp
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 hq).le
  have ha' : 0 < a := by have := Rat.num_pos.2 hq; lia
  refine ⟨q.den * n, Nat.mul_pos q.den_pos hn, a • x, nsmul_mem N hx ha', ?_⟩
  have hq' : (q.den : ℚ) * q = a := by rw [Rat.den_mul_eq_num, ha]; rfl
  rw [TensorProduct.tmul_smul, ← h, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul, ← hq', Nat.cast_mul]
  congr 1
  ring

end ComplementaryLemmas.NeronSeveriAmple
