/-
Two involutions of a finite set.
-/
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Conj
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two involutions of a finite set

If one of two involutions of a finite set has no fixed points, then the fixed points of the other come
in pairs: an orbit of the two together that has one has exactly two.
-/

open Function MulAction

namespace ComplementaryLemmas

/-- Let `p` and `a` be involutions of a finite set, `p` without fixed points.  In the orbit of a fixed
point `x` of `a` under both there is exactly one other fixed point of `a`. -/
theorem existsUnique_ne_of_involutive {T : Type*} [Finite T] {p a : T → T} (hp : Involutive p)
    (ha : Involutive a) (hpn : ∀ x, p x ≠ x) {x : T} (hx : a x = x) :
    ∃! y, y ≠ x ∧ a y = y ∧ Relation.EqvGen (fun u v => v = p u ∨ v = a u) x y := by
  set A : Equiv.Perm T := ha.toPerm a with hA
  set P : Equiv.Perm T := hp.toPerm p with hP
  set σ : Equiv.Perm T := P * A with hσ
  have hAA : A * A = 1 := Equiv.ext ha
  have hPP : P * P = 1 := Equiv.ext hp
  have hA1 : A⁻¹ = A := inv_eq_of_mul_eq_one_left hAA
  have hP1 : P⁻¹ = P := inv_eq_of_mul_eq_one_left hPP
  have hconj : ∀ k : ℤ, A * σ ^ k = σ ^ (-k) * A := fun k => by
    have h1 : A * σ * A⁻¹ = σ⁻¹ := by rw [hσ, mul_inv_rev, hA1, hP1, mul_assoc, mul_assoc, hAA, mul_one]
    have h2 : A * σ ^ k * A⁻¹ = σ ^ (-k) := by rw [← conj_zpow, h1, inv_zpow, zpow_neg]
    rw [← h2, mul_assoc, inv_mul_cancel, mul_one]
  have hak : ∀ k : ℤ, a ((σ ^ k) x) = (σ ^ (-k)) x := fun k => by
    have := congrArg (fun e : Equiv.Perm T => e x) (hconj k)
    simp only [Equiv.Perm.mul_apply] at this
    rwa [show A x = x from hx] at this
  have hpk : ∀ k : ℤ, p ((σ ^ k) x) = (σ ^ (1 - k)) x := fun k => by
    have h1 : P = σ * A := by rw [hσ, mul_assoc, hAA, mul_one]
    have h2 : p ((σ ^ k) x) = σ (a ((σ ^ k) x)) := congrArg (fun e : Equiv.Perm T => e ((σ ^ k) x)) h1
    rw [h2, hak, sub_eq_add_neg, zpow_add, zpow_one]
    rfl
  have horb : ∀ y, Relation.EqvGen (fun u v => v = p u ∨ v = a u) x y → ∃ k : ℤ, y = (σ ^ k) x := by
    have key : ∀ u v, Relation.EqvGen (fun u v => v = p u ∨ v = a u) u v →
        ((∃ k : ℤ, u = (σ ^ k) x) ↔ ∃ k : ℤ, v = (σ ^ k) x) := by
      intro u v h
      induction h with
      | rel u v h =>
        constructor
        · rintro ⟨k, rfl⟩
          rcases h with rfl | rfl
          · exact ⟨_, hpk k⟩
          · exact ⟨_, hak k⟩
        · rintro ⟨k, hk⟩
          rcases h with rfl | rfl
          · exact ⟨1 - k, by rw [← hpk, ← hk, hp]⟩
          · exact ⟨-k, by rw [← hak, ← hk, ha]⟩
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ h1 h2 => exact h1.trans h2
    exact fun y h => (key x y h).1 ⟨0, by simp⟩
  have hcon : ∀ k : ℕ, Relation.EqvGen (fun u v => v = p u ∨ v = a u) x ((σ ^ k) x) := fun k => by
    induction k with
    | zero => exact .refl x
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans _ _ _ (.trans _ (a ((σ ^ k) x)) _ (.rel _ _ (.inr rfl)) (.rel _ _ (.inl rfl)))
  have hdvd : ∀ k : ℤ, (σ ^ k) x = x ↔ (minimalPeriod (σ • · : T → T) x : ℤ) ∣ k :=
    fun k => zpow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := x)
  set n := minimalPeriod (σ • · : T → T) x
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts
    ((MulAction.injective σ).mem_periodicPts x)
  have hev : Even n := by
    by_contra hodd
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 hodd
    refine hpn ((σ ^ ((m : ℤ) + 1)) x) ?_
    rw [hpk]
    have h1 : (σ ^ (-(n : ℤ))) x = x := (hdvd _).2 (by simp)
    have h2 : (1 - ((m : ℤ) + 1)) = ((m : ℤ) + 1) + -(n : ℤ) := by omega
    rw [h2, zpow_add, Equiv.Perm.mul_apply, h1]
  obtain ⟨m, hm⟩ := hev
  have hfix : ∀ k : ℤ, a ((σ ^ k) x) = (σ ^ k) x ↔ (n : ℤ) ∣ 2 * k := fun k => by
    rw [hak, ← hdvd, two_mul, zpow_add, Equiv.Perm.mul_apply]
    constructor
    · intro h
      rw [← h, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
    · intro h
      have := congrArg (σ ^ (-k)) h
      rwa [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply,
        eq_comm] at this
  refine ⟨(σ ^ m) x, ⟨fun h => ?_, ?_, hcon m⟩, ?_⟩
  · have h1 := (hdvd m).1 (by rwa [zpow_natCast])
    have := Int.le_of_dvd (by omega) h1
    omega
  · have := (hfix m).2 ⟨1, by omega⟩
    rwa [zpow_natCast] at this
  · rintro y ⟨hy1, hy2, hy3⟩
    obtain ⟨k, rfl⟩ := horb y hy3
    obtain ⟨c, hc⟩ := (hfix k).1 hy2
    have hk : k = m * c := by
      have : (n : ℤ) = 2 * m := by omega
      rw [this] at hc
      linarith
    have hodd : ¬ Even c := fun ⟨d, hd⟩ => hy1 ((hdvd _).2 ⟨d, by
      rw [hk, hd, hm]; push_cast; ring⟩)
    obtain ⟨d, hd⟩ := Int.not_even_iff_odd.1 hodd
    have h1 : k = m + n * d := by rw [hk, hd, hm]; push_cast; ring
    rw [h1, zpow_add, Equiv.Perm.mul_apply, (hdvd _).2 (dvd_mul_right _ _), zpow_natCast]

end ComplementaryLemmas
