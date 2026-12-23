import Canon.Lemmas.BMW.MarkovModel.Systems
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The levels of a model with a walk graph are semisimple

With a system of walk idempotents every corner of a nilpotent ideal of a level is zero, since it
would give a multiple of an idempotent in the ideal; so the levels are semisimple.

## Main results

* `BMW.MarkovModel.isSemisimpleRing_level`.
-/

namespace BMW

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B] (M : MarkovModel r q B)

/-- **The levels are semisimple.** -/
theorem isSemisimpleRing_level (Γ : WalkGraph r q) (hx : loop r q ≠ 0) (hη : eta q ≠ 0) (n : ℕ) :
    IsSemisimpleRing (M.level n) := by
  obtain ⟨S⟩ := M.exists_system Γ hx hη n
  have : FiniteDimensional ℂ (M.level n) := M.finite n
  have : IsArtinianRing (M.level n) := IsArtinianRing.of_finite ℂ (M.level n)
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := M.level n)
  intro a ha
  rw [← Ideal.jacobson_bot] at ha
  rw [Submodule.mem_bot]
  refine Subtype.ext ((S.eq_sum le_rfl (a : B)).trans ?_)
  refine Finset.sum_eq_zero fun ⟨b, t⟩ _ => Finset.sum_eq_zero fun ⟨b', s⟩ _ => ?_
  rcases eq_or_ne b b' with rfl | hne
  swap
  · exact S.corner_ne t s le_rfl hne _ a.2
  obtain ⟨U, hU, U', hU', -, hU'U, htU, -, -, hU't⟩ := S.corner_eq t s le_rfl
  obtain ⟨l, hl⟩ := S.exists_eq_smul_corner le_rfl hU' hU'U htU hU't a.2
  let p : M.level n := ⟨S.P t, S.mem t le_rfl⟩
  let p' : M.level n := ⟨S.P s, S.mem s le_rfl⟩
  let u : M.level n := ⟨U', hU'⟩
  have hmem : u * p * a * p' ∈ Ideal.jacobson (⊥ : Ideal (M.level n)) :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ha)
  have hval : ((u * p * a * p' : M.level n) : B) = l • S.P s := by
    show U' * S.P t * (a : B) * S.P s = _
    rw [mul_assoc, mul_assoc, ← mul_assoc (S.P t), hl, mul_smul_comm, hU'U]
  have hpow : (u * p * a * p') ^ k = 0 := by
    have hk' := Ideal.pow_mem_pow hmem k
    rwa [hk, Ideal.zero_eq_bot, Ideal.mem_bot] at hk'
  have hidem : IsIdempotentElem (S.P s) := S.mul_self s le_rfl
  have hzero : (l • S.P s) ^ (k + 1) = 0 := by
    rw [← hval, pow_succ, ← SubmonoidClass.coe_pow, hpow, ZeroMemClass.coe_zero, zero_mul]
  rw [smul_pow, hidem.pow_succ_eq k, smul_eq_zero,
    or_iff_left (S.P_ne_zero hx s le_rfl), pow_eq_zero_iff (Nat.succ_ne_zero k)] at hzero
  rw [hl, hzero, zero_smul]

end MarkovModel

end BMW
