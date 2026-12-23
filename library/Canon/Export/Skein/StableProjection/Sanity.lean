/-
Tests for the projections of stable Temperley–Lieb tangles.
-/
import Canon.Export.Skein.StableProjection
import Canon.Lemmas.Export.Skein.StableProjectionLaws
import Canon.Lemmas.TemperleyLieb.TLBasic
import Canon.Lemmas.WRT.ChebyshevQInt
import Mathlib.Data.ZMod.Basic

/-!
# Tests for stable projections

* Degenerate case. The projections on zero and one strand are `1`.
* Value. The projection on two strands is `1 + [2]⁻¹ • e` for the turnback `e`.
* Property. The turnback kills the second projection and the shifted turnback the third, as
  Jones–Wenzl projections are killed.
* Source. The projections are the images of the Jones–Wenzl idempotents, which are characterised
  by absorption.
* Non-example. The second projection is not `1`: the character that sends every diagram to `1`
  at loop value `1` sends it to `0`.
-/

namespace Export.StableProjectionSanity

open TemperleyLiebB Export.StableTangle

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- The projection on no strands is the unit. -/
theorem stableProjection_zero (q : kˣ) : stableProjection k q 0 = 1 := rfl

/-- The projection on one strand is the unit. -/
theorem stableProjection_one (q : kˣ) : stableProjection k q 1 = 1 := by
  rw [stableProjection, stableProjection, show QuantumGroup.qInt q ((0 : ℕ) : ℤ) = 0 by
    simp [QuantumGroup.qInt], zero_mul, zero_smul, add_zero]

theorem of_gen {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    of k δ n (TL.gen k δ i h) = ofDiagram k δ (Diagram.cupCap i h) := by
  rw [TL.gen_eq, TL.basis_apply, of, Finsupp.lift_apply]
  simp

/-- The turnback on the first two strands. -/
noncomputable def e (k : Type u) [CommRing k] (δ : k) : StableTangle k δ :=
  ofDiagram k δ (Diagram.cupCap 0 Nat.one_lt_two)

/-- The projection on two strands. -/
theorem stableProjection_two (q : kˣ) :
    stableProjection k q 2 =
      1 + Ring.inverse (QuantumGroup.qInt q 2) • e k (-QuantumGroup.qInt q 2) := by
  rw [stableProjection, stableProjection_one, of_gen, show QuantumGroup.qInt q ((1 : ℕ) : ℤ) = 1 by
    simp [QuantumGroup.qInt], one_mul, one_mul, mul_one, Function.iterate_zero_apply]
  rfl

theorem e_mul_e : e k δ * e k δ = δ • e k δ := by
  unfold e
  rw [ofDiagram_mul,
    show (Diagram.cupCap 0 Nat.one_lt_two).comp (Diagram.cupCap 0 Nat.one_lt_two) =
      (Diagram.cupCap 0 Nat.one_lt_two : Diagram 2 2) by decide,
    show (Diagram.cupCap 0 Nat.one_lt_two : Diagram 2 2).loops
      (Diagram.cupCap 0 Nat.one_lt_two) = 1 by decide, pow_one]

theorem shift_e : shift k δ (e k δ) =
    ofDiagram k δ (Diagram.cupCap 1 (by omega) : Diagram 3 3) :=
  ((RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)).trans
    (congrArg (ofDiagram k δ) (show ((Diagram.id 1).tensor (Diagram.cupCap 0 Nat.one_lt_two) :
      Diagram 3 3) = Diagram.cupCap 1 (by omega) by decide))

theorem shift_e_mul_e_mul_shift_e :
    shift k δ (e k δ) * e k δ * shift k δ (e k δ) = shift k δ (e k δ) := by
  rw [shift_e, e, ← ofDiagram_tensor_id (Diagram.cupCap 0 Nat.one_lt_two),
    show (Diagram.cupCap 0 Nat.one_lt_two).tensor (Diagram.id 1) =
      (Diagram.cupCap 0 (by omega) : Diagram 3 3) by decide,
    ofDiagram_mul, smul_mul_assoc, ofDiagram_mul, smul_smul,
    show ((Diagram.cupCap 1 (by omega) : Diagram 3 3).comp
      ((Diagram.cupCap 0 (by omega) : Diagram 3 3).comp (Diagram.cupCap 1 (by omega)))) =
        Diagram.cupCap 1 (by omega) by decide,
    show ((Diagram.cupCap 0 (by omega) : Diagram 3 3).loops (Diagram.cupCap 1 (by omega))) = 0
      by decide,
    show ((Diagram.cupCap 1 (by omega) : Diagram 3 3).loops
      ((Diagram.cupCap 0 (by omega) : Diagram 3 3).comp (Diagram.cupCap 1 (by omega)))) = 0
      by decide, pow_zero, one_mul, one_smul]

theorem shift_e_mul_shift_e :
    shift k δ (e k δ) * shift k δ (e k δ) = δ • shift k δ (e k δ) := by
  rw [← map_mul, e_mul_e, map_smul]

/-- The turnback kills the projection on two strands. -/
theorem e_mul_stableProjection_two (q : kˣ) (h2 : IsUnit (QuantumGroup.qInt q 2)) :
    e k (-QuantumGroup.qInt q 2) * stableProjection k q 2 = 0 := by
  rw [stableProjection_two, mul_add, mul_one, mul_smul_comm, e_mul_e, smul_smul]
  have h : Ring.inverse (QuantumGroup.qInt q 2) * (-QuantumGroup.qInt q 2) = -1 := by
    rw [mul_neg, Ring.inverse_mul_cancel _ h2]
  rw [h, neg_smul, one_smul, add_neg_cancel]

/-- The shifted turnback kills the projection on three strands. -/
theorem shift_e_mul_stableProjection_three (q : kˣ) (h2 : IsUnit (QuantumGroup.qInt q 2))
    (h3 : IsUnit (QuantumGroup.qInt q 3)) :
    shift k (-QuantumGroup.qInt q 2) (e k (-QuantumGroup.qInt q 2)) * stableProjection k q 3 =
      0 := by
  have h : stableProjection k q 3 = stableProjection k q 2 +
      (QuantumGroup.qInt q 2 * Ring.inverse (QuantumGroup.qInt q 3)) •
        (stableProjection k q 2 *
          shift k (-QuantumGroup.qInt q 2) (e k (-QuantumGroup.qInt q 2)) *
          stableProjection k q 2) := by
    rw [stableProjection, of_gen]
    rfl
  set δ := -QuantumGroup.qInt q 2 with hδ
  set a := Ring.inverse (QuantumGroup.qInt q 2) with ha
  have key : shift k δ (e k δ) * stableProjection k q 2 * shift k δ (e k δ) =
      (δ + a) • shift k δ (e k δ) := by
    rw [stableProjection_two, ← ha, mul_add, mul_one, add_mul, shift_e_mul_shift_e, mul_smul_comm,
      smul_mul_assoc, shift_e_mul_e_mul_shift_e, add_smul]
  rw [h, mul_add, mul_smul_comm, ← mul_assoc, ← mul_assoc, key, smul_mul_assoc, smul_smul]
  have hs : QuantumGroup.qInt q 2 * Ring.inverse (QuantumGroup.qInt q 3) * (δ + a) = -1 := by
    have h3' : QuantumGroup.qInt q 3 =
        QuantumGroup.qInt q 2 * QuantumGroup.qInt q 2 - 1 := by
      have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := Units.mul_inv q
      simp [QuantumGroup.qInt, Finset.sum_range_succ, show Int.sign 3 = 1 from rfl,
        show Int.sign 2 = 1 from rfl]
      linear_combination (-2 : k) * hq
    have hinv := Ring.mul_inverse_cancel _ h2
    have hinv3 := Ring.inverse_mul_cancel _ h3
    rw [← ha] at hinv
    rw [hδ]
    linear_combination Ring.inverse (QuantumGroup.qInt q 3) * hinv - hinv3 +
      Ring.inverse (QuantumGroup.qInt q 3) * h3'
  rw [hs, neg_smul, one_smul, add_neg_cancel]

section Absorption

variable {q : kˣ} {n : ℕ} (hq : ∀ j : ℕ, j < n → IsUnit (QuantumGroup.qInt q (j + 1 : ℕ)))

include hq

/-- **The source's idempotent.** While the quantum integers up to `n` are invertible, the projection
is the tangle of the one element of the Temperley–Lieb algebra on `n` strands that has coefficient
`1` at the identity and absorbs every other element at the price of that coefficient. -/
theorem exists_of_eq_stableProjection :
    ∃ w : TL k (-QuantumGroup.qInt q 2) n, of k _ n w = stableProjection k q n ∧
      ∀ v : TL k (-QuantumGroup.qInt q 2) n, v = w ↔ TL.eps k _ n v = 1 ∧
        (∀ x, v * x = TL.eps k _ n x • v) ∧ ∀ x, x * v = TL.eps k _ n x • v := by
  have h := isUnit_eval_S_neg_qInt_two hq
  refine ⟨jonesWenzl k _ n, (stableProjection_eq_of_jonesWenzl q n).symm,
    fun v => ⟨?_, fun hv => ?_⟩⟩
  · rintro rfl
    exact ⟨eps_jonesWenzl _ n, jonesWenzl_mul h, mul_jonesWenzl h⟩
  · have h1 := hv.2.1 (jonesWenzl k _ n)
    rw [mul_jonesWenzl h, eps_jonesWenzl, hv.1, one_smul, one_smul] at h1
    exact h1.symm

/-- A projection absorbs every tangle on its strands, on either side. -/
theorem stableProjection_absorbs (x : TL k (-QuantumGroup.qInt q 2) n) :
    stableProjection k q n * of k _ n x = TL.eps k _ n x • stableProjection k q n ∧
      of k _ n x * stableProjection k q n = TL.eps k _ n x • stableProjection k q n :=
  ⟨stableProjection_mul_of hq x, of_mul_stableProjection hq x⟩

/-- The projections are idempotent, and the later ones absorb the earlier ones. -/
theorem stableProjection_mul_stableProjection {m : ℕ} (hm : m ≤ n) :
    stableProjection k q n * stableProjection k q m = stableProjection k q n ∧
      stableProjection k q m * stableProjection k q n = stableProjection k q n :=
  Export.stableProjection_mul_stableProjection hq hm

end Absorption

section Rational

/-- The quantum integer `2` at `q = -1` is `-2`, so the loop value is `2`. -/
theorem qInt_neg_one_two : QuantumGroup.qInt (-1 : ℚˣ) 2 = -2 := by
  norm_num [QuantumGroup.qInt_two]

/-- Over the rationals, at loop value `2`, the turnback kills the second projection. -/
theorem turnback_mul_stableProjection_two_rat :
    ofDiagram ℚ (-QuantumGroup.qInt (-1 : ℚˣ) 2) (Diagram.cupCap 0 Nat.one_lt_two) *
      stableProjection ℚ (-1) 2 = 0 :=
  e_mul_stableProjection_two (-1) (by rw [qInt_neg_one_two]; norm_num)

end Rational

section Character

/-- The unit `2` of the field with seven elements, with `2 + 2⁻¹ = -1`. -/
def q7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- The stable tangles for `q7`, of loop value `1`. -/
abbrev Tangle7 : Type := StableTangle (ZMod 7) (-QuantumGroup.qInt q7 2)

/-- The character sending every diagram to `1`; the loop value is `1`. -/
noncomputable def character : Tangle7 →ₐ[ZMod 7] ZMod 7 :=
  RingQuot.liftAlgHom (ZMod 7)
    ⟨FreeAlgebra.lift (ZMod 7) fun _ => (1 : ZMod 7), by
      intro x y h; cases h <;> simp [show -QuantumGroup.qInt q7 2 = 1 from by decide]⟩

/-- The projection on two strands is not the unit. -/
theorem stableProjection_two_ne_one : stableProjection (ZMod 7) q7 2 ≠ 1 := by
  intro h
  have h' := congrArg character h
  rw [stableProjection_two, map_add, map_smul, map_one,
    show character (e (ZMod 7) (-QuantumGroup.qInt q7 2)) = 1 from
      (RingQuot.liftAlgHom_mkAlgHom_apply (ZMod 7) _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    show QuantumGroup.qInt q7 2 = ((⟨6, 6, by decide, by decide⟩ : (ZMod 7)ˣ) : ZMod 7) from by
      decide, Ring.inverse_unit] at h'
  revert h'
  decide

/-- Over the field with seven elements the turnback kills the second projection. -/
theorem turnback_mul_stableProjection_two :
    ofDiagram (ZMod 7) (-QuantumGroup.qInt q7 2) (Diagram.cupCap 0 Nat.one_lt_two) *
      stableProjection (ZMod 7) q7 2 = 0 :=
  e_mul_stableProjection_two q7 ⟨⟨6, 6, by decide, by decide⟩, by decide⟩

/-- Over the field with seven elements the first projection is the unit. -/
theorem stableProjection_one_seven : stableProjection (ZMod 7) q7 1 = 1 :=
  stableProjection_one q7

/-- Over the field with seven elements the projection on no strands is the unit. -/
theorem stableProjection_zero_seven : stableProjection (ZMod 7) q7 0 = 1 := rfl

end Character

end Export.StableProjectionSanity
