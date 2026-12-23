/-
The holonomy of the loop of a torus link, and monotone changes of the angle.
-/
import Canon.Braid.Band
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Braid.ConfLoop.CarrierHolonomy
import Canon.Lemmas.Braid.ConfLoop.Stabilise
import Mathlib.Topology.Order.IntermediateValue

/-!
# The holonomy of the torus loop

The loop of `p` points that turn around a track, making `q` steps in a turn around the axis, has
the holonomy `dualGarside p ^ q`, for every integer `q`: for positive `q` it reads this word, for
negative `q` it is the reversed loop with renumbered points.

## Main results

* `Braid.Holonomy.comp_monotone`: a monotone change of the angle keeps the holonomy.
* `Braid.holonomy_torus`: the holonomy of the torus loop.
-/

open Real Set

namespace Braid

open ClosedBraid

variable {m : ℕ}

/-- A monotone change of the angle keeps the holonomy. -/
theorem Holonomy.comp_monotone {r z : Fin (m + 1) → ℝ → ℝ} {α β : ℝ} {g : BraidGroup (m + 1)}
    (h : Holonomy r z α β g) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) {α' β' : ℝ}
    (hle : α' ≤ β') (h0 : φ α' = α) (h1 : φ β' = β) :
    Holonomy (fun a θ => r a (φ θ)) (fun a θ => z a (φ θ)) α' β' g := by
  induction h generalizing α' β' with
  | @piece α β _ hp =>
    have hmem : ∀ θ ∈ Icc α' β', φ θ ∈ Icc α β := fun θ hθ => by
      rw [← h0, ← h1]
      exact ⟨hm hθ.1, hm hθ.2⟩
    have h2 := Holonomy.piece (r := fun a θ => r a (φ θ)) (z := fun a θ => z a (φ θ)) hle
      fun θ hθ θ' hθ' => hp (φ θ) (hmem θ hθ) (φ θ') (hmem θ' hθ')
    simpa only [transportAt, h0, h1] using h2
  | @trans α β γ g g' h h' ih ih' =>
    obtain ⟨β₁, hβ₁, hφ⟩ := intermediate_value_Icc hle hc.continuousOn
      (show β ∈ Icc (φ α') (φ β') by rw [h0, h1]; exact ⟨h.le, h'.le⟩)
    exact (ih hβ₁.1 h0 hφ).trans (ih' hβ₁.2 hφ h1)

/-- The torus loop with a positive number of steps. -/
theorem holonomy_torus_pos {p : ℕ} (hp : p = m + 1) (h2 : 2 ≤ p) {q : ℕ} (hq : 0 < q) :
    Holonomy (torusRadius (m + 1) q (trackParam (torusWidth (m + 1))) π)
      (torusHeight (m + 1) q (trackParam (torusWidth (m + 1))) π) 0 (2 * π)
      (dualGarside (m + 1) ^ q) := by
  subst hp
  obtain ⟨W, hW, hread⟩ := exists_readsOn_torus_step h2 hq
  have h := (readsOn_torus_steps (Nat.succ_pos m) hq hread (j := q) hq).holonomy
  rwa [mk_flatten_replicate, mk_torus_step_word hW, mul_div_assoc,
    div_self (Nat.cast_ne_zero.2 hq.ne' : (q : ℝ) ≠ 0), mul_one] at h

/-- The angles of the resting torus loop lie on the arc on which the radius falls. -/
theorem torusAngle_rest_mem (k : Fin (m + 1)) :
    (π + 2 * π * (k : ℕ)) / (m + 1 : ℕ) ∈
      Icc (torusWidth (m + 1)) (2 * π - torusWidth (m + 1)) := by
  have h := torusAngle_mem_arc_of_le (q := 0) (Nat.succ_pos m) k (θ := 0) (by simp)
    (by simp; positivity)
  have h' : torusAngle (m + 1) 0 π k 0 = (π + 2 * π * (k : ℕ)) / (m + 1 : ℕ) := by
    simp [torusAngle]
  rw [h'] at h
  refine ⟨le_trans ?_ h.1, h.2⟩
  rw [← two_mul_torusWidth (Nat.succ_pos m)]
  linarith [torusWidth_pos (Nat.succ_pos m)]

/-- **The holonomy of the torus loop.** -/
theorem holonomy_torus (m : ℕ) (q : ℤ) :
    Holonomy
      (fun (k : Fin (m + 1)) θ => trackRadius (trackParam (torusWidth (m + 1)))
        ((q * θ + π + 2 * π * (k : ℕ)) / (m + 1 : ℕ)))
      (fun (k : Fin (m + 1)) θ => trackHeight (trackParam (torusWidth (m + 1)))
        ((q * θ + π + 2 * π * (k : ℕ)) / (m + 1 : ℕ)))
      0 (2 * π) (dualGarside (m + 1) ^ q) := by
  have hπ := pi_pos
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hsub : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have hB : Subsingleton (BraidGroup (0 + 1)) := BraidGroup.subsingleton_of_le_one le_rfl
    have h := Holonomy.piece (r := fun (k : Fin (0 + 1)) θ =>
        trackRadius (trackParam (torusWidth (0 + 1)))
          ((q * θ + π + 2 * π * (k : ℕ)) / (0 + 1 : ℕ)))
      (z := fun (k : Fin (0 + 1)) θ => trackHeight (trackParam (torusWidth (0 + 1)))
        ((q * θ + π + 2 * π * (k : ℕ)) / (0 + 1 : ℕ)))
      (show (0 : ℝ) ≤ 2 * π by positivity)
      fun _ _ _ _ a b hab => absurd (Subsingleton.elim a b) hab
    rwa [Subsingleton.elim (dualGarside (0 + 1) ^ q) _]
  rcases q with (_ | j) | j
  · have hδ0 := torusWidth_pos (Nat.succ_pos m)
    have hδ2 := torusWidth_le (Nat.succ_pos m)
    have anti := strictAntiOn_trackRadius (trackParam_nonneg hδ0.le hδ2)
      (trackParam_lt_one hδ0 hδ2) hδ0 (by linarith) (two_mul_trackParam hδ0.le hδ2)
    simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_mul, zero_add, zpow_zero]
    have hp : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hread : ReadsOn
        (fun (k : Fin (m + 1)) (_ : ℝ) => trackRadius (trackParam (torusWidth (m + 1)))
          ((π + 2 * π * (k : ℕ)) / (m + 1 : ℕ)))
        (fun (k : Fin (m + 1)) (_ : ℝ) => trackHeight (trackParam (torusWidth (m + 1)))
          ((π + 2 * π * (k : ℕ)) / (m + 1 : ℕ))) [] (Equiv.refl _) 0 (2 * π) := by
      refine ⟨by positivity, fun θ _ a b hab => ?_⟩
      refine anti (torusAngle_rest_mem a) (torusAngle_rest_mem b) ?_
      have hab' : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
      rw [div_lt_div_iff_of_pos_right hp]
      nlinarith
    have h := hread.holonomy
    rwa [show BraidGroup.mk (m + 1)
      (FreeGroup.mk ([] : List (Fin (m + 1 - 1) × Bool))) = 1 from map_one _] at h
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact (holonomy_torus_pos rfl (by omega) (Nat.succ_pos j)).congr
      (fun _ _ _ => by simp [torusRadius, torusAngle])
      (fun _ _ _ => by simp [torusHeight, torusAngle])
  · rw [zpow_negSucc]
    have h := ((holonomy_torus_pos rfl (by omega) (Nat.succ_pos j)).comp_const_sub
      (2 * π)).relabel (finRotate (m + 1) ^ (j + 1))⁻¹
    rw [sub_self, sub_zero] at h
    have key : ∀ (k : Fin (m + 1)) (θ : ℝ), ∃ i : ℤ,
        torusAngle (m + 1) (j + 1) π ((finRotate (m + 1) ^ (j + 1))⁻¹ k) (2 * π - θ) =
          (((Int.negSucc j : ℤ) : ℝ) * θ + π + 2 * π * (k : ℕ)) / (m + 1 : ℕ) +
            i * (2 * π) := by
      intro k θ
      set k' := (finRotate (m + 1) ^ (j + 1))⁻¹ k
      have hk : (k : ℕ) = (k' + (j + 1)) % (m + 1) := by
        rw [← val_finRotate_pow]
        simp [k']
      refine ⟨(((k' : ℕ) + (j + 1)) / (m + 1) : ℕ), ?_⟩
      have hdiv : ((k' : ℕ) : ℝ) + (j + 1) =
          (k : ℕ) + (m + 1) * (((k' + (j + 1)) / (m + 1) : ℕ) : ℝ) := by
        rw [hk]
        exact_mod_cast (Nat.mod_add_div ((k' : ℕ) + (j + 1)) (m + 1)).symm
      have hp : ((m : ℝ) + 1) ≠ 0 := by positivity
      generalize ((k' : ℕ) + (j + 1)) / (m + 1) = D at hdiv ⊢
      unfold torusAngle
      rw [Int.cast_negSucc]
      push_cast
      field_simp
      linear_combination 2 * π * hdiv
    refine h.congr (fun k θ _ => ?_) (fun k θ _ => ?_) <;> obtain ⟨i, hi⟩ := key k θ
    · simp only [torusRadius, hi, trackRadius_add_int_mul_two_pi]
    · simp only [torusHeight, hi, trackHeight_add_int_mul_two_pi]

end Braid
