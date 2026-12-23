/-
The zigzag of a birth and a death of neighbouring pairs.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.BirthDeath

/-!
# The pieces of a zigzag

A birth at the places `a`, `a + 1` below a death at `a + 1`, `a + 2` joins the parallel `a` to
itself by a curve of the time `t` in `[0, 6]`: up to the place `a + 2`, over the arc of the death,
down the arc of the birth and up again.  Where its level rests its place falls.

## Main definitions and results

* `FoamCat.KirbyColour.zigLevel`, `FoamCat.KirbyColour.zigPlace`: the curve.
* `FoamCat.KirbyColour.IsLayer.deriv_zigPlace_neg`: where the level rests the place falls.
* `FoamCat.KirbyColour.zigTime`, `FoamCat.KirbyColour.zigFall`: a time and a falling place.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {a : ℕ}

/-- The parallel `a` of the component `i`. -/
def zigParallel (ha : a + 1 ≤ m i) : Parallel m := ⟨i, ⟨a, Nat.lt_of_succ_le ha⟩⟩

theorem newNumber_zigParallel (ha : a + 1 ≤ m i) :
    newNumber i a (zigParallel ha) = a + 2 ∧ newNumber i (a + 1) (zigParallel ha) = a := by
  simp [newNumber, zigParallel, skipPair]

/-- Off the parallel `a` the neighbouring pairs shift alike. -/
theorem newNumber_succ (ha : a + 1 ≤ m i) {x : Parallel m} (hx : x ≠ zigParallel ha) :
    newNumber i (a + 1) x = newNumber i a x := by
  by_cases hk : x.1 = i
  · have hne : (x.2 : ℕ) ≠ a := fun e => hx (parallel_ext hk e)
    simp only [newNumber, if_pos hk, skipPair]
    split_ifs <;> omega
  · simp [newNumber, if_neg hk]

/-- The level of the zigzag at the time `t`. -/
def zigLevel (l l' : ℝ → ℝ) (t : ℝ) : ℝ := 2 - l' (2 - t) + (l (4 - t) - (4 - t))

/-- The place of the zigzag at the time `t`. -/
def zigPlace (a : ℕ) (p q y y' : ℝ → ℝ) (t : ℝ) : ℝ :=
  p t + (y' (2 - t) - copyRadius (a + 2)) + (y (4 - t) - copyRadius (a + 1)) +
    (q (t - 5) - copyRadius a)

/-- The time on the zigzag at the level `s` of a straight parallel, as a level near the ends. -/
def zigTime (s : ℝ) : ℝ := s + 4 * Real.smoothTransition ((s - 1 / 4) / (3 / 2))

/-- A place which falls during the times of the two arcs and rests near the ends. -/
def zigFall (a : ℕ) (t : ℝ) : ℝ :=
  copyRadius a + Real.smoothTransition (2 * t - 1 / 2) -
    Real.smoothTransition ((t - 7 / 8) / (9 / 2))

theorem contDiff_zigTime : ContDiff ℝ ∞ zigTime :=
  contDiff_id.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)))

theorem deriv_zigTime_pos (s : ℝ) : 0 < deriv zigTime s := by
  have hs : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((s - 1 / 4) / (3 / 2))) ((s - 1 / 4) / (3 / 2)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hd : HasDerivAt zigTime
      (1 + 4 * (deriv Real.smoothTransition ((s - 1 / 4) / (3 / 2)) * (1 / (3 / 2)))) s := by
    have h1 := ((hasDerivAt_id' s).sub_const (1 / 4)).div_const (3 / 2)
    have h2 := (hs.comp s h1).const_mul (4 : ℝ)
    exact (hasDerivAt_id' s).fun_add h2
  rw [hd.deriv]
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num)
    (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by norm_num)))

theorem zigTime_of_le {s : ℝ} (hs : s ≤ 1 / 4) : zigTime s = s := by
  rw [zigTime, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

theorem zigTime_of_ge {s : ℝ} (hs : 7 / 4 ≤ s) : zigTime s = s + 4 := by
  rw [zigTime, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)]
  ring

theorem contDiff_zigFall (a : ℕ) : ContDiff ℝ ∞ (zigFall a) :=
  (contDiff_const.add (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem zigFall_of_le {t : ℝ} (ht : t ≤ 1 / 4) : zigFall a t = copyRadius a := by
  rw [zigFall, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

theorem zigFall_of_ge {t : ℝ} (ht : 23 / 4 ≤ t) : zigFall a t = copyRadius a := by
  rw [zigFall, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)]
  ring

theorem deriv_zigFall_neg {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 5) : deriv (zigFall a) t < 0 := by
  obtain ⟨h1, h2⟩ := ht
  have e : zigFall a =ᶠ[𝓝 t] fun s =>
      copyRadius a + 1 - Real.smoothTransition ((s - 7 / 8) / (9 / 2)) := by
    filter_upwards [Ioi_mem_nhds (show (3 / 4 : ℝ) < t by linarith)] with s hs
    rw [zigFall, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * s - 1 / 2 by
      linarith [mem_Ioi.1 hs])]
  have hs : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((t - 7 / 8) / (9 / 2))) ((t - 7 / 8) / (9 / 2)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hd : HasDerivAt (fun s => copyRadius a + 1 - Real.smoothTransition ((s - 7 / 8) / (9 / 2)))
      (-(deriv Real.smoothTransition ((t - 7 / 8) / (9 / 2)) * (1 / (9 / 2)))) t := by
    have h3 := ((hasDerivAt_id' t).sub_const (7 / 8)).div_const (9 / 2)
    have h4 := hs.comp t h3
    exact h4.const_sub (copyRadius a + 1)
  rw [e.deriv_eq, hd.deriv]
  refine neg_lt_zero.2 (mul_pos (Real.deriv_smoothTransition_pos ?_ ?_) (by norm_num))
  · exact div_pos (by linarith) (by norm_num)
  · rw [div_lt_one (by norm_num)]; linarith

namespace IsLayer

variable {p p' : Parallel m → ℝ → ℝ} {l y l' y' : ℝ → ℝ} {ha : a + 1 ≤ m i}
  (h : IsLayer m i a p l y) (h' : IsLayer m i (a + 1) p' l' y')

include h h'

theorem contDiff_zigLevel : ContDiff ℝ ∞ (zigLevel l l') :=
  (contDiff_const.sub (h'.contDiff_level.comp (contDiff_const.sub contDiff_id))).add
    ((h.contDiff_level.comp (contDiff_const.sub contDiff_id)).sub
      (contDiff_const.sub contDiff_id))

theorem contDiff_zigPlace :
    ContDiff ℝ ∞ (zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y y') :=
  (((h.contDiff_path _).add ((h'.contDiff_place.comp (contDiff_const.sub contDiff_id)).sub
    contDiff_const)).add ((h.contDiff_place.comp (contDiff_const.sub contDiff_id)).sub
      contDiff_const)).add (((contDiff_revPath (h'.contDiff_path _)).comp
        (contDiff_id.sub contDiff_const)).sub contDiff_const)

omit h' in
theorem zigLevel_early {t : ℝ} (ht : t ≤ 49 / 16) : zigLevel l l' t = 2 - l' (2 - t) := by
  simp [zigLevel, h.level_eq (4 - t) (by rw [abs_of_pos] <;> linarith),
    abs_of_pos (show 0 < 4 - t by linarith)]

omit h in
theorem zigLevel_late {t : ℝ} (ht : 47 / 16 ≤ t) : zigLevel l l' t = l (4 - t) := by
  simp [zigLevel, h'.level_eq (2 - t) (by rw [abs_of_neg] <;> linarith),
    abs_of_neg (show 2 - t < 0 by linarith)]
  ring

theorem zigLevel_bottom {t : ℝ} (ht : t ≤ 17 / 16) : zigLevel l l' t = t := by
  rw [h.zigLevel_early (by linarith), h'.level_eq _ (by rw [abs_of_pos] <;> linarith),
    abs_of_pos (by linarith)]
  ring

theorem zigLevel_top {t : ℝ} (ht : 79 / 16 ≤ t) : zigLevel l l' t = t - 4 := by
  rw [h'.zigLevel_late (by linarith), h.level_eq _ (by rw [abs_of_neg] <;> linarith),
    abs_of_neg (by linarith)]
  ring

theorem zigPlace_rest {t : ℝ} (ht : t ≤ 17 / 16) :
    zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y y' t =
      p (zigParallel ha) t := by
  simp [zigPlace, h'.place_right (2 - t) (by linarith), h.place_right (4 - t) (by linarith),
    revPath, h'.path_late (zigParallel ha) (1 - (t - 5)) (by linarith),
    (newNumber_zigParallel ha).2]

theorem zigPlace_death {t : ℝ} (ht : 15 / 16 ≤ t) (ht' : t ≤ 49 / 16) :
    zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y y' t = y' (2 - t) := by
  simp [zigPlace, h.path_late (zigParallel ha) t ht, (newNumber_zigParallel ha).1,
    h.place_right (4 - t) (by linarith),
    revPath, h'.path_late (zigParallel ha) (1 - (t - 5)) (by linarith),
    (newNumber_zigParallel ha).2]

theorem zigPlace_birth {t : ℝ} (ht : 47 / 16 ≤ t) (ht' : t ≤ 81 / 16) :
    zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y y' t = y (4 - t) := by
  simp [zigPlace, h.path_late (zigParallel ha) t (by linarith), (newNumber_zigParallel ha).1,
    h'.place_left (2 - t) (by linarith),
    revPath, h'.path_late (zigParallel ha) (1 - (t - 5)) (by linarith),
    (newNumber_zigParallel ha).2]

theorem zigPlace_again {t : ℝ} (ht : 79 / 16 ≤ t) :
    zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y y' t =
      revPath (p' (zigParallel ha)) (t - 5) := by
  simp [zigPlace, h.path_late (zigParallel ha) t (by linarith), (newNumber_zigParallel ha).1,
    h'.place_left (2 - t) (by linarith), h.place_left (4 - t) (by linarith)]

/-- Outside the times of the arcs the level rises. -/
theorem mem_Icc_of_deriv_zigLevel_nonpos {t : ℝ} (ht : deriv (zigLevel l l') t ≤ 0) :
    t ∈ Icc (1 : ℝ) 5 := by
  by_contra hn
  rcases not_and_or.1 hn with hn | hn <;> rw [not_le] at hn
  · have e : zigLevel l l' =ᶠ[𝓝 t] id := by
      filter_upwards [Iio_mem_nhds (show t < 17 / 16 by linarith)] with s hs
      exact h.zigLevel_bottom h' (le_of_lt hs)
    rw [e.deriv_eq, deriv_id] at ht
    linarith
  · have e : zigLevel l l' =ᶠ[𝓝 t] fun s => s - 4 := by
      filter_upwards [Ioi_mem_nhds (show 79 / 16 < t by linarith)] with s hs
      exact h.zigLevel_top h' (le_of_lt hs)
    rw [e.deriv_eq, deriv_sub_const, deriv_id''] at ht
    linarith

/-- **Where the level of the zigzag rests its place falls.** -/
theorem deriv_zigPlace_neg {t : ℝ} (ht : deriv (zigLevel l l') t = 0) :
    deriv (zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y y') t < 0 := by
  obtain ⟨h1, h5⟩ := h.mem_Icc_of_deriv_zigLevel_nonpos h' ht.le
  rcases le_or_gt t 3 with h3 | h3
  · have e : zigLevel l l' =ᶠ[𝓝 t] fun s => 2 - l' (2 - s) := by
      filter_upwards [Iio_mem_nhds (show t < 49 / 16 by linarith)] with s hs
      exact h.zigLevel_early (le_of_lt hs)
    have e' : zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y y' =ᶠ[𝓝 t]
        fun s => y' (2 - s) := by
      filter_upwards [Ioo_mem_nhds (show 15 / 16 < t by linarith) (show t < 49 / 16 by linarith)]
        with s hs
      exact h.zigPlace_death h' (le_of_lt hs.1) (le_of_lt hs.2)
    rw [e.deriv_eq, deriv_const_sub, deriv_comp_const_sub, neg_neg] at ht
    rw [e'.deriv_eq, deriv_comp_const_sub]
    exact neg_lt_zero.2 ((h'.deriv_place_nonneg _).lt_of_ne
      ((h'.immersed (2 - t)).resolve_left (fun hne => hne ht)).symm)
  · have e : zigLevel l l' =ᶠ[𝓝 t] fun s => l (4 - s) := by
      filter_upwards [Ioi_mem_nhds (show 47 / 16 < t by linarith)] with s hs
      exact h'.zigLevel_late (le_of_lt hs)
    have e' : zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y y' =ᶠ[𝓝 t]
        fun s => y (4 - s) := by
      filter_upwards [Ioo_mem_nhds (show 47 / 16 < t by linarith) (show t < 81 / 16 by linarith)]
        with s hs
      exact h.zigPlace_birth h' (le_of_lt hs.1) (le_of_lt hs.2)
    rw [e.deriv_eq, deriv_comp_const_sub, neg_eq_zero] at ht
    rw [e'.deriv_eq, deriv_comp_const_sub]
    exact neg_lt_zero.2 ((h.deriv_place_nonneg _).lt_of_ne
      ((h.immersed (4 - t)).resolve_left (fun hne => hne ht)).symm)

end IsLayer

end FoamCat.KirbyColour

end
