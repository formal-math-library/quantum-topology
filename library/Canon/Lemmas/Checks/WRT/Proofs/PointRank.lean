/-
Verlinde's formula for the spaces of surfaces with coloured points.
-/
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Lemmas.Checks.KirbyColours.VerlindeFormula
import Canon.WRT.BandedPoints.Proofs.EvenColourRank

/-!
# The rank of the space of a surface with coloured points

At an odd prime `p = 2 m + 1` the space `V_p` of a connected surface of genus `g` with evenly
coloured points has a basis of admissible colourings of a graph with `g` loops.  The characters of
the colours diagonalise the rule of fusion, so the number of these colourings is a sum over the
angles `2 π j / p`.

## Main results

* `Checks.PointRank.card_legPath_eq`: the number of colourings.
* `Checks.PointRank.finrank_pointStateSpace`: the dimension of the space.
* `Checks.PointRank.finrank_pointStateSpace_empty`: the formula without points.
-/

open Finset Real

noncomputable section

namespace Checks.PointRank

open Canon.TL (colourPaths truncatedCG card_colourPaths_succ card_colourPaths_zero)
open Canon.BHMVPlanar (LegPath)
open WRT BordismB Module

/-- The value of the character of the colour `a` at the angle `π j / n`. -/
def character (n a j : ℕ) : ℝ := sin (π * (a + 1 : ℕ) * j / n) / sin (π * j / n)

/-- **The orthogonality** of the sines, as a sum over the colours. -/
theorem sum_sin_mul_sin {m i j : ℕ} (hi : i < 2 * m + 1) (hj : 0 < j) (hj' : j < 2 * m + 1) :
    ∑ e ∈ range (2 * m), sin (π * (e + 1 : ℕ) * i / (2 * m + 1 : ℕ)) *
        sin (π * (e + 1 : ℕ) * j / (2 * m + 1 : ℕ)) =
      if i = j then ((2 * m + 1 : ℕ) : ℝ) / 2 else 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi'
  · simp [hj.ne]
  have h := Verlinde.sum_sin_mul_sin_pi_div (2 * m + 1) i j hi' hi hj hj'
  rw [sum_range_succ'] at h
  simp only [Nat.cast_zero, mul_zero, zero_div, sin_zero, add_zero] at h
  rw [← h]
  exact sum_congr rfl fun e _ => by rw [mul_right_comm, mul_right_comm π _ (j : ℝ)]

/-- **The product of two characters**, by the rule of Clebsch and Gordan at the level. -/
theorem sum_truncatedCG_mul_sin {m b c j : ℕ} (hb : b < 2 * m) (hc : c < 2 * m)
    (hj : j < 2 * m + 1) :
    ∑ e ∈ range (2 * m), sin (π * (e + 1 : ℕ) * j / (2 * m + 1 : ℕ)) *
        (truncatedCG (2 * m - 1) e b c : ℝ) =
      character (2 * m + 1) b j * sin (π * (c + 1 : ℕ) * j / (2 * m + 1 : ℕ)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · simp
  have hn : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : ∀ e ∈ range (2 * m), sin (π * (e + 1 : ℕ) * j / (2 * m + 1 : ℕ)) *
      (truncatedCG (2 * m - 1) e b c : ℝ) = ∑ i ∈ range (2 * m + 1),
      2 / (2 * m + 1 : ℕ) * (character (2 * m + 1) b i *
        sin (π * (c + 1 : ℕ) * i / (2 * m + 1 : ℕ))) *
        (sin (π * (e + 1 : ℕ) * i / (2 * m + 1 : ℕ)) *
          sin (π * (e + 1 : ℕ) * j / (2 * m + 1 : ℕ))) := fun e he => by
    have he := mem_range.1 he
    have h := congrArg (2 / ((2 * m + 1 : ℕ) : ℝ) * sin (π * (e + 1 : ℕ) * j / (2 * m + 1 : ℕ)) * ·)
      (KirbyColours.sum_sin_mul_sin_mul_sin (r := 2 * m + 1) (a := e + 1) (b := b + 1) (c := c + 1)
        (by omega) (by omega) (by omega) (by omega))
    rw [mul_sum] at h
    refine Eq.trans ?_ (h.symm.trans (sum_congr rfl fun i _ => by rw [character]; ring))
    rw [truncatedCG]
    split_ifs
    · rw [Nat.cast_one]
      field_simp
    · omega
    · omega
    · simp
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ i ∈ range (2 * m + 1), ∑ e ∈ range (2 * m), 2 / ((2 * m + 1 : ℕ) : ℝ) *
      (character (2 * m + 1) b i * sin (π * (c + 1 : ℕ) * i / (2 * m + 1 : ℕ))) *
        (sin (π * (e + 1 : ℕ) * i / (2 * m + 1 : ℕ)) *
          sin (π * (e + 1 : ℕ) * j / (2 * m + 1 : ℕ))) =
      if i = j then character (2 * m + 1) b i * sin (π * (c + 1 : ℕ) * i / (2 * m + 1 : ℕ)) else
        0 := fun i hi => by
    rw [← mul_sum, sum_sin_mul_sin (mem_range.1 hi) hj' hj]
    split_ifs
    · field_simp
    · simp
  rw [sum_congr rfl h2, sum_ite_eq' _ _ _, if_pos (mem_range.2 hj)]

/-- **The number of paths of colours.** -/
theorem card_colourPaths {m : ℕ} (hm : 1 ≤ m) : ∀ {N : ℕ} (b : Fin N → ℕ) (_ : ∀ t, b t < 2 * m)
    {c : ℕ} (_ : c < 2 * m), ((colourPaths (2 * m - 1) b c).card : ℝ) =
      ∑ j ∈ range (2 * m + 1), 2 / (2 * m + 1 : ℕ) * sin (π * j / (2 * m + 1 : ℕ)) *
        (∏ t, character (2 * m + 1) (b t) j) * sin (π * (c + 1 : ℕ) * j / (2 * m + 1 : ℕ))
  | 0, b, _, c, hc => by
    have hn : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h := congrArg (2 / ((2 * m + 1 : ℕ) : ℝ) * ·) (Verlinde.sum_sin_mul_sin_pi_div (2 * m + 1)
      1 (c + 1) one_pos (by omega) (by omega) (by omega))
    rw [mul_sum] at h
    rw [card_colourPaths_zero]
    refine Eq.trans ?_ (h.symm.trans (sum_congr rfl fun j _ => ?_))
    · rw [if_congr (show 1 = c + 1 ↔ c = 0 by omega) rfl rfl]
      split_ifs
      · rw [Nat.cast_one]
        field_simp
      · simp
    · simp only [univ_eq_empty, prod_empty, Nat.cast_one, mul_one]
      ring
  | N + 1, b, hb, c, hc => by
    rw [card_colourPaths_succ b (by omega), Nat.cast_sum]
    have h1 := fun e : Fin (2 * m - 1 + 1) => card_colourPaths hm (fun t : Fin N => b t.castSucc)
      (fun t => hb _) (c := e) (by omega)
    simp only [Nat.cast_mul, h1, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [Fin.sum_univ_eq_sum_range (fun e : ℕ => 2 / ((2 * m + 1 : ℕ) : ℝ) *
      sin (π * j / (2 * m + 1 : ℕ)) * (∏ t : Fin N, character (2 * m + 1) (b t.castSucc) j) *
        sin (π * (e + 1 : ℕ) * j / (2 * m + 1 : ℕ)) *
          (truncatedCG (2 * m - 1) e (b (Fin.last N)) c : ℝ)), show 2 * m - 1 + 1 = 2 * m by omega]
    have h2 := sum_truncatedCG_mul_sin (hb (Fin.last N)) hc (mem_range.1 hj)
    simp only [mul_assoc _ (sin (π * (_ + 1 : ℕ) * _ / _)), ← mul_sum]
    rw [h2, Fin.prod_univ_castSucc]
    ring

/-- The squares of the characters of the colours below `m` at one angle. -/
theorem sum_character_sq {m j : ℕ} (hj : 0 < j) (hj' : j < 2 * m + 1) :
    ∑ a : Fin m, character (2 * m + 1) a j ^ 2 =
      (2 * m + 1 : ℕ) / (4 * sin (π * j / (2 * m + 1 : ℕ)) ^ 2) := by
  have hn : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h := sum_sin_mul_sin hj' hj hj'
  rw [if_pos rfl, two_mul m, sum_range_add, ← two_mul m,
    ← sum_range_reflect (fun x => sin (π * (m + x + 1 : ℕ) * j / (2 * m + 1 : ℕ)) *
      sin (π * (m + x + 1 : ℕ) * j / (2 * m + 1 : ℕ)))] at h
  have h1 : ∀ x ∈ range m, sin (π * (m + (m - 1 - x) + 1 : ℕ) * j / (2 * m + 1 : ℕ)) *
      sin (π * (m + (m - 1 - x) + 1 : ℕ) * j / (2 * m + 1 : ℕ)) =
        sin (π * (x + 1 : ℕ) * j / (2 * m + 1 : ℕ)) *
          sin (π * (x + 1 : ℕ) * j / (2 * m + 1 : ℕ)) := fun x hx => by
    have hx := mem_range.1 hx
    have h2 : ((m + (m - 1 - x) + 1 : ℕ) : ℝ) = (2 * m + 1 : ℕ) - (x + 1 : ℕ) := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast (by omega : m + (m - 1 - x) + 1 + (x + 1) = 2 * m + 1)
    rw [h2, show π * (((2 * m + 1 : ℕ) : ℝ) - (x + 1 : ℕ)) * j / (2 * m + 1 : ℕ) =
      j * π - π * (x + 1 : ℕ) * j / (2 * m + 1 : ℕ) by field_simp, sin_nat_mul_pi_sub]
    rw [neg_mul_neg, mul_mul_mul_comm, ← mul_pow]
    simp
  rw [sum_congr rfl h1, ← two_mul] at h
  rw [Fin.sum_univ_eq_sum_range (fun a => character (2 * m + 1) a j ^ 2)]
  simp only [character, div_pow]
  rw [← sum_div]
  simp only [sq]
  rw [eq_div_of_mul_eq two_ne_zero ((mul_comm _ _).trans h), div_div, div_div]
  ring

/-- The number of paths of colours through `g` loops with sticks and through legs of colours `c`,
as a sum over the angles. -/
theorem card_legPath {m : ℕ} (hm : 1 ≤ m) (g : ℕ) {n : ℕ} (c : Fin n → ℕ)
    (hc : ∀ i, c i < 2 * m) : (Fintype.card (LegPath (2 * m - 1) m g c) : ℝ) =
      ∑ j ∈ range (2 * m + 1), 2 / (2 * m + 1 : ℕ) * sin (π * j / (2 * m + 1 : ℕ)) ^ 2 *
        (∑ a : Fin m, character (2 * m + 1) a j ^ 2) ^ g * ∏ i, character (2 * m + 1) (c i) j := by
  classical
  have h1 : (Fintype.card (LegPath (2 * m - 1) m g c) : ℝ) = ∑ a : Fin g → Fin m,
      ∑ s : Fin g → Fin (2 * m - 1 + 1), (∏ t, (truncatedCG (2 * m - 1) (a t) (a t) (s t) : ℝ)) *
        (colourPaths (2 * m - 1) (Fin.append (fun t => (s t : ℕ)) c) 0).card := by
    rw [Fintype.card_subtype, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : ∀ t, truncatedCG (2 * m - 1) (a t) (a t) (s t) = 1
    · simp only [h, implies_true, true_and, Nat.cast_one, prod_const_one, one_mul, Nat.cast_ite,
        Nat.cast_zero]
      rw [sum_boole, filter_mem_eq_inter, univ_inter]
    · obtain ⟨t, ht⟩ := not_forall.1 h
      have h0 : truncatedCG (2 * m - 1) (a t) (a t) (s t) = 0 := by
        have := Canon.TL.truncatedCG_le_one (2 * m - 1) (a t) (a t) (s t)
        omega
      rw [prod_eq_zero (mem_univ t) (by rw [h0, Nat.cast_zero]), zero_mul]
      exact sum_eq_zero fun p _ => by rw [if_neg fun hp => h hp.1, Nat.cast_zero]
  have h2 : ∀ (a : Fin m) j, j ∈ range (2 * m + 1) → ∑ s : Fin (2 * m - 1 + 1),
      (truncatedCG (2 * m - 1) a a s : ℝ) * character (2 * m + 1) s j =
        character (2 * m + 1) a j ^ 2 := fun a j hj => by
    have h := sum_truncatedCG_mul_sin (b := a) (c := a) (by omega) (by omega) (mem_range.1 hj)
    rw [Fin.sum_univ_eq_sum_range (fun s => (truncatedCG (2 * m - 1) a a s : ℝ) *
      character (2 * m + 1) s j), show 2 * m - 1 + 1 = 2 * m by omega, sq]
    nth_rw 2 [character]
    rw [← mul_div_assoc, ← h, sum_div]
    refine sum_congr rfl fun s _ => ?_
    have h3 : truncatedCG (2 * m - 1) a a s = truncatedCG (2 * m - 1) s a a :=
      if_congr (by omega) rfl rfl
    rw [h3, character]
    ring
  have h4 : ∀ s : Fin g → Fin (2 * m - 1 + 1),
      ((colourPaths (2 * m - 1) (Fin.append (fun t => (s t : ℕ)) c) 0).card : ℝ) =
        ∑ j ∈ range (2 * m + 1), 2 / (2 * m + 1 : ℕ) * sin (π * j / (2 * m + 1 : ℕ)) ^ 2 *
          (∏ i, character (2 * m + 1) (c i) j) * ∏ t, character (2 * m + 1) (s t) j := fun s => by
    rw [card_colourPaths hm _ (fun t => Fin.addCases (fun t => ?_) (fun t => ?_) t) (by omega)]
    · refine sum_congr rfl fun j _ => ?_
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, zero_add, Nat.cast_one, mul_one]
      ring
    · rw [Fin.append_left]
      omega
    · rw [Fin.append_right]
      exact hc t
  rw [h1]
  refine (sum_congr rfl fun a _ => (sum_congr rfl fun s _ => by rw [h4 s, mul_sum]).trans
    sum_comm).trans (sum_comm.trans (sum_congr rfl fun j hj => ?_))
  rw [Fintype.sum_pow, mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_congr rfl fun t _ => (h2 (a t) j hj).symm, Fintype.prod_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib]
  ring

/-- **The Verlinde formula** for the paths, with legs of even colours. -/
theorem card_legPath_eq {m : ℕ} (hm : 1 ≤ m) (g : ℕ) {n : ℕ} (c : Fin n → ℕ)
    (hc : ∀ i, Even (c i) ∧ c i < 2 * m) : (Fintype.card (LegPath (2 * m - 1) m g c) : ℝ) =
      ∑ j ∈ Icc 1 m,
        ((2 * m + 1 : ℕ) / (4 * sin (2 * π * j / (2 * m + 1 : ℕ)) ^ 2)) ^ ((g : ℤ) - 1) *
          ∏ i, sin ((c i + 1) * (2 * π * j / (2 * m + 1 : ℕ))) /
            sin (2 * π * j / (2 * m + 1 : ℕ)) := by
  have hn : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [card_legPath hm g c fun i => (hc i).2, KirbyColours.sum_range_eq_two_mul m (by simp),
    mul_sum, show Icc 1 m = Ico 1 (m + 1) by ext; simp, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  · refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    have hpos := Verlinde.sin_pi_mul_div_pos (2 * (j + 1)) (2 * m + 1) (by omega) (by omega)
    have h1 : 2 * π * (1 + j : ℕ) / (2 * m + 1 : ℕ) = π * (2 * (j + 1) : ℕ) / (2 * m + 1 : ℕ) := by
      push_cast
      ring
    rw [sum_character_sq (by omega) (by omega), h1, zpow_sub_one₀ (by positivity), zpow_natCast]
    have h2 : ∀ i, sin ((c i + 1) * (π * (2 * (j + 1) : ℕ) / (2 * m + 1 : ℕ))) /
        sin (π * (2 * (j + 1) : ℕ) / (2 * m + 1 : ℕ)) =
          character (2 * m + 1) (c i) (2 * (j + 1)) := fun i => by
      rw [character]
      congr 2
      push_cast
      ring
    simp only [h2]
    field_simp
    norm_num
  · -- the angles `π j / (2 m + 1)` and `π - π j / (2 m + 1)` give the same terms
    intro j hj
    have hs : sin (π * (2 * (m - 1 - j) + 1 : ℕ) / (2 * m + 1 : ℕ)) =
        sin (π * (2 * (j + 1) : ℕ) / (2 * m + 1 : ℕ)) := by
      simpa using KirbyColours.sin_odd_reflect 0 hj
    have hchar : ∀ i, character (2 * m + 1) (c i) (2 * (m - 1 - j) + 1) =
        character (2 * m + 1) (c i) (2 * (j + 1)) := fun i => by
      obtain ⟨a, ha⟩ := (hc i).1
      rw [character, character, hs, ha, ← two_mul, KirbyColours.sin_odd_reflect a hj]
    rw [sum_character_sq (by omega) (by omega), sum_character_sq (by omega) (by omega), hs,
      prod_congr rfl fun i _ => hchar i]

/-- **The Verlinde formula** for a surface of genus `g` with evenly coloured points. -/
theorem finrank_pointStateSpace {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {S : ExtendedSurface} {g : ℕ}
    (hS : Surface.IsOfType S.surface.carrier g 0 0) (P : BandedPoints S)
    (hP : ∀ i, Even (P.colour i) ∧ P.colour i + 3 ≤ p) :
    (finrank ℂ (PointStateSpace p A P) : ℝ) =
      ∑ j ∈ Icc 1 (p / 2), (p / (4 * sin (2 * π * j / p) ^ 2)) ^ ((g : ℤ) - 1) *
        ∏ i, sin ((P.colour i + 1) * (2 * π * j / p)) / sin (2 * π * j / p) := by
  obtain ⟨m, rfl⟩ := hp.odd_of_ne_two (by omega)
  have : Fact (2 * m + 1).Prime := ⟨hp⟩
  have := hS.connectedSpace
  obtain ⟨e, he⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType
    S.surface.toOther.reverse (g := g) (Surface.IsOfType.isSurfaceOfType_other hS)
  rw [FurtherTheory.WRT.finrank_pointStateSpace_eq_card_legPath hA (by omega) P hP e he,
    card_legPath_eq (by omega) g _ fun i => ⟨(hP i).1, by have := (hP i).2; omega⟩]
  congr 2
  omega

/-- The formula of the source for a surface without points. -/
theorem finrank_pointStateSpace_empty {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {S : ExtendedSurface} {g : ℕ}
    (hS : Surface.IsOfType S.surface.carrier g 0 0) :
    (finrank ℂ (PointStateSpace p A (BandedPoints.empty S)) : ℝ) =
      (p / 4) ^ ((g : ℤ) - 1) *
        ∑ j ∈ Icc 1 ((p - 1) / 2), sin (2 * π * j / p) ^ (2 - 2 * (g : ℤ)) := by
  rw [finrank_pointStateSpace hp hp3 hA hS _ fun i => i.elim0, mul_sum]
  refine sum_congr (by obtain ⟨m, rfl⟩ := hp.odd_of_ne_two (by omega); congr 1; omega) fun j _ => ?_
  rw [← div_div, div_zpow, ← zpow_natCast, ← zpow_mul, div_eq_mul_inv, ← zpow_neg]
  rw [prod_eq_one fun i _ => i.elim0, mul_one]
  congr 2
  push_cast
  ring

end Checks.PointRank
