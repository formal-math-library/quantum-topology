/-
The moves passing a neighbouring vertical part that shares a row.
-/
import Canon.Diagram.MoveBound.Proofs.GridTurn
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.SplitStraight

/-!
# The moves of a flip

The moving column of a sweep passes the column of the next or of the previous part of the knot.
If the two parts run the same way, no step is needed.  If they do not, one kink leads to data in
which two parts without a common row pass each other.

* `LowDimensionalTopology.GridPicture.IsPairData.simplifiesWithin_exchange`: exchanging the two parts of
  pair data of `n` rows costs at most `n + 3` steps.
* `LowDimensionalTopology.GridPicture.flipsWithin`: so does every flip of a sweep.
-/

open Real Set Grid Grid.RoundStair Diagram Diagram.PlaneDiagram

noncomputable section

namespace LowDimensionalTopology.GridPicture

variable {n B : ℕ} {K : ℝ} {a b lev : ℤ → ℝ} {D D' : PlaneDiagram 1} {G : Grid.Diagram n}
  {i : Fin n}

/-- Pictures with at most one row more than `n` stay within the bound. -/
theorem crossingNumber_le_of_corners {N : ℕ} (h : IsCorners N K a b) (hD : IsPicture N a b lev D)
    (hN : N ≤ n + 1) (hB : pictureBound n ≤ B) : D.crossingNumber ≤ B := by
  have h₁ := hD.two_mul_crossingNumber_le fun q q' he => h.sep_fst q q' (by simp [he])
  have h₂ : (N - 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h₃ : n ^ 2 ≤ (n - 1) ^ 2 + 2 * n := by
    rcases n with - | m
    · simp
    · simp only [Nat.add_sub_cancel]
      nlinarith
  refine le_trans ?_ hB
  unfold pictureBound
  omega

namespace IsPairData

/-- At the level of a part that is neither of the two, every split level is a level of the data,
and only the two parts keep their own. -/
theorem exists_splitLevels_eq (h : IsPairData n K a b) (m : ℤ) :
    ∃ u : ℤ, splitLevels n lev (lev 0) m = lev u ∧ (Even u ↔ Even m) ∧
      ((2 * n : ℤ) ∣ u - (2 * n - 2) → (2 * (n + 1 : ℕ) : ℤ) ∣ m - 2 * n) ∧
      ((2 * n : ℤ) ∣ u - (2 * n - 4) → (2 * (n + 1 : ℕ) : ℤ) ∣ m - (2 * n - 4)) := by
  have h3 := h.three_le
  obtain ⟨r, j, r0, r1, rfl⟩ :
      ∃ r j : ℤ, 0 ≤ r ∧ r < 2 * (n + 1) ∧ m = r + j * (2 * ((n + 1 : ℕ) : ℤ)) := by
    refine ⟨m % (2 * ((n + 1 : ℕ) : ℤ)), m / (2 * ((n + 1 : ℕ) : ℤ)),
      Int.emod_nonneg _ (by omega), ?_, by rw [mul_comm (m / _), Int.emod_add_mul_ediv]⟩
    have := Int.emod_lt_of_pos m (show (0 : ℤ) < 2 * ((n + 1 : ℕ) : ℤ) by omega)
    omega
  have hev : Even (r + j * (2 * ((n + 1 : ℕ) : ℤ))) ↔ Even r := by simp [Int.even_add, parity_simps]
  have shiftj := Function.Periodic.int_mul (periodic_split n a b lev 0 0 (lev 0)).2.2 j r
  simp only [Int.cast_id] at shiftj
  rw [hev, shiftj, splitLevels_eq r0 (by simpa using r1)]
  have small : ∀ {u t : ℤ}, (2 * n : ℤ) ∣ u - t → |u - t| < 2 * n → u = t := fun d e =>
    sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd d e)
  have conv : ∀ {t : ℤ}, r = t →
      (2 * (n + 1 : ℕ) : ℤ) ∣ r + j * (2 * ((n + 1 : ℕ) : ℤ)) - t := fun e =>
    ⟨j, by rw [e]; ring⟩
  rcases (by omega : r = 2 * (n : ℤ) - 2 ∨ r ≤ 2 * n - 3 ∨ 2 * (n : ℤ) - 1 ≤ r) with g | g | g
  · refine ⟨0, by rw [if_pos g], ?_, fun d => ?_, fun d => ?_⟩
    · exact iff_of_true ⟨0, rfl⟩ ⟨n - 1, by omega⟩
    · have := small d (abs_lt.2 ⟨by omega, by omega⟩); omega
    · have := small d (abs_lt.2 ⟨by omega, by omega⟩); omega
  · refine ⟨r, by rw [if_neg (by omega), if_pos g], Iff.rfl, fun d => ?_, fun d => ?_⟩
    · have := small d (abs_lt.2 ⟨by omega, by omega⟩); omega
    · exact conv (small d (abs_lt.2 ⟨by omega, by omega⟩))
  · refine ⟨r - 2, by rw [if_neg (by omega), if_neg (by omega)], by simp [parity_simps],
      fun d => ?_, fun d => ?_⟩
    · exact conv (by have := small d (abs_lt.2 ⟨by omega, by omega⟩); omega)
    · have := small d (abs_lt.2 ⟨by omega, by omega⟩); omega

/-- **The hairpin.**  If the two parts leave the common row to one side, exchanging them costs one
kink and the passing of two parts without a common row. -/
theorem simplifiesWithin_exchange_of_turn (h : IsPairData n K a b)
    (hturn : b (n - 1) < b (n - 2) ↔ b (n - 1) < b 0)
    (hvh : ∀ q p, lev (2 * q) ≠ lev (2 * p + 1))
    (hext : (∀ m, ¬ (2 * n : ℤ) ∣ m - (2 * n - 4) → lev m < lev (2 * n - 4)) ∧
        (∀ m, ¬ (2 * n : ℤ) ∣ m - (2 * n - 2) → lev (2 * n - 2) < lev m) ∨
      (∀ m, ¬ (2 * n : ℤ) ∣ m - (2 * n - 4) → lev (2 * n - 4) < lev m) ∧
        (∀ m, ¬ (2 * n : ℤ) ∣ m - (2 * n - 2) → lev m < lev (2 * n - 2)))
    (hD : IsPicture n a b lev D) (hD' : IsPicture n (exchange n a (n - 2) (n - 1)) b lev D')
    (hB : pictureBound n ≤ B) : SimplifiesWithin (n + 3) B D D' := by
  have h3 := h.three_le
  obtain ⟨Ke, he⟩ := h.exists_isCorners_exchange
  obtain ⟨K₁, h₁⟩ := h.exists_isCorners_split (va := 3 / 2) (vb := 3) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨K₂, h₂⟩ := h.exists_isCorners_split (va := -2) (vb := 3) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨K₃, h₃⟩ := h.exists_isCorners_split (va := -2) (vb := 1) (by norm_num) (by norm_num)
    (by norm_num)
  have col : ∀ v : ℝ, splitColumns n a (-2) v n = v := fun v => by
    rw [splitColumns_eq (by omega) le_rfl, if_neg (by omega), if_pos rfl]
  have hadj : IsAdjacent (n + 1) K₃ (splitColumns n a (-2) 1) (splitRows n b) (n - 2) n := by
    refine ⟨h₃, by rw [col, h.place_zero]; norm_num, fun d => ?_, fun d => ?_⟩ <;>
    · have := Int.eq_zero_of_abs_lt_dvd d (abs_lt.2 ⟨by omega, by omega⟩)
      omega
  have h₄ := hadj.isCorners_exchange
  obtain ⟨E₁, hE₁⟩ := h.exists_split hvh (va := 3 / 2) (vb := 3) (by norm_num) (by norm_num)
    (by norm_num) (lev (2 * n - 2))
  obtain ⟨E₂, hE₂⟩ := h.exists_split hvh (va := -2) (vb := 3) (by norm_num) (by norm_num)
    (by norm_num) (lev (2 * n - 2))
  obtain ⟨E₃, hE₃⟩ := h.exists_split hvh (va := -2) (vb := 1) (by norm_num) (by norm_num)
    (by norm_num) (lev (2 * n - 2))
  obtain ⟨E₄, hE₄⟩ := h.exists_split hvh (va := -2) (vb := 1) (by norm_num) (by norm_num)
    (by norm_num) (lev 0)
  obtain ⟨E₅, hE₅⟩ := exists_isPicture (isLoose_of_isCorners h₄)
    (h.isLevels_split hvh (c := lev 0) _) (Nat.succ_pos n)
  obtain ⟨E₆, hE₆⟩ := exists_isPicture (isLoose_of_isCorners h₄)
    (h.isLevels_split hvh (c := lev (2 * n - 2)) _) (Nat.succ_pos n)
  have bd : ∀ {L A : ℤ → ℝ} {K' : ℝ} {E : PlaneDiagram 1}, IsCorners (n + 1) K' A (splitRows n b) →
      IsPicture (n + 1) A (splitRows n b) L E → E.crossingNumber ≤ B := fun hA hE =>
    crossingNumber_le_of_corners hA hE le_rfl hB
  have ord : ∀ q q', splitColumns n a (-2) 3 q < splitColumns n a (-2) 3 q' ↔
      splitColumns n a (-2) 1 q < splitColumns n a (-2) 1 q' := by
    have kind : ∀ r : ℤ, splitColumns n a (-2) 3 r = 3 ∧ splitColumns n a (-2) 1 r = 1 ∨
        splitColumns n a (-2) 3 r = splitColumns n a (-2) 1 r ∧
          (splitColumns n a (-2) 1 r ≤ 0 ∨ 10 ≤ splitColumns n a (-2) 1 r) := by
      intro r
      obtain ⟨u, j, u0, u1, rfl⟩ :
          ∃ u j : ℤ, 0 ≤ u ∧ u ≤ n ∧ r = u + ((n + 1 : ℕ) : ℤ) * j := by
        refine ⟨r % ((n + 1 : ℕ) : ℤ), r / ((n + 1 : ℕ) : ℤ), Int.emod_nonneg _ (by omega), ?_,
          (Int.emod_add_mul_ediv _ _).symm⟩
        have := Int.emod_lt_of_pos r (show (0 : ℤ) < ((n + 1 : ℕ) : ℤ) by omega)
        omega
      rw [add_mul_eq (periodic_split n a b lev (-2) 3 0).1,
        add_mul_eq (periodic_split n a b lev (-2) 1 0).1, splitColumns_eq u0 u1,
        splitColumns_eq u0 u1]
      rcases (by omega : u + 1 = n ∨ u = n ∨ u + 2 = n ∨ u + 2 < n) with g | g | g | g
      · rw [if_pos g, if_pos g]; exact Or.inr ⟨rfl, Or.inl (by norm_num)⟩
      · rw [if_neg (by omega), if_pos g, if_neg (by omega), if_pos g]; exact Or.inl ⟨rfl, rfl⟩
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), splitPlace,
          show u = (n : ℤ) - 2 by omega, if_pos le_rfl, sub_self, mul_zero]
        exact Or.inr ⟨rfl, Or.inl le_rfl⟩
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rcases h.place_far u0 g with ⟨e, -⟩ | ⟨e, -⟩
        · exact Or.inr ⟨rfl, Or.inl (by linarith)⟩
        · exact Or.inr ⟨rfl, Or.inr e⟩
    intro q q'
    rcases kind q with ⟨e, e'⟩ | ⟨e, k | k⟩ <;> rcases kind q' with ⟨f, f'⟩ | ⟨f, l | l⟩ <;>
      constructor <;> intro <;> linarith
  have hper' := (periodic_split n a b lev 0 0 (lev 0)).2.2
  have hvh' : ∀ q p, splitLevels n lev (lev 0) (2 * q) ≠ splitLevels n lev (lev 0) (2 * p + 1) := by
    intro q p
    obtain ⟨u, eu, pu, -, -⟩ := h.exists_splitLevels_eq (2 * q)
    obtain ⟨w, ew, pw, -, -⟩ := h.exists_splitLevels_eq (2 * p + 1)
    obtain ⟨u', rfl⟩ := pu.2 (even_two_mul q)
    obtain ⟨w', rfl⟩ := Int.not_even_iff_odd.1
      fun e => (by simp [parity_simps] : ¬ Even (2 * p + 1)) (pw.1 e)
    rw [eu, ew, ← two_mul]
    exact hvh u' w'
  have top : splitLevels n lev (lev 0) (2 * n) = lev (2 * n - 2) := h.splitLevels_last.2.1
  have low : splitLevels n lev (lev 0) (2 * ((n : ℤ) - 2)) = lev (2 * n - 4) := by
    rw [splitLevels_eq (by omega) (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1
    ring
  have away : ∀ k ∈ Finset.Icc (-3 : ℤ) 3,
      (∃ u, splitLevels n lev (lev 0) (2 * ((n : ℤ) - 2) + k) = lev u ∧
        ¬ (2 * n : ℤ) ∣ u - (2 * n - 2)) ∧
      ∃ u, splitLevels n lev (lev 0) (2 * (n : ℤ) + k) = lev u ∧
        ¬ (2 * n : ℤ) ∣ u - (2 * n - 4) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨u, eu, -, du, -⟩ := h.exists_splitLevels_eq (2 * ((n : ℤ) - 2) + k)
    obtain ⟨w, ew, -, -, dw⟩ := h.exists_splitLevels_eq (2 * (n : ℤ) + k)
    refine ⟨⟨u, eu, fun d => ?_⟩, w, ew, fun d => ?_⟩
    · have := Int.eq_zero_of_abs_lt_dvd (du d) (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    · have := Int.eq_zero_of_abs_lt_dvd (dw d) (abs_lt.2 ⟨by omega, by omega⟩)
      omega
  have apart : ¬ (2 * n : ℤ) ∣ 2 * n - 2 - (2 * n - 4) := fun d => by
    have := Int.eq_zero_of_abs_lt_dvd d (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  have hmid :
      splitLevels n lev (lev 0) (2 * ((n : ℤ) - 2)) ≠ splitLevels n lev (lev 0) (2 * n) := by
    rw [top, low]
    rcases hext with ⟨e, -⟩ | ⟨e, -⟩
    exacts [(e _ apart).ne', (e _ apart).ne]
  have hex : SimplifiesWithin (n + 2) B E₄ E₅ := by
    refine hadj.simplifiesWithin_exchange hper' hvh' hmid ?_ hE₄ hE₅ (bd h₃ hE₄) (bd h₄ hE₅)
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) -
    · rw [top]
      rcases hext with ⟨-, e⟩ | ⟨-, e⟩
      · refine Or.inr fun k hk => ?_
        obtain ⟨⟨w, ew, dw⟩, -⟩ := away k hk
        exact ew ▸ e w dw
      · refine Or.inl fun k hk => ?_
        obtain ⟨⟨w, ew, dw⟩, -⟩ := away k hk
        exact ew ▸ e w dw
    · rw [low]
      rcases hext with ⟨e, -⟩ | ⟨e, -⟩
      · refine Or.inl fun k hk => ?_
        obtain ⟨-, w, ew, dw⟩ := away k hk
        exact ew ▸ e w dw
      · refine Or.inr fun k hk => ?_
        obtain ⟨-, w, ew, dw⟩ := away k hk
        exact ew ▸ e w dw
  have s₁ : SimplifiesWithin 0 B D E₁ :=
    .of_planeIsotopic (h.planeIsotopic_join (by norm_num) (by norm_num) (by norm_num) hD hE₁)
      (crossingNumber_le_of_corners h.corners hD (by omega) hB)
  have s₂ : SimplifiesWithin 1 B E₁ E₂ :=
    .of_step (h.reidemeisterStep_loop hturn hE₁ hE₂) (bd h₁ hE₁) (bd h₂ hE₂)
  have s₃ : SimplifiesWithin 0 B E₂ E₄ :=
    .of_planeIsotopic ((planeIsotopic_of_same_order h₂ h₃ ord (fun _ _ => Iff.rfl) hE₂ hE₃).trans
      (h.planeIsotopic_relevel h₃ hvh hE₃ hE₄)) (bd h₂ hE₂)
  have s₄ : SimplifiesWithin 0 B E₅ D' :=
    .of_planeIsotopic ((h.planeIsotopic_relevel h₄ hvh hE₅ hE₆).trans
      (h.planeIsotopic_join_exchanged he h₄ hD' hE₆).symm) (bd h₄ hE₅)
  exact (((s₁.trans s₂).trans s₃).trans (hex.trans s₄)).mono (by omega) le_rfl

/-- **Exchanging the parts of pair data.** -/
theorem simplifiesWithin_exchange (h : IsPairData n K a b)
    (hvh : ∀ q p, lev (2 * q) ≠ lev (2 * p + 1))
    (hext : (∀ m, ¬ (2 * n : ℤ) ∣ m - (2 * n - 4) → lev m < lev (2 * n - 4)) ∧
        (∀ m, ¬ (2 * n : ℤ) ∣ m - (2 * n - 2) → lev (2 * n - 2) < lev m) ∨
      (∀ m, ¬ (2 * n : ℤ) ∣ m - (2 * n - 4) → lev (2 * n - 4) < lev m) ∧
        (∀ m, ¬ (2 * n : ℤ) ∣ m - (2 * n - 2) → lev m < lev (2 * n - 2)))
    (hD : IsPicture n a b lev D) (hD' : IsPicture n (exchange n a (n - 2) (n - 1)) b lev D')
    (hB : pictureBound n ≤ B) : SimplifiesWithin (n + 3) B D D' := by
  by_cases hturn : b (n - 1) < b (n - 2) ↔ b (n - 1) < b 0
  · exact h.simplifiesWithin_exchange_of_turn hturn hvh hext hD hD' hB
  · exact .of_planeIsotopic (h.planeIsotopic_exchange_of_straight hturn hvh hD hD')
      (crossingNumber_le_of_corners h.corners hD n.le_succ hB)

end IsPairData

/-- **The flip.**  Passing the column of a neighbouring part of the knot costs at most `n + 3`
steps. -/
theorem flipsWithin (hper : Function.minimalPeriod G.next i = n) (hi : (i : ℕ) = 0) (h3 : 3 ≤ n)
    (hB : pictureBound n ≤ B) : FlipsWithin (n + 3) B G i := by
  intro k q₁ E E' hk hq₁ hq hE hE' hEB hE'B
  have h₀ : ¬ (n : ℤ) ∣ q₁ := fun e => by
    have h := (Grid.Diagram.zpow_apply_eq_iff G.next i q₁ 0).2 (by simpa [hper] using e)
    rw [h] at hq₁
    simp [hi] at hq₁
  have hc := isCorners_sweep (G := G) hper (k := k) (by omega)
  have hc' := isCorners_sweep (G := G) hper (k := k + 1) hk
  obtain ⟨F, hF, i₀⟩ := exists_raised hc i.pos h₀ hE
  obtain ⟨F', hF', i₁⟩ := exists_raised hc' i.pos h₀ hE'
  suffices key : SimplifiesWithin (n + 3) B F F' from
    ((SimplifiesWithin.of_planeIsotopic (m := 0) i₀ hEB).trans (key.trans
      (SimplifiesWithin.of_planeIsotopic (m := 0) i₁.symm (i₁.crossingNumber_eq ▸ hE'B)))).mono
      (by omega) le_rfl
  have hex := exchange_sweepColumns hper hi hq₁ (G := G)
  have at₀ : ∀ (j : ℕ) (r : ℤ), (n : ℤ) ∣ r → sweepColumns G i j r = 1 / 2 + j := fun j r hr => by
    have e : (G.next ^ r) i = i := by
      simpa using (Grid.Diagram.zpow_apply_eq_iff G.next i r 0).2 (by simpa [hper] using hr)
    simp [sweepColumns, e, hi, sweepPlace]
  have at₁ : ∀ r : ℤ, (n : ℤ) ∣ r - q₁ → sweepColumns G i k r = 1 / 2 + (k + 1 : ℕ) ∧
      sweepColumns G i (k + 1) r = 1 / 2 + k := fun r hr => by
    have e : (G.next ^ r) i = (G.next ^ q₁) i :=
      (Grid.Diagram.zpow_apply_eq_iff G.next i r q₁).2 (by simpa [hper] using hr)
    simp [sweepColumns, e, hq₁, sweepPlace]
  have mult : ∀ {m t : ℤ}, (n : ℤ) ∣ t → ((2 * n : ℤ) ∣ m ↔ (2 * n : ℤ) ∣ m + 2 * t) := fun ht =>
    (dvd_add_left (mul_dvd_mul_left 2 ht)).symm
  have bound : ∀ {A A' L : ℤ → ℝ} {M : ℝ} {T : PlaneDiagram 1}, IsCorners n M A A' →
      IsPicture n A A' L T → T.crossingNumber ≤ B := fun hA hT =>
    crossingNumber_le_of_corners hA hT n.le_succ hB
  rcases hq with hq | hq
  · -- the part after the moving one
    have hp : IsPairData n n (fun q => sweepColumns G i k (q + 2))
        fun q => gridRows G i (q + 2) := by
      refine ⟨h3, isCorners_shift_index hc 2, ?_⟩
      have e₀ := at₀ k ((n : ℤ) - 2 + 2) (by simp)
      have e₁ := (at₁ ((n : ℤ) - 1 + 2) (by
        rw [show (n : ℤ) - 1 + 2 - q₁ = n - (q₁ - 1) by ring]; exact dvd_sub dvd_rfl hq)).1
      show sweepColumns G i k ((n : ℤ) - 1 + 2) = sweepColumns G i k ((n : ℤ) - 2 + 2) + 1
      rw [e₀, e₁]
      push_cast
      ring
    have hex' : exchange n (fun q => sweepColumns G i k (q + 2)) (n - 2) (n - 1) =
        fun q => sweepColumns G i (k + 1) (q + 2) := by
      funext q
      show _ = sweepColumns G i (k + 1) (q + 2)
      rw [← hex]
      simp only [exchange, classBump]
      congr 3
      · rw [show q - ((n : ℤ) - 2) = q + 2 - 0 - n by ring, dvd_sub_self_right]
      · rw [show q - ((n : ℤ) - 1) = q + 2 - q₁ + (q₁ - 1) - n by ring, dvd_sub_self_right,
          dvd_add_left hq]
    obtain ⟨T, hT⟩ := exists_isPicture ((isLoose_of_isCorners hc).shift_index 2)
      (lev := fun m => raisedLevel n q₁ (m + 2 * 2))
      ⟨fun m => by rw [add_right_comm, raisedLevel_add], fun q p _ => by
        rw [← mul_add, add_right_comm, ← mul_add]; exact raisedLevel_ne n q₁ _ _⟩ i.pos
    obtain ⟨T', hT'⟩ := exists_isPicture ((isLoose_of_isCorners hc').shift_index 2)
      (lev := fun m => raisedLevel n q₁ (m + 2 * 2))
      ⟨fun m => by rw [add_right_comm, raisedLevel_add], fun q p _ => by
        rw [← mul_add, add_right_comm, ← mul_add]; exact raisedLevel_ne n q₁ _ _⟩ i.pos
    have low : raisedLevel n q₁ (2 * n - 4 + 2 * 2) = -2 := by
      rw [show (2 * (n : ℤ) - 4 + 2 * 2) = 2 * n by ring, raisedLevel_two_mul,
        if_neg fun d => h₀ (by simpa using dvd_sub (dvd_refl (n : ℤ)) d), sweepLevel_two_mul,
        if_pos dvd_rfl]
    have top : raisedLevel n q₁ (2 * n - 2 + 2 * 2) = 2 := by
      rw [show (2 * (n : ℤ) - 2 + 2 * 2) = 2 * (n + 1) by ring, raisedLevel_two_mul, if_pos]
      rw [show (n : ℤ) + 1 - q₁ = n - (q₁ - 1) by ring]
      exact dvd_sub dvd_rfl hq
    have key := hp.simplifiesWithin_exchange (lev := fun m => raisedLevel n q₁ (m + 2 * 2))
      (fun q p => by rw [← mul_add, add_right_comm, ← mul_add]; exact raisedLevel_ne n q₁ _ _)
      (Or.inr ⟨fun m hm => low ▸ neg_two_lt_raisedLevel n q₁ fun d => hm (by
          rwa [show m - (2 * (n : ℤ) - 4) = m + 2 * 2 - 2 * n by ring, dvd_sub_self_right]),
        fun m hm => top ▸ raisedLevel_lt_two n fun d => hm (by
          rw [show m - (2 * (n : ℤ) - 2) = m + 2 * 2 - 2 * q₁ + 2 * (q₁ - 1) - 2 * n by ring,
            dvd_sub_self_right]
          exact (mult hq).1 d)⟩) hT (by rwa [hex']) hB
    exact ((SimplifiesWithin.of_planeIsotopic (m := 0) (hF.planeIsotopic_shift 2 hT)
      (bound hc hF)).trans (key.trans (SimplifiesWithin.of_planeIsotopic (m := 0)
        (hF'.planeIsotopic_shift 2 hT').symm
        (bound (isCorners_shift_index hc' 2) hT')))).mono (by omega) le_rfl
  · -- the part before the moving one
    have hp : IsPairData n n (fun q => sweepColumns G i (k + 1) (q + 1))
        fun q => gridRows G i (q + 1) := by
      refine ⟨h3, isCorners_shift_index hc' 1, ?_⟩
      have e₀ := at₀ (k + 1) ((n : ℤ) - 1 + 1) (by simp)
      have e₁ := (at₁ ((n : ℤ) - 2 + 1) (by
        rw [show (n : ℤ) - 2 + 1 - q₁ = n - (q₁ + 1) by ring]; exact dvd_sub dvd_rfl hq)).2
      show sweepColumns G i (k + 1) ((n : ℤ) - 1 + 1) =
        sweepColumns G i (k + 1) ((n : ℤ) - 2 + 1) + 1
      rw [e₀, e₁]
      push_cast
      ring
    have hex' : exchange n (fun q => sweepColumns G i (k + 1) (q + 1)) (n - 2) (n - 1) =
        fun q => sweepColumns G i k (q + 1) := by
      funext q
      simp only [← hex, exchange, classBump]
      rw [show q - ((n : ℤ) - 2) = q + 1 - q₁ + (q₁ + 1) - n by ring,
        show q - ((n : ℤ) - 1) = q + 1 - 0 - n by ring]
      simp only [dvd_sub_self_right, dvd_add_left hq]
      ring
    obtain ⟨T, hT⟩ := exists_isPicture ((isLoose_of_isCorners hc').shift_index 1)
      (lev := fun m => raisedLevel n q₁ (m + 2 * 1))
      ⟨fun m => by rw [add_right_comm, raisedLevel_add], fun q p _ => by
        rw [← mul_add, add_right_comm, ← mul_add]; exact raisedLevel_ne n q₁ _ _⟩ i.pos
    obtain ⟨T', hT'⟩ := exists_isPicture ((isLoose_of_isCorners hc).shift_index 1)
      (lev := fun m => raisedLevel n q₁ (m + 2 * 1))
      ⟨fun m => by rw [add_right_comm, raisedLevel_add], fun q p _ => by
        rw [← mul_add, add_right_comm, ← mul_add]; exact raisedLevel_ne n q₁ _ _⟩ i.pos
    have low : raisedLevel n q₁ (2 * n - 2 + 2 * 1) = -2 := by
      rw [show (2 * (n : ℤ) - 2 + 2 * 1) = 2 * n by ring, raisedLevel_two_mul,
        if_neg fun d => h₀ (by simpa using dvd_sub (dvd_refl (n : ℤ)) d), sweepLevel_two_mul,
        if_pos dvd_rfl]
    have top : raisedLevel n q₁ (2 * n - 4 + 2 * 1) = 2 := by
      rw [show (2 * (n : ℤ) - 4 + 2 * 1) = 2 * (n - 1) by ring, raisedLevel_two_mul, if_pos]
      rw [show (n : ℤ) - 1 - q₁ = n - (q₁ + 1) by ring]
      exact dvd_sub dvd_rfl hq
    have key := hp.simplifiesWithin_exchange (lev := fun m => raisedLevel n q₁ (m + 2 * 1))
      (fun q p => by rw [← mul_add, add_right_comm, ← mul_add]; exact raisedLevel_ne n q₁ _ _)
      (Or.inl ⟨fun m hm => top ▸ raisedLevel_lt_two n fun d => hm (by
          rw [show m - (2 * (n : ℤ) - 4) = m + 2 * 1 - 2 * q₁ + 2 * (q₁ + 1) - 2 * n by ring,
            dvd_sub_self_right]
          exact (mult hq).1 d),
        fun m hm => low ▸ neg_two_lt_raisedLevel n q₁ fun d => hm (by
          rwa [show m - (2 * (n : ℤ) - 2) = m + 2 * 1 - 2 * n by ring, dvd_sub_self_right])⟩)
      hT (by rwa [hex']) hB
    exact ((SimplifiesWithin.of_planeIsotopic (m := 0) (hF.planeIsotopic_shift 1 hT')
      (bound hc hF)).trans (key.symm.trans (SimplifiesWithin.of_planeIsotopic (m := 0)
        (hF'.planeIsotopic_shift 1 hT).symm
        (bound (isCorners_shift_index hc' 1) hT)))).mono (by omega) le_rfl

end LowDimensionalTopology.GridPicture
