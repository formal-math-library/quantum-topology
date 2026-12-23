/-
A commutation of a pictured grid diagram costs at most one step more than the grid number.
-/
import Canon.Diagram.MoveBound.Proofs.GridExchange
import Canon.Diagram.MoveBound.Proofs.SimplifiesTransposed
import Canon.Diagram.MoveBound.Proofs.Transfers
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.GridData

/-!
# Commutations as transfers of pictures

A commutation of two columns is an exchange of two neighbouring vertical parts: the part that
contains an end of the other is lifted above it first, which keeps every crossing.  A commutation
of two rows is one of two columns after the half turn, which transposes pictures.

## Main results

* `LowDimensionalTopology.transfers_of_isCommutation`: a commutation transfers within `n + 1` steps.
-/

open Grid Grid.RoundStair Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology

open GridPicture

variable {n : ℕ} {G G' : Grid.Diagram n} {i j : Fin n} {B : ℕ}

/-- Two pairs `b, a` and `d, c` that are not interleaved: four different members, both or no
member of a pair between those of the other, and not each pair between the members of the other. -/
theorem onOneArc_cases {a b c d : Fin n} (h : Grid.Diagram.OnOneArc a b c d) :
    (b ≠ c ∧ a ≠ d) ∧
      ((d < b ∧ b < c ∨ c < b ∧ b < d) ↔ (d < a ∧ a < c ∨ c < a ∧ a < d)) ∧
      ((b < d ∧ d < a ∨ a < d ∧ d < b) ↔ (b < c ∧ c < a ∨ a < c ∧ c < b)) ∧
      ¬ ((d < b ∧ b < c ∨ c < b ∧ b < d) ∧ (b < d ∧ d < a ∨ a < d ∧ d < b)) := by
  simp only [Grid.Diagram.OnOneArc, Grid.InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at *
  omega

/-- **The lifted part.**  Of two vertical parts `0` and `k` that are not interleaved, one is lifted
above all others, so that it is higher than all parts near an end of the other between its own. -/
theorem exists_liftedLevels {b : ℤ → ℝ} {k : ℤ} (hk : ¬ (n : ℤ) ∣ k - 0)
    (hsucc : ¬ (n : ℤ) ∣ k - (0 + 1)) (hpred : ¬ (n : ℤ) ∣ 0 - (k + 1))
    (h₀ : Strictly (b (0 + 1)) (b k) (b (k + 1)) → Strictly (b 0) (b k) (b (k + 1)))
    (h₁ : Strictly (b (k + 1)) (b 0) (b (0 + 1)) → Strictly (b k) (b 0) (b (0 + 1)))
    (hexcl : ¬ (Strictly (b 0) (b k) (b (k + 1)) ∧ Strictly (b k) (b 0) (b (0 + 1)))) :
    ∃ lev : ℤ → ℝ, (∀ m, lev (m + 2 * n) = lev m) ∧
      (∀ q p, 0 < lev (2 * q) - lev (2 * p + 1)) ∧ lev (2 * 0) ≠ lev (2 * k) ∧
      ∀ i j, (i = k ∧ j = 0 ∨ i = 0 ∧ j = k) →
        (Strictly (b j) (b i) (b (i + 1)) ∨ Strictly (b (j + 1)) (b i) (b (i + 1))) →
        (∀ m ∈ Finset.Icc (-3 : ℤ) 3, lev (2 * j + m) < lev (2 * i)) ∨
          ∀ m ∈ Finset.Icc (-3 : ℤ) 3, lev (2 * i) < lev (2 * j + m) := by
  classical
  obtain ⟨e, he, he', hek⟩ : ∃ e : ℤ,
      (Strictly (b 0) (b k) (b (k + 1)) → e = k) ∧ (Strictly (b k) (b 0) (b (0 + 1)) → e = 0) ∧
        (e = 0 ∨ e = k) := by
    by_cases g : Strictly (b 0) (b k) (b (k + 1))
    · exact ⟨k, fun _ => rfl, fun g' => absurd ⟨g, g'⟩ hexcl, Or.inr rfl⟩
    · exact ⟨0, fun g' => absurd g' g, fun _ => rfl, Or.inl rfl⟩
  let lev : ℤ → ℝ := fun m => if (2 * n : ℤ) ∣ m - 2 * e then 2 else gridLevel m
  have hodd : ∀ p, lev (2 * p + 1) = 0 := fun p => by
    have h2 : ¬ (2 * n : ℤ) ∣ 2 * p + 1 - 2 * e := fun ⟨c, hc⟩ => by
      rw [mul_assoc] at hc
      omega
    simp [lev, h2, gridLevel_two_mul_add_one]
  have heven : ∀ q, lev (2 * q) = if (n : ℤ) ∣ q - e then 2 else 1 := fun q => by
    simp [lev, gridLevel_two_mul, ← mul_sub, mul_dvd_mul_iff_left]
  refine ⟨lev, fun m => by simp [lev, add_sub_right_comm, gridLevel_add_two_mul], fun q p => ?_,
    ?_, fun i j hij hend => ?_⟩
  · rw [hodd, heven]
    split_ifs <;> norm_num
  · rw [heven, heven]
    rcases hek with rfl | rfl <;> simpa using hk
  · have hi : i = e ∧ ¬ (n : ℤ) ∣ j - e ∧ ¬ (n : ℤ) ∣ j + 1 - e ∧ ¬ (n : ℤ) ∣ j - 1 - e := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl := he (hend.elim id h₀)
        exact ⟨rfl, fun g => hk (dvd_sub_comm.1 g), fun g => hsucc (dvd_sub_comm.1 g),
          fun g => hpred (by rwa [show 0 - (e + 1) = 0 - 1 - e by ring])⟩
      · obtain rfl := he' (hend.elim id h₁)
        exact ⟨rfl, hk, fun g => hpred (dvd_sub_comm.1 (by simpa using g)),
          fun g => hsucc (by simpa [sub_sub] using g)⟩
    obtain ⟨rfl, t₀, t₁, t₂⟩ := hi
    refine Or.inl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [heven i, if_pos (by simp)]
    obtain ⟨u, rfl | rfl⟩ : ∃ u : ℤ, m = 2 * u ∨ m = 2 * u + 1 := ⟨m / 2, by omega⟩
    · rw [← mul_add, heven, if_neg]
      · norm_num
      rcases (by omega : u = -1 ∨ u = 0 ∨ u = 1) with rfl | rfl | rfl
      · simpa [← sub_eq_add_neg] using t₂
      · simpa using t₀
      · exact t₁
    · rw [← add_assoc, ← mul_add, hodd]
      norm_num

/-- **A commutation of two columns.** -/
theorem transfers_of_swap_columns (hij : (j : ℕ) = i + 1)
    (harc : Grid.Diagram.OnOneArc (G.O i) (G.X i) (G.O j) (G.X j))
    (hO : G'.O = G.O * Equiv.swap i j) (hX : G'.X = G.X * Equiv.swap i j)
    (hB : pictureBound n ≤ B) : Transfers (n + 1) B G G' := by
  intro D hD
  obtain ⟨hper, E, hE, hiso⟩ := hD.isPicture i
  obtain ⟨k, hk⟩ := exists_zpow_eq hper j
  obtain ⟨⟨n₁, n₂⟩, hmem, hmem', hexcl⟩ := onOneArc_cases harc
  obtain ⟨ea, eb⟩ := gridColumns_swap hper hij hk hO hX
  have hper' := minimalPeriod_swap hper hO hX
  set a := gridColumns G i with ha
  set b := gridRows G i with hb
  -- the rows at the four ends
  have b0 : b 0 = 1 / 2 + ((G.X i : ℕ) : ℝ) := by simp [hb, gridRows, Grid.Diagram.cornerY]
  have b1 : b (0 + 1) = 1 / 2 + ((G.O i : ℕ) : ℝ) := by
    rw [hb, gridRows_add_one]
    simp
  have bk : b k = 1 / 2 + ((G.X j : ℕ) : ℝ) := by simp [hb, gridRows, Grid.Diagram.cornerY, hk]
  have bk1 : b (k + 1) = 1 / 2 + ((G.O j : ℕ) : ℝ) := by rw [hb, gridRows_add_one, hk]
  have hcor : IsCorners n n a b := isCorners_grid hper
  have hsucc : ¬ (n : ℤ) ∣ k - (0 + 1) := fun e => by
    have := IsPassing.congr_of_dvd hcor.periodic_snd e
    rw [bk, b1] at this
    exact n₂ (Fin.ext (by exact_mod_cast (by linarith : ((G.O i : ℕ) : ℝ) = (G.X j : ℕ))))
  have hpred : ¬ (n : ℤ) ∣ 0 - (k + 1) := fun e => by
    have := IsPassing.congr_of_dvd hcor.periodic_snd e
    rw [b0, bk1] at this
    exact n₁ (Fin.ext (by exact_mod_cast (by linarith : ((G.X i : ℕ) : ℝ) = (G.O j : ℕ))))
  have hadj : IsAdjacent n n a b 0 k := ⟨hcor, by
    simp [ha, gridColumns, Grid.Diagram.cornerX, hk, hij]
    ring, hsucc, hpred⟩
  have hlt : ∀ {x y : Fin n}, 1 / 2 + ((x : ℕ) : ℝ) < 1 / 2 + ((y : ℕ) : ℝ) ↔ x < y := by
    intro x y
    simp
  obtain ⟨lev, hlper, hvh, hmid, hends⟩ := exists_liftedLevels (n := n) (b := b)
    hadj.isPassing.not_dvd hsucc hpred
    (by simpa only [Strictly, b0, b1, bk, bk1, hlt] using hmem.2)
    (by simpa only [Strictly, b0, b1, bk, bk1, hlt] using hmem'.2)
    (by simpa only [Strictly, b0, b1, bk, bk1, hlt] using hexcl)
  have hrel : ∀ q p, 0 < (gridLevel (2 * q) - gridLevel (2 * p + 1)) *
      (lev (2 * q) - lev (2 * p + 1)) := fun q p =>
    mul_pos (by simp [gridLevel_two_mul, gridLevel_two_mul_add_one]) (hvh q p)
  obtain ⟨E₁, hE₁, hiso₁⟩ := hE.exists_relevel hcor
    ⟨hlper, fun q p _ => (sub_ne_zero.1 (hvh q p).ne')⟩ hrel
  obtain ⟨D₁, hD₁⟩ := exists_isPicture
    (isLoose_of_isCorners hadj.isCorners_exchange) (lev := lev)
    ⟨hlper, fun q p _ => (sub_ne_zero.1 (hvh q p).ne')⟩ i.pos
  obtain ⟨D', hD', hiso'⟩ := hD₁.exists_relevel hadj.isCorners_exchange
    (isLevels_gridLevel n _ _) fun q p => by rw [mul_comm]; exact hrel q p
  have hpic : IsPictured G' D' := ⟨j, hper', by rwa [ea, eb]⟩
  refine ⟨D', hpic, ?_⟩
  have hc : E₁.crossingNumber ≤ B := by
    rw [(hiso.trans hiso₁).crossingNumber_eq]
    exact (crossingNumber_le_pictureBound hD).trans hB
  have hc' : D₁.crossingNumber ≤ B := by
    rw [← hiso'.crossingNumber_eq]
    exact (crossingNumber_le_pictureBound hpic).trans hB
  have key := hadj.simplifiesWithin_exchange hlper (fun q p => sub_ne_zero.1 (hvh q p).ne') hmid
    hends hE₁ hD₁ hc hc'
  simpa only [zero_add, add_zero] using ((SimplifiesWithin.of_planeIsotopic (m := 0)
    (hiso.trans hiso₁) ((crossingNumber_le_pictureBound hD).trans hB)).trans key).trans
    (SimplifiesWithin.of_planeIsotopic (m := 0) hiso' hc')

/-- Transfers between diagrams after the half turn are transfers between the diagrams. -/
theorem Transfers.of_halfTurn {m : ℕ} (h : Transfers m B G.halfTurn G'.halfTurn)
    (hB : pictureBound n ≤ B) : Transfers m B G G' := by
  intro D hD
  obtain ⟨E, hE, -⟩ := hD.exists_transposed
  obtain ⟨E', hE', hs⟩ := h E hE
  obtain ⟨D₂, hD₂, hiso⟩ := hE.exists_transposed
  obtain ⟨D', hD', hiso'⟩ := hE'.exists_transposed
  rw [show G.halfTurn.halfTurn = G from rfl] at hD₂
  rw [show G'.halfTurn.halfTurn = G' from rfl] at hD'
  refine ⟨D', hD', ?_⟩
  have c₀ : (transposed E).crossingNumber ≤ B := by
    rw [crossingNumber_transposed]
    exact (crossingNumber_le_pictureBound hE).trans hB
  have c₁ : (transposed E').crossingNumber ≤ B := by
    rw [crossingNumber_transposed]
    exact (crossingNumber_le_pictureBound hE').trans hB
  simpa only [zero_add, add_zero] using ((SimplifiesWithin.of_planeIsotopic (m := 0)
    ((hD.planeIsotopic hD₂).trans hiso.symm) ((crossingNumber_le_pictureBound hD).trans hB)).trans
    hs.transposed).trans (SimplifiesWithin.of_planeIsotopic (m := 0) hiso' c₁)

/-- **A commutation transfers within `n + 1` steps.** -/
theorem transfers_of_isCommutation (hB : pictureBound n ≤ B) (h : G.IsCommutation G') :
    Transfers (n + 1) B G G' := by
  rcases h with ⟨i, j, hij, hj, harc, hO, hX⟩ | ⟨i, j, hij, hj, harc, hO, hX⟩
  · exact transfers_of_swap_columns (by rw [Fin.lt_def] at hij; omega) harc hO hX hB
  · have hij' : (j : ℕ) = i + 1 := by rw [Fin.lt_def] at hij; omega
    have hO' : G'.halfTurn.O = G.halfTurn.O * Equiv.swap i j := by
      simp [Grid.Diagram.halfTurn, hX, Equiv.swap_inv]
    have hX' : G'.halfTurn.X = G.halfTurn.X * Equiv.swap i j := by
      simp [Grid.Diagram.halfTurn, hO, Equiv.swap_inv]
    have harc' : Grid.Diagram.OnOneArc (G.halfTurn.O i) (G.halfTurn.X i) (G.halfTurn.O j)
        (G.halfTurn.X j) := by
      show Grid.Diagram.OnOneArc (G.X.symm i) (G.O.symm i) (G.X.symm j) (G.O.symm j)
      simp only [Grid.Diagram.OnOneArc, Grid.InOpenArc, Fin.lt_def] at harc ⊢
      omega
    exact (transfers_of_swap_columns hij' harc' hO' hX' hB).of_halfTurn hB

end LowDimensionalTopology
