/-
The Berge parameter of a lens space surgery from the least squares and the torsion numbers.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Glue.Unique

/-!
# The Berge parameter from the least squares

The torsion numbers of a lens space surgery are, in the half range `2 i ≤ p`, either all positive
or decreasing to zero.  The first case does not occur, as the cubic lattice has a characteristic
vector of norm the rank, and the second gives Greene's parameter.

## Main results

* `FarFloer.LensSpace.exists_zero_of_leastSquare`: some torsion number vanishes.
* `FarFloer.LensSpace.exists_isBergeParameter_of_leastSquare_eq`: the parameter.
-/

open Matrix Finset Greene

namespace FarFloer.LensSpace

variable {l : List ℤ} {p : ℕ} {N₀ a : ℤ} {T : ℕ → ℕ}

/-- The least squares of a surgery force a torsion number of the half range to vanish. -/
theorem exists_zero_of_leastSquare (hl : ∀ b ∈ l, (2 : ℤ) ≤ b) (hnum : num l = (p : ℤ))
    (hp : 2 ≤ p) (hN : Even (N₀ + num l + den l + 1))
    (h : ∀ i : ℕ, i ≤ p → leastSquare l (N₀ + 2 * a * i) =
      l.length + 1 - (2 * (i : ℚ) - p) ^ 2 / p + 8 * T (min i (p - i))) :
    ∃ i, 2 * i ≤ p ∧ T i = 0 := by
  obtain ⟨ν, ξ₀, hs, -⟩ := exists_hasShifts_of_leastSquare hl hnum hp hN h
  obtain ⟨hsym, htwo⟩ := isSymm_and_pos_chainMatrix hl
  have hdet : (chainMatrix l).det = (p : ℤ) := by rw [det_chainMatrix, hnum]
  obtain ⟨σ, w, hσ, hgram, -, hamb⟩ :=
    hs.exists_embedding hsym hdet hp fun z hz => zero_lt_two.trans_le (htwo z hz)
  have hwdet : (Matrix.of fun a b => perpForm σ (w a) (w b)).det = σ ⬝ᵥ σ := by
    rw [show (Matrix.of fun a b => perpForm σ (w a) (w b)) = chainMatrix l from Matrix.ext hgram,
      hdet, hσ]
  have hnorm : ∑ j, σ j ^ 2 = (p : ℤ) := hσ ▸ sum_congr rfl fun j _ => sq (σ j)
  have hle := sum_abs_le_sum_sq σ
  obtain ⟨d, hd⟩ := even_sum_sq_sub_sum_abs (σ := σ)
  rw [hnorm] at hle hd
  have hS : 0 ≤ ∑ j, |σ j| := sum_nonneg fun j _ => abs_nonneg (σ j)
  lift d to ℕ using (by omega) with d
  have hdp : 2 * d ≤ p := by omega
  let c : Fin (l.length + 1) → ℤ := fun j => if 0 ≤ σ j then -1 else 1
  have hc : ∀ j, c j = 1 ∨ c j = -1 := fun j => by simp only [c]; split_ifs <;> simp
  have hodd : ∀ j, Odd (c j) := fun j => by rcases hc j with e | e <;> simp [e]
  have hneg : c ⬝ᵥ σ = -∑ j, |σ j| := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [c]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hG := hamb d (by omega)
  rw [min_eq_left (by omega)] at hG
  have := (isLeast_norm_of_isGreatest_shift hwdet hσ (by omega) hdp hG).2
    ⟨c, hodd, by rw [hneg]; exact Int.modEq_iff_dvd.2 ⟨1, by linarith⟩, rfl⟩
  rw [(card_le_sum_sq_of_odd hodd).2.2 hc] at this
  exact ⟨d, hdp, by omega⟩

/-- **The Berge parameter of a lens space surgery.**  If along an affine labelling of the classes
the least squares are those of a surgery with symmetric torsion numbers `T` that are positive on
`2 i ≤ p` or decrease there to zero, then some `(p, k)` is on the Berge list and `q k² ≡ -1` for
one of the two denominators; with it come shifts along the class `k` of the string `l'` with
`q k² ≡ -1` for the denominator `q` of the reverse of `l'`. -/
theorem exists_isBergeParameter_of_leastSquare_eq (hl : ∀ b ∈ l, (2 : ℤ) ≤ b)
    (hnum : num l = (p : ℤ)) (hp : 2 ≤ p) (hN : Even (N₀ + num l + den l + 1))
    (hsymm : ∀ i : ℕ, i ≤ p → T (p - i) = T i)
    (h : ∀ i : ℕ, i ≤ p → leastSquare l (N₀ + 2 * a * i) =
      l.length + 1 + 8 * T i - (2 * (i : ℚ) - p) ^ 2 / p)
    (hT : (∀ i, 2 * i ≤ p → 0 < T i) ∨ (AntitoneOn T {i | 2 * i ≤ p} ∧ T (p / 2) = 0)) :
    ∃ k, IsBergeParameter p k ∧
      ((p : ℤ) ∣ den l * k ^ 2 + 1 ∨ (p : ℤ) ∣ den l.reverse * k ^ 2 + 1) ∧
      ∃ (l' : List ℤ) (ν ξ : Fin l'.length → ℤ), (l' = l ∨ l' = l.reverse) ∧
        (p : ℤ) ∣ den l'.reverse * k ^ 2 + 1 ∧ HasShifts (chainMatrix l') p ν ξ (fun i => T (min i (p / 2))) ∧
        firstPairing l' ν = k := by
  have hmin : ∀ i, i ≤ p → T (min (min i (p - i)) (p / 2)) = T i := fun i hi => by
    rw [min_eq_left (by omega)]
    rcases le_total i (p - i) with e | e
    · rw [min_eq_left e]
    · rw [min_eq_right e, hsymm i hi]
  have h' : ∀ i : ℕ, i ≤ p → leastSquare l (N₀ + 2 * a * i) =
      l.length + 1 - (2 * (i : ℚ) - p) ^ 2 / p +
        8 * (fun i => T (min i (p / 2))) (min i (p - i)) := fun i hi => by
    simp only [hmin i hi, h i hi]
    ring
  obtain ⟨i₀, hi₀, h₀⟩ := exists_zero_of_leastSquare (T := fun i => T (min i (p / 2))) hl hnum hp hN
    h'
  have h₀' : T i₀ = 0 := by rwa [min_eq_left (by omega)] at h₀
  obtain ⟨hanti, hzero⟩ := hT.resolve_left fun hpos => absurd h₀' (hpos i₀ hi₀).ne'
  have hV : Antitone fun i => T (min i (p / 2)) := fun i j hij =>
    hanti (show 2 * min i (p / 2) ≤ p by omega) (show 2 * min j (p / 2) ≤ p by omega)
      (min_le_min_right _ hij)
  have hex : ∃ i, (fun i => T (min i (p / 2))) i = 0 :=
    ⟨p / 2, by simp only [min_self, hzero]⟩
  obtain ⟨l', ν, ξ, hl', hs, hk, hdvd⟩ := exists_hasShifts_bergeParameter hl hnum hp hN hV
    ⟨Nat.find_spec hex, fun i hi => Nat.find_min' hex hi⟩ h'
  refine ⟨firstPairing l' ν, hk, ?_, l', ν, ξ, hl', hdvd, hs, rfl⟩
  rcases hl' with rfl | rfl
  · exact Or.inr hdvd
  · rw [List.reverse_reverse] at hdvd
    exact Or.inl hdvd

end FarFloer.LensSpace
