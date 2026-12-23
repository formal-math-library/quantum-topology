/-
Gates in a told column.
-/
import Canon.Lemmas.FerromagneticPoint.HalfDiscs

/-!
# Gates in a told column

A gap in a told column is a gate if, up to a certain distance, the bonds on its two sides balance
each other: at every scale the logarithms of the two likelihood ratios are near opposite values of
a given path.  The probability of a gate does not depend on its place.

## Main definitions

* `ComparisonTheorems.RandomBond.rightRatio`, `ComparisonTheorems.RandomBond.leftRatio`,
  `ComparisonTheorems.RandomBond.lowerRatio`: likelihood ratios from more and more bonds.
* `ComparisonTheorems.RandomBond.gate`: the wrong bonds for which a gap is a gate.

## Main results

* `ComparisonTheorems.RandomBond.add_cut_mem_gate`: gates do not depend on the spins.
* `ComparisonTheorems.RandomBond.sum_gate_mem`: the probability of a gate.
-/

open Finset Real
open scoped Classical
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

section Turns

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {ends : E → V × V} {p : E → ℝ}
  {K U : Set V} {S : Set E} {σ : V → ZMod 2}

/-- The likelihood ratio depends on the bonds that are seen. -/
theorem dependsOn_toldRatio (S : Set E) (K U : Set V) :
    DependsOn (toldRatio ends (seen p S) K U) S := fun _ _ hc =>
  congrArg₂ (· / ·) (dependsOn_toldWeight S K fun e he => congrArg (· + _) (hc e he))
    (dependsOn_toldWeight S K hc)

/-- Spins that are not told do not matter. -/
theorem toldRatio_add_cut (hσ : ∀ v ∈ K, v ∈ touched ends S → σ v = 0) (c : E → ZMod 2) :
    toldRatio ends (seen p S) K U (c + cut ends σ) = toldRatio ends (seen p S) K U c := by
  -- the spins that are told are not turned
  have h1 : ∀ v ∈ touched ends S, Kᶜ.indicator σ v = σ v := fun v hv => by
    by_cases hvK : v ∈ K
    · rw [hσ v hvK hv, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hvK)]
    · exact Set.indicator_of_mem hvK σ
  have h2 : ∀ v ∈ K, Kᶜ.indicator σ v = 0 := fun v hv =>
    Set.indicator_of_notMem (Set.notMem_compl_iff.2 hv) σ
  rw [dependsOn_toldRatio S K U (y := c + cut ends (Kᶜ.indicator σ)) fun e he => by
    rw [Pi.add_apply, Pi.add_apply, cut_apply, cut_apply, h1 _ ⟨e, he, .inl rfl⟩,
      h1 _ ⟨e, he, .inr rfl⟩]]
  rw [toldRatio, toldRatio, add_right_comm, toldWeight_add h2, toldWeight_add h2]

/-- Turning the part `U` of the told spins. -/
theorem toldRatio_add_cut_eq_inv (hσ : ∀ v ∈ K, v ∈ touched ends S → σ v = U.indicator 1 v)
    (c : E → ZMod 2) :
    toldRatio ends (seen p S) K U (c + cut ends σ) = (toldRatio ends (seen p S) K U c)⁻¹ := by
  have h1 : c + cut ends σ = c + border ends U + cut ends (σ + U.indicator 1) := by
    rw [map_add, ← add_assoc, add_right_comm c, ← border, border_add_border]
  rw [h1, toldRatio_add_cut fun v hv hv' => by
    rw [Pi.add_apply, hσ v hv hv', CharTwo.add_self_eq_zero], toldRatio, toldRatio,
    border_add_border, inv_div]

end Turns

/-- The likelihood ratios of the two parts of a column with a gap, from the bonds to its right. -/
noncomputable def rightRatio (L i j : ℕ) [NeZero L] (q : ℝ) (s : ℕ → ℕ)
    (c : ZMod L × ZMod L × Fin 2 → ZMod 2) (k : ℕ) : ℝ :=
  toldRatio (edgeFaces L) (seen (fun _ => q) (rightDisc L i j (s k))) (column L i) (above L i j) c

/-- The likelihood ratios of the two parts of a column with a gap, from the bonds to its left. -/
noncomputable def leftRatio (L i j : ℕ) [NeZero L] (q : ℝ) (s : ℕ → ℕ)
    (c : ZMod L × ZMod L × Fin 2 → ZMod 2) (k : ℕ) : ℝ :=
  toldRatio (edgeFaces L) (seen (fun _ => q) (leftDisc L i j (s k))) (column L i) (above L i j) c

/-- The likelihood ratios of the two parts of the upper side of a box, from the bonds below the gap
in its middle. -/
noncomputable def lowerRatio (L n : ℕ) [NeZero L] (q : ℝ) (s : ℕ → ℕ)
    (c : ZMod L × ZMod L × Fin 2 → ZMod 2) (k : ℕ) : ℝ :=
  toldRatio (edgeFaces L) (seen (fun _ => q) (lowerDisc L n (s k))) (box L 0 (2 * n + 1) n n)
    (box L 0 n n n) c

/-- The logarithms of a sequence are near a path up to the time `k`. -/
def IsNear (C : ℝ) (ψ : ℕ → ℝ) (k : ℕ) (r : ℕ → ℝ) : Prop :=
  ∀ m ≤ k, |log (r m) - ψ m| ≤ C

/-- The wrong bonds for which the gap above the face `(i, j)` is a gate up to the scale `k`. -/
def gate (L i j : ℕ) [NeZero L] (q : ℝ) (s : ℕ → ℕ) (C : ℝ) (ψ : ℕ → ℝ) (k : ℕ) :
    Set (ZMod L × ZMod L × Fin 2 → ZMod 2) :=
  {c | IsNear C ψ k (rightRatio L i j q s c) ∧ IsNear C (-ψ) k (leftRatio L i j q s c) ∨
    IsNear C (-ψ) k (rightRatio L i j q s c) ∧ IsNear C ψ k (leftRatio L i j q s c)}

section Gates

variable {L i j n k : ℕ} [NeZero L] {q C : ℝ} {s : ℕ → ℕ} {ψ : ℕ → ℝ}
  {c c' : ZMod L × ZMod L × Fin 2 → ZMod 2}

/-- The inverse numbers are near the opposite path. -/
theorem isNear_inv {r : ℕ → ℝ} : IsNear C ψ k r⁻¹ ↔ IsNear C (-ψ) k r :=
  forall₂_congr fun m _ => by
    rw [Pi.inv_apply, log_inv, Pi.neg_apply, ← abs_neg]
    ring_nf

/-- A path up to the time `k`. -/
theorem isNear_congr {r r' : ℕ → ℝ} (h : ∀ m ≤ k, r m = r' m) :
    IsNear C ψ k r ↔ IsNear C ψ k r' :=
  forall₂_congr fun m hm => by rw [h m hm]

omit [NeZero L] in
/-- Larger discs. -/
theorem rightDisc_mono (L i j : ℕ) : Monotone (rightDisc L i j) := fun _ _ h =>
  Set.sdiff_subset_sdiff_left (inside_mono fun _ hv => by rw [mem_box] at *; omega)

omit [NeZero L] in
/-- Larger discs. -/
theorem leftDisc_mono (L i j : ℕ) : Monotone (leftDisc L i j) := fun _ _ h =>
  Set.sdiff_subset_sdiff_left (inside_mono fun _ hv => by rw [mem_box] at *; omega)

/-- Gates are found with the bonds near the gap. -/
theorem mem_gate_congr (hs : Monotone s)
    (h : ∀ e ∈ rightDisc L i j (s k) ∪ leftDisc L i j (s k), c e = c' e) :
    c ∈ gate L i j q s C ψ k ↔ c' ∈ gate L i j q s C ψ k := by
  have h1 : ∀ m ≤ k, rightRatio L i j q s c m = rightRatio L i j q s c' m := fun m hm =>
    dependsOn_toldRatio _ _ _ fun e he => h e (.inl (rightDisc_mono L i j (hs hm) he))
  have h2 : ∀ m ≤ k, leftRatio L i j q s c m = leftRatio L i j q s c' m := fun m hm =>
    dependsOn_toldRatio _ _ _ fun e he => h e (.inr (leftDisc_mono L i j (hs hm) he))
  simp only [gate, Set.mem_ofPred_eq, isNear_congr h1, isNear_congr h2]

/-- **Gates do not depend on the spins**, if the spins on either part of the column are told up to a
sign. -/
theorem add_cut_mem_gate {σ : ZMod L × ZMod L → ZMod 2} {a b : ZMod 2} (hs : Monotone s)
    (h : ∀ v ∈ box L (i - s k) (i + s k) (j + 1 - s k) (j + s k), v.1.val = i →
      σ v = if j < v.2.val then a else b) :
    c + cut (edgeFaces L) σ ∈ gate L i j q s C ψ k ↔ c ∈ gate L i j q s C ψ k := by
  -- a common sign of all spins does not matter
  obtain ⟨τ, hτ⟩ : ∃ τ : ZMod L × ZMod L → ZMod 2, ∀ v, τ v = σ v + b := ⟨_, fun _ => rfl⟩
  have h1 : cut (edgeFaces L) σ = cut (edgeFaces L) τ := funext fun e => by
    rw [cut_apply, cut_apply, hτ, hτ]
    linear_combination -CharTwo.add_self_eq_zero b
  have h2 : ∀ m ≤ k, ∀ v, v ∈ touched (edgeFaces L) (rightDisc L i j (s m)) ∨
      v ∈ touched (edgeFaces L) (leftDisc L i j (s m)) →
        v ∈ box L (i - s k) (i + s k) (j + 1 - s k) (j + s k) := fun m hm v hv => by
    have := hs hm
    rcases hv with ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl | rfl⟩
    · have := he.1.1; rw [mem_box] at *; omega
    · have := he.1.2; rw [mem_box] at *; omega
    · have := he.1.1; rw [mem_box] at *; omega
    · have := he.1.2; rw [mem_box] at *; omega
  rcases eq_or_ne a b with rfl | hab
  · have h3 : ∀ v ∈ column L i, v ∈ box L (i - s k) (i + s k) (j + 1 - s k) (j + s k) → τ v = 0 :=
      fun v hv hv' => by rw [hτ, h v hv' hv, ite_self, CharTwo.add_self_eq_zero]
    have h4 : ∀ m ≤ k, rightRatio L i j q s (c + cut (edgeFaces L) σ) m =
        rightRatio L i j q s c m := fun m hm =>
      h1 ▸ toldRatio_add_cut (fun v hv hv' => h3 v hv (h2 m hm v (.inl hv'))) c
    have h5 : ∀ m ≤ k, leftRatio L i j q s (c + cut (edgeFaces L) σ) m =
        leftRatio L i j q s c m := fun m hm =>
      h1 ▸ toldRatio_add_cut (fun v hv hv' => h3 v hv (h2 m hm v (.inr hv'))) c
    simp only [gate, Set.mem_ofPred_eq, isNear_congr h4, isNear_congr h5]
  · have h3 : ∀ v ∈ column L i, v ∈ box L (i - s k) (i + s k) (j + 1 - s k) (j + s k) →
        τ v = (above L i j).indicator 1 v := fun v hv hv' => by
      have h4 : ∀ a b : ZMod 2, a ≠ b → a + b = 1 := by decide
      rw [hτ, h v hv' hv]
      split_ifs with h5
      · rw [Set.indicator_of_mem (show v ∈ above L i j from ⟨hv, h5⟩), h4 a b hab, Pi.one_apply]
      · rw [Set.indicator_of_notMem fun h6 => h5 h6.2, CharTwo.add_self_eq_zero]
    have h4 : ∀ m ≤ k, rightRatio L i j q s (c + cut (edgeFaces L) σ) m =
        (rightRatio L i j q s c)⁻¹ m := fun m hm =>
      h1 ▸ toldRatio_add_cut_eq_inv (fun v hv hv' => h3 v hv (h2 m hm v (.inl hv'))) c
    have h5 : ∀ m ≤ k, leftRatio L i j q s (c + cut (edgeFaces L) σ) m =
        (leftRatio L i j q s c)⁻¹ m := fun m hm =>
      h1 ▸ toldRatio_add_cut_eq_inv (fun v hv hv' => h3 v hv (h2 m hm v (.inr hv'))) c
    simp only [gate, Set.mem_ofPred_eq, isNear_congr h4, isNear_congr h5, isNear_inv, neg_neg]
    exact or_comm

omit [NeZero L] in
/-- The bonds on the two sides of a column. -/
theorem disjoint_disc (L i j n : ℕ) : Disjoint (rightDisc L i j n) (leftDisc L i j n) := by
  refine Set.disjoint_left.2 fun e he he' => he.2 ?_
  have h1 := he.1
  have h2 := he'.1
  simp only [inside, Set.mem_ofPred_eq, mem_box, column] at *
  omega

/-- **The probability of a gate** does not depend on its place. -/
theorem sum_gate_mem {L' : ℕ} [NeZero L'] (hq : 0 < q ∧ q < 1) (hs : Monotone s) (hn : s k ≤ n)
    (hL' : 2 * n + 3 ≤ L') (hi : n ≤ i) (hi' : i + n + 2 ≤ L) (hj : n ≤ j + 1)
    (hj' : j + n + 3 ≤ L) : ∑ c with c ∈ gate L i j q s C ψ k, noise (fun _ => q) c ∈
      Set.Icc (nearProb (noise fun _ => q) (lowerRatio L' n q s) C ψ k *
        nearProb (noise fun _ => q) (lowerRatio L' n q s) C (-ψ) k)
      (2 * (nearProb (noise fun _ => q) (lowerRatio L' n q s) C ψ k *
        nearProb (noise fun _ => q) (lowerRatio L' n q s) C (-ψ) k)) := by
  have h0 : ∀ m, s (min m k) ≤ n := fun m => (hs (min_le_right m k)).trans hn
  -- one side of the column
  have h1 : ∀ φ, noiseMean (fun _ => q) (fun c => if IsNear C φ k (rightRatio L i j q s c) then 1
      else 0) = nearProb (noise fun _ => q) (lowerRatio L' n q s) C φ k := fun φ => by
    have h2 := noiseMean_rightDisc hq hL' hi' hj hj' h0 fun r => if IsNear C φ k r then 1 else 0
    rw [nearProb, sum_filter]
    refine .trans (congrArg _ (funext fun c => if_congr (isNear_congr fun m hm => ?_) rfl rfl))
      (h2.trans (sum_congr rfl fun c _ => ?_))
    · rw [min_eq_left hm, rightRatio]
    · rw [mul_ite, mul_one, mul_zero]
      exact if_congr (isNear_congr fun m hm => by rw [min_eq_left hm, lowerRatio]) rfl rfl
  have h2 : ∀ φ, noiseMean (fun _ => q) (fun c => if IsNear C φ k (leftRatio L i j q s c) then 1
      else 0) = nearProb (noise fun _ => q) (lowerRatio L' n q s) C φ k := fun φ => by
    have h2 := noiseMean_leftDisc hq hL' hi (by omega) hj hj' h0 fun r =>
      if IsNear C φ k r then 1 else 0
    rw [nearProb, sum_filter]
    refine .trans (congrArg _ (funext fun c => if_congr (isNear_congr fun m hm => ?_) rfl rfl))
      (h2.trans (sum_congr rfl fun c _ => ?_))
    · rw [min_eq_left hm, leftRatio]
    · rw [mul_ite, mul_one, mul_zero]
      exact if_congr (isNear_congr fun m hm => by rw [min_eq_left hm, lowerRatio]) rfl rfl
  -- both sides
  have h3 : ∀ φ φ', ∑ c with IsNear C φ k (rightRatio L i j q s c) ∧
      IsNear C φ' k (leftRatio L i j q s c), noise (fun _ => q) c =
        nearProb (noise fun _ => q) (lowerRatio L' n q s) C φ k *
          nearProb (noise fun _ => q) (lowerRatio L' n q s) C φ' k := fun φ φ' => by
    rw [← h1, ← h2, ← noiseMean_mul (disjoint_disc L i j (s k)), sum_filter]
    · refine sum_congr rfl fun c _ => ?_
      by_cases h5 : IsNear C φ k (rightRatio L i j q s c) <;>
        by_cases h6 : IsNear C φ' k (leftRatio L i j q s c) <;> simp [h5, h6]
    · exact fun c c' hc => if_congr (isNear_congr fun m hm => dependsOn_toldRatio _ _ _ fun e he =>
        hc e (rightDisc_mono L i j (hs hm) he)) rfl rfl
    · exact fun c c' hc => if_congr (isNear_congr fun m hm => dependsOn_toldRatio _ _ _ fun e he =>
        hc e (leftDisc_mono L i j (hs hm) he)) rfl rfl
  have h4 : ∀ c : ZMod L × ZMod L × Fin 2 → ZMod 2, 0 ≤ noise (fun _ => q) c := fun c =>
    (noise_pos (fun _ => hq) c).le
  have h5 := h3 (-ψ) ψ
  rw [mul_comm] at h5
  rw [Set.mem_Icc, two_mul]
  nth_rw 3 [← h5]
  rw [← h3]
  constructor
  · exact sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun c _ hc => .inl hc)
      fun c _ _ => h4 c
  · simp only [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    have := h4 c
    by_cases h6 : c ∈ gate L i j q s C ψ k
    · rw [if_pos h6]
      rcases h6 with h6 | h6 <;> rw [if_pos h6] <;> split_ifs <;> linarith
    · rw [if_neg h6]
      split_ifs <;> linarith

end Gates

end ComparisonTheorems.RandomBond
