/-
The distance between a bond and a gap in a told column.
-/
import Canon.Lemmas.FerromagneticPoint.Gates

/-!
# The distance between a bond and a gap

The scale of the distance between a bond and a gap in a told column tells how far a gate has to be
followed until the bond is seen.  At a given scale from a bond there are few gaps.

## Main definitions

* `ComparisonTheorems.RandomBond.gapScale`: the scale of the distance between a bond and a gap.

## Main results

* `ComparisonTheorems.RandomBond.dependsOn_gate`: gates are found with the bonds at smaller scales.
* `ComparisonTheorems.RandomBond.card_gapScale_eq_le`: the number of gaps at a given scale from a bond.
-/

open Finset
open scoped Classical
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

/-- The bonds in the disc of the scale `k` around the gap above the face `(i, j)`. -/
def nearGap (L i j : ℕ) (s : ℕ → ℕ) (k : ℕ) : Set (ZMod L × ZMod L × Fin 2) :=
  inside (edgeFaces L) (box L (i - s k) (i + s k) (j + 1 - s k) (j + s k))

/-- The scale of the distance between a bond and the gap above the face `(i, j)`, up to `m`. -/
noncomputable def gapScale (L i j : ℕ) (s : ℕ → ℕ) (m : ℕ) (e : ZMod L × ZMod L × Fin 2) : ℕ :=
  #{k ∈ range m | e ∉ nearGap L i j s (k + 1)}

variable {L i j k m : ℕ} {s : ℕ → ℕ} {e : ZMod L × ZMod L × Fin 2}

/-- Larger discs. -/
theorem nearGap_mono (hs : Monotone s) : Monotone (nearGap L i j s) := fun k l h =>
  inside_mono fun v hv => by
    have := hs h
    rw [mem_box] at *
    omega

/-- There are not more than `m` scales. -/
theorem gapScale_le : gapScale L i j s m e ≤ m :=
  (card_filter_le _ _).trans (card_range m).le

/-- The bonds in a disc have a smaller scale. -/
theorem gapScale_lt (hs : Monotone s) (hs₀ : s 0 = 0) (he : e ∈ nearGap L i j s k) :
    gapScale L i j s m e < k := by
  obtain _ | k := k
  · have h1 := he.1
    rw [mem_box, hs₀] at h1
    omega
  · refine Nat.lt_succ_of_le ((card_le_card fun l hl => ?_).trans (card_range k).le)
    rw [mem_filter] at hl
    by_contra! h
    exact hl.2 (nearGap_mono hs (by simpa using h) he)

/-- The bonds of a small scale are in a disc. -/
theorem mem_nearGap_of_gapScale_eq (hs : Monotone s) (he : gapScale L i j s m e = k) (hk : k < m) :
    e ∈ nearGap L i j s (k + 1) := by
  by_contra h
  have h1 : range (k + 1) ⊆ {k ∈ range m | e ∉ nearGap L i j s (k + 1)} := fun l hl => by
    rw [mem_range] at hl
    exact mem_filter.2 ⟨mem_range.2 (by omega), fun h' => h (nearGap_mono hs (by omega) h')⟩
  have h2 := card_le_card h1
  rw [card_range] at h2
  unfold gapScale at he
  omega

variable [NeZero L] {q C : ℝ} {ψ : ℕ → ℝ}

/-- The discs on both sides of a column. -/
theorem mem_gate_congr_nearGap (hs : Monotone s) {c c' : ZMod L × ZMod L × Fin 2 → ZMod 2}
    (h : ∀ e ∈ nearGap L i j s k, c e = c' e) :
    c ∈ gate L i j q s C ψ k ↔ c' ∈ gate L i j q s C ψ k :=
  mem_gate_congr hs fun e he => h e <| by
    rcases he with he | he
    · exact inside_mono (fun v hv => by rw [mem_box] at *; omega) he.1
    · exact inside_mono (fun v hv => by rw [mem_box] at *; omega) he.1

/-- **Gates are found with the bonds at smaller scales.** -/
theorem dependsOn_gate (hs : Monotone s) (hs₀ : s 0 = 0) :
    DependsOn (· ∈ gate L i j q s C ψ k) {e | gapScale L i j s m e < k} := fun _ _ h =>
  propext (mem_gate_congr_nearGap hs fun e he => h e (gapScale_lt hs hs₀ he))

omit [NeZero L] in
/-- **The number of gaps** at a given scale from a bond. -/
theorem card_gapScale_eq_le {b x y : ℕ} (hb : 2 ≤ b) (hs : Monotone s)
    (hs' : ∀ k, s (k + 1) = b ^ (k + 1)) (hk : k ≤ m) (e : ZMod L × ZMod L × Fin 2) :
    (#{z : Fin (b ^ m) × Fin (b ^ m) | gapScale L (x + z.1) (y + z.2) s m e = k} : ℝ) ≤
      9 * b ^ 2 * (b ^ 2) ^ k := by
  have hb' : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ (by omega)
  suffices h : #{z : Fin (b ^ m) × Fin (b ^ m) | gapScale L (x + z.1) (y + z.2) s m e = k} ≤
      9 * b ^ 2 * (b ^ 2) ^ k by exact_mod_cast h
  rcases hk.eq_or_lt with rfl | hk
  · refine (card_filter_le _ _).trans ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_two, ← pow_mul, mul_comm k 2, pow_mul]
    exact Nat.le_mul_of_pos_left _ (by omega)
  -- the coordinates of the gap are near those of the bond
  have h1 : ∀ v r : ℕ, #{z : Fin (b ^ m) | v ≤ r + z + b ^ (k + 1) ∧ r + z ≤ v + b ^ (k + 1)} ≤
      3 * b ^ (k + 1) := fun v r => by
    have h2 : 1 ≤ b ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    refine (card_le_card_of_injOn (t := Icc (v - b ^ (k + 1)) (v + b ^ (k + 1))) (fun z => r + z.1)
      (fun z hz => ?_) fun z _ z' _ h => Fin.ext (by simpa using h)).trans ?_
    · have := (mem_filter.1 hz).2
      rw [coe_Icc, Set.mem_Icc]
      dsimp only
      omega
    · rw [Nat.card_Icc]
      omega
  have h2 := Nat.mul_le_mul (h1 (edgeFaces L e).1.1.val x) (h1 (edgeFaces L e).1.2.val y)
  rw [← card_product, show 3 * b ^ (k + 1) * (3 * b ^ (k + 1)) = 9 * b ^ 2 * (b ^ 2) ^ k by ring]
    at h2
  refine (card_le_card fun z hz => ?_).trans h2
  have h3 := (mem_nearGap_of_gapScale_eq hs (mem_filter.1 hz).2 hk).1
  rw [mem_box, hs'] at h3
  have : 0 < b ^ (k + 1) := by positivity
  simp only [mem_product, mem_filter, mem_univ, true_and]
  omega

end ComparisonTheorems.RandomBond
