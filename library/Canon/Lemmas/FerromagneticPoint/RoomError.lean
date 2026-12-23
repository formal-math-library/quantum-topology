/-
Two balanced gates of a room.
-/
import Canon.Lemmas.FerromagneticPoint.CornerGates
import Canon.Lemmas.FerromagneticPoint.Reflection
import Canon.Lemmas.FerromagneticPoint.SideGate

/-!
# Two balanced gates of a room

The rim of a square room is told, but for a gap in its left side and one in its upper side.  At a
record scale, and if both gaps are balanced gates, the corner between them is not known from the
rest of the rim.

## Main definitions

* `AdditionalLemmas.RandomBond.cornerArc`, `AdditionalLemmas.RandomBond.farArc`: the two told arcs.
* `AdditionalLemmas.RandomBond.gateBonds`: the bonds of a balanced gate.

## Main results

* `AdditionalLemmas.RandomBond.exists_le_noiseMean_room`: the error of the best guess.
-/

open Finset Real
open scoped Classical
open ToricCode (edgeFaces)
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

section

variable {L : ℕ}

/-- What a reflection does to a cut. -/
theorem cut_comp_flipBond (a : ZMod L) (σ : ZMod L × ZMod L → ZMod 2) :
    cut (edgeFaces L) σ ∘ flipBond a = cut (edgeFaces L) (σ ∘ flipFace a) := funext fun e => by
  rw [Function.comp_apply, cut_apply, edgeFaces_flipBond, cut_apply, add_comm]
  rfl

/-- The told spins on the rim of a room between the gate in its left side, at the distance `d` from
the upper left corner `(x, y)`, and the gate in its upper side, at the distance `d'`. -/
def cornerArc (L x y d d' : ℕ) : Set (ZMod L × ZMod L) :=
  box L x x (y - d) y ∪ box L x (x + d') y y

/-- The other told spins on the rim of a room of width `m`. -/
def farArc (L x y m d d' : ℕ) : Set (ZMod L × ZMod L) :=
  box L (x + d' + 1) (x + m) y y ∪ box L (x + m) (x + m) (y - m) y ∪
    (box L x x (y - m) (y - d - 1) ∪ box L x (x + m) (y - m) (y - m))

/-- The bonds of a balanced gate. -/
def gateBonds (L x j s : ℕ) : Set (ZMod L × ZMod L × Fin 2) :=
  insert (gapBond L x j) (rightDisc L x j s)

/-- Where the bonds of a gate are. -/
theorem gateBonds_subset {x j s : ℕ} (hx : x < L) (hj : j + 1 < L) (hs : 1 ≤ s) (hsj : s ≤ j + 1) :
    gateBonds L x j s ⊆ inside (edgeFaces L) (box L x (x + s) (j + 1 - s) (j + s)) := by
  rintro e (rfl | he)
  · exact gapBond_mem_inside hx hj (by omega) (by omega)
  · exact he.1

/-- The bonds of a gate do not belong to one part of the column. -/
theorem notMem_inside_of_mem_gateBonds {x j s : ℕ} (hx : x < L) (hj : j + 1 < L)
    {e : ZMod L × ZMod L × Fin 2} (he : e ∈ gateBonds L x j s) (l : ℕ) :
    e ∉ inside (edgeFaces L) (box L x x l j) ∧ e ∉ inside (edgeFaces L) (box L x x (j + 1) l) := by
  rcases he with rfl | he
  · have h2 : ((x : ℕ) : ZMod L).val = x := ZMod.val_natCast_of_lt hx
    have h3 : ((j + 1 : ℕ) : ZMod L).val = j + 1 := ZMod.val_natCast_of_lt hj
    have h4 : ((j : ℕ) : ZMod L).val = j := ZMod.val_natCast_of_lt (by omega)
    simp only [inside, Set.mem_ofPred_eq, edgeFaces_gapBond, mem_box]
    omega
  · refine ⟨fun h => he.2 ?_, fun h => he.2 ?_⟩ <;>
    · obtain ⟨h2, h3⟩ := h
      rw [mem_box] at h2 h3
      simp only [inside, column, Set.mem_ofPred_eq]
      omega

end

/-- **Two balanced gates of a room** leave the corner between them open, at a record scale. -/
theorem exists_le_noiseMean_room {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1 / 2)
    (h : ∀ b ≥ 1, ∃ (L : ℕ) (_ : NeZero L), 2 * b + 2 ≤ L ∧ ¬RectTells L p (2 * b) b (1 / 4000))
    {K : ℕ} (hK : 2 ≤ K) {B C : ℝ} (hB : 1 ≤ B) (hBK : B < K ^ 2) (J : ℕ) (hJ : 128 ≤ K ^ J) :
    ∃ c > 0, ∃ k₀, ∀ k ≥ k₀, ∀ (L' N : ℕ) [NeZero L'] (ψ : ℕ → ℝ), K ^ (k + J) ≤ N →
      2 * N + 3 ≤ L' → ∀ n : ℕ → ZMod 2 → ℝ,
      (∀ j a, n j a = nearProb (noise fun _ => p) (lowerRatio L' N p (radii K)) C
        (typeSign a • ψ) j) →
      0 < n (k + J) 0 * n (k + J) 1 →
      (∀ j ≤ k + J, n j 0 * n j 1 ≤ B ^ (k + J - j) * (n (k + J) 0 * n (k + J) 1)) →
      ∀ (L : ℕ) [NeZero L] (x y m d d' : ℕ), N ≤ x → N + m ≤ y → x + m + N + 3 ≤ L →
        y + N + 3 ≤ L → m ≤ 16 * K ^ k → 4 * K ^ k ≤ d → 4 * K ^ k ≤ d' → d + 4 * K ^ k ≤ m →
        d' + 4 * K ^ k ≤ m → ∀ (r : ℝ), 0 < r ∧ r < 1 → (1 - r) * n k 0 = r * n k 1 →
        ∀ (a : ZMod L), a = (x + y : ℕ) → ∀ (Q : ZMod L × ZMod L × Fin 2 → ℝ),
        Q (gapBond L x (y - d - 1)) = r → Q (flipBond a (gapBond L x (y - d' - 1))) = r →
        (∀ e ∈ rightDisc L x (y - d - 1) (K ^ k), Q e = p) →
        (∀ e, flipBond a e ∈ rightDisc L x (y - d' - 1) (K ^ k) → Q e = p) →
        (∀ e ∈ inside (edgeFaces L) (box L x (x + m) (y - m) y),
          e ∉ gateBonds L x (y - d - 1) (K ^ k) →
          flipBond a e ∉ gateBonds L x (y - d' - 1) (K ^ k) → Q e = q) →
        (∀ e ∉ inside (edgeFaces L) (box L x (x + m) (y - m) y), Q e = 1 / 2) →
        ∀ f f' : (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ,
        f = (balancedGate L x (y - d - 1) p (radii K) C ψ k).indicator 1 →
        f' = (balancedGate L x (y - d' - 1) p (radii K) C ψ k).indicator 1 →
        c * noiseMean Q (fun t => f' (t ∘ flipBond a) * f t) ≤
          noiseMean Q fun t => f' (t ∘ flipBond a) * f t *
            setError (edgeFaces L) Q (cornerArc L x y d d') (farArc L x y m d d') t := by
  obtain ⟨p₁, hpp₁, hp₁⟩ := exists_between hpq
  obtain ⟨c₁, hc₁, k₁, h₁⟩ := exists_le_noiseMean_balancedGate_sides (C := C) hp hpp₁
    (hp₁.trans hq) h hK hB hBK J hJ
  obtain ⟨c₂, hc₂, k₂, h₂⟩ := exists_le_noiseMean_balancedGate_sides (C := C) hp hpq hq h hK hB hBK
    J hJ
  obtain ⟨c, hc, hcorner⟩ := exists_le_noiseMean_mul_setError_corner (hp.trans hpp₁) hp₁ hq
    (lt_min hc₁ hc₂)
  refine ⟨c, hc, max (max k₁ k₂) 1, ?_⟩
  intro k hk L' N _ ψ hN hL' n hn hn₀ hrec L _ x y m d d' hx hy hxL hyL hm hd hd' hdm hdm' r hr₀ hr
    a ha Q hQg hQg' hQd hQd' hQW hQout f f' hf hf'
  have hk₁ := h₁ k (by omega) L' N ψ hN hL' n hn hn₀ hrec L
  have hk₂ := h₂ k (by omega) L' N ψ hN hL' n hn hn₀ hrec L
  have hKk : 1 ≤ K ^ k := Nat.one_le_pow _ _ (by omega)
  have hKJ : 128 * K ^ k ≤ K ^ (k + J) := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ hJ
  set D := gateBonds L x (y - d - 1) (K ^ k) with hD
  set D' := flipBond a ⁻¹' gateBonds L x (y - d' - 1) (K ^ k) with hD'
  set P : ZMod L × ZMod L × Fin 2 → ℝ := fun e => if e ∈ D' ∪ D then Q e else
    if e ∈ inside (edgeFaces L) (box L x (x + m) (y - m) y) then p₁ else 1 / 2 with hP
  have hf₀ : ∀ t, 0 ≤ f t := fun t => hf ▸ Set.indicator_nonneg (fun _ _ => zero_le_one) t
  have hf₀' : ∀ t, 0 ≤ f' t := fun t => hf' ▸ Set.indicator_nonneg (fun _ _ => zero_le_one) t
  have hmono : Monotone (radii K) := radii_mono (by omega)
  have hs : radii K k = K ^ k := if_neg (by omega)
  have hgate : ∀ {i : ℕ} {f : (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ}, i + 2 ≤ L →
      f = (balancedGate L x i p (radii K) C ψ k).indicator 1 →
        DependsOn f (gateBonds L x i (K ^ k)) ∧
          ∀ c σ u v, (∀ w ∈ box L x x (i + 1) (i + K ^ k), σ w = u) →
            (∀ w ∈ box L x x (i + 1 - K ^ k) i, σ w = v) → f (c + cut (edgeFaces L) σ) = f c :=
    fun {i f} hi hf => by
      refine ⟨fun t t' ht => ?_, fun t σ u v hu hv => ?_⟩
      · rw [hf]
        simp only [Set.indicator, mem_balancedGate_congr (q := p) (C := C) (ψ := ψ) hmono (hs ▸ ht),
          Pi.one_apply]
      · have h2 := add_cut_mem_balancedGate (c := t) (σ := σ) (a := u) (b := v) (i := x) (j := i)
          (q := p) (C := C) (ψ := ψ) (k := k) hmono (by omega) (by omega) (by omega) fun w hw => ?_
        · rw [hf]
          simp only [Set.indicator, h2, Pi.one_apply]
        · rw [hs, mem_box] at hw
          split_ifs with h3
          · exact hu w (by rw [mem_box]; omega)
          · exact hv w (by rw [mem_box]; omega)
  obtain ⟨hfD, hfσ⟩ := hgate (i := y - d - 1) (by omega) hf
  obtain ⟨hfD', hfσ'⟩ := hgate (i := y - d' - 1) (by omega) hf'
  have hD₁ := gateBonds_subset (L := L) (x := x) (j := y - d - 1) (s := K ^ k) (by omega)
    (by omega) hKk (by omega)
  have hD₁' := gateBonds_subset (L := L) (x := x) (j := y - d' - 1) (s := K ^ k) (by omega)
    (by omega) hKk (by omega)
  -- the reflection
  have hflip : ∀ {x₁ x₂ y₁ y₂ : ℕ}, x ≤ x₁ ∧ x₁ ≤ x + m → x₂ ≤ x + m → y - m ≤ y₁ ∧ y₁ ≤ y →
      y₂ ≤ y → ∀ v,
      flipFace a v ∈ box L x₁ x₂ y₁ y₂ ↔
        v ∈ box L (x + y - y₂) (x + y - y₁) (x + y - x₂) (x + y - x₁) := fun h1 h2 h3 h4 v => by
    rw [ha]
    exact flipFace_mem_box (by omega) (by omega) (by omega) (by omega)
  have hD₂ : D' ⊆ inside (edgeFaces L)
      (box L (x + d' + 1 - K ^ k) (x + d' + K ^ k) (y - K ^ k) y) := fun e he => by
    refine inside_mono (fun v hv => ?_) ((flipBond_mem_inside a).1 (hD₁' he))
    have h1 := (hflip (by omega) (by omega) (by omega) (by omega) v).1 hv
    rw [mem_box] at h1 ⊢
    omega
  have hDW : ∀ e ∈ D' ∪ D, e ∈ inside (edgeFaces L) (box L x (x + m) (y - m) y) := by
    rintro e (he | he)
    · exact inside_mono (fun v hv => by rw [mem_box] at *; omega) (hD₂ he)
    · exact inside_mono (fun v hv => by rw [mem_box] at *; omega) (hD₁ he)
  have hQ₀ : ∀ e ∈ D' ∪ D, 0 < Q e ∧ Q e < 1 := by
    have h0 : ∀ {s : ℝ}, s = r ∨ s = p → 0 < s ∧ s < 1 := by
      rintro s (rfl | rfl)
      exacts [hr₀, ⟨hp, by linarith⟩]
    rintro e (he | rfl | he)
    · rcases he with he | he
      · exact h0 (.inl (by rw [← hQg', ← he, flipBond_flipBond]))
      · exact h0 (.inr (hQd' e he))
    · exact h0 (.inl hQg)
    · exact h0 (.inr (hQd e he))
  have hP₁ : ∀ e, 0 < P e ∧ P e < 1 := fun e => by
    simp only [hP]
    split_ifs with h1 h2
    · exact hQ₀ e h1
    · constructor <;> linarith
    · norm_num
  have hQ₁ : ∀ e, 0 < Q e ∧ Q e < 1 := fun e => by
    by_cases h1 : e ∈ D' ∪ D
    · exact hQ₀ e h1
    by_cases h2 : e ∈ inside (edgeFaces L) (box L x (x + m) (y - m) y)
    · rw [hQW e h2 (fun h => h1 (.inr h)) fun h => h1 (.inl h)]
      constructor <;> linarith
    · rw [hQout e h2]
      norm_num
  set W₁ := inside (edgeFaces L) (box L x (x + m) (y - m) (y - K ^ k - 1)) with hW₁
  set W₂ := inside (edgeFaces L) (box L (x + K ^ k + 1) (x + m) (y - m) y) with hW₂
  have hW₁₂ : ∀ e, flipBond a e ∈ W₂ ↔ e ∈ W₁ := fun e => by
    rw [hW₂, flipBond_mem_inside]
    have h1 : flipFace a ⁻¹' box L (x + K ^ k + 1) (x + m) (y - m) y =
        box L x (x + m) (y - m) (y - K ^ k - 1) := by
      ext v
      rw [Set.mem_preimage, hflip (by omega) (by omega) (by omega) (by omega), mem_box, mem_box]
      omega
    rw [h1]
  have key := hcorner L x (x + m) (y - m) y (x + d') (y - d - 1) (x + K ^ k + 1) (y - K ^ k - 1) D'
    D P Q (fun t => f' (t ∘ flipBond a)) f (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hP₁ (fun e he => (if_pos he).symm)
    (fun e he he' => ⟨(if_neg he').trans (if_pos he), hQW e he (fun h => he' (.inr h))
      fun h => he' (.inl h)⟩)
    (fun e he => ⟨(if_neg fun h => he (hDW e h)).trans (if_neg he), hQout e he⟩)
    (hD₂.trans (inside_mono fun v hv => by rw [mem_box] at *; omega))
    (hD₁.trans (inside_mono fun v hv => by rw [mem_box] at *; omega)) (fun e he => ⟨fun h => ?_,
      fun h => ?_⟩)
    (fun e he => ⟨(notMem_inside_of_mem_gateBonds (by omega) (by omega) he _).2,
      (notMem_inside_of_mem_gateBonds (by omega) (by omega) he _).1⟩)
    (fun t => hf₀' _) hf₀ (fun t t' ht => hfD' fun e he => ht _ ?_) hfD (fun t σ u v hu hv => ?_)
    (fun t σ u v hu hv => hfσ t σ u v (fun w hw => hu w ?_) fun w hw => hv w ?_)
    (fun P' hP' => ?_) (fun P' hP' => ?_)
  rotate_left
  · exact (notMem_inside_of_mem_gateBonds (by omega) (by omega) he _).2 ((flipBond_mem_inside a).2
      (inside_mono (fun v hv => (hflip (y₂ := y) (by omega) (by omega) (by omega) (by omega) v).2
        (by rw [mem_box] at *; omega)) h))
  · exact (notMem_inside_of_mem_gateBonds (by omega) (by omega) he _).1 ((flipBond_mem_inside a).2
      (inside_mono (fun v hv => (hflip (y₁ := y - m) (by omega) (by omega) (by omega) (by omega)
        v).2 (by rw [mem_box] at *; omega)) h))
  · rw [hD', Set.mem_preimage, flipBond_flipBond]
    exact he
  · have h1 : (t + cut (edgeFaces L) σ) ∘ flipBond a =
        t ∘ flipBond a + cut (edgeFaces L) (σ ∘ flipFace a) := by
      rw [← cut_comp_flipBond]
      rfl
    rw [h1]
    refine hfσ' _ _ u v
      (fun w hw => hu _ ((hflip (by omega) (by omega) (by omega) (by omega) w).2 ?_))
      (fun w hw => hv _ ((hflip (by omega) (by omega) (by omega) (by omega) w).2 ?_)) <;>
    · rw [mem_box] at *
      omega
  · rw [mem_box] at *; omega
  · rw [mem_box] at *; omega
  · -- the gate in the upper side
    have hP'₀ : ∀ e, 0 < P' e ∧ P' e < 1 := hP' ▸ seen_mem hP₁ _
    have h1 : ∀ e ∈ W₁, (P' ∘ flipBond a) e = P (flipBond a e) := fun e he => by
      rw [Function.comp_apply, hP', seen, if_pos ((hW₁₂ e).2 he)]
    have h2 : ∀ e ∈ gateBonds L x (y - d' - 1) (K ^ k), (P' ∘ flipBond a) e = Q (flipBond a e) :=
      fun e he => (h1 e (inside_mono (fun v hv => by rw [mem_box] at *; omega) (hD₁' he))).trans
        (if_pos (.inl (by rw [hD', Set.mem_preimage, flipBond_flipBond]; exact he)))
    have h3 : (P' ∘ flipBond a) (gapBond L x (y - d' - 1)) = r := (h2 _ (.inl rfl)).trans hQg'
    have h4 := hk₁ x (x + m) (y - m) (y - K ^ k - 1) (y - d' - 1) (P' ∘ flipBond a) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rwa [h3])
      (by rwa [h3])
      (fun e he => (h2 e (.inr he)).trans (hQd' _ (by rwa [flipBond_flipBond])))
      (fun e he he' he'' => ?_) fun e he => by
        rw [Function.comp_apply, hP', seen, if_neg (mt (hW₁₂ e).1 he)]
    · have h5 : flipFace a ⁻¹' (box L (x + K ^ k + 1) (x + d') y y ∪
          box L (x + K ^ k + 1) (x + K ^ k + 1) (y - m) y) =
          box L x x (y - d' - 1 + 1) (y - K ^ k - 1) ∪
            box L x (x + m) (y - K ^ k - 1) (y - K ^ k - 1) := by
        ext v
        rw [Set.mem_preimage, Set.mem_union, hflip (by omega) (by omega) (by omega) (by omega),
          hflip (by omega) (by omega) (by omega) (by omega)]
        simp only [Set.mem_union, mem_box]
        omega
      have h6 : flipFace a ⁻¹' (box L (x + d' + 1) (x + m) y y ∪ box L (x + m) (x + m) (y - m) y) =
          box L x x (y - m) (y - d' - 1) ∪ box L x (x + m) (y - m) (y - m) := by
        ext v
        rw [Set.mem_preimage, Set.mem_union, hflip (by omega) (by omega) (by omega) (by omega),
          hflip (by omega) (by omega) (by omega) (by omega)]
        simp only [Set.mem_union, mem_box]
        omega
      rw [noiseMean_flip, noiseMean_mul_setError_flip a hP'₀, h5, h6, setError_comm]
      · rw [← hf'] at h4
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sum_nonneg fun t _ => mul_nonneg
          (noise_pos (fun e => hP'₀ _) t).le (hf₀' t))).trans h4
      · rw [Set.disjoint_left]
        intro v hv hv'
        simp only [Set.mem_union, mem_box] at hv hv'
        omega
    · have h5 := (hW₁₂ e).2 he
      rw [h1 e he, hP]
      refine (if_neg ?_).trans (if_pos (inside_mono (fun v hv => by rw [mem_box] at *; omega) h5))
      rintro (h6 | h6)
      · rw [hD', Set.mem_preimage, flipBond_flipBond] at h6
        exact h6.elim he' he''
      · have h7 := (hD₁ h6).1
        have h8 := h5.1
        rw [mem_box] at h7 h8
        omega
  · -- the gate in the left side
    have hP'₀ : ∀ e, 0 < P' e ∧ P' e < 1 := hP' ▸ seen_mem hQ₁ _
    have h1 : ∀ e ∈ W₁, P' e = Q e := fun e he => by rw [hP', seen, if_pos he]
    have h2 : ∀ e ∈ gateBonds L x (y - d - 1) (K ^ k), P' e = Q e := fun e he =>
      h1 e (inside_mono (fun v hv => by rw [mem_box] at *; omega) (hD₁ he))
    have h3 : P' (gapBond L x (y - d - 1)) = r := (h2 _ (.inl rfl)).trans hQg
    have h4 := hk₂ x (x + m) (y - m) (y - K ^ k - 1) (y - d - 1) P' (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rwa [h3]) (by rwa [h3])
      (fun e he => (h2 e (.inr he)).trans (hQd e he)) (fun e he he' he'' => ?_)
      fun e he => by rw [hP', seen, if_neg he]
    · rw [setError_comm]
      · rw [← hf] at h4
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sum_nonneg fun t _ => mul_nonneg
          (noise_pos hP'₀ t).le (hf₀ t))).trans h4
      · rw [Set.disjoint_left]
        intro v hv hv'
        simp only [Set.mem_union, mem_box] at hv hv'
        omega
    · refine (h1 e he).trans (hQW e (inside_mono (fun v hv => by rw [mem_box] at *; omega) he)
        (fun h => h.elim he' he'') fun h => ?_)
      have h7 := (hD₂ h).1
      have h8 := he.1
      rw [mem_box] at h7 h8
      omega
  · have h1 : box L x x (y - d - 1 + 1) y ∪ box L x (x + d') y y = cornerArc L x y d d' := by
      rw [cornerArc, show y - d - 1 + 1 = y - d by omega]
    rwa [h1] at key

end AdditionalLemmas.RandomBond
