/-
Long boxes at a record scale.
-/
import Canon.Lemmas.FerromagneticPoint.ArcLanding
import Canon.Lemmas.FerromagneticPoint.Corner
import Canon.Lemmas.FerromagneticPoint.GateGluing
import Canon.Lemmas.FerromagneticPoint.GateRecord
import Canon.Lemmas.FerromagneticPoint.GateScales
import Canon.Lemmas.FerromagneticPoint.OpenBoxes
import Canon.Lemmas.FerromagneticPoint.OppositePieces
import Canon.Lemmas.FerromagneticPoint.RecordScales

/-!
# Long boxes at a record scale

At a record scale of the gates no box of bounded proportions tells its lower side from its upper
side, however long it is.

Suppose that a long box does.  Then the upper part of a told column is known from the upper side
beyond a short distance, and its lower part from the lower side.  Hence a domain wall that passes a
gate in this column leaves the box far from the column, and two short pieces of the upper and of the
lower side next to the column do not know each other.  The same is true for many gates in a square
and the same two pieces.  These gates glue, so with a little more noise the pieces do not know each
other even if nothing else is told.  But in a long box that tells its lower side from its upper side
opposite pieces know each other.

## Main results

* `ComparisonTheorems.RandomBond.le_sum_noise_gate_opposite`: a gate leaves the relative sign of two
  opposite pieces open.
* `ComparisonTheorems.RandomBond.exists_forall_not_rectTells`: long boxes at a record scale.
-/

open Finset Real
open scoped Classical
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

section Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {ends : E → V × V}
  {p : E → ℝ} {A S : Set V}

omit [Fintype V] [DecidableEq V] in
/-- The probability of an event as a mean. -/
theorem noiseMean_indicator (p : E → ℝ) (T : Set (E → ZMod 2)) [DecidablePred (· ∈ T)] :
    noiseMean p (T.indicator 1) = ∑ c with c ∈ T, noise p c := by
  rw [sum_filter, noiseMean]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ T <;> simp [hc]

/-- If the best guess errs often on an event, then the two likelihoods are comparable often. -/
theorem noiseMean_indicator_mul_setError_le (h : ∀ e, 0 < p e ∧ p e < 1) (T : Set (E → ZMod 2))
    {k : ℝ} (hk : 0 ≤ k) : noiseMean p (fun c => T.indicator 1 c * setError ends p A S c) ≤
      ∑ c with c ∈ T ∧ k * toldWeight ends p (A ∪ S) c ≤
        toldWeight ends p (A ∪ S) (c + border ends A), noise p c +
          k * noiseMean p (T.indicator 1) := by
  rw [noiseMean_indicator, noiseMean, sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  have h1 := (noise_pos h c).le
  have h2 := toldWeight_pos (ends := ends) (K := A ∪ S) h c
  have h3 := toldWeight_pos (ends := ends) (K := A ∪ S) h (c + border ends A)
  by_cases hc : c ∈ T
  · rw [Set.indicator_of_mem hc, Pi.one_apply, one_mul, if_pos hc]
    by_cases h4 : k * toldWeight ends p (A ∪ S) c ≤ toldWeight ends p (A ∪ S) (c + border ends A)
    · rw [if_pos ⟨hc, h4⟩]
      have h5 : setError ends p A S c ≤ 1 := by
        rw [setError, div_le_one (add_pos h2 h3)]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right h3.le)
      nlinarith [mul_nonneg hk h1]
    · rw [if_neg fun h => h4 h.2, zero_add, mul_comm k]
      refine mul_le_mul_of_nonneg_left ?_ h1
      rw [setError, div_le_iff₀ (add_pos h2 h3)]
      exact (min_le_right _ _).trans ((not_le.1 h4).le.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h3.le) hk))
  · rw [Set.indicator_of_notMem hc, zero_mul, mul_zero, if_neg fun h => hc h.1, if_neg hc, mul_zero,
      add_zero]

end Network

section Gate

variable {L L' i j k n N x₁ x₂ y₁ y₂ a d : ℕ} [NeZero L] [NeZero L'] {q C δ : ℝ} {s : ℕ → ℕ}
  {ψ : ℕ → ℝ}

/-- The event of a gate is found with the bonds near the gap. -/
theorem dependsOn_indicator_gate (hs : Monotone s) : DependsOn ((gate L i j q s C ψ k).indicator
    (1 : (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ)) (nearGap L i j s k) := fun c c' hc => by
  have h1 := mem_gate_congr_nearGap (q := q) (C := C) (ψ := ψ) hs hc
  by_cases h2 : c ∈ gate L i j q s C ψ k
  · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (h1.1 h2)]; rfl
  · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem (h1.not.1 h2)]

/-- **A gate leaves the relative sign of two opposite pieces open.**  Suppose that the upper part
of a told column is known from both parts of the upper side beyond the piece `[a, d]`, and its lower
part from those of the lower side.  Then on a gate the pieces `[a, d]` of the two sides, together
with the parts of the column, do not know each other. -/
theorem le_sum_noise_gate_opposite (hq : 0 < q ∧ q < 1 / 2) (hs : Monotone s) (hkn : k ≤ n)
    (hN : s n ≤ N) (hL' : 2 * N + 3 ≤ L') (hi : N ≤ i) (hi' : i + N + 2 ≤ L) (hj : N ≤ j + 1)
    (hj' : j + N + 3 ≤ L) (hx₁ : i ≤ x₁ + s n ∧ x₁ + s k ≤ i) (hx₂ : x₂ ≤ i + s n ∧ i + s k ≤ x₂)
    (hy₁ : j + 1 ≤ y₁ + s n ∧ y₁ + s k ≤ j) (hy₂ : y₂ ≤ j + s n ∧ j + s k < y₂)
    (hxa : x₁ < a) (hai : a ≤ i) (hid : i ≤ d) (hdx : d < x₂)
    (h₁ : Tells (edgeFaces L) (fun _ => q) (box L x₁ x₂ (j + s k + 1) y₂)
      (box L i i (j + s k + 1) y₂) (box L x₁ (a - 1) y₂ y₂) δ)
    (h₂ : Tells (edgeFaces L) (fun _ => q) (box L x₁ x₂ (j + s k + 1) y₂)
      (box L i i (j + s k + 1) y₂) (box L (d + 1) x₂ y₂ y₂) δ)
    (h₃ : Tells (edgeFaces L) (fun _ => q) (box L x₁ x₂ y₁ (j - s k)) (box L i i y₁ (j - s k))
      (box L x₁ (a - 1) y₁ y₁) δ)
    (h₄ : Tells (edgeFaces L) (fun _ => q) (box L x₁ x₂ y₁ (j - s k)) (box L i i y₁ (j - s k))
      (box L (d + 1) x₂ y₁ y₁) δ) {κ : ℝ} (hκ : 0 ≤ κ) {P : ZMod L × ZMod L × Fin 2 → ℝ}
    (hP : P = seen (fun _ => q) (inside (edgeFaces L) (box L x₁ x₂ y₁ y₂))) :
    q * exp (-2 * C) * (nearProb (noise fun _ => q) (lowerRatio L' N q s) C ψ n *
        nearProb (noise fun _ => q) (lowerRatio L' N q s) C (-ψ) n) ≤
      2 * ∑ c with c ∈ gate L i j q s C ψ k ∧ κ * toldWeight (edgeFaces L) P
          (box L i i (j + 1) y₂ ∪ box L a d y₂ y₂ ∪ (box L i i y₁ j ∪ box L a d y₁ y₁)) c ≤
        toldWeight (edgeFaces L) P (box L i i (j + 1) y₂ ∪ box L a d y₂ y₂ ∪
          (box L i i y₁ j ∪ box L a d y₁ y₁)) (c + border (edgeFaces L)
            (box L i i (j + 1) y₂ ∪ box L a d y₂ y₂)), noise P c +
      (2 * κ + 8 * δ) * noiseMean P ((gate L i j q s C ψ k).indicator 1) := by
  have hP₀ : ∀ e, 0 < P e ∧ P e < 1 := hP ▸ seen_mem (fun _ => ⟨hq.1, by linarith [hq.2]⟩) _
  have hP₁ : ∀ e, P e = 1 / 2 ↔ e ∉ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂) := fun e => by
    rw [hP, seen]
    split_ifs with he
    · exact iff_of_false hq.2.ne (not_not.2 he)
    · exact iff_of_true rfl he
  set f : (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ := (gate L i j q s C ψ k).indicator 1 with hf
  have hf₀ : ∀ c, 0 ≤ f c := fun c => Set.indicator_nonneg (fun _ _ => zero_le_one) c
  have hfσ : ∀ c σ a b, (∀ v ∈ box L i i (j + 1) y₂, σ v = a) → (∀ v ∈ box L i i y₁ j, σ v = b) →
      f (c + cut (edgeFaces L) σ) = f c := fun c σ a b ha hb => by
    have h1 : c + cut (edgeFaces L) σ ∈ gate L i j q s C ψ k ↔ c ∈ gate L i j q s C ψ k :=
      add_cut_mem_gate (a := a) (b := b) hs fun v hv hv' => by
        rw [mem_box] at hv
        split_ifs with h
        · exact ha v (by rw [mem_box]; omega)
        · exact hb v (by rw [mem_box]; omega)
    by_cases h2 : c ∈ gate L i j q s C ψ k
    · rw [hf, Set.indicator_of_mem h2, Set.indicator_of_mem (h1.2 h2)]; rfl
    · rw [hf, Set.indicator_of_notMem h2, Set.indicator_of_notMem (h1.not.2 h2)]
  obtain ⟨E, hE⟩ : ∃ E : Set (ZMod L × ZMod L) → Set (ZMod L × ZMod L) → ℝ, ∀ A S, E A S =
    noiseMean P fun c => f c * setError (edgeFaces L) P A S c := ⟨_, fun _ _ => rfl⟩
  -- what is known without the bonds near the gate
  have key : ∀ {y z : ℕ} {A S A' S' : Set (ZMod L × ZMod L)},
      Tells (edgeFaces L) (fun _ => q) (box L x₁ x₂ y z) A S δ → y₁ ≤ y → z ≤ y₂ →
      z < j + 1 - s k ∨ j + s k < y → A ⊆ A' → S ⊆ S' → box L i i (j + 1) y₂ ⊆ A' →
      box L i i y₁ j ⊆ S' → (∀ v ∈ A', v ∉ S') → E A' S' ≤ noiseMean P f * δ :=
    fun hT hy hz hyz hA hS hU hD hAS => (hE _ _).trans_le (hT.noiseMean_mul_setError_le hP₀
      (fun e he => hP ▸ if_pos (inside_mono (fun v hv => by rw [mem_box] at *; omega) he)) hA hS
      (Set.disjoint_left.2 hAS) hf₀ (fun c σ a b ha hb => hfσ c σ a b (fun v hv => ha v (hU hv))
        fun v hv => hb v (hD hv))
      (dependsOn_indicator_gate hs) (disjoint_inside (Set.disjoint_left.2 fun v hv hv' => by
        rw [mem_box] at hv hv'; omega)))
  have hU : box L i i (j + s k + 1) y₂ ⊆ box L i i (j + 1) y₂ := fun v hv => by
    rw [mem_box] at *; omega
  have hD : box L i i y₁ (j - s k) ⊆ box L i i y₁ j := fun v hv => by rw [mem_box] at *; omega
  have g₁ := key h₁ (by omega) le_rfl (by omega) hU Set.subset_union_right subset_rfl
    Set.subset_union_left fun v hv hv' => by simp only [Set.mem_union, mem_box] at hv hv'; omega
  have g₂ := key h₂ (by omega) le_rfl (by omega) hU Set.subset_union_right subset_rfl
    Set.subset_union_left fun v hv hv' => by simp only [Set.mem_union, mem_box] at hv hv'; omega
  have g₃ := key h₃.symm le_rfl (by omega) (by omega) Set.subset_union_right hD
    Set.subset_union_left subset_rfl fun v hv hv' => by
      simp only [Set.mem_union, mem_box] at hv hv'; omega
  have g₄ := key h₄.symm le_rfl (by omega) (by omega) Set.subset_union_right hD
    Set.subset_union_left subset_rfl fun v hv hv' => by
      simp only [Set.mem_union, mem_box] at hv hv'; omega
  have h := noiseMean_mul_setError_le_caps (by omega) (by omega) hxa hai hid hdx (by omega)
    (by omega) hP₀ hP₁ hf₀ hfσ hE
  have h' := le_noiseMean_gate (C := C) (ψ := ψ) hq hs hkn hN hL' hi hi' hj hj' hx₁ hx₂
    ⟨hy₁.1, by omega⟩ ⟨hy₂.1, by omega⟩
  have h'' := (hE _ _).trans_le <| noiseMean_indicator_mul_setError_le (ends := edgeFaces L)
    (A := box L i i (j + 1) y₂ ∪ box L a d y₂ y₂) (S := box L i i y₁ j ∪ box L a d y₁ y₁) hP₀
    (gate L i j q s C ψ k) hκ
  rw [← hP, ← hE] at h'
  linarith

end Gate

/-- **Long boxes at a record scale.** Suppose that no rectangle twice as long as high tells its left
side from its right side at the noise `p`, and let `n` be a late record scale of the gates.  Then at
the noise `q > p` no rectangle of bounded proportions does so, however high it is. -/
theorem exists_forall_not_rectTells {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1 / 2)
    (h : ∀ b ≥ 1, ∃ (L : ℕ) (_ : NeZero L), 2 * b + 2 ≤ L ∧ ¬RectTells L p (2 * b) b (1 / 4000))
    {K : ℕ} (hK : 2 ≤ K) {B C : ℝ} (hB : 0 < B) (hBK : B < K ^ 2) (A : ℕ) :
    ∃ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ (L' N : ℕ) [NeZero L'] (ψ : ℕ → ℝ), K ^ n ≤ N → 2 * N + 3 ≤ L' →
      ∀ e : ℕ → ℝ, (∀ j, e j = nearProb (noise fun _ => p) (lowerRatio L' N p (radii K)) C ψ j *
        nearProb (noise fun _ => p) (lowerRatio L' N p (radii K)) C (-ψ) j) → 0 < e n →
      (∀ j ≤ n, e j ≤ B ^ (n - j) * e n) → ∀ (L : ℕ) [NeZero L] (x y : ℕ), x + 2 ≤ L → y + 2 ≤ L →
        K ^ n ≤ A * x → 8 * y ≤ K ^ n → ¬RectTells L q x y ε := by
  have hs := radii_mono (K := K) (by omega)
  have hs' : ∀ k, radii K (k + 1) = K ^ (k + 1) := fun k => if_neg (Nat.succ_ne_zero k)
  obtain ⟨q₁, hpq₁, hq₁q⟩ := exists_between hpq
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt (40 * A + 40) (show 1 < K by omega)
  -- the constants
  have hB₀ : 0 < B ^ j₀ := pow_pos hB j₀
  obtain ⟨c, hc, hc'⟩ : ∃ c > 0, p * exp (-2 * C) = 8 * c := ⟨p * exp (-2 * C) / 8, by positivity,
    by ring⟩
  obtain ⟨κ, hκ, glue⟩ := exists_forall_le_sum_noise_of_gates hp.le hpq₁ (hq₁q.trans hq) hB hBK
    one_pos (by positivity : 0 < c / B ^ j₀) (by positivity : 0 ≤ 2 * B ^ j₀ / c)
    (by positivity : (0 : ℝ) ≤ 9 * K ^ 2)
  obtain ⟨ε₁, hε₁, corner⟩ := exists_corners hp hpq hq (by positivity : 0 < c / (8 * B ^ j₀))
    (K ^ j₀)
  obtain ⟨ε₂, hε₂, opposite⟩ := exists_tells_opposite (hp.trans hpq₁) hq₁q hq
    (by positivity : 0 < κ ^ 2 / 4) (K ^ j₀)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, j₀ + 1, fun n hn L' N _ ψ hN hL' e he hen hrec L _ x l hx hl
    hxn hln hT => ?_⟩
  -- the scale of the gates
  obtain ⟨m, rfl⟩ : ∃ m, n = m + j₀ + 1 := ⟨n - (j₀ + 1), by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, u = K ^ (m + 1) := ⟨_, rfl⟩
  have hsu : radii K (m + 1) = u := (hs' m).trans hu.symm
  have hsn : K ^ (m + j₀ + 1) = K ^ j₀ * u := by rw [hu, ← pow_add]; congr 1; omega
  rw [← hs'] at hN hxn hln hsn
  have hu₀ : 0 < u := by rw [hu]; positivity
  have h40 : 40 * (A * u) + 40 * u ≤ radii K (m + j₀ + 1) := by
    rw [hsn]
    exact (Nat.mul_le_mul_right u hj₀.le).trans_eq' (by ring)
  have hxu : 40 * u ≤ x := by
    by_contra! h
    have := Nat.mul_le_mul_left A h.le
    have h2 : A * (40 * u) = 40 * (A * u) := by ring
    omega
  -- the rectangle on a large torus
  obtain ⟨M, hM⟩ : ∃ M, M = 8 * N + 8 := ⟨_, rfl⟩
  have : NeZero M := ⟨by omega⟩
  have hq' : 0 < q ∧ q < 1 := ⟨hp.trans hpq, by linarith⟩
  have hT₁ : RectTells M q (40 * u) l (min ε₁ ε₂) :=
    (hT.shorter hq' hxu hx hl).transfer (by omega) hl (by omega) (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * N := ⟨_, rfl⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = X - (l + 3 * u) := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x₂, x₂ = X + (l + 3 * u) := ⟨_, rfl⟩
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, y₁ = X - 20 * u := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y₂, y₂ = X + 20 * u := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = X - 2 * u := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = X + 2 * u := ⟨_, rfl⟩
  refine not_tells_of_le_sum (fun _ => ⟨hp.trans hpq₁, by linarith⟩) ?_ hκ.le (by nlinarith) ?_
    (opposite M (40 * u) l u a d x₁ x₂ y₁ y₂ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (hT₁.mono (min_le_right _ _))).symm
  · exact Set.disjoint_left.2 fun v hv hv' => by rw [mem_box] at hv hv'; omega
  have hp' : 0 < p ∧ p < 1 := ⟨hp, by linarith⟩
  set P := seen (fun _ => p) (inside (edgeFaces M) (box M x₁ x₂ y₁ y₂)) with hP
  have hP₀ : ∀ e, 0 < P e ∧ P e < 1 := seen_mem (fun _ => hp') _
  -- the probabilities of the gates
  have hsum : ∀ z : Fin u × Fin u, ∀ k ≤ m + 1,
      noiseMean P ((gate M (X + z.1) (X + z.2) p (radii K) C ψ k).indicator 1) ≤
        2 * B ^ j₀ * B ^ (m + 1 - k) * e (m + j₀ + 1) := fun z k hk => by
    have h1 := hs hk
    have h2 := (sum_gate_mem (C := C) (ψ := ψ) hp' hs ((hs (by omega)).trans hN) hL' (L := M)
      (i := X + z.1) (j := X + z.2) (k := k) (by omega) (by omega) (by omega) (by omega)).2
    rw [← he, ← noiseMean_indicator] at h2
    refine ((noiseMean_congr (dependsOn_indicator_gate hs) fun e he => if_pos
      (inside_mono (fun v hv => by rw [mem_box] at *; omega) he)).trans_le h2).trans
        ((mul_le_mul_of_nonneg_left (hrec k (by omega)) two_pos.le).trans_eq ?_)
    rw [show m + j₀ + 1 - k = j₀ + (m + 1 - k) by omega, pow_add]
    ring
  -- gluing
  refine glue _ _ (Fin u × Fin u) (edgeFaces M) (box M a d y₂ y₂ ∪ box M a d y₁ y₁)
    (box M a d y₂ y₂) (fun z => box M (X + z.1) (X + z.1) (X + z.2 + 1) y₂ ∪ box M a d y₂ y₂ ∪
      (box M (X + z.1) (X + z.1) y₁ (X + z.2) ∪ box M a d y₁ y₁))
    (fun z => box M (X + z.1) (X + z.1) (X + z.2 + 1) y₂ ∪ box M a d y₂ y₂) (fun _ => P) _
    (fun z => gapScale M (X + z.1) (X + z.2) (radii K) (m + 1)) (m + 1) (c * e (m + j₀ + 1))
    (fun z k => gate M (X + z.1) (X + z.2) p (radii K) C ψ k) (fun z v hv => hv.imp .inr .inr)
    (fun z => ?_) (fun z e => (hP₀ e).1.le) (fun z e => ?_) (fun z e => gapScale_le)
    (fun e k hk => ?_) ?_ (fun z k hk => ?_) (fun z k hk => dependsOn_gate hs rfl)
    (fun z t σ hσ => ?_) (fun z t => ?_) (fun z k hk => ?_) (by positivity) fun z => ?_
  · ext v
    simp only [Set.mem_inter_iff, Set.mem_union, mem_box]
    omega
  · by_cases he : e ∈ inside (edgeFaces M) (box M x₁ x₂ y₁ y₂)
    · exact .inr (.inr ⟨(if_pos he).le, if_pos he⟩)
    · exact .inr (.inl ⟨(hP₀ e).2.le, if_neg he⟩)
  · subst hu
    exact card_gapScale_eq_le hK hs hs' hk e
  · rw [one_mul, Fintype.card_prod, Fintype.card_fin, hu]
    push_cast
    exact le_of_eq (by ring)
  · exact fun c hc => hc.imp
      (fun h => ⟨fun k' hk' => h.1 k' (hk'.trans hk), fun k' hk' => h.2 k' (hk'.trans hk)⟩)
      fun h => ⟨fun k' hk' => h.1 k' (hk'.trans hk), fun k' hk' => h.2 k' (hk'.trans hk)⟩
  · refine add_cut_mem_gate (a := 0) (b := 0) hs fun v hv hv' => ?_
    rw [ite_self]
    refine hσ v ?_
    simp only [Set.mem_union, mem_box] at hv ⊢
    omega
  · refine add_cut_mem_gate (a := 1) (b := 0) hs fun v hv hv' => ?_
    rw [mem_box] at hv
    split_ifs with h1
    · refine Set.indicator_of_mem ?_ _
      simp only [Set.mem_union, mem_box]
      omega
    · refine Set.indicator_of_notMem ?_ _
      simp only [Set.mem_union, mem_box]
      omega
  · refine (noiseMean_indicator _ _).symm.trans_le ((hsum z k hk).trans_eq ?_)
    field_simp
  · have hz₁ := z.1.2
    have hz₂ := z.2.2
    obtain ⟨k₁, k₂, k₃, k₄⟩ := corner M u l (X + z.1) x₁ x₂ y₁ y₂ hu₀ (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (not_rectTells_of_forall_exists h (by omega) (by omega))
      ((hT₁.shorter hq' (by omega) (by omega) (by omega)).mono (min_le_left _ _))
    have h1 := le_sum_noise_gate_opposite (C := C) (ψ := ψ) (k := m + 1) (n := m + j₀ + 1)
      (i := X + z.1) (j := X + z.2) (a := a) (d := d) (δ := c / (8 * B ^ j₀)) ⟨hp, hpq.trans hq⟩ hs
      (by omega) hN hL' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
      (by positivity : 0 ≤ c / B ^ j₀) hP
    · rw [hc', ← he] at h1
      have h2 := mul_le_mul_of_nonneg_left (hsum z (m + 1) le_rfl)
        (by positivity : 0 ≤ 2 * (c / B ^ j₀) + 8 * (c / (8 * B ^ j₀)))
      have h3 : (2 * (c / B ^ j₀) + 8 * (c / (8 * B ^ j₀))) * (2 * B ^ j₀ * B ^ (m + 1 - (m + 1)) *
          e (m + j₀ + 1)) = 6 * (c * e (m + j₀ + 1)) := by
        rw [Nat.sub_self]
        field_simp
        norm_num
      linarith
    · exact k₁.mono (fun v hv => by rw [mem_box] at *; omega)
        (fun v hv => by rw [mem_box] at *; omega) (fun v hv => by rw [mem_box] at *; omega) le_rfl
    · exact k₂.mono (fun v hv => by rw [mem_box] at *; omega)
        (fun v hv => by rw [mem_box] at *; omega) (fun v hv => by rw [mem_box] at *; omega) le_rfl
    · exact k₃.mono (fun v hv => by rw [mem_box] at *; omega)
        (fun v hv => by rw [mem_box] at *; omega) (fun v hv => by rw [mem_box] at *; omega) le_rfl
    · exact k₄.mono (fun v hv => by rw [mem_box] at *; omega)
        (fun v hv => by rw [mem_box] at *; omega) (fun v hv => by rw [mem_box] at *; omega) le_rfl

end ComparisonTheorems.RandomBond
