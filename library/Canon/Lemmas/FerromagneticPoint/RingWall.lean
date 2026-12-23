/-
A wall around a ring of four rooms.
-/
import Canon.Lemmas.FerromagneticPoint.FourCycles
import Canon.Lemmas.FerromagneticPoint.GateGluing
import Canon.Lemmas.FerromagneticPoint.RingGates

/-!
# A wall around a ring of four rooms

If no rectangle tells its left side from its right side, then with more noise the class of a wall
around a ring of four rooms is undecided at late scales.  For many choices of the four gates the
wall can pass through all rooms, and these events glue.

## Main result

* `AdditionalLemmas.RandomBond.exists_forall_isRoomRing`: a wall around a ring of rooms.
-/

open Finset Real
open scoped Classical
open ToricCode (edgeFaces)
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

/-- The number of tuples at given scales. -/
theorem card_forall_le {ι X Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Z]
    {w : Z → ι → X} (hw : Function.Injective w) {f : ι → X → ℕ} {j : ι → ℕ} {b : ι → ℝ}
    (h : ∀ i, (#{x | f i x = j i} : ℝ) ≤ b i) :
    (#{z | ∀ i, f i (w z i) = j i} : ℝ) ≤ ∏ i, b i := by
  have h₁ : #{z | ∀ i, f i (w z i) = j i} ≤ ∏ i, #{x | f i x = j i} := by
    rw [← Fintype.card_piFinset]
    refine card_le_card_of_injOn w (fun z hz => ?_) hw.injOn
    rw [mem_coe, Fintype.mem_piFinset]
    exact fun i => mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hz)).2 i⟩
  refine (Nat.cast_le.2 h₁).trans ?_
  rw [Nat.cast_prod]
  exact prod_le_prod (fun i _ => Nat.cast_nonneg _) fun i _ => h i

/-- **A wall around a ring of rooms.** If no rectangle tells at the noise `p`, then with more noise
the class of a wall around a ring of four rooms is undecided at late scales. -/
theorem exists_forall_isRoomRing {p r : ℝ} (hp : 0 < p) (hpr : p < r) (hr : r < 1 / 2)
    (h : ∀ b ≥ 1, ∃ (L : ℕ) (_ : NeZero L), 2 * b + 2 ≤ L ∧ ¬RectTells L p (2 * b) b (1 / 4000))
    (N : ℕ) :
    ∃ κ > 0, ∀ M₀ : ℕ, ∃ M ≥ M₀, ∀ (V E X : Type) [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype X] (ends : E → V × V) (K₀ : Set V) (u : E → ZMod 2) (Q : E → ℝ)
      (φ : Fin 4 → ℤ × ℤ → V) (χ : Fin 4 → ℤ × ℤ × Fin 2 → E) (left top : X → ℤ × ℤ) (m : ℕ),
      m ≤ 16 * M → IsRoomRing ends K₀ u φ χ left top M m N → (∀ e, Q e = r ∨ Q e = 1 / 2) →
      κ ≤ ∑ t with κ * toldWeight ends Q K₀ t ≤ toldWeight ends Q K₀ (t + u), noise Q t := by
  obtain ⟨p₁, hp₁, hp₁r⟩ := exists_between hpr
  obtain ⟨q, hq, hqr⟩ := exists_between hp₁r
  have h₀ : 0 < p₁ := hp.trans hp₁
  have hq₂ : q < 1 / 2 := hqr.trans hr
  have h' : ∀ b ≥ 1, ∃ (L : ℕ) (_ : NeZero L), 2 * b + 2 ≤ L ∧
      ¬RectTells L p₁ (2 * b) b (1 / 4000) := fun b hb => by
    obtain ⟨L, hL, hbL, h⟩ := h b hb
    exact ⟨L, hL, hbL, fun h' => h (Tells.of_noise_le h' (fun _ => hp₁.le)
      fun _ => (hq.trans hq₂).le)⟩
  obtain ⟨K, hK, B, C, hB, hBK, hC, hrec⟩ := exists_record_scale hp hp₁ (hq.trans hq₂) h 128
  obtain ⟨c, hc, C', k₀, hroom⟩ := exists_room h₀ hq hq₂ h' (K := K) (C := C) (by omega) hB hBK 1
    (by rwa [pow_one])
  have hK₀ : 0 < K := by omega
  have hB₀ : 0 < B := one_pos.trans_le hB
  obtain ⟨κ, hκ, hglue⟩ := exists_forall_le_sum_noise_of_gate_tuples 4 (h₀.trans hq).le hqr hr hB₀
    hBK (c := 1 / 120) (k := exp (-4 * C') * p₁ ^ N) (A := 16 * B ^ 4 / c ^ 4)
    (C := (24 * K ^ 2) ^ 4) (by norm_num) (by positivity) (by positivity) (by positivity)
  refine ⟨κ, hκ, fun M₀ => ?_⟩
  obtain ⟨k, hk, ψ, -, hψ⟩ : ∃ k ≥ max k₀ M₀, ∃ ψ : ℕ → ℝ, ψ 0 = 0 ∧
      ∀ (L m : ℕ) [NeZero L], K ^ (k + 1) ≤ m → 2 * m + 3 ≤ L →
        0 < nearProb (noise fun _ => p₁) (lowerRatio L m p₁ (radii K)) C ψ (k + 1) *
          nearProb (noise fun _ => p₁) (lowerRatio L m p₁ (radii K)) C (-ψ) (k + 1) ∧
        ∀ j ≤ k + 1, nearProb (noise fun _ => p₁) (lowerRatio L m p₁ (radii K)) C ψ j *
            nearProb (noise fun _ => p₁) (lowerRatio L m p₁ (radii K)) C (-ψ) j ≤
          B ^ (k + 1 - j) *
            (nearProb (noise fun _ => p₁) (lowerRatio L m p₁ (radii K)) C ψ (k + 1) *
            nearProb (noise fun _ => p₁) (lowerRatio L m p₁ (radii K)) C (-ψ) (k + 1)) := by
    obtain ⟨n, hn, ψ, hψ⟩ := hrec (max k₀ M₀ + 1)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨k, by omega, ψ, hψ⟩
  refine ⟨K ^ k, ((le_max_right _ _).trans hk).trans (k.lt_pow_self (by omega)).le, ?_⟩
  intro V E X _ _ _ _ _ ends K₀ u Q φ χ left top m hm hring hQ
  -- the place of the rooms on a torus
  set N₁ := K ^ (k + 1) with hN₁
  set L := 2 * N₁ + 4 * K ^ k + 4 * m + 3 with hL
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * N₁ + 3) := ⟨by omega⟩
  have hM : 0 < K ^ k := pow_pos hK₀ k
  have hMN : K ^ k ≤ N₁ := Nat.pow_le_pow_right hK₀ (by omega)
  obtain ⟨o, ho⟩ : ∃ o : ℤ, o = N₁ + (K ^ k : ℕ) := ⟨_, rfl⟩
  have hx : ∀ a, ∃ x : ℕ, x = o + (left a).1 := fun a => by
    have h₁ := hring.le_left a
    exact ⟨(o + (left a).1).toNat, by omega⟩
  choose x hx using hx
  have hy : ∀ b, ∃ y : ℕ, y = o + m + (top b).2 := fun b => by
    have h₁ := hring.le_top b
    exact ⟨(o + m + (top b).2).toNat, by omega⟩
  choose y hy using hy
  have hd : ∀ a b, ∃ d d' : ℕ, y b - d - 1 = o + m + (left a).2 ∧ x a + d' = o + (top b).1 :=
    fun a b => by
    have h₁ := hring.le_sub a b
    have h₂ := hx a
    have h₃ := hy b
    exact ⟨((top b).2 - (left a).2 - 1).toNat, ((top b).1 - (left a).1).toNat, by omega, by omega⟩
  choose d d' hd hd' using hd
  have hw : ∀ w : Fin 4 → X, IsRoomTuple left top w m o (fun i => x (w i)) (fun i => y (w (i + 1)))
      (fun i => d (w i) (w (i + 1))) fun i => d' (w i) (w (i + 1)) := fun w =>
    ⟨fun i => hx _, fun i => hy _, fun i => hd _ _, fun i => hd' _ _⟩
  -- the probabilities of the gates
  obtain ⟨n, hn⟩ : ∃ n : ℕ → ZMod 2 → ℝ, ∀ l a, n l a = nearProb (noise fun _ => p₁)
    (lowerRatio (2 * N₁ + 3) N₁ p₁ (radii K)) C (typeSign a • ψ) l := ⟨_, fun _ _ => rfl⟩
  have hn₀ : ∀ l a, 0 ≤ n l a := fun l a => (hn l a).symm ▸
    sum_nonneg fun c _ => noise_nonneg (fun _ => h₀.le) (fun _ => by linarith) c
  obtain ⟨hpos, hrec'⟩ := hψ (2 * N₁ + 3) N₁ le_rfl le_rfl
  have hψ₀ : typeSign 0 • ψ = ψ := by rw [typeSign, if_pos rfl, one_smul]
  have hψ₁ : typeSign 1 • ψ = -ψ := by rw [typeSign, if_neg one_ne_zero, neg_one_smul]
  have hn₁ : ∀ l, nearProb (noise fun _ => p₁) (lowerRatio (2 * N₁ + 3) N₁ p₁ (radii K)) C ψ l *
      nearProb (noise fun _ => p₁) (lowerRatio (2 * N₁ + 3) N₁ p₁ (radii K)) C (-ψ) l =
        n l 0 * n l 1 := fun l => by rw [hn, hn, hψ₀, hψ₁]
  simp only [hn₁] at hpos hrec'
  have hnk : n (k + 1) 0 * n (k + 1) 1 ≤ n k 0 * n k 1 := by
    have h₁ : ∀ a, n (k + 1) a ≤ n k a := fun a => by
      rw [hn, hn]
      refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ =>
        noise_nonneg (fun _ => h₀.le) (fun _ => by linarith) t
      rw [mem_filter] at ht ⊢
      exact ⟨ht.1, fun i hi => ht.2 i (by omega)⟩
    exact mul_le_mul (h₁ 0) (h₁ 1) (hn₀ _ _) (hn₀ _ _)
  -- the parities of the rooms
  have hs := fun a b => by
    have h₁ := hring.le_left a
    have h₂ := hring.le_top b
    have h₃ := hring.le_sub a b
    have h₄ := hx a
    have h₅ := hy b
    have h₆ := hd a b
    have h₇ := hd' a b
    exact hroom k ((le_max_left _ _).trans hk) (2 * N₁ + 3) N₁ ψ le_rfl le_rfl n hn hpos hrec' L
      (x a) (y b) m (d a b) (d' a b) (by omega) (by omega) (by omega) (by omega) hm (by omega)
      (by omega) (by omega) (by omega)
  choose s hs using hs
  have hkM : ∀ {l}, l ≤ k → radii K l ≤ K ^ k := fun {l} hl => by
    unfold radii
    split_ifs
    exacts [zero_le, Nat.pow_le_pow_right hK₀ hl]
  -- the walls
  choose σ hσ₀ hσ hσS using hring.wall
  set D : (Fin 4 → X) → Fin 4 → Set (ZMod L × ZMod L × Fin 2) := fun w i =>
    nearGates L (x (w i)) (y (w (i + 1))) (d (w i) (w (i + 1))) (d' (w i) (w (i + 1))) (K ^ k)
      with hD
  set P : (Fin 4 → X) → E → ℝ := fun w => gateNoise (D w) (fun i => χ i ∘ planeBond o (o + m)) p₁ q
    with hP
  have hP₁ : ∀ w e, p₁ ≤ P w e ∧ P w e ≤ q := fun w e => by
    simp only [hP, gateNoise]
    split_ifs
    exacts [⟨le_rfl, hq.le⟩, ⟨hq.le, le_rfl⟩]
  have hP₂ : ∀ w e, 0 < P w e ∧ P w e < 1 := fun w e =>
    ⟨h₀.trans_le (hP₁ w e).1, by linarith [(hP₁ w e).2]⟩
  refine hglue V E
    {w : Fin 4 → X // s (w 0) (w 1) + s (w 1) (w 2) + s (w 2) (w 3) + s (w 3) (w 0) = 0} ends K₀ u
    (fun w => toldSpins φ left top m w.1) (fun w => u + cut ends (σ w.1)) (fun w => P w.1) Q k
    (fun w i e => ⟨gateScale χ left top K k i (w.1 i) e,
      Nat.lt_succ_of_le ((card_filter_le _ _).trans (card_range k).le)⟩)
    (c ^ 4 * (n k 0 * n k 1) ^ 4)
    (fun w => gateTuple L (fun i => x (w.1 i)) (fun i => y (w.1 (i + 1)))
      (fun i => d (w.1 i) (w.1 (i + 1))) (fun i => d' (w.1 i) (w.1 (i + 1))) p₁ K C ψ
        (fun i => χ i ∘ planeBond o (o + m)) fun _ => k)
    (fun w j => gateTuple L (fun i => x (w.1 i)) (fun i => y (w.1 (i + 1)))
      (fun i => d (w.1 i) (w.1 (i + 1))) (fun i => d' (w.1 i) (w.1 (i + 1))) p₁ K C ψ
        (fun i => χ i ∘ planeBond o (o + m)) fun i => j i)
    (fun w v hv i v' hv' h₁ => hring.notMem w.1 i v' hv' (h₁ ▸ hv)) (fun w => ⟨σ w.1, hσ₀ w.1, rfl⟩)
    (fun w e => (hP₂ w.1 e).1.le) (fun w e => ?_) (fun e j => ?_) ?_ (fun w j => ?_) (fun w j => ?_)
    (fun w t τ hτ => ?_) (fun w t => ?_) (fun w j => ?_) ?_ fun w => ?_
  · rcases hQ e with h₁ | h₁
    exacts [.inr (.inr ⟨(hP₁ w.1 e).2, h₁⟩), .inr (.inl ⟨(hP₂ w.1 e).2.le, h₁⟩)]
  · have h₁ := card_forall_le (Subtype.val_injective (p := fun w : Fin 4 → X =>
      s (w 0) (w 1) + s (w 1) (w 2) + s (w 2) (w 3) + s (w 3) (w 0) = 0))
      (f := fun i x => gateScale χ left top K k i x (e i)) (j := fun i => j i)
      (b := fun i => 24 * K ^ 2 * ((K : ℝ) ^ 2) ^ (j i : ℕ)) fun i =>
        hring.card_gateScale_eq_le (by omega) hm i (e i) (Nat.lt_succ_iff.1 (j i).2)
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h₁
    simp only [Fin.ext_iff]
    convert h₁
  · have h₁ := hring.le_card
    have : Nonempty X := (Nat.card_pos_iff.1 ((pow_pos hM 2).trans_le h₁)).1
    have h₂ := card_pow_four_le s
    rw [Nat.card_eq_fintype_card] at h₁
    rw [Fintype.card_of_subtype {w : Fin 4 → X | s (w 0) (w 1) + s (w 1) (w 2) + s (w 2) (w 3) +
      s (w 3) (w 0) = 0} fun w => mem_filter_univ w]
    have h₃ := (Nat.pow_le_pow_left h₁ 4).trans h₂
    have h₄ : (((K ^ k) ^ 2) ^ 4 : ℝ) ≤ 120 * (#{w : Fin 4 → X |
        s (w 0) (w 1) + s (w 1) (w 2) + s (w 2) (w 3) + s (w 3) (w 0) = 0} : ℕ) := by
      exact_mod_cast h₃
    rw [pow_right_comm (K : ℝ)]
    linarith
  · exact fun t ⟨a, ha⟩ => ⟨a, fun i => ⟨halfGate_subset (Nat.lt_succ_iff.1 (j i).2) (ha i).1,
      halfGate_subset (Nat.lt_succ_iff.1 (j (i + 1)).2) (ha i).2⟩⟩
  · exact hring.dependsOn_gateTuple (hw w.1) hK₀ (fun i => Nat.lt_succ_iff.1 (j i).2) hMN ho
      (by omega)
  · exact hring.add_cut_mem_gateTuple (hw w.1) hM hK₀ (fun i => hkM le_rfl) hMN ho (by omega) hτ
  · exact hring.add_mem_gateTuple (hw w.1) hM hK₀ (fun i => hkM le_rfl) hMN ho (by omega) (hσ w.1)
  · refine (hring.sum_gateTuple_le (hw w.1) hM hK₀ (fun i => hkM (Nat.lt_succ_iff.1 (j i).2)) hMN ho
      (by omega) (hP₂ w.1) (fun i e he => ?_) ⟨h₀, by linarith⟩ le_rfl hn).trans ?_
    · exact (hring.gateNoise_apply (hw w.1) hM hMN ho (by omega) i
        (hring.nearGates_subset (hw w.1) hM hMN ho (by omega) i he)).trans (if_pos he)
    · calc _ ≤ ∏ i : Fin 4, 2 * B * (n k 0 * n k 1) * B ^ (k - j i) := prod_le_prod (fun i _ =>
            mul_nonneg zero_le_two (mul_nonneg (hn₀ _ _) (hn₀ _ _))) fun i _ => ?_
        _ = _ := ?_
      · have h₁ := Nat.lt_succ_iff.1 (j i).2
        have h₂ := hrec' (j i) (by omega)
        rw [Nat.sub_add_comm h₁, pow_succ] at h₂
        have h₃ := mul_le_mul_of_nonneg_left hnk (mul_nonneg (pow_nonneg hB₀.le (k - j i)) hB₀.le)
        linarith
      · rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        field_simp
        ring
  · have h₁ := hpos.trans_le hnk
    positivity
  · refine hring.le_sum_noise_gateTuple (g := u + cut ends (σ w.1)) (hw w.1) hM hK₀ hMN ho
      (by omega) (hP₂ w.1) (hkM le_rfl) h₀ (by linarith)
      (fun e => ⟨(hP₁ w.1 e).1, by linarith [(hP₁ w.1 e).2]⟩) (hσ w.1) ?_
      (s := fun i => s (w.1 i) (w.1 (i + 1))) ((Fin.sum_univ_four _).trans w.2) hc.le (hn₀ k)
        fun i a b hab => hs (w.1 i) (w.1 (i + 1)) _ (fun e => hP₂ w.1 _) (fun e he =>
          (hring.gateNoise_apply (hw w.1) hM hMN ho (by omega) i he).trans
            (if_congr Iff.rfl rfl rfl)) a b hab
    obtain ⟨S, hS, hS'⟩ := hσS w.1
    refine (card_le_card fun e he => ?_).trans hS
    by_contra! h₁
    rw [mem_filter] at he
    have h₂ := hring.compl_subset_inside w.1 he.2.1
    exact he.2.2 (hS' e h₁ fun i v hv => ⟨(h₂.1 i v hv).symm, (h₂.2 i v hv).symm⟩)

end AdditionalLemmas.RandomBond
