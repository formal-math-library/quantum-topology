/-
Knowledge in a planar window comes from one side.
-/
import Canon.Lemmas.FerromagneticPoint.BestGuess
import Canon.Lemmas.FerromagneticPoint.Cheap
import Canon.Lemmas.FerromagneticPoint.PlanarLemma

/-!
# Knowledge in a planar window comes from one side

The spins in three sets `S`, `A` and `T` on the rim of a planar window are told up to signs.  If the
bonds in the window tell the sign of `A` relative to `S` and `T` together, then, as soon as the
noise is a little smaller, they tell it relative to one of the two sets alone, and the spins in the
other set need not be told.

## Main results

* `ComparisonTheorems.RandomBond.noiseMean_setError_mul_le`: the planar lemma in the mean.
* `ComparisonTheorems.RandomBond.exists_isCheap_of_not_tells`: what is not told is cheap with more noise.
* `ComparisonTheorems.RandomBond.exists_tells_or_tells`: the planar lemma with slack.
-/

open Finset
open scoped Classical

namespace ComparisonTheorems.RandomBond

section Told

variable {V E : Type*} {ends : E → V × V} {p : E → ℝ} {W : (V → ZMod 2) → ℝ} {A : Set V}

/-- The weights of the configurations that are constant on a set `A`, when `A` is connected by bonds
between its vertices. -/
theorem IsTurnable.told (hW : IsTurnable ends p W)
    (hA : ∀ σ : V → ZMod 2, (∀ u ∈ A, ∀ v ∈ A, σ u = σ v) → ∀ u ∈ A, ∀ v ∈ A, Joined ends p σ u v) :
    IsTurnable ends p fun x => if ∀ u ∈ A, ∀ v ∈ A, x u = x v then W x else 0 where
  nonneg x := by
    split_ifs
    exacts [hW.nonneg x, le_rfl]
  turn {σ χ} h x := by
    by_cases hσ : ∀ u ∈ A, ∀ v ∈ A, σ u = σ v
    · have hχ : ∀ u ∈ A, ∀ v ∈ A, χ u = χ v := fun u hu v hv => h u v (hA σ hσ u hu v hv)
      have h1 : ∀ y τ : V → ZMod 2, (∀ u ∈ A, ∀ v ∈ A, τ u = τ v) →
          ((∀ u ∈ A, ∀ v ∈ A, (y + τ) u = (y + τ) v) ↔ ∀ u ∈ A, ∀ v ∈ A, y u = y v) :=
        fun y τ hτ => forall₄_congr fun u hu v hv => by
          rw [Pi.add_apply, Pi.add_apply, hτ u hu v hv, add_left_inj]
      simp only [h1 _ _ hσ, h1 _ _ hχ]
      split_ifs
      exacts [hW.turn h x, rfl]
    · have h1 : ∀ y : V → ZMod 2, (∀ u ∈ A, ∀ v ∈ A, y u = y v) →
          ¬∀ u ∈ A, ∀ v ∈ A, (y + σ) u = (y + σ) v := fun y hy h2 => hσ fun u hu v hv => by
        have h3 := h2 u hu v hv
        rwa [Pi.add_apply, Pi.add_apply, hy u hu v hv, add_right_inj] at h3
      have h2 : ∀ y : V → ZMod 2, (if ∀ u ∈ A, ∀ v ∈ A, y u = y v then W y else 0) *
          (if ∀ u ∈ A, ∀ v ∈ A, (y + σ) u = (y + σ) v then W (y + σ) else 0) = 0 := fun y => by
        by_cases hy : ∀ u ∈ A, ∀ v ∈ A, y u = y v
        · rw [if_neg (h1 y hy), mul_zero]
        · rw [if_neg hy, zero_mul]
      rw [h2, h2]

/-- The weights of the configurations that are constant on `A`, when the wrong bonds are `c`. -/
noncomputable def constantWeight [Fintype E] (ends : E → V × V) (p : E → ℝ) (A : Set V)
    (c : E → ZMod 2) (x : V → ZMod 2) : ℝ :=
  if ∀ u ∈ A, ∀ v ∈ A, x u = x v then noise p (c + cut ends x) else 0

end Told

section Mean

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {ends : E → V × V} {p : E → ℝ}
  {A S : Set V} {b : ℤ → V} {m n : ℤ} {I : Finset ℤ} {c : E → ZMod 2}

/-- The weight of a pattern that is constant on `A`. -/
theorem patternSum_constantWeight (h0 : 0 ∈ I) (hA : b 0 ∈ A) (hS : A ∪ S = A ∪ b '' I)
    {U : V → ZMod 2} (hU : ∀ u ∈ A, ∀ v ∈ A, U u = U v) {φ : ℤ → ZMod 2}
    (hφ : ∀ i ∈ I, U (b i) = φ i) :
    patternSum b (constantWeight ends p A c) I φ = toldWeight ends p (A ∪ S) (c + cut ends U) := by
  rw [← zero_add φ, patternSum_add hφ, patternSum, toldWeight_eq_sum, sum_filter, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  simp only [constantWeight, hS, Pi.zero_apply, Pi.add_apply]
  by_cases hy : ∀ v ∈ A ∪ b '' I, y v = 0
  · have h1 : ∀ i ∈ I, y (b i) = 0 := fun i hi => hy _ (.inr (Set.mem_image_of_mem b hi))
    have h2 : ∀ u ∈ A, ∀ v ∈ A, y u + U u = y v + U v := fun u hu v hv => by
      rw [hy u (.inl hu), hy v (.inl hv), hU u hu v hv]
    rw [if_pos hy, if_pos h1, if_pos h2, map_add, add_assoc, add_comm (cut ends U)]
  · rw [if_neg hy]
    by_cases hy' : ∀ i ∈ I, y (b i) = 0
    · rw [if_pos hy', if_neg fun h => hy ?_]
      rintro v (hv | ⟨i, hi, rfl⟩)
      · have := h v hv _ hA
        rwa [hU v hv _ hA, add_left_inj, hy' 0 h0] at this
      · exact hy' i hi
    · rw [if_neg hy']

/-- The error of the guess of a spin in `A`. -/
theorem guessError_constantWeight (h0 : 0 ∈ I) (hA : b 0 ∈ A) (hb : ∀ i ∈ I, i ≠ 0 → b i ∉ A)
    (hS : A ∪ S = A ∪ b '' I) {x : V → ZMod 2} (hx : ∀ u ∈ A, ∀ v ∈ A, x u = x v) :
    guessError b (constantWeight ends p A c) I (x ∘ b) =
      setError ends p A S (c + cut ends x) := by
  have h1 : patternSum b (constantWeight ends p A c) I (x ∘ b + mark (· = 0)) =
      toldWeight ends p (A ∪ S) (c + cut ends x + border ends A) := by
    rw [add_assoc, border, ← map_add]
    refine patternSum_constantWeight h0 hA hS (fun u hu v hv => ?_) fun i hi => ?_
    · rw [Pi.add_apply, Pi.add_apply, Set.indicator_of_mem hu, Set.indicator_of_mem hv,
        hx u hu v hv]
      rfl
    · rcases eq_or_ne i 0 with rfl | hi0
      · simp [hA, mark]
      · simp [hb i hi hi0, mark, hi0]
  rw [guessError, setError, h1, patternSum_constantWeight (φ := x ∘ b) h0 hA hS hx fun _ _ => rfl]

/-- The mean over the wrong bonds as a mean over the configurations. -/
theorem sum_constantWeight_mul [DecidableEq E] (f : (E → ZMod 2) → ℝ) :
    ∑ c, ∑ x, constantWeight ends p A c x * f (c + cut ends x) =
      #{x : V → ZMod 2 | ∀ u ∈ A, ∀ v ∈ A, x u = x v} * noiseMean p f := by
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  simp only [constantWeight]
  split_ifs
  · exact Fintype.sum_equiv (Equiv.addRight (cut ends x)) _ _ fun c => rfl
  · simp

/-- **The planar lemma in the mean.** -/
theorem noiseMean_setError_mul_le [DecidableEq E] (h₀ : ∀ e, 0 ≤ p e) (h₁ : ∀ e, p e ≤ 1)
    (hA : ∀ σ : V → ZMod 2, (∀ u ∈ A, ∀ v ∈ A, σ u = σ v) → ∀ u ∈ A, ∀ v ∈ A, Joined ends p σ u v)
    (hb : IsPlanarRim ends p b n m) (hm : 0 ≤ m) (hn : 0 < n) (hbA : b 0 ∈ A)
    (hbA' : ∀ i ∈ Icc (-n) m, i ≠ 0 → b i ∉ A) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    noiseMean p (fun c => setError ends p A (b '' Set.Icc 1 m) c *
        setError ends p A (b '' Set.Icc (-n) (-1)) c) ≤
      7 * η + (η ^ 42)⁻¹ *
        noiseMean p (setError ends p A (b '' Set.Icc (-n) (-1) ∪ b '' Set.Icc 1 m)) := by
  set N : ℝ := (#{x : V → ZMod 2 | ∀ u ∈ A, ∀ v ∈ A, x u = x v} : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 (card_pos.2 ⟨0, by simp⟩)
  -- the guesses in terms of the wrong bonds
  have h1 : ∀ (I : Finset ℤ) (J : Set ℤ), I ⊆ Icc (-n) m → (∀ i, i ∈ I ↔ i = 0 ∨ i ∈ J) → ∀ c x,
      (∀ u ∈ A, ∀ v ∈ A, x u = x v) → guessError b (constantWeight ends p A c) I (x ∘ b) =
        setError ends p A (b '' J) (c + cut ends x) := fun I J hI hIJ c x hx => by
    refine guessError_constantWeight ((hIJ 0).2 (.inl rfl)) hbA (fun i hi => hbA' i (hI hi)) ?_ hx
    refine Set.Subset.antisymm (Set.union_subset_union_right _ (Set.image_mono fun i hi =>
      (hIJ i).2 (.inr hi))) (Set.union_subset Set.subset_union_left ?_)
    rintro _ ⟨i, hi, rfl⟩
    rcases (hIJ i).1 hi with rfl | hi
    exacts [.inl hbA, .inr ⟨i, hi, rfl⟩]
  have h2 := h1 (Icc 0 m) (Set.Icc 1 m) (Icc_subset_Icc_left (by omega))
    (by simp only [mem_Icc, Set.mem_Icc]; omega)
  have h3 := h1 (Icc (-n) 0) (Set.Icc (-n) (-1)) (Icc_subset_Icc_right hm)
    (by simp only [mem_Icc, Set.mem_Icc]; omega)
  have h4 := h1 (Icc (-n) m) (Set.Icc (-n) (-1) ∪ Set.Icc 1 m) subset_rfl
    (by simp only [mem_Icc, Set.mem_Icc, Set.mem_union]; omega)
  rw [← Set.image_union]
  -- the planar lemma for given wrong bonds
  have h5 : ∀ c, ∑ x, constantWeight ends p A c x * (setError ends p A (b '' Set.Icc 1 m)
      (c + cut ends x) * setError ends p A (b '' Set.Icc (-n) (-1)) (c + cut ends x)) ≤
      7 * η * ∑ x, constantWeight ends p A c x * 1 + (η ^ 42)⁻¹ *
        ∑ x, constantWeight ends p A c x *
          setError ends p A (b '' (Set.Icc (-n) (-1) ∪ Set.Icc 1 m)) (c + cut ends x) := fun c => by
    have hW : IsTurnable ends p (constantWeight ends p A c) :=
      (isTurnable_noise ends h₀ h₁ c).told hA
    have h6 : ∀ F G : (V → ZMod 2) → ℝ, (∀ x, (∀ u ∈ A, ∀ v ∈ A, x u = x v) → F x = G x) →
        ∑ x, constantWeight ends p A c x * G x = ∑ x, constantWeight ends p A c x * F x :=
      fun F G hFG => sum_congr rfl fun x _ => by
        by_cases hx : ∀ u ∈ A, ∀ v ∈ A, x u = x v
        · rw [hFG x hx]
        · simp only [constantWeight, if_neg hx, zero_mul]
    rw [h6 _ _ (h4 c), h6 (fun x => guessError b (constantWeight ends p A c) (Icc 0 m) (x ∘ b) *
      guessError b (constantWeight ends p A c) (Icc (-n) 0) (x ∘ b)) _ fun x hx => by
        rw [h2 c x hx, h3 c x hx]]
    simp only [mul_one]
    have h7 : 0 ≤ ∑ x, constantWeight ends p A c x := sum_nonneg fun x _ => hW.nonneg x
    have h8 : 0 ≤ ∑ x, constantWeight ends p A c x *
        guessError b (constantWeight ends p A c) (Icc (-n) m) (x ∘ b) :=
      sum_nonneg fun x _ => mul_nonneg (hW.nonneg x) (guessError_nonneg hW.nonneg _)
    rcases le_or_gt (∑ x, constantWeight ends p A c x *
      guessError b (constantWeight ends p A c) (Icc (-n) m) (x ∘ b))
        (η ^ 42 * ∑ x, constantWeight ends p A c x) with h9 | h9
    · refine (sum_guessError_mul_le hW hb hm hn hη hη' h9).trans (le_add_of_nonneg_right ?_)
      positivity
    · have h10 : ∑ x, constantWeight ends p A c x *
          (guessError b (constantWeight ends p A c) (Icc 0 m) (x ∘ b) *
            guessError b (constantWeight ends p A c) (Icc (-n) 0) (x ∘ b)) ≤
          ∑ x, constantWeight ends p A c x := sum_le_sum fun x _ => by
        refine mul_le_of_le_one_right (hW.nonneg x)
          (mul_le_one₀ ?_ (guessError_nonneg hW.nonneg _) ?_)
        · exact (guessError_le_half hW.nonneg _).trans (by norm_num)
        · exact (guessError_le_half hW.nonneg _).trans (by norm_num)
      have h11 := (lt_inv_mul_iff₀ (pow_pos hη 42)).2 h9
      have h12 : 0 ≤ 7 * η * ∑ x, constantWeight ends p A c x := by positivity
      linarith
  have h6 := sum_le_sum fun c (_ : c ∈ univ) => h5 c
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_constantWeight_mul fun c =>
      setError ends p A (b '' Set.Icc 1 m) c * setError ends p A (b '' Set.Icc (-n) (-1)) c,
    sum_constantWeight_mul fun _ => 1, sum_constantWeight_mul, ← hN] at h6
  have h7 : noiseMean p (fun _ => 1) = 1 := by simp only [noiseMean, mul_one, sum_noise]
  rw [h7] at h6
  refine le_of_mul_le_mul_left ?_ hN0
  linarith

end Mean

section Slack

/-- The truth is rarely much less likely than another class. -/
theorem sum_likelihood_lt_mul_le {A G : Type*} [AddCommGroup A] [AddCommGroup G] [Fintype A]
    [Fintype G] {ω : A → ℝ} (hω : ∀ a, 0 ≤ ω a) (hω₁ : ∑ a, ω a = 1) (d : G →+ A) (g : A) {κ : ℝ}
    (hκ : 0 ≤ κ) : ∑ a with likelihood ω d a < κ * likelihood ω d (a + g), ω a ≤ κ := by
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have h₁ := sum_mul_eq_sum_likelihood (d := d) ω (f := fun _ => 1) fun _ _ => rfl
  have h₂ := sum_mul_eq_sum_likelihood (d := d) ω
    (f := fun a => if likelihood ω d a < κ * likelihood ω d (a + g) then 1 else 0) fun t x => by
      simp only [add_right_comm _ (d x), likelihood_add]
  simp only [mul_one, hω₁] at h₁
  simp only [mul_ite, mul_one, mul_zero] at h₂
  have h₃ : ∑ t, likelihood ω d t = Fintype.card G :=
    ((eq_div_iff hG.ne').1 h₁).symm.trans (one_mul _)
  rw [sum_filter, h₂, div_le_iff₀ hG, ← h₃, mul_sum, ← Equiv.sum_comp (Equiv.addRight g) fun t =>
    κ * likelihood ω d t]
  refine sum_le_sum fun t _ => ?_
  split_ifs with h₄
  · exact h₄.le
  · exact mul_nonneg hκ (likelihood_nonneg hω _)

/-- **What is not told is cheap** as soon as the noise has grown. -/
theorem exists_isCheap_of_not_tells {q p : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1 / 2) {δ δ' : ℝ}
    (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∃ κ > 0, ∀ (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (ends : E → V × V) (W A S : Set V), ¬Tells ends (fun _ => q) W A S δ →
      IsCheap (noise (seen (fun _ => p) (inside ends W)))
        ((cut ends).comp (vanishing (A ∪ S)).subtype) (border ends A) κ δ' := by
  obtain ⟨κ, hκ, h⟩ := exists_forall_sum_noise_le hq hqp hp (half_pos hδ) (half_pos hδ) hδ'
  refine ⟨κ, hκ, fun V E _ _ _ _ ends W A S hT => h E (vanishing (A ∪ S))
    ((cut ends).comp (vanishing (A ∪ S)).subtype) (seen (fun _ => q) (inside ends W)) _ _
    (fun e => ?_) ?_⟩
  · by_cases he : e ∈ inside ends W
    · exact .inr (.inr ⟨if_pos he, if_pos he⟩)
    · exact .inr (.inl ⟨by rw [seen, if_neg he]; norm_num, if_neg he⟩)
  · have hq' : ∀ e : E, 0 < (fun _ => q) e ∧ (fun _ => q) e < 1 :=
      fun _ => ⟨hq, by dsimp only; linarith⟩
    have h1 := lt_of_not_ge fun h1 =>
      hT ((tells_posterior hq').mono subset_rfl subset_rfl subset_rfl h1)
    have hP := seen_mem hq' (inside ends W)
    change δ / 2 ≤ ∑ a with δ / 2 * toldWeight ends (seen (fun _ => q) (inside ends W)) (A ∪ S) a ≤
      toldWeight ends (seen (fun _ => q) (inside ends W)) (A ∪ S) (a + border ends A), _
    generalize seen (fun _ => q) (inside ends W) = P at *
    have hw := toldWeight_pos (ends := ends) (K := A ∪ S) hP
    have h2 : noiseMean P (fun c => toldWeight ends P (A ∪ S) (c + border ends A) /
        (toldWeight ends P (A ∪ S) c + toldWeight ends P (A ∪ S) (c + border ends A))) ≤
        δ / 2 + ∑ a with δ / 2 * toldWeight ends P (A ∪ S) a ≤
          toldWeight ends P (A ∪ S) (a + border ends A), noise P a := by
      have h3 : ∑ c, δ / 2 * noise P c = δ / 2 := by rw [← mul_sum, sum_noise, mul_one]
      rw [sum_filter]
      refine le_of_le_of_eq (sum_le_sum fun c _ => ?_) (sum_add_distrib.trans (congrArg (· + _) h3))
      have h3 := (noise_pos hP c).le
      have h4 := add_pos (hw c) (hw (c + border ends A))
      split_ifs with h5
      · have h6 := (div_le_one h4).2 (le_add_of_nonneg_left (hw c).le)
        have h7 := mul_le_mul_of_nonneg_left h6 h3
        have h8 : 0 ≤ δ / 2 * noise P c := by positivity
        linarith
      · rw [add_zero, mul_comm]
        refine mul_le_mul_of_nonneg_right ((div_le_iff₀ h4).2 ?_) h3
        have h6 : 0 ≤ δ / 2 * toldWeight ends P (A ∪ S) (c + border ends A) :=
          mul_nonneg (half_pos hδ).le (hw _).le
        linarith
    linarith

/-- Where two relative signs are cheap, both guesses are often wrong. -/
theorem le_noiseMean_setError_mul {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {ends : E → V × V} {p : E → ℝ} (h : ∀ e, 0 < p e ∧ p e < 1) {A : Set V}
    {S : Fin 2 → Set V} {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 8)
    (hS : ∀ i, IsCheap (noise p) ((cut ends).comp (vanishing (A ∪ S i)).subtype) (border ends A) κ
      (1 / 8)) :
    κ ^ 2 / 8 ≤ noiseMean p fun c => setError ends p A (S 0) c * setError ends p A (S 1) c := by
  have hp := fun c => (noise_pos h c).le
  set w : Fin 2 → (E → ZMod 2) → ℝ := fun i => toldWeight ends p (A ∪ S i) with hw
  have hw0 : ∀ i c, 0 < w i c := fun i => toldWeight_pos h
  have h1 : ∀ i, ∑ c with w i (c + border ends A) < κ * w i c, noise p c ≤ 1 / 8 := hS
  have h2 : ∀ i, ∑ c with w i c < κ * w i (c + border ends A), noise p c ≤ 1 / 8 := fun i =>
    (sum_likelihood_lt_mul_le hp (sum_noise p) _ _ hκ.le).trans hκ'
  -- a guess is wrong with a certain probability if no class is unlikely
  have h3 : ∀ i c, 0 ≤ setError ends p A (S i) c := fun i c =>
    div_nonneg (le_min (hw0 i c).le (hw0 i _).le) (add_pos (hw0 i c) (hw0 i _)).le
  have h4 : ∀ i c, ¬w i (c + border ends A) < κ * w i c → ¬w i c < κ * w i (c + border ends A) →
      κ / 2 ≤ setError ends p A (S i) c := fun i c h5 h6 => by
    have h7 := hw0 i c
    have h8 := hw0 i (c + border ends A)
    rw [setError, le_div_iff₀ (add_pos h7 h8)]
    refine le_min ?_ ?_ <;> nlinarith
  have h5 : ∀ c, κ ^ 2 / 4 * (1 - ∑ i, ((if w i (c + border ends A) < κ * w i c then 1 else 0) +
      if w i c < κ * w i (c + border ends A) then 1 else 0)) ≤
        setError ends p A (S 0) c * setError ends p A (S 1) c := fun c => by
    by_cases h5 : ∀ i, ¬w i (c + border ends A) < κ * w i c ∧ ¬w i c < κ * w i (c + border ends A)
    · have h6 := mul_le_mul (h4 0 c (h5 0).1 (h5 0).2) (h4 1 c (h5 1).1 (h5 1).2) (half_pos hκ).le
        (h3 0 c)
      simp only [if_neg (h5 _).1, if_neg (h5 _).2, add_zero, sum_const_zero]
      linarith
    · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
        (mul_nonneg (h3 0 c) (h3 1 c))
      push Not at h5
      obtain ⟨i, hi⟩ := h5
      refine sub_nonpos.2 (le_trans ?_ (single_le_sum (fun j _ => ?_) (mem_univ i)))
      · by_cases h6 : w i (c + border ends A) < κ * w i c
        · rw [if_pos h6]
          split_ifs <;> norm_num
        · rw [if_neg h6, if_pos (hi (not_lt.1 h6)), zero_add]
      · split_ifs <;> norm_num
  have h6 := sum_le_sum fun c (_ : c ∈ univ) => mul_le_mul_of_nonneg_left (h5 c) (hp c)
  refine le_trans ?_ h6
  have h7 : ∀ c, noise p c * (κ ^ 2 / 4 * (1 - ∑ i,
      ((if w i (c + border ends A) < κ * w i c then 1 else 0) +
        if w i c < κ * w i (c + border ends A) then 1 else 0))) =
      κ ^ 2 / 4 * (noise p c - ∑ i,
        ((if w i (c + border ends A) < κ * w i c then noise p c else 0) +
          if w i c < κ * w i (c + border ends A) then noise p c else 0)) := fun c => by
    rw [mul_left_comm, mul_sub, mul_one, mul_sum]
    simp only [mul_add, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl fun c _ => h7 c, ← mul_sum, sum_sub_distrib, sum_noise, sum_comm]
  simp only [sum_add_distrib, ← sum_filter, Fin.sum_univ_two]
  have := h1 0
  have := h1 1
  have := h2 0
  have := h2 1
  nlinarith [pow_pos hκ 2]

/-- The planar lemma with slack, for labels. -/
theorem exists_tells_or_tells_of_rim {q p : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1 / 2) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (ends : E → V × V) (W A : Set V) (b : ℤ → V) (n m : ℤ),
      (∀ σ : V → ZMod 2, (∀ u ∈ A, ∀ v ∈ A, σ u = σ v) → ∀ u ∈ A, ∀ v ∈ A,
        Joined ends (seen (fun _ => p) (inside ends W)) σ u v) →
      IsPlanarRim ends (seen (fun _ => p) (inside ends W)) b n m → 0 ≤ m → 0 < n → b 0 ∈ A →
      (∀ i ∈ Icc (-n) m, i ≠ 0 → b i ∉ A) →
      Tells ends (fun _ => p) W A (b '' Set.Icc (-n) (-1) ∪ b '' Set.Icc 1 m) ε →
      Tells ends (fun _ => q) W A (b '' Set.Icc 1 m) δ ∨
        Tells ends (fun _ => q) W A (b '' Set.Icc (-n) (-1)) δ := by
  obtain ⟨κ, hκ, h⟩ := exists_isCheap_of_not_tells hq hqp hp hδ (by norm_num : (0 : ℝ) < 1 / 8)
  set μ := min κ (1 / 8) with hμ
  have hμ0 : 0 < μ := lt_min hκ (by norm_num)
  have hμ1 : μ ≤ 1 / 8 := min_le_right _ _
  set η := μ ^ 2 / 112 with hη
  have hη0 : 0 < η := by positivity
  refine ⟨η ^ 42 * (μ ^ 2 / 32), by positivity, fun V E _ _ _ _ ends W A b n m hA hb hm hn hbA hbA'
    hT => ?_⟩
  by_contra! hc
  have hp' : ∀ e : E, 0 < (fun _ => p) e ∧ (fun _ => p) e < 1 :=
    fun _ => ⟨hq.trans hqp, by dsimp only; linarith⟩
  have hP := seen_mem hp' (inside ends W)
  have h1 := hT.noiseMean_setError_le hp' (Set.disjoint_left.2 ?_)
  · have h2 := noiseMean_setError_mul_le (fun e => (hP e).1.le) (fun e => (hP e).2.le) hA hb hm hn
      hbA hbA' hη0 (by nlinarith)
    have h3 := le_noiseMean_setError_mul (ends := ends) hP (A := A)
      (S := ![b '' Set.Icc 1 m, b '' Set.Icc (-n) (-1)]) hμ0 hμ1 fun i =>
        IsCheap.mono (κ := κ) (ε := 1 / 8) ?_ (fun c => (noise_pos hP c).le) (min_le_left _ _)
          le_rfl
    · have h4 := h3.trans h2
      have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (η ^ 42)⁻¹)
      rw [inv_mul_cancel_left₀ (by positivity)] at h5
      have : 0 < μ ^ 2 := by positivity
      linarith
    · fin_cases i
      exacts [h V E ends W A _ hc.1, h V E ends W A _ hc.2]
  · rintro v hv (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> rw [Set.mem_Icc] at hi <;>
      exact hbA' i (mem_Icc.2 (by omega)) (by omega) hv

/-- A finite set in the order of a function. -/
theorem exists_image_Icc_eq {V : Type*} [Nonempty V] (S : Finset V) (r : V → ℤ)
    (hr : Set.InjOn r S) : ∃ (k : ℕ) (f : ℤ → V), f '' Set.Icc 1 k = S ∧
      ∀ i j : ℤ, 1 ≤ i → i < j → j ≤ k → r (f i) < r (f j) := by
  induction S using Finset.induction_on_max_value r with
  | empty => exact ⟨0, fun _ => Classical.arbitrary V, by simp, by omega⟩
  | insert a S ha hmax ih =>
    obtain ⟨k, f, hf, h⟩ := ih (hr.mono (by simp))
    have h1 : ∀ i : ℤ, 1 ≤ i → i ≤ k → f i ∈ S := fun i hi hi' =>
      hf.subset (Set.mem_image_of_mem f ⟨hi, hi'⟩)
    refine ⟨k + 1, fun i => if i = k + 1 then a else f i, ?_, fun i j hi hij hj => ?_⟩
    · ext v
      simp only [Set.mem_image, Set.mem_Icc, coe_insert, Set.mem_insert_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        split_ifs with h2
        exacts [.inl rfl, .inr (h1 i hi.1 (by push_cast at hi; omega))]
      · rintro (rfl | hv)
        · exact ⟨k + 1, by push_cast; omega, if_pos rfl⟩
        · obtain ⟨i, hi, rfl⟩ := hf.superset hv
          rw [Set.mem_Icc] at hi
          exact ⟨i, by push_cast; omega, if_neg (by omega)⟩
    · push_cast at hj
      dsimp only
      rw [if_neg (by omega)]
      split_ifs with h2
      · have h3 := h1 i (by omega) (by omega)
        refine (hmax _ h3).lt_of_ne fun h4 => ha ?_
        rwa [← hr (by simp [h3]) (by simp) h4]
      · exact h i j hi hij (by omega)

/-- **The planar lemma with slack.** The sets `S`, `A`, `T` lie in this order on the rim of a planar
window, and `A` is connected.  If `A` is known from `S` and `T` together, then with less noise it is
known from one of them alone. -/
theorem exists_tells_or_tells {q p : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1 / 2) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (ends : E → V × V) (W A S T : Set V) (r : V → ℤ), A.Nonempty → S.Nonempty →
      (∀ u ∈ A, ∀ v ∈ A, Linked ends W (· ∈ A) u v) →
      (∀ u ∈ S, ∀ v ∈ A, r u < r v) → (∀ u ∈ A, ∀ v ∈ T, r u < r v) →
      Set.InjOn r S → Set.InjOn r T →
      (∀ (P Q : V → Prop), ∀ u₁ ∈ A ∪ S ∪ T, ∀ u₂ ∈ A ∪ S ∪ T, ∀ u₃ ∈ A ∪ S ∪ T, ∀ u₄ ∈ A ∪ S ∪ T,
        r u₁ < r u₂ → r u₂ < r u₃ → r u₃ < r u₄ → Linked ends W P u₁ u₃ → Linked ends W Q u₂ u₄ →
          ∃ v, P v ∧ Q v) →
      Tells ends (fun _ => p) W A (S ∪ T) ε →
      Tells ends (fun _ => q) W A S δ ∨ Tells ends (fun _ => q) W A T δ := by
  obtain ⟨ε, hε, h⟩ := exists_tells_or_tells_of_rim hq hqp hp hδ
  refine ⟨ε, hε, fun V E _ _ _ _ ends W A S T r hA hS hAA hSA hAT hrS hrT hX hT => ?_⟩
  obtain ⟨a, ha⟩ := hA
  have : Nonempty V := ⟨a⟩
  obtain ⟨m, f, hf, hfr⟩ := exists_image_Icc_eq T.toFinset r (by simpa using hrT)
  obtain ⟨n, g, hg, hgr⟩ := exists_image_Icc_eq S.toFinset (fun v => -r v)
    (fun u hu v hv h => hrS (by simpa using hu) (by simpa using hv) (neg_injective h))
  rw [Set.coe_toFinset] at hf hg
  -- the labels
  set b : ℤ → V := fun i => if 0 < i then f i else if i < 0 then g (-i) else a with hb
  have hb1 : ∀ i, 0 < i → b i = f i := fun i hi => if_pos hi
  have hb2 : ∀ i, i < 0 → b i = g (-i) := fun i hi => (if_neg hi.not_gt).trans (if_pos hi)
  have hb0 : b 0 = a := by simp [hb]
  have hbT : b '' Set.Icc 1 m = T := by
    rw [← hf]
    exact Set.image_congr fun i hi => hb1 i hi.1
  have hbS : b '' Set.Icc (-n) (-1) = S := by
    rw [← hg]
    ext v
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨-i, by omega, (hb2 i (by omega)).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨-i, by omega, (hb2 (-i) (by omega)).trans (by rw [neg_neg])⟩
  have hn : 0 < (n : ℤ) := by
    obtain ⟨v, hv⟩ := hS
    obtain ⟨i, hi, -⟩ := hg.superset hv
    rw [Set.mem_Icc] at hi
    omega
  have hS' : ∀ i : ℤ, -n ≤ i → i < 0 → b i ∈ S := fun i hi hi' =>
    hbS.subset (Set.mem_image_of_mem b ⟨hi, by omega⟩)
  have hT' : ∀ i : ℤ, 0 < i → i ≤ m → b i ∈ T := fun i hi hi' =>
    hbT.subset (Set.mem_image_of_mem b ⟨by omega, hi'⟩)
  have hlt : ∀ i j : ℤ, -n ≤ i → i < j → j ≤ m → r (b i) < r (b j) := fun i j hi hij hj => by
    rcases lt_trichotomy i 0 with h1 | rfl | h1
    · rcases lt_trichotomy j 0 with h2 | rfl | h2
      · rw [hb2 i h1, hb2 j h2]
        exact neg_lt_neg_iff.1 (hgr (-j) (-i) (by omega) (by omega) (by omega))
      · exact hb0 ▸ hSA _ (hS' i hi h1) a ha
      · exact (hSA _ (hS' i hi h1) a ha).trans (hAT a ha _ (hT' j h2 hj))
    · exact hb0 ▸ hAT a ha _ (hT' j hij hj)
    · rw [hb1 i h1, hb1 j (h1.trans hij)]
      exact hfr i j (by omega) hij hj
  have hmem : ∀ i : ℤ, -n ≤ i → i ≤ m → b i ∈ A ∪ S ∪ T := fun i hi hi' => by
    rcases lt_trichotomy i 0 with h1 | rfl | h1
    exacts [.inl (.inr (hS' i hi h1)), .inl (.inl (hb0 ▸ ha)), .inr (hT' i h1 hi')]
  have h1 := h V E ends W A b n m (fun σ hσ u hu v hv => ?_)
    (fun i j k l hi hij hjk hkl hl σ hik hjl => ?_) (by omega) hn (hb0 ▸ ha)
    (fun i hi hi0 hiA => ?_)
  · rw [hbS, hbT] at h1
    exact (h1 hT).symm
  · -- the set `A` is connected
    refine Relation.ReflTransGen.mono (fun u v h2 => ⟨hσ u h2.1.1 v h2.1.2, h2.2.imp fun e he =>
      ⟨fun h3 => hp.ne ?_, he.2⟩⟩) _ _ (hAA u hu v hv)
    rwa [seen, if_pos he.1] at h3
  · -- paths that cross
    have key : ∀ u v, Joined ends (seen (fun _ => p) (inside ends W)) σ u v →
        Linked ends W (Joined ends (seen (fun _ => p) (inside ends W)) σ u) u v := fun u v huv => by
      induction huv with
      | refl => exact .refl
      | tail hv hvw ih =>
        refine ih.tail ⟨⟨hv, hv.tail hvw⟩, hvw.2.imp fun e he => ⟨?_, he.2⟩⟩
        by_contra h2
        exact he.1 (if_neg h2)
    obtain ⟨v, hv, hv'⟩ := hX _ _ (b i) (hmem i hi (by omega)) (b j) (hmem j (by omega) (by omega))
      (b k) (hmem k (by omega) (by omega)) (b l) (hmem l (by omega) hl) (hlt i j hi hij (by omega))
      (hlt j k (by omega) hjk (by omega)) (hlt k l (by omega) hkl hl) (key _ _ hik) (key _ _ hjl)
    exact hv.trans hv'.symm
  · rw [mem_Icc] at hi
    rcases lt_or_gt_of_ne hi0 with h2 | h2
    · exact (hSA _ (hS' i hi.1 h2) _ hiA).false
    · exact (hAT _ hiA _ (hT' i h2 hi.2)).false

end Slack

end ComparisonTheorems.RandomBond
