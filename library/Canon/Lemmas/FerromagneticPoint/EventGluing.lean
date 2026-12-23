/-
Gluing two open relative signs on an event.
-/
import Canon.Lemmas.FerromagneticPoint.ArcLanding
import Canon.Lemmas.FerromagneticPoint.OneSide

/-!
# Gluing on an event

The told sets `S`, `A` and `T` lie in this order on the rim of a planar network.  If the relative
sign of `A` and `S` is open, and that of `A` and `T` too, then `A` is not known from `S` and `T`
together, as soon as the noise has grown a little.  This holds on every event that does not see the
spins, however rare it is, if the noise stays the same where the event is found.

## Main results

* `AdditionalLemmas.RandomBond.noiseMean_mul_setError_mul_le`: the planar lemma on an event.
* `AdditionalLemmas.RandomBond.pow_mul_le_sum_noise`: two observers of an event.
* `AdditionalLemmas.RandomBond.exists_le_noiseMean_mul_setError`: gluing on an event.
-/

open Finset
open scoped Classical
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

section Planar

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {ends : E → V × V} {p : E → ℝ}
  {A S : Set V} {b : ℤ → V} {m n : ℤ} {I : Finset ℤ} {c : E → ZMod 2}

/-- **The planar lemma on an event** `f` that does not see the spins outside `A`. -/
theorem noiseMean_mul_setError_mul_le [DecidableEq E] (h₀ : ∀ e, 0 ≤ p e) (h₁ : ∀ e, p e ≤ 1)
    (hA : ∀ σ : V → ZMod 2, (∀ u ∈ A, ∀ v ∈ A, σ u = σ v) → ∀ u ∈ A, ∀ v ∈ A, Joined ends p σ u v)
    (hb : IsPlanarRim ends p b n m) (hm : 0 ≤ m) (hn : 0 < n) (hbA : b 0 ∈ A)
    (hbA' : ∀ i ∈ Icc (-n) m, i ≠ 0 → b i ∉ A) {f : (E → ZMod 2) → ℝ} (hf₀ : ∀ c, 0 ≤ f c)
    (hf : ∀ c σ, (∀ u ∈ A, ∀ v ∈ A, σ u = σ v) → f (c + cut ends σ) = f c) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 4) :
    noiseMean p (fun c => f c * (setError ends p A (b '' Set.Icc 1 m) c *
        setError ends p A (b '' Set.Icc (-n) (-1)) c)) ≤
      7 * η * noiseMean p f + (η ^ 42)⁻¹ * noiseMean p fun c => f c *
        setError ends p A (b '' Set.Icc (-n) (-1) ∪ b '' Set.Icc 1 m) c := by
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
  have h5 : ∀ c, ∑ x, constantWeight ends p A c x * (f (c + cut ends x) *
      (setError ends p A (b '' Set.Icc 1 m) (c + cut ends x) *
        setError ends p A (b '' Set.Icc (-n) (-1)) (c + cut ends x))) ≤
      7 * η * ∑ x, constantWeight ends p A c x * f (c + cut ends x) + (η ^ 42)⁻¹ *
        ∑ x, constantWeight ends p A c x * (f (c + cut ends x) *
          setError ends p A (b '' (Set.Icc (-n) (-1) ∪ Set.Icc 1 m)) (c + cut ends x)) :=
    fun c => by
    have hW : IsTurnable ends p (constantWeight ends p A c) :=
      (isTurnable_noise ends h₀ h₁ c).told hA
    have h6 : ∀ F G : (V → ZMod 2) → ℝ, (∀ x, (∀ u ∈ A, ∀ v ∈ A, x u = x v) → F x = G x) →
        ∑ x, constantWeight ends p A c x * (f (c + cut ends x) * G x) =
          f c * ∑ x, constantWeight ends p A c x * F x := fun F G hFG => by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : ∀ u ∈ A, ∀ v ∈ A, x u = x v
      · rw [hFG x hx, hf c x hx]
        ring
      · simp only [constantWeight, if_neg hx, zero_mul, mul_zero]
    have h6' := h6 (fun _ => 1) (fun _ => 1) fun _ _ => rfl
    simp only [mul_one] at h6'
    rw [h6 _ _ (h4 c), h6', h6 (fun x =>
      guessError b (constantWeight ends p A c) (Icc 0 m) (x ∘ b) *
        guessError b (constantWeight ends p A c) (Icc (-n) 0) (x ∘ b)) _ fun x hx => by
          rw [h2 c x hx, h3 c x hx], mul_left_comm _ (f c), mul_left_comm _ (f c), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hf₀ c)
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
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_constantWeight_mul fun c => f c *
      (setError ends p A (b '' Set.Icc 1 m) c * setError ends p A (b '' Set.Icc (-n) (-1)) c),
    sum_constantWeight_mul f, sum_constantWeight_mul fun c => f c * _, ← hN] at h6
  refine le_of_mul_le_mul_left ?_ hN0
  linarith

end Planar

/-- The mean of a power, for weights that do not add up to one. -/
theorem pow_mul_sum_le {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) (h : c * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i * x i)
    (M : ℕ) : c ^ M * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i * x i ^ M := by
  have h1 : ∀ i ∈ s, c ^ M * (w i + M * (w i * x i / c - w i)) ≤ w i * x i ^ M := fun i hi => by
    have h2 : 0 ≤ x i / c := div_nonneg (hx i hi) hc.le
    have h3 := mul_le_mul_of_nonneg_left (one_add_mul_sub_le_pow (a := x i / c) (by linarith) M)
      (mul_nonneg (pow_nonneg hc.le M) (hw i hi))
    have h4 : c ^ M * w i * (x i / c) ^ M = w i * x i ^ M := by
      rw [div_pow, mul_comm (c ^ M), mul_assoc, mul_div_cancel₀ _ (pow_pos hc M).ne']
    rw [← h4]
    exact le_of_eq_of_le (by ring) h3
  refine le_trans ?_ (sum_le_sum h1)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_div]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg M.cast_nonneg ?_))
    (pow_nonneg hc.le M)
  rw [sub_nonneg, le_div_iff₀ hc, mul_comm]
  exact h

section Discs

variable {E : Type*} [Fintype E] {P P' R : E → ℝ} {D D₁ D₂ : Set E}

/-- A set of wrong bonds that is possible contains no bond that is certainly right. -/
theorem noise_eq_zero {c : E → ZMod 2} {e : E} (he : P e = 0) (hc : c e ≠ 0) : noise P c = 0 :=
  prod_eq_zero (mem_univ e) (by rw [if_neg hc, he])

/-- The noise on the bonds in `D`. -/
noncomputable def within (P : E → ℝ) (D : Set E) (e : E) : ℝ :=
  if e ∈ D then P e else 0

variable [DecidableEq E]

/-- A mean depends on the possible errors only. -/
theorem noiseMean_congr_of_ne_zero {F G : (E → ZMod 2) → ℝ}
    (h : ∀ c, (∀ e, P e = 0 → c e = 0) → F c = G c) : noiseMean P F = noiseMean P G :=
  sum_congr rfl fun c _ => by
    by_cases hc : ∀ e, P e = 0 → c e = 0
    · rw [h c hc]
    · push Not at hc
      obtain ⟨e, he, hc⟩ := hc
      rw [noise_eq_zero he hc, zero_mul, zero_mul]

/-- The errors on the bonds in `D` and on the others are independent. -/
theorem noiseMean_eq_noiseMean_within (P : E → ℝ) (D : Set E) (F : (E → ZMod 2) → ℝ) :
    noiseMean P F = noiseMean (within P D) fun d => noiseMean (within P Dᶜ) fun a => F (a + d) := by
  have h : ∀ c, noise P c = ∑ d, noise (within P D) d * noise (within P Dᶜ) (c + d) :=
    noise_eq_sum fun e => by
      by_cases he : e ∈ D <;> simp [within, he]
  simp only [noiseMean, h, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => Fintype.sum_equiv (Equiv.addRight d) _ _ fun c => ?_
  simp only [Equiv.coe_addRight, add_add_self, mul_assoc]

/-- The mean of a constant. -/
theorem noiseMean_const (P : E → ℝ) (c : ℝ) : noiseMean P (fun _ => c) = c := by
  rw [noiseMean, ← sum_mul, sum_noise, one_mul]

/-- A constant factor. -/
theorem noiseMean_const_mul (P : E → ℝ) (c : ℝ) (F : (E → ZMod 2) → ℝ) :
    noiseMean P (fun a => c * F a) = c * noiseMean P F := by
  simp only [noiseMean, mul_sum, mul_left_comm]

/-- **Two observers of an event.**  The errors on the bonds in `D₁` and `D₂` are the same for two
observers, and there is further noise `R` for the second one on the other bonds.  The event `f₁` is
found in `D₁` and `f₂` in `D₂`.  If `X`, which does not see `D₂`, is large on the event `f₁`, and
`Y`, which does not see `D₁`, on the event `f₂`, then both are large together on both events. -/
theorem pow_mul_le_sum_noise {M : ℕ} (hM : M ≠ 0) (hP : ∀ e, 0 ≤ P e ∧ P e ≤ 1)
    (hR : ∀ e, 0 ≤ R e ∧ R e ≤ 1) (hRD : ∀ e ∈ D₁ ∪ D₂, R e = 0)
    (hP' : ∀ e, P' e = P e * (1 - R e) + (1 - P e) * R e) (hRH : IsReverseHypercontractive M
      fun a a' => noise (within P (D₁ ∪ D₂)ᶜ) a * noise R (a - a')) (hD : Disjoint D₁ D₂)
    {f₁ f₂ X Y : (E → ZMod 2) → ℝ} (hf₁ : ∀ c, 0 ≤ f₁ c) (hf₂ : ∀ c, 0 ≤ f₂ c)
    (hf₁D : DependsOn f₁ D₁) (hf₂D : DependsOn f₂ D₂) (hX : ∀ c, 0 ≤ X c ∧ X c ≤ 1)
    (hY : ∀ c, 0 ≤ Y c ∧ Y c ≤ 1) (hXD : DependsOn X D₂ᶜ) (hYD : DependsOn Y D₁ᶜ) {c : ℝ}
    (hc : 0 < c) (hcX : c * noiseMean P f₁ ≤ noiseMean P fun a => f₁ a * X a)
    (hcY : c * noiseMean P' f₂ ≤ noiseMean P' fun a => f₂ a * Y a) :
    c ^ M * noiseMean P f₁ * (c ^ M * noiseMean P' f₂) ≤
      ∑ n, noise R n * noiseMean P fun a => f₁ a * f₂ a * (X a * Y (a + n)) := by
  set D := D₁ ∪ D₂ with hDD
  have hN : ∀ e, e ∉ D → within P D e = 0 := fun e he => if_neg he
  have hO : ∀ e ∈ D, within P Dᶜ e = 0 := fun e he => if_neg (not_not_intro he)
  have hO' : ∀ e ∈ D, within P' Dᶜ e = 0 := fun e he => if_neg (not_not_intro he)
  have hPP : within P' D = within P D := funext fun e => by
    by_cases he : e ∈ D
    · rw [within, within, if_pos he, if_pos he, hP', hRD e he]
      ring
    · rw [hN e he, within, if_neg he]
  have hw : ∀ D e, 0 ≤ within P D e ∧ within P D e ≤ 1 := fun D e => by
    unfold within
    split_ifs
    exacts [hP e, ⟨le_rfl, zero_le_one⟩]
  have hw₀ : ∀ D d, 0 ≤ noise (within P D) d := fun D =>
    noise_nonneg (fun e => (hw D e).1) fun e => (hw D e).2
  have hR₀ : ∀ n, 0 ≤ noise R n := noise_nonneg (fun e => (hR e).1) fun e => (hR e).2
  -- the observers for given errors in the discs
  set x : (E → ZMod 2) → ℝ := fun d => noiseMean (within P Dᶜ) fun a => X (a + D₁.indicator d)
    with hx
  set y : (E → ZMod 2) → ℝ := fun d => noiseMean (within P' Dᶜ) fun a => Y (a + D₂.indicator d)
    with hy
  have hXd : ∀ d, (∀ e, within P D e = 0 → d e = 0) → ∀ a, X (a + d) = X (a + D₁.indicator d) :=
    fun d hd a => hXD fun e he => by
      rw [Pi.add_apply, Pi.add_apply]
      by_cases h : e ∈ D₁
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, hd e (hN e fun h' => h'.elim h he)]
  have hYd : ∀ d, (∀ e, within P D e = 0 → d e = 0) → ∀ a, Y (a + d) = Y (a + D₂.indicator d) :=
    fun d hd a => hYD fun e he => by
      rw [Pi.add_apply, Pi.add_apply]
      by_cases h : e ∈ D₂
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, hd e (hN e fun h' => h'.elim he h)]
  have hfd : ∀ {f : (E → ZMod 2) → ℝ} {D' : Set E}, DependsOn f D' → D' ⊆ D → ∀ d a,
      (∀ e ∈ D, a e = 0) → f (a + d) = f d := fun hf hD' d a ha => hf fun e he => by
    rw [Pi.add_apply, ha e (hD' he), zero_add]
  have hsplit : ∀ {f Z z : (E → ZMod 2) → ℝ} {D' : Set E} {P : E → ℝ}, DependsOn f D' → D' ⊆ D →
      (∀ d, (∀ e, within P D e = 0 → d e = 0) →
        noiseMean (within P Dᶜ) (fun a => Z (a + d)) = z d) →
      noiseMean P (fun a => f a * Z a) = noiseMean (within P D) fun d => f d * z d :=
    fun {f Z z D' P} hf hD' hz => by
      rw [noiseMean_eq_noiseMean_within P D]
      refine noiseMean_congr_of_ne_zero fun d hd => ?_
      rw [← hz d hd, ← noiseMean_const_mul]
      exact noiseMean_congr_of_ne_zero fun a ha => by
        rw [hfd hf hD' d a fun e he => ha e (if_neg (not_not_intro he))]
  have h1 : noiseMean P f₁ = noiseMean (within P D) f₁ := by
    have := hsplit (P := P) (Z := fun _ => 1) (z := fun _ => 1) hf₁D Set.subset_union_left
      fun d _ => noiseMean_const _ _
    simpa only [mul_one] using this
  have h2 : noiseMean P' f₂ = noiseMean (within P D) f₂ := by
    have := hsplit (P := P') (Z := fun _ => 1) (z := fun _ => 1) hf₂D Set.subset_union_right
      fun d _ => noiseMean_const _ _
    simpa only [mul_one, hPP] using this
  have h3 : noiseMean P (fun a => f₁ a * X a) = noiseMean (within P D) fun d => f₁ d * x d :=
    hsplit hf₁D Set.subset_union_left fun d hd => by simp only [hXd d hd, hx]
  have h4 : noiseMean P' (fun a => f₂ a * Y a) = noiseMean (within P D) fun d => f₂ d * y d := by
    rw [← hPP]
    exact hsplit hf₂D Set.subset_union_right fun d hd => by
      rw [hPP] at hd
      simp only [hYd d hd, hy]
  have hx₀ : ∀ d, 0 ≤ x d := fun d => sum_nonneg fun a _ => mul_nonneg (hw₀ _ a) (hX _).1
  have hP'₁ : ∀ e, 0 ≤ P' e ∧ P' e ≤ 1 := fun e => by
    have h1 := hP e
    have h2 := hR e
    rw [hP']
    constructor <;> nlinarith
  have hw' : ∀ d, 0 ≤ noise (within P' Dᶜ) d := noise_nonneg
    (fun e => by unfold within; split_ifs; exacts [(hP'₁ e).1, le_rfl])
    fun e => by unfold within; split_ifs; exacts [(hP'₁ e).2, zero_le_one]
  have hy₀ : ∀ d, 0 ≤ y d := fun d => sum_nonneg fun a _ => mul_nonneg (hw' a) (hY _).1
  rw [h1, h3] at hcX
  rw [h2, h4] at hcY
  rw [h1, h2]
  have h5 : c ^ M * noiseMean (within P D) f₁ ≤ noiseMean (within P D) fun d => f₁ d * x d ^ M := by
    have := pow_mul_sum_le (s := univ) (w := fun d => noise (within P D) d * f₁ d) (x := x) hc
      (fun d _ => mul_nonneg (hw₀ _ d) (hf₁ d)) (fun d _ => hx₀ d)
      (by simpa only [noiseMean, mul_assoc] using hcX) M
    simpa only [noiseMean, mul_assoc] using this
  have h6 : c ^ M * noiseMean (within P D) f₂ ≤ noiseMean (within P D) fun d => f₂ d * y d ^ M := by
    have := pow_mul_sum_le (s := univ) (w := fun d => noise (within P D) d * f₂ d) (x := y) hc
      (fun d _ => mul_nonneg (hw₀ _ d) (hf₂ d)) (fun d _ => hy₀ d)
      (by simpa only [noiseMean, mul_assoc] using hcY) M
    simpa only [noiseMean, mul_assoc] using this
  have hnn : ∀ {F : (E → ZMod 2) → ℝ}, (∀ d, 0 ≤ F d) → 0 ≤ noiseMean (within P D) F := fun hF =>
    sum_nonneg fun d _ => mul_nonneg (hw₀ _ d) (hF d)
  refine (mul_le_mul h5 h6 (mul_nonneg (pow_nonneg hc.le M) (hnn hf₂))
    (hnn fun d => mul_nonneg (hf₁ d) (pow_nonneg (hx₀ d) M))).trans ?_
  rw [← noiseMean_mul hD (F := fun d => f₁ d * x d ^ M) (G := fun d => f₂ d * y d ^ M)]
  rotate_left
  · intro d d' hd
    have h7 : D₁.indicator d = D₁.indicator d' := Set.indicator_congr hd
    simp only [hx, h7, hf₁D hd]
  · intro d d' hd
    have h7 : D₂.indicator d = D₂.indicator d' := Set.indicator_congr hd
    simp only [hy, h7, hf₂D hd]
  -- the two observers together
  have h7 : ∀ d, (x d * y d) ^ M ≤ ∑ n, noise R n * noiseMean (within P Dᶜ) fun a =>
      X (a + D₁.indicator d) * Y (a + n + D₂.indicator d) := fun d => by
    have h8 := hRH (fun a => X (a + D₁.indicator d)) (fun a => Y (a + D₂.indicator d))
      (fun a => (hX _).1) fun a => (hY _).1
    have h9 : ∀ a : E → ZMod 2, ∑ a', noise R (a - a') = 1 := fun a =>
      (Equiv.sum_comp (Equiv.subLeft a) fun n => noise R n).trans (sum_noise R)
    have h10 : ∀ a', noise (within P' Dᶜ) a' = ∑ a, noise (within P Dᶜ) a * noise R (a - a') :=
      fun a' => by
        rw [noise_eq_sum (p := within P Dᶜ) (r := R) fun e => ?_]
        · refine Fintype.sum_equiv (Equiv.addLeft a') _ _ fun n => ?_
          rw [Equiv.coe_addLeft, add_sub_cancel_left, mul_comm]
        · by_cases he : e ∈ D
          · rw [hO e he, hO' e he, hRD e he]
            ring
          · rw [within, within, if_pos (Set.mem_compl he), if_pos (Set.mem_compl he), hP']
    have h11 : ∑ a, ∑ a', noise (within P Dᶜ) a * noise R (a - a') * X (a + D₁.indicator d) =
        x d := sum_congr rfl fun a _ => by
      rw [← sum_mul, ← mul_sum, h9, mul_one]
    have h12 : ∑ a, ∑ a', noise (within P Dᶜ) a * noise R (a - a') * Y (a' + D₂.indicator d) =
        y d := by
      rw [sum_comm]
      refine sum_congr rfl fun a' _ => ?_
      rw [h10, sum_mul]
    rw [h11, h12] at h8
    refine h8.trans ?_
    simp only [noiseMean, mul_sum]
    rw [sum_comm (f := fun n a => noise R n * _)]
    refine sum_le_sum fun a _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft a)]
    refine sum_le_sum fun n _ => ?_
    have h13 : a - (a + n) = n := funext fun e => by
      rw [Pi.sub_apply, Pi.add_apply, sub_add_cancel_left, ZMod.neg_eq_self_mod_two]
    rw [Equiv.coe_addLeft, h13, mul_comm (noise _ a), mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hw₀ _ a)) (hR₀ n)
    exact pow_le_of_le_one (mul_nonneg (hX _).1 (hY _).1)
      (mul_le_one₀ (hX _).2 (hY _).1 (hY _).2) hM
  have h8 : ∀ n, noiseMean P (fun a => f₁ a * f₂ a * (X a * Y (a + n))) =
      noiseMean (within P D) fun d => f₁ d * f₂ d * noiseMean (within P Dᶜ) fun a =>
        X (a + D₁.indicator d) * Y (a + n + D₂.indicator d) := fun n => by
    rw [noiseMean_eq_noiseMean_within P D]
    refine noiseMean_congr_of_ne_zero fun d hd => ?_
    rw [← noiseMean_const_mul]
    refine noiseMean_congr_of_ne_zero fun a ha => ?_
    have h9 : ∀ e ∈ D, a e = 0 := fun e he => ha e (if_neg (not_not_intro he))
    rw [hfd hf₁D Set.subset_union_left d a h9, hfd hf₂D Set.subset_union_right d a h9, hXd d hd,
      add_right_comm, hYd d hd]
  have h9 : ∀ Z : (E → ZMod 2) → (E → ZMod 2) → ℝ, ∑ n, noise R n * noiseMean (within P D)
      (fun d => f₁ d * f₂ d * Z n d) = noiseMean (within P D) fun d => f₁ d * f₂ d *
        ∑ n, noise R n * Z n d := fun Z => by
    unfold noiseMean
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun n _ => by ring
  rw [sum_congr rfl fun n _ => congrArg _ (h8 n), h9]
  refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (hw₀ _ d)
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (h7 d) (mul_nonneg (hf₁ d) (hf₂ d)))
  rw [mul_pow]
  ring

end Discs

section Labels

variable {V E : Type*} {ends : E → V × V} {p : E → ℝ} {A S T : Set V} {r : V → ℤ}

/-- The spins in `S`, `A` and `T`, which lie in this order on the rim of a planar network, get
labels. -/
theorem exists_isPlanarRim [Finite V] (hA : A.Nonempty) (hS : S.Nonempty)
    (hSA : ∀ u ∈ S, ∀ v ∈ A, r u < r v) (hAT : ∀ u ∈ A, ∀ v ∈ T, r u < r v) (hrS : Set.InjOn r S)
    (hrT : Set.InjOn r T) (hX : ∀ σ : V → ZMod 2, ∀ u₁ ∈ A ∪ S ∪ T, ∀ u₂ ∈ A ∪ S ∪ T,
      ∀ u₃ ∈ A ∪ S ∪ T, ∀ u₄ ∈ A ∪ S ∪ T, r u₁ < r u₂ → r u₂ < r u₃ → r u₃ < r u₄ →
        Joined ends p σ u₁ u₃ → Joined ends p σ u₂ u₄ → Joined ends p σ u₁ u₂) :
    ∃ (b : ℤ → V) (n m : ℤ), IsPlanarRim ends p b n m ∧ 0 ≤ m ∧ 0 < n ∧ b 0 ∈ A ∧
      (∀ i ∈ Icc (-n) m, i ≠ 0 → b i ∉ A) ∧ b '' Set.Icc 1 m = T ∧ b '' Set.Icc (-n) (-1) = S := by
  obtain ⟨a, ha⟩ := hA
  have : Nonempty V := ⟨a⟩
  have : Fintype V := Fintype.ofFinite V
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
  refine ⟨b, n, m, fun i j k l hi hij hjk hkl hl σ hik hjl => ?_, by omega, hn, hb0 ▸ ha,
    fun i hi hi0 hiA => ?_, hbT, hbS⟩
  · exact hX σ (b i) (hmem i hi (by omega)) (b j) (hmem j (by omega) (by omega)) (b k)
      (hmem k (by omega) (by omega)) (b l) (hmem l (by omega) hl) (hlt i j hi hij (by omega))
      (hlt j k (by omega) hjk (by omega)) (hlt k l (by omega) hkl hl) hik hjl
  · rw [mem_Icc] at hi
    rcases lt_or_gt_of_ne hi0 with h2 | h2
    · exact (hSA _ (hS' i hi.1 h2) _ hiA).false
    · exact (hAT _ hiA _ (hT' i h2 hi.2)).false

end Labels

section Gluing

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {ends : E → V × V}
  {P Q R : E → ℝ} {A S A' S' : Set V}

/-- A mean after further noise. -/
theorem noiseMean_eq_sum_noise (hQ : ∀ e, Q e = P e * (1 - R e) + (1 - P e) * R e)
    (F : (E → ZMod 2) → ℝ) :
    noiseMean Q F = ∑ n, noise R n * noiseMean P fun a => F (a + n) := by
  simp only [noiseMean, noise_eq_sum hQ, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => Fintype.sum_equiv (Equiv.addRight n) _ _ fun c => ?_
  simp only [Equiv.coe_addRight, add_add_self, mul_assoc]

/-- **Data processing on an event.**  An observer who has seen the bonds with less noise, and has
been told more, errs less often on every event that does not see the relative sign. -/
theorem sum_noise_mul_setError_le (hP : ∀ e, 0 < P e ∧ P e < 1) (hQ : ∀ e, 0 < Q e ∧ Q e < 1)
    (hR : ∀ e, 0 ≤ R e ∧ R e ≤ 1) (hQR : ∀ e, Q e = P e * (1 - R e) + (1 - P e) * R e)
    (hA : A ⊆ A') (hS : S ⊆ S') (hAS : Disjoint A' S') {g : (E → ZMod 2) → ℝ} (hg₀ : ∀ c, 0 ≤ g c)
    (hg : ∀ c σ a b, (∀ v ∈ A, σ v = a) → (∀ v ∈ S, σ v = b) → g (c + cut ends σ) = g c) :
    ∑ n, noise R n * noiseMean P (fun a => g (a + n) * setError ends P A' S' a) ≤
      noiseMean Q fun c => g c * setError ends Q A S c := by
  obtain ⟨F, hF₀, hF, hFg⟩ := exists_rule_eq_setError (ends := ends) hQ (hAS.mono hA hS)
  rw [← hFg g hg, noiseMean_eq_sum_noise hQR]
  refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_
    (noise_nonneg (fun e => (hR e).1) (fun e => (hR e).2) n)
  refine noiseMean_mul_setError_le (F := fun a => F (a + n)) (f := fun a => g (a + n)) hP hAS
    (fun c => hg₀ _) (fun c σ a b ha hb => ?_) (fun c => hF₀ _) fun c σ a b hab ha hb => ?_
  · rw [add_right_comm]
    exact hg _ σ a b (fun v hv => ha v (hA hv)) fun v hv => hb v (hS hv)
  · rw [add_right_comm c]
    exact hF _ σ a b hab (fun v hv => ha v (hA hv)) fun v hv => hb v (hS hv)

end Gluing

section Gluing

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {ends : E → V × V}
  {P : E → ℝ} {A S A' S' : Set V}

/-- The error does not depend on the signs of the two sets. -/
theorem setError_add_cut {c : E → ZMod 2} {σ : V → ZMod 2}
    {a b : ZMod 2} (ha : ∀ v ∈ A, σ v = a) (hb : ∀ v ∈ S, σ v = b) :
    setError ends P A S (c + cut ends σ) = setError ends P A S c := by
  have key : ∀ (σ : V → ZMod 2) (b : ZMod 2), cut ends (fun v => σ v + b) = cut ends σ :=
    fun σ b => funext fun e => by
      rw [cut_apply, cut_apply, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  rcases eq_or_ne a b with rfl | hab
  · rw [← key σ a]
    refine setError_add (fun v hv => ?_) c
    rw [hv.elim (ha v) (hb v), CharTwo.add_self_eq_zero]
  · rw [← setError_add_border, ← key σ b, add_assoc, border, ← map_add]
    refine setError_add (fun v hv => ?_) c
    have h1 : ∀ a b : ZMod 2, a ≠ b → a + b + 1 = 0 := by decide
    rw [Pi.add_apply]
    by_cases hvA : v ∈ A
    · rw [ha v hvA, Set.indicator_of_mem hvA, Pi.one_apply, h1 a b hab]
    · rw [hb v (hv.resolve_left hvA), Set.indicator_of_notMem hvA, add_zero,
        CharTwo.add_self_eq_zero]

/-- Who is told more errs less often, on every event that does not see the relative sign. -/
theorem noiseMean_mul_setError_anti [DecidableEq E] (hP : ∀ e, 0 < P e ∧ P e < 1) (hA : A ⊆ A')
    (hS : S ⊆ S') (hAS : Disjoint A' S') {g : (E → ZMod 2) → ℝ} (hg₀ : ∀ c, 0 ≤ g c)
    (hg : ∀ c σ a b, (∀ v ∈ A, σ v = a) → (∀ v ∈ S, σ v = b) → g (c + cut ends σ) = g c) :
    noiseMean P (fun c => g c * setError ends P A' S' c) ≤
      noiseMean P fun c => g c * setError ends P A S c := by
  obtain ⟨F, hF₀, hF, hFg⟩ := exists_rule_eq_setError (ends := ends) hP (hAS.mono hA hS)
  rw [← hFg g hg]
  exact noiseMean_mul_setError_le hP hAS hg₀
    (fun c σ a b ha hb => hg c σ a b (fun v hv => ha v (hA hv)) fun v hv => hb v (hS hv)) hF₀
    fun c σ a b hab ha hb => hF c σ a b hab (fun v hv => ha v (hA hv)) fun v hv => hb v (hS hv)

/-- Two numbers are large together, or one of the observers errs although the other number is
small. -/
theorem mul_mul_le_add {f x y s t ε : ℝ} (hε : 0 < ε) (hf : 0 ≤ f) (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (hs : 0 ≤ s) (ht : 0 ≤ t) : f * (x * y) ≤ (ε ^ 2)⁻¹ * (f * (t * s)) +
      (if s ≤ ε then f else 0) * x + (if t ≤ ε then f else 0) * y := by
  have h1 : 0 ≤ (ε ^ 2)⁻¹ * (f * (t * s)) := by positivity
  have h2 : f * (x * y) ≤ f * x :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hx.1 hy.2) hf
  have h3 : f * (x * y) ≤ f * y :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hy.1 hx.2) hf
  have h4 := mul_nonneg hf hy.1
  split_ifs with h5 h6 h6
  · linarith
  · linarith
  · linarith
  · have h7 : 1 ≤ (ε ^ 2)⁻¹ * (t * s) := by
      rw [inv_mul_eq_div, one_le_div (by positivity), sq]
      exact mul_le_mul (not_le.1 h6).le (not_le.1 h5).le hε.le ht
    have h8 := mul_le_mul_of_nonneg_left ((mul_le_one₀ hx.2 hy.1 hy.2).trans h7) hf
    linarith

/-- The further noise that turns `p` into `q`. -/
theorem exists_further {p q : ℝ} (hpq : p < q) (hq : q < 1 / 2) :
    ∃ ρ, (0 < ρ ∧ ρ < 1 / 2) ∧ q = p * (1 - ρ) + (1 - p) * ρ := by
  have h : 0 < 1 - 2 * p := by linarith
  refine ⟨(q - p) / (1 - 2 * p), ⟨div_pos (sub_pos.2 hpq) h, (div_lt_iff₀ h).2 (by linarith)⟩, ?_⟩
  linear_combination -div_mul_cancel₀ (q - p) h.ne'

/-- **Gluing on an event.**  The told sets `S`, `A` and `T` lie in this order on the rim of a planar
network, and `A` is connected.  The events `f₁` and `f₂` are found in disjoint sets of bonds, where
the noise is `P`, and do not see the spins outside `A`; elsewhere the noise grows from `p` to `q`.
If the relative sign of `A` and `S` is often wrong on the event `f₁`, and that of `A` and `T` on the
event `f₂`, then on both events `A` is not known from `S` and `T` together.  The two errors may be
those of observers who are told more; the first one must not see the bonds of the second event, and
conversely. -/
theorem exists_le_noiseMean_mul_setError {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1 / 2)
    {c : ℝ} (hc : 0 < c) :
    ∃ c' > 0, ∀ (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (ends : E → V × V) (P Q : E → ℝ) (D₁ D₂ : Set E) (A S T A₁ S₁ A₂ T₂ : Set V) (r : V → ℤ)
      (f₁ f₂ : (E → ZMod 2) → ℝ), (∀ e, 0 < P e ∧ P e < 1) → Disjoint D₁ D₂ →
      (∀ e ∈ D₁ ∪ D₂, Q e = P e) →
      (∀ e ∉ D₁ ∪ D₂, P e = 1 / 2 ∧ Q e = 1 / 2 ∨ P e = p ∧ Q e = q) →
      A.Nonempty → S.Nonempty → (∀ u ∈ S, ∀ v ∈ A, r u < r v) → (∀ u ∈ A, ∀ v ∈ T, r u < r v) →
      Set.InjOn r S → Set.InjOn r T →
      (∀ σ : V → ZMod 2, (∀ u ∈ A, ∀ v ∈ A, σ u = σ v) → ∀ u ∈ A, ∀ v ∈ A, Joined ends Q σ u v) →
      (∀ σ : V → ZMod 2, ∀ u₁ ∈ A ∪ S ∪ T, ∀ u₂ ∈ A ∪ S ∪ T, ∀ u₃ ∈ A ∪ S ∪ T, ∀ u₄ ∈ A ∪ S ∪ T,
        r u₁ < r u₂ → r u₂ < r u₃ → r u₃ < r u₄ → Joined ends Q σ u₁ u₃ → Joined ends Q σ u₂ u₄ →
          Joined ends Q σ u₁ u₂) →
      (∀ c, 0 ≤ f₁ c) → (∀ c, 0 ≤ f₂ c) → DependsOn f₁ D₁ → DependsOn f₂ D₂ →
      (∀ c σ, (∀ u ∈ A, ∀ v ∈ A, σ u = σ v) → f₁ (c + cut ends σ) = f₁ c) →
      (∀ c σ, (∀ u ∈ A, ∀ v ∈ A, σ u = σ v) → f₂ (c + cut ends σ) = f₂ c) →
      A ⊆ A₁ → S ⊆ S₁ → Disjoint A₁ S₁ → A ⊆ A₂ → T ⊆ T₂ → Disjoint A₂ T₂ →
      DependsOn (setError ends P A₁ S₁) D₂ᶜ → DependsOn (setError ends Q A₂ T₂) D₁ᶜ →
      c * noiseMean P f₁ ≤ noiseMean P (fun a => f₁ a * setError ends P A₁ S₁ a) →
      c * noiseMean Q f₂ ≤ noiseMean Q (fun a => f₂ a * setError ends Q A₂ T₂ a) →
      c' * noiseMean Q (fun a => f₁ a * f₂ a) ≤
        noiseMean Q fun a => f₁ a * f₂ a * setError ends Q A (S ∪ T) a := by
  obtain ⟨ρ, ⟨hρ, hρ'⟩, hpqρ⟩ := exists_further hpq hq
  set m := min p ρ with hm
  have hm0 : 0 < m := lt_min hp hρ
  obtain ⟨k, hk⟩ := exists_nat_ge (8 / (m * m) ^ 3)
  rw [div_le_iff₀ (by positivity)] at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at hk
  set κ := (min c 1 ^ (2 * k)) ^ 2 with hκ
  have hc1 : 0 < min c 1 := lt_min hc one_pos
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hc1.le (min_le_right _ _))
  set η := κ ^ 3 / 448 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 4 := by
    have := pow_le_one₀ (n := 3) hκ0.le hκ1
    linarith
  refine ⟨η ^ 42 * (κ ^ 3 / 64), by positivity, ?_⟩
  intro V E _ _ _ _ ends P Q D₁ D₂ A S T A₁ S₁ A₂ T₂ r f₁ f₂ hP hD hQP hPQ hA hS hSA hAT hrS hrT hAA
    hX hf₁ hf₂ hf₁D hf₂D hf₁A hf₂A hAA₁ hSS₁ hAS₁ hAA₂ hTT₂ hAT₂ hXD hYD hcX hcY
  -- the further noise
  set R : E → ℝ := fun e =>
    if e ∈ D₁ ∪ D₂ then 0 else if P e = 1 / 2 ∧ Q e = 1 / 2 then 1 / 2 else ρ with hR
  have hRcase : ∀ e, (e ∈ D₁ ∪ D₂ ∧ Q e = P e ∧ R e = 0) ∨
      (e ∉ D₁ ∪ D₂ ∧ P e = 1 / 2 ∧ Q e = 1 / 2 ∧ R e = 1 / 2) ∨
      (e ∉ D₁ ∪ D₂ ∧ P e = p ∧ Q e = q ∧ R e = ρ) := fun e => by
    by_cases he : e ∈ D₁ ∪ D₂
    · exact .inl ⟨he, hQP e he, if_pos he⟩
    · by_cases h : P e = 1 / 2 ∧ Q e = 1 / 2
      · exact .inr (.inl ⟨he, h.1, h.2, (if_neg he).trans (if_pos h)⟩)
      · have h1 := (hPQ e he).resolve_left h
        exact .inr (.inr ⟨he, h1.1, h1.2, (if_neg he).trans (if_neg h)⟩)
  have hR01 : ∀ e, 0 ≤ R e ∧ R e ≤ 1 := fun e => by
    rcases hRcase e with h | h | h
    · rw [h.2.2]; norm_num
    · rw [h.2.2.2]; norm_num
    · rw [h.2.2.2]; constructor <;> linarith
  have hQR : ∀ e, Q e = P e * (1 - R e) + (1 - P e) * R e := fun e => by
    rcases hRcase e with h | h | h
    · rw [h.2.2, h.2.1]; ring
    · rw [h.2.2.2, h.2.2.1, h.2.1]; norm_num
    · rw [h.2.2.2, h.2.2.1, h.2.1]; exact hpqρ
  have hQ : ∀ e, 0 < Q e ∧ Q e < 1 := fun e => by
    rcases hRcase e with h | h | h
    · rw [h.2.1]; exact hP e
    · rw [h.2.2.1]; norm_num
    · rw [h.2.2.1]; constructor <;> linarith
  have hRH : IsReverseHypercontractive (2 * k)
      fun a a' => noise (within P (D₁ ∪ D₂)ᶜ) a * noise R (a - a') := by
    refine isReverseHypercontractive_noise hm0 hk fun e => ?_
    have hmp : m ≤ p := min_le_left _ _
    have hmρ : m ≤ ρ := min_le_right _ _
    rcases hRcase e with h | h | h
    · exact .inl ⟨if_neg (not_not_intro h.1), h.2.2⟩
    · refine .inr (.inl ⟨?_, h.2.2.2⟩)
      rw [within, if_pos (Set.mem_compl h.1), h.2.1]
      norm_num
    · refine .inr (.inr ?_)
      rw [within, if_pos (Set.mem_compl h.1), h.2.1, h.2.2.2]
      refine ⟨⟨hmp, ?_⟩, hmρ, ?_⟩ <;> linarith
  have hcP : ∀ c, 0 ≤ noise P c := fun c => (noise_pos hP c).le
  have hcQ : ∀ c, 0 ≤ noise Q c := fun c => (noise_pos hQ c).le
  have herr : ∀ {p : E → ℝ}, (∀ e, 0 < p e ∧ p e < 1) → ∀ A S c, 0 ≤ setError ends p A S c ∧
      setError ends p A S c ≤ 1 := fun {p} hp A S c => by
    have h1 := toldWeight_pos (ends := ends) (K := A ∪ S) hp c
    have h2 := toldWeight_pos (ends := ends) (K := A ∪ S) hp (c + border ends A)
    exact ⟨div_nonneg (le_min h1.le h2.le) (add_pos h1 h2).le,
      (div_le_one (add_pos h1 h2)).2 ((min_le_left _ _).trans (le_add_of_nonneg_right h2.le))⟩
  -- the two observers together
  have h1 := pow_mul_le_sum_noise (M := 2 * k) (by omega) (fun e => ⟨(hP e).1.le, (hP e).2.le⟩) hR01
    (fun e he => by
      rcases hRcase e with h | h | h
      exacts [h.2.2, absurd he h.1, absurd he h.1]) hQR hRH hD hf₁ hf₂ hf₁D hf₂D (herr hP A₁ S₁)
    (herr hQ A₂ T₂) hXD hYD hc1 ((mul_le_mul_of_nonneg_right (min_le_left _ _)
      (sum_nonneg fun c _ => mul_nonneg (hcP c) (hf₁ c))).trans hcX)
    ((mul_le_mul_of_nonneg_right (min_le_left _ _)
      (sum_nonneg fun c _ => mul_nonneg (hcQ c) (hf₂ c))).trans hcY)
  set f : (E → ZMod 2) → ℝ := fun a => f₁ a * f₂ a with hf
  have hf₀ : ∀ c, 0 ≤ f c := fun c => mul_nonneg (hf₁ c) (hf₂ c)
  have hfA : ∀ c σ, (∀ u ∈ A, ∀ v ∈ A, σ u = σ v) → f (c + cut ends σ) = f c := fun c σ hσ => by
    simp only [hf, hf₁A c σ hσ, hf₂A c σ hσ]
  have h2 : min c 1 ^ (2 * k) * noiseMean P f₁ * (min c 1 ^ (2 * k) * noiseMean Q f₂) =
      κ * noiseMean Q f := by
    rw [hf, noiseMean_mul hD hf₁D hf₂D, noiseMean_congr hf₁D fun e he => (hQP e (.inl he)).symm]
    ring
  rw [h2] at h1
  -- both errors are large together
  set ε := κ / 4 with hε
  have hε0 : 0 < ε := by positivity
  set g : Set V → (E → ZMod 2) → ℝ := fun S c => if setError ends Q A S c ≤ ε then f c else 0
    with hg
  have hg₀ : ∀ S c, 0 ≤ g S c := fun S c => by
    simp only [hg]
    split_ifs
    exacts [hf₀ c, le_rfl]
  have hgA : ∀ S c σ a b, (∀ v ∈ A, σ v = a) → (∀ v ∈ S, σ v = b) →
      g S (c + cut ends σ) = g S c := fun S c σ a b ha hb => by
    have h3 := hfA c σ fun u hu v hv => (ha u hu).trans (ha v hv).symm
    simp only [hg, setError_add_cut ha hb, h3]
  have hgε : ∀ S, noiseMean Q (fun c => g S c * setError ends Q A S c) ≤ ε * noiseMean Q f :=
    fun S => by
      rw [← noiseMean_const_mul]
      refine noiseMean_mono hQ fun c => ?_
      simp only [hg]
      split_ifs with h
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right h (hf₀ c)
      · rw [zero_mul]
        exact mul_nonneg hε0.le (hf₀ c)
  have h3 := (sum_noise_mul_setError_le hP hQ hR01 hQR hAA₁ hSS₁ hAS₁ (hg₀ S)
    (hgA S)).trans (hgε S)
  have h4 := (noiseMean_mul_setError_anti hQ hAA₂ hTT₂ hAT₂ (hg₀ T)
    (hgA T)).trans (hgε T)
  have h5 : ∑ n, noise R n * noiseMean P (fun a => f₁ a * f₂ a *
      (setError ends P A₁ S₁ a * setError ends Q A₂ T₂ (a + n))) ≤
      (ε ^ 2)⁻¹ * noiseMean Q (fun c => f c * (setError ends Q A T c * setError ends Q A S c)) +
        ∑ n, noise R n * noiseMean P (fun a => g S (a + n) * setError ends P A₁ S₁ a) +
        noiseMean Q fun c => g T c * setError ends Q A₂ T₂ c := by
    have h5 : ∀ Z : (E → ZMod 2) → ℝ,
        noiseMean Q Z = ∑ n, noise R n * noiseMean P fun a => Z (a + n) :=
      noiseMean_eq_sum_noise hQR
    rw [← noiseMean_const_mul, h5, h5 fun c => g T c * _, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    rw [← mul_add, ← mul_add]
    by_cases hn : ∀ e ∈ D₁ ∪ D₂, n e = 0
    · refine mul_le_mul_of_nonneg_left ?_
        (noise_nonneg (fun e => (hR01 e).1) (fun e => (hR01 e).2) n)
      simp only [noiseMean, ← sum_add_distrib, ← mul_add]
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hcP a)
      have h6 : f₁ a * f₂ a = f (a + n) := congrArg₂ (· * ·)
        (hf₁D fun e he => by rw [Pi.add_apply, hn e (.inl he), add_zero])
        (hf₂D fun e he => by rw [Pi.add_apply, hn e (.inr he), add_zero])
      rw [h6]
      exact mul_mul_le_add hε0 (hf₀ _) (herr hP A₁ S₁ a) (herr hQ A₂ T₂ (a + n))
        (herr hQ A S (a + n)).1 (herr hQ A T (a + n)).1
    · push Not at hn
      obtain ⟨e, he, hn⟩ := hn
      rw [noise_eq_zero (e := e) ?_ hn, zero_mul, zero_mul]
      exact if_pos he
  obtain ⟨b, n, m', hb, hm', hn, hbA, hbA', hbT, hbS⟩ :=
    exists_isPlanarRim hA hS hSA hAT hrS hrT hX
  have h6 := noiseMean_mul_setError_mul_le (fun e => (hQ e).1.le) (fun e => (hQ e).2.le) hAA hb hm'
    hn hbA hbA' hf₀ hfA hη0 hη1
  rw [hbT, hbS] at h6
  have h7 := h1.trans h5
  set F := noiseMean Q f
  set G := noiseMean Q fun c => f c * (setError ends Q A T c * setError ends Q A S c)
  have h8 : κ * F ≤ (ε ^ 2)⁻¹ * G + 2 * (ε * F) := by linarith
  have h9 : κ ^ 3 / 32 * F ≤ G := by
    have h10 := mul_le_mul_of_nonneg_left h8 (sq_nonneg ε)
    rw [mul_add, mul_inv_cancel_left₀ (by positivity)] at h10
    rw [hε] at h10
    linarith
  have h10 : κ ^ 3 / 64 * F ≤
      (η ^ 42)⁻¹ * noiseMean Q fun c => f c * setError ends Q A (S ∪ T) c := by
    rw [hη] at h6 ⊢
    linarith
  rw [mul_assoc, ← le_inv_mul_iff₀ (by positivity)]
  exact h10

end Gluing

end AdditionalLemmas.RandomBond
