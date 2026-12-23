/-
Sorted chains of solutions of the continuation equation.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ChainMoves
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Compactness
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Translates

/-!
# Chains of continuation solutions

Bounded solutions of the equation of a family that joins `J₀` to `J₁` have a subsequence that
converges to a chain in which exactly one member keeps a bounded time.  That member solves the
equation of the family, is seen from the time `0`, and may be constant; the members before it are
non-constant strips of `J₀` and those after it are non-constant strips of `J₁`.

## Main results

* `FloerAnalysis.Continuation.IsPathJoining.exists_subseq_translate_eq`: a member of a chain
  solves the equation of the translate by the limit of its times.
* `FloerAnalysis.Continuation.IsPathJoining.exists_subseq_sorted_chain`: **the sorted chain**.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

open HeegaardFloer (EndomorphismPath)

noncomputable section

namespace FloerAnalysis

section Limits

variable {W : Type*} [MetricSpace W] {f : ℕ → ℝ × ℝ → W}

/-- A subsequence of a limiting chain has the same chain. -/
theorem IsChainLimit.comp_strictMono {m : ℕ} {p : Fin (m + 1) → W} {v : Fin m → ℝ × ℝ → W}
    {c : ℕ → Fin m → ℝ} (h : IsChainLimit f m p v c) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsChainLimit (fun n => f (ψ n)) m p v fun n => c (ψ n) :=
  ⟨fun i j hij => (h.gap i j hij).comp hψ.tendsto_atTop,
    fun i R ε hε => hψ.tendsto_atTop.eventually (h.tendsto i R ε hε), h.end_bot, h.end_top,
    fun ε hε => (h.neck ε hε).imp fun _ hR => hψ.tendsto_atTop.eventually hR⟩

/-- Uniform limits on bounded intervals of time are unique on the closed strip. -/
theorem eq_of_boxLimits {g g' : ℝ × ℝ → W}
    (h : ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ stripBox (-R) R, dist (f n z) (g z) < ε)
    (h' : ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ stripBox (-R) R, dist (f n z) (g' z) < ε) :
    EqOn g g' (Icc (0 : ℝ) 1 ×ˢ univ) := fun z hz => by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨n, h1, h2⟩ := ((h |z.2| _ (half_pos hε)).and (h' |z.2| _ (half_pos hε))).exists
  have hmem : z ∈ stripBox (-|z.2|) |z.2| := ⟨hz.1, abs_le.1 le_rfl⟩
  linarith [dist_triangle_left (g z) (g' z) (f n z), h1 z hmem, h2 z hmem]

end Limits

namespace Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {T₀ T₁ : Set X} {e : X → W}
  {A : ℝ} {C : ℕ → ℝ} {K : ℝ → EndomorphismPath 𝓘(ℝ, E) X}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, E) X} {T : ℝ}

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] in
/-- The family seen from the time `τ`. -/
theorem pointFamily_shift (τ : ℝ) :
    (fun z : ℝ × ℝ => pointFamily K (z.1, z.2 + τ)) = translates K J₀ J₁ (τ : EReal) := by
  funext z
  simp only [pointFamily, translates, EReal.rec_coe]

omit [FiniteDimensional ℝ E] in
/-- Translates of translates subconverge to a translate. -/
theorem IsPathJoining.exists_subseq_tendsto (h : IsPathJoining K J₀ J₁ T) (r : ℕ → EReal)
    (τ : ℕ → ℝ) :
    ∃ (ψ : ℕ → ℕ) (a : EReal), StrictMono ψ ∧
      ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
        Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x)
            (fun z => translates K J₀ J₁ (r (ψ p.1)) (z.1, z.2 + τ (ψ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (translates K J₀ J₁ a) (z, y))) := by
  obtain ⟨a, -, ψ, hψ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => r n + (τ n : EReal)) fun _ => mem_univ _
  refine ⟨ψ, a, hψ, fun x z hz y hy => ?_⟩
  simp only [translates_shift]
  exact h.tendsto_translates hlim x hz hy

/-- **A member of a chain** of solutions of the family, at times that tend to `a`, solves the
equation of the translate by `a` on the strip. -/
theorem IsPathJoining.exists_subseq_translate_eq (h : IsPathJoining K J₀ J₁ T)
    (Tg : IsStripTarget (E := E) T₀ T₁ e) {v : ℕ → ℝ × ℝ → X}
    (hv : ∀ n, IsBoundedSolution T₀ T₁ e (pointFamily K) A C (v n)) {τ : ℕ → ℝ} {a : EReal}
    (hτ : Tendsto (fun n => (τ n : EReal)) atTop (𝓝 a)) {w : ℝ × ℝ → X}
    (hw : ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ stripBox (-R) R,
      dist (e (v n (z.1, z.2 + τ n))) (e (w z)) < ε) :
    ∃ w', IsBoundedSolution T₀ T₁ e (translates K J₀ J₁ a) A C w' ∧
      EqOn w' w (Icc (0 : ℝ) 1 ×ˢ univ) := by
  obtain ⟨ψ, w', hψ, hw', hconv, -⟩ := exists_subseq_translate Tg
    (Fn := fun _ => pointFamily K) (τ := τ) (F := translates K J₀ J₁ a)
    (fun x z hz y hy => by
      simp only [pointFamily_shift (J₀ := J₀) (J₁ := J₁)]
      exact h.tendsto_translates hτ x hz hy) hv
  exact ⟨w', hw', fun z hz => Tg.isClosedEmbedding.injective (eq_of_boxLimits
    (f := fun n z => e (v (ψ n) (z.1, z.2 + τ (ψ n)))) (g := e ∘ w') (g' := e ∘ w) hconv
    (fun R ε hε => hψ.tendsto_atTop.eventually (hw R ε hε)) hz)⟩

variable [CompactSpace X]

/-- **The sorted chain.**  Bounded solutions of the family with ends `x` and `y` have a subsequence
that converges to a chain from `x` to `y` with one member `k` at time zero: that member solves
the equation of the family, those before it are non-constant strips of the first path and those
after it are non-constant strips of the second. -/
theorem IsPathJoining.exists_subseq_sorted_chain (h : IsPathJoining K J₀ J₁ T)
    (Tg : IsStripTarget (E := E) T₀ T₁ e)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (translates K J₀ J₁) x)
    (hA0 : 0 ≤ A) {v : ℕ → ℝ × ℝ → X}
    (hv : ∀ n, IsBoundedSolution T₀ T₁ e (pointFamily K) A C (v n)) {x y : X}
    (hx : x ∈ T₀ ∩ T₁) (hy : y ∈ T₀ ∩ T₁)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (e (v n z)) (e x) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v n z)) (e y) < ε) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (k : Fin (m + 1)) (p : Fin (m + 2) → X)
      (w : Fin (m + 1) → ℝ × ℝ → X) (c : ℕ → Fin (m + 1) → ℝ),
      StrictMono ψ ∧ IsChainLimit (fun n => e ∘ v (ψ n)) (m + 1) (e ∘ p) (fun i => e ∘ w i) c ∧
      (∀ j, p j ∈ T₀ ∩ T₁) ∧ p 0 = x ∧ p (Fin.last (m + 1)) = y ∧ (∀ n, c n k = 0) ∧
      IsBoundedSolution T₀ T₁ e (pointFamily K) A C (w k) ∧
      (∀ i < k, IsBoundedStrip T₀ T₁ e J₀ A C (w i) ∧
        ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ p i.castSucc) ∧
      ∀ i, k < i → IsBoundedStrip T₀ T₁ e J₁ A C (w i) ∧
        ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ p i.castSucc := by
  classical
  have h0 : translates K J₀ J₁ ((0 : ℝ) : EReal) = pointFamily K := translates_zero
  -- the limit at time zero
  obtain ⟨ψ₀, g, hψ₀, hg, hgconv, -⟩ := exists_subseq_translate Tg
    (Fn := fun _ => pointFamily K) (τ := fun _ => (0 : ℝ)) (F := pointFamily K)
    (fun x z hz y hy => by
      rw [← h0]
      simp only [add_zero]
      exact h.tendsto_translates (r := fun _ => ((0 : ℝ) : EReal)) tendsto_const_nhds x hz hy) hv
  -- the chain
  obtain ⟨ψ₁, m, p, w, c, hψ₁, hchain, hp, hp0, hpl, hw⟩ := exists_subseq_chain Tg
    (𝓕 := translates K J₀ J₁) (fun r τ => h.exists_subseq_tendsto r τ)
    (fun r z hz x a => by
      obtain ⟨τ, -, hτ⟩ := h.exists_translates_eq r z
      rw [hτ]
      exact (h.isPath τ).1 z.1 hz.1 x a)
    hcorner hA0 (i := fun _ => ((0 : ℝ) : EReal)) (v := fun n => v (ψ₀ n))
    (fun n => h0.symm ▸ hv (ψ₀ n)) (x := fun _ => x) (y := fun _ => y) (fun _ => hx) (fun _ => hy)
    (fun n => hbot _) fun n => htop _
  obtain rfl : p 0 = x := hp0 0
  obtain rfl : p (Fin.last m) = y := hpl 0
  -- the limits of the times
  obtain ⟨a, -, ψ₂, hψ₂, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n i => (c n i : EReal)) fun _ => mem_univ (_ : Fin m → EReal)
  have ha : ∀ i, Tendsto (fun n => (c (ψ₂ n) i : EReal)) atTop (𝓝 (a i)) := tendsto_pi_nhds.1 hlim
  set ψ : ℕ → ℕ := ψ₀ ∘ ψ₁ ∘ ψ₂
  have hψ : StrictMono ψ := hψ₀.comp (hψ₁.comp hψ₂)
  set f : ℕ → ℝ × ℝ → W := fun n => e ∘ v (ψ n)
  set d : ℕ → Fin m → ℝ := fun n => c (ψ₂ n)
  have hch : IsChainLimit f m (e ∘ p) (fun i => e ∘ w i) d := hchain.comp_strictMono hψ₂
  have hgf : ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ stripBox (-R) R,
      dist (f n (z.1, z.2 + 0)) (e (g z)) < ε := fun R ε hε =>
    (((hψ₁.comp hψ₂).tendsto_atTop.eventually (hgconv R ε hε))).mono fun n hn z hz => by
      simpa [f, ψ] using hn z hz
  -- the members
  choose w' hw' hww using fun i => h.exists_subseq_translate_eq Tg (fun n => hv (ψ n)) (ha i)
    (fun R ε hε => hch.tendsto i R ε hε)
  have hch' : IsChainLimit f m (e ∘ p) (fun i => e ∘ w' i) d :=
    hch.congr fun i z hz => congrArg e (hww i hz)
  have hne : ∀ i, ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w' i z ≠ p i.castSucc := fun i => by
    obtain ⟨z, hz, hzne⟩ := (hw i).2
    exact ⟨z, hz, hww i hz ▸ hzne⟩
  have hbotStrip : ∀ i, a i = ⊥ → IsBoundedStrip T₀ T₁ e J₀ A C (w' i) := fun i hi =>
    IsBoundedSolution.isBoundedStrip (by simpa [hi, translates_bot] using hw' i)
  have htopStrip : ∀ i, a i = ⊤ → IsBoundedStrip T₀ T₁ e J₁ A C (w' i) := fun i hi =>
    IsBoundedSolution.isBoundedStrip (by simpa [hi, translates_top] using hw' i)
  -- the times are sorted
  have hsort : ∀ i j, i < j → a i ≠ ⊥ → a j = ⊤ := fun i j hij hi => by
    refine tendsto_nhds_unique (ha j) (EReal.tendsto_nhds_top_iff_real.2 fun M => ?_)
    obtain ⟨L, -, hL⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 hi)
    filter_upwards [(ha i).eventually_const_lt hL,
      (hch.gap i j hij).eventually_gt_atTop (M - L)] with n h1 h2
    have h3 : L < d n i := EReal.coe_lt_coe_iff.1 h1
    exact EReal.coe_lt_coe_iff.2 (by
      simp only [d] at h2 h3
      linarith)
  by_cases hfin : ∃ i, a i ≠ ⊥ ∧ a i ≠ ⊤
  · obtain ⟨k, hk1, hk2⟩ := hfin
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero fun hm => by
      subst hm
      exact k.elim0
    have hd : Tendsto (fun n => d n k - 0) atTop (𝓝 (a k).toReal) := by
      exact ((EReal.tendsto_toReal hk2 hk1).comp (ha k)).congr fun n => by simp [d]
    obtain ⟨-, hnew⟩ := hch'.retime k hd hgf ((hw' k).contDiffOn Tg.contMDiff).continuousOn
    refine ⟨ψ, m, k, p, Function.update w' k g, fun n => Function.update (d n) k 0, hψ, ?_, hp,
      rfl, rfl, fun n => Function.update_self _ _ _, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · refine hnew.congr fun i z _ => ?_
      rcases eq_or_ne i k with rfl | hik
      · simp
      · simp [Function.update_of_ne hik]
    · simpa using hg
    · rw [Function.update_of_ne hi.ne]
      refine ⟨hbotStrip i ?_, hne i⟩
      by_contra hi'
      exact hk2 (hsort i k hi hi')
    · rw [Function.update_of_ne hi.ne']
      exact ⟨htopStrip i (hsort k i hi hk1), hne i⟩
  · push Not at hfin
    obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), ∀ i : Fin m, i.castSucc < k ↔ a i = ⊥ := by
      by_cases hall : ∀ i, a i = ⊥
      · exact ⟨Fin.last m, fun i => iff_of_true i.castSucc_lt_last (hall i)⟩
      push Not at hall
      obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun i => a i ≠ ⊥) id (by
          obtain ⟨i, hi⟩ := hall
          exact ⟨i, by simp [hi]⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq] at hi₀ hmin
      refine ⟨i₀.castSucc, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
      · by_contra hi'
        exact (hmin i hi').not_gt (Fin.castSucc_lt_castSucc_iff.1 hi)
      · refine Fin.castSucc_lt_castSucc_iff.2 (lt_of_not_ge fun hle => ?_)
        rcases hle.eq_or_lt with rfl | hlt
        · exact hi₀ hi
        · simpa [hi] using hsort i₀ i hlt hi₀
    have hins := hch'.insert_const k (c' := fun _ => (0 : ℝ)) (fun i hi => ?_) fun i hi => ?_
    · set c₁ : ℕ → Fin (m + 1) → ℝ := fun n => (Fin.insertNth k 0 (d n) : Fin (m + 1) → ℝ)
      set w₁ : Fin (m + 1) → ℝ × ℝ → X := (Fin.insertNth k g w' : Fin (m + 1) → ℝ × ℝ → X)
      have hconst : EqOn (e ∘ g) (fun _ => e (p k)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
        eq_of_boxLimits (f := f) (fun R ε hε => by simpa using hgf R ε hε) fun R ε hε => by
          simpa [c₁] using hins.tendsto k R ε hε
      refine ⟨ψ, m, k, fun j => p (k.predAbove j), w₁, c₁, hψ, ?_, fun j => hp _, ?_, ?_,
        fun n => by simp [c₁], by simpa [w₁] using hg, fun i hi => ?_, fun i hi => ?_⟩
      · refine hins.congr fun i z hz => ?_
        induction i using Fin.succAboveCases k with
        | x => simpa [w₁] using hconst hz
        | p i => simp [w₁]
      · simp
      · exact congrArg p (Fin.predAbove_right_last)
      · induction i using Fin.succAboveCases k with
        | x => exact absurd hi (lt_irrefl _)
        | p i =>
          have hi' := (Fin.succAbove_lt_iff_castSucc_lt k i).1 hi
          obtain ⟨z, hz, hzne⟩ := hne i
          refine ⟨by simpa [w₁] using hbotStrip i ((hk i).1 hi'), z, hz, ?_⟩
          obtain ⟨h1, h2⟩ := val_predAbove_succAbove k (k.succAbove i).castSucc i
          have e1 : k.predAbove (k.succAbove i).castSucc = i.castSucc := by
            rw [Fin.ext_iff, Fin.val_castSucc, h1, Fin.val_castSucc, h2]
            split_ifs <;> omega
          simpa [w₁, e1] using hzne
      · induction i using Fin.succAboveCases k with
        | x => exact absurd hi (lt_irrefl _)
        | p i =>
          have hi' := (Fin.lt_succAbove_iff_le_castSucc k i).1 hi
          obtain ⟨z, hz, hzne⟩ := hne i
          refine ⟨by simpa [w₁] using htopStrip i (hfin i fun hb => hi'.not_gt ((hk i).2 hb)),
            z, hz, ?_⟩
          obtain ⟨h1, h2⟩ := val_predAbove_succAbove k (k.succAbove i).castSucc i
          have e1 : k.predAbove (k.succAbove i).castSucc = i.castSucc := by
            rw [Fin.ext_iff, Fin.val_castSucc, h1, Fin.val_castSucc, h2]
            split_ifs <;> omega
          simpa [w₁, e1] using hzne
    · refine tendsto_atTop.2 fun M => ?_
      filter_upwards [EReal.tendsto_nhds_bot_iff_real.1 ((hk i).1 hi ▸ ha i) (-M)] with n hn
      have h3 : d n i < -M := EReal.coe_lt_coe_iff.1 hn
      linarith
    · refine tendsto_atTop.2 fun M => ?_
      filter_upwards [EReal.tendsto_nhds_top_iff_real.1
        (hfin i (fun hb => hi.not_gt ((hk i).2 hb)) ▸ ha i) M] with n hn
      have h3 : M < d n i := EReal.coe_lt_coe_iff.1 hn
      linarith

end Continuation

end FloerAnalysis
