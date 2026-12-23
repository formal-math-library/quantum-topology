/-
The squeeze of a window off given curves.
-/
import Canon.DGGPR.StateSpace.Proofs.Linking.ArchMaps
import Canon.Lemmas.Skein.TwoCores.Generic

/-!
# Squeezing a window off given curves

The squeeze of a window onto the core is followed by a small horizontal shift, constant on most
of the core, which takes it off a set covered by countably many curves.  So everything below
`shortTop` goes below a given height, into a given neighbourhood of the middle of the arch, or
off the set.

## Main results

* `FieldTheoryResults.DGGPR.exists_coreShift`: the shift.
* `FieldTheoryResults.DGGPR.exists_columnSqueeze`: the squeeze onto the core and the squeeze off curves,
  with one change of height.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open DGGPR DGGPR.Finger

noncomputable section

namespace FieldTheoryResults.DGGPR

/-- The sum over the two horizontal coordinates and the height bounds the distance. -/
private theorem dist_middle_le (t u v : ℝ) :
    dist (!₂[u, v, t] : E3) !₂[0, 0, 2 / 3] ≤ |u| + |v| + |t - 2 / 3| := by
  simpa using dist_le_abs_add (!₂[u, v, t] : E3) !₂[0, 0, 2 / 3]

/-- A shift of one horizontal coordinate `j` by `a` on a box about the core. -/
private theorem exists_axisShift (j : Fin 3) (hj : j ≠ 2) {χ ξ : ℝ → ℝ} (hχs : ContDiff ℝ ∞ χ)
    (hξs : ContDiff ℝ ∞ ξ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hξ : ∀ t, ξ t ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ t, 2 < |t| → χ t = 0) {lo hi : ℝ} (hξ0 : ∀ t, t ∉ Icc lo hi → ξ t = 0) {a : ℝ}
    (ha : ∀ t, 0 < 1 + a * deriv χ t) :
    ∃ Γ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3,
      (∀ q, Γ q = q +
        (χ (if j = 0 then q 1 else q 0) * ξ (q 2) * (a * χ (q j))) • EuclideanSpace.single j 1) ∧
      (∀ q, (|q 0| ≤ 2 ∧ |q 1| ≤ 2 ∧ q 2 ∈ Icc lo hi) ∨ Γ q = q) := by
  obtain ⟨Γ, hΓ, -, hΓK⟩ := exists_blend (Diffeomorph.refl (𝓡 3) E3 ∞) j
    (ρ := fun q => χ (if j = 0 then q 1 else q 0) * ξ (q 2))
    (by fin_cases j <;> simp <;> fun_prop)
    (fun q => ⟨mul_nonneg (hχ _).1 (hξ _).1, mul_le_one₀ (hχ _).2 (hξ _).1 (hξ _).2⟩)
    (fun q s => by fin_cases j <;> simp at hj ⊢)
    (f := fun t => t + a * χ t) (by fun_prop) (fun t => by
      rw [((hasDerivAt_id' t).fun_add
        (((hχs.differentiable (by simp) t).hasDerivAt).const_mul a)).deriv]
      exact ha t)
    (isCompact_box ![-2, -2, lo] ![2, 2, hi]) fun q hq hfq => by
      have hz : q 2 ∈ Icc lo hi := by
        by_contra h
        exact right_ne_zero_of_mul hq (hξ0 _ h)
      have hs : ∀ t, χ t ≠ 0 → t ∈ Icc (-2 : ℝ) 2 := fun t ht => by
        refine abs_le.1 ?_
        by_contra h
        exact ht (hχ0 t (not_le.1 h))
      have hj' : χ (q j) ≠ 0 := fun h => hfq (by simp [h])
      intro i
      fin_cases j <;> simp at hj hj' hq ⊢ <;> fin_cases i <;> simp <;>
        first
          | exact hz
          | exact hs _ hj'
          | exact hs _ hq.1
  refine ⟨Γ, fun q => ?_, fun q => ?_⟩
  · refine (hΓ q).trans ?_
    simp
  · by_cases h : q ∈ Diffeomorph.refl (𝓡 3) E3 ∞ ''
        {q : E3 | ∀ i, q i ∈ Icc ((![-2, -2, lo] : Fin 3 → ℝ) i) ((![2, 2, hi] : Fin 3 → ℝ) i)}
    · rw [show (Diffeomorph.refl (𝓡 3) E3 ∞ : E3 → E3) '' _ = _ from image_id _] at h
      exact Or.inl ⟨abs_le.2 (by simpa using h 0), abs_le.2 (by simpa using h 1),
        by simpa using h 2⟩
    · exact Or.inr (hΓK q h)

/-- **A shift of the core off curves.**  A diffeomorphism of space which keeps heights and moves
only heights between `δ / 2` and below `2 / 3` carries the part of the core above height `δ` into
`B` or off `F`, near the axis. -/
theorem exists_coreShift {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {B F : Set E3} (hB : IsOpen B)
    (hmid : (!₂[0, 0, 2 / 3] : E3) ∈ B) {ι : Type*} [Countable ι] {D : ι → Set ℝ}
    (hD : ∀ i, IsOpen (D i)) {c : ι → ℝ → E3} (hc : ∀ i, ContDiffOn ℝ 1 (c i) (D i))
    (hF : ∀ p ∈ F, 0 < p 2 → p 2 < 2 / 3 → ∃ i, ∃ s ∈ D i, c i s = p) :
    ∃ (τ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (hi : ℝ), hi < 2 / 3 ∧ (∀ p, τ p 2 = p 2) ∧
      (∀ p, (|p 0| ≤ 2 ∧ |p 1| ≤ 3 ∧ p 2 ∈ Icc (δ / 2) hi) ∨ τ p = p) ∧
      ∀ p ∈ core, ‖planePart (τ p)‖ < 2 ∧ (δ ≤ p 2 → τ p ∈ B ∨ (τ p ∉ F ∧ τ p 2 < 2 / 3)) := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hB _ hmid
  set r := min r₀ (1 / 3)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hr3 : r ≤ 1 / 3 := min_le_right _ _
  set hi := 2 / 3 - r / 4 with hhi
  obtain ⟨χ, hχs, hχ, hχ1, hχ0, -⟩ := Canon.exists_plateau (a' := -2) (a := -1) (b := 1)
    (b' := 2) (by norm_num) (by norm_num)
  obtain ⟨ξ, hξs, hξ, hξ1, hξ0, -⟩ := Canon.exists_plateau (a' := δ / 2) (a := δ)
    (b := 2 / 3 - r / 2) (b' := hi) (by linarith) (by linarith)
  have hχ0' : ∀ t, 2 < |t| → χ t = 0 := fun t ht => hχ0 t (by
    rcases lt_abs.1 ht with h | h <;> [right; left] <;> linarith)
  have hξ0' : ∀ t, t ∉ Icc (δ / 2) hi → ξ t = 0 := fun t ht => hξ0 t (by
    simp only [mem_Icc, not_and_or, not_le] at ht
    exact ht.imp le_of_lt le_of_lt)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hχs.continuous_deriv (by simp)).continuousOn
  have hMb : ∀ t, |deriv χ t| ≤ |M| := fun t => by
    by_cases h : t ∈ Icc (-2 : ℝ) 2
    · exact (hM t h).trans (le_abs_self M)
    · have h0 : χ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with s hs
        exact hχ0' s (by by_contra hh; exact hs (abs_le.1 (not_lt.1 hh)))
      simp [h0.deriv_eq]
  -- the shift avoids the shadows of the curves
  set ε := min (r / 8) (1 / (|M| + 1)) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
  have hplane : ContDiff ℝ 1 fun p : E3 => planePart p := planePart.contDiff
  obtain ⟨w, hw, hwn⟩ := (Skein.dense_compl_iUnion_image_of_contDiffOn hD
    (fun i => hplane.comp_contDiffOn (hc i)) (by simp)).inter_open_nonempty
      (ball (0 : EuclideanSpace ℝ (Fin 2)) ε) isOpen_ball ⟨0, mem_ball_self hε0⟩
  rw [mem_ball_zero_iff] at hw
  have hwi : ∀ i, |w i| < ε := fun i => (PiLp.norm_apply_le w i).trans_lt hw
  have hw1 : ∀ i, |w i| < 1 ∧ |w i| < r / 8 := fun i =>
    ⟨(hwi i).trans_le ((min_le_left _ _).trans (by linarith)),
      (hwi i).trans_le (min_le_left _ _)⟩
  have hpos : ∀ i t, 0 < 1 + w i * deriv χ t := fun i t => by
    have h1 : |w i * deriv χ t| < 1 := by
      rw [abs_mul]
      calc |w i| * |deriv χ t| ≤ ε * |M| :=
            mul_le_mul (hwi i).le (hMb t) (abs_nonneg _) hε0.le
        _ ≤ 1 / (|M| + 1) * |M| := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
        _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
    linarith [(abs_lt.1 h1).1]
  obtain ⟨Γ₀, h₀, h₀'⟩ := exists_axisShift 0 (by decide) hχs hξs hχ hξ hχ0' hξ0' (hpos 0)
  obtain ⟨Γ₁, h₁, h₁'⟩ := exists_axisShift 1 (by decide) hχs hξs hχ hξ hχ0' hξ0' (hpos 1)
  have hz₀ : ∀ p, Γ₀ p 2 = p 2 := fun p => by simp [h₀]
  have hz₁ : ∀ p, Γ₁ p 2 = p 2 := fun p => by simp [h₁]
  refine ⟨Γ₀.trans Γ₁, hi, by linarith, fun p => ?_, fun p => ?_, ?_⟩
  · show Γ₁ (Γ₀ p) 2 = p 2
    rw [hz₁, hz₀]
  · rcases h₀' p with h | h
    · exact Or.inl ⟨h.1, h.2.1.trans (by norm_num), h.2.2⟩
    · rcases h₁' p with h' | h'
      · exact Or.inl ⟨h'.1, h'.2.1.trans (by norm_num), h'.2.2⟩
      · exact Or.inr (show Γ₁ (Γ₀ p) = p by rw [h, h'])
  rintro _ ⟨t, ⟨-, ht1⟩, rfl⟩
  have e : (Γ₀.trans Γ₁) (!₂[0, 0, t] : E3) = !₂[ξ t * w 0, ξ t * w 1, t] := by
    show Γ₁ (Γ₀ _) = _
    have hc0 : χ 0 = 1 := hχ1 0 ⟨by norm_num, by norm_num⟩
    have e₀ : Γ₀ (!₂[0, 0, t] : E3) = !₂[ξ t * w 0, 0, t] := by
      rw [h₀]
      ext i; fin_cases i <;> simp [hc0]
    have hc1 : χ (ξ t * w 0) = 1 := hχ1 _ (abs_le.1 (by
      rw [abs_mul, abs_of_nonneg (hξ t).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hξ t).2).trans (hw1 0).1.le))
    rw [e₀, h₁]
    ext i; fin_cases i <;> simp [hc0, hc1]
  rw [e]
  have hb : ∀ i, |ξ t * w i| ≤ |w i| := fun i => by
    rw [abs_mul, abs_of_nonneg (hξ t).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hξ t).2
  have hpl : planePart (!₂[ξ t * w 0, ξ t * w 1, t] : E3) = ξ t • w := by
    ext i; fin_cases i <;> simp
  refine ⟨?_, fun htδ => ?_⟩
  · rw [hpl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hξ t).1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (hξ t).2).trans_lt hw).trans_le
      ((min_le_left _ _).trans (by linarith))
  have htδ' : δ ≤ t := by simpa using htδ
  by_cases hts : 2 / 3 - r / 2 < t
  · refine Or.inl (hball (mem_ball.2 ((dist_middle_le _ _ _).trans_lt ?_)))
    have h2 : |t - 2 / 3| < r / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith [hb 0, hb 1, (hw1 0).2, (hw1 1).2, min_le_left r₀ (1 / 3 : ℝ)]
  · have h1 : ξ t = 1 := hξ1 t ⟨htδ', not_lt.1 hts⟩
    refine Or.inr ⟨fun hmem => ?_, by simp; linarith⟩
    obtain ⟨i, s, hs, hcs⟩ := hF _ hmem (by simp; linarith) (by simp; linarith)
    exact hwn (mem_iUnion.2 ⟨i, s, hs, (congrArg planePart hcs).trans
      (by rw [hpl, h1, one_smul])⟩)

/-- **The squeeze of a window onto its core, and off curves**, with one change of height. -/
theorem exists_columnSqueeze {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, (∀ t, 0 < deriv φ t) ∧
      (∀ t ∉ Ioo (η / 4) moveTop, φ t = t) ∧ (∀ t ≤ shortTop, φ t ≤ η / 2) ∧
      (∀ N : Set E3, IsOpen N → core ⊆ N →
        ∃ (R : ℝ) (A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3), IsCompact K ∧
          (∀ p ∈ K, p 2 ∈ Icc (η / 4) moveTop ∧ ‖planePart p‖ ≤ R) ∧ (∀ p ∉ K, A p = p) ∧
          (∀ b, arch b 2 ≤ longTop → ‖planePart (arch b)‖ ≤ R) ∧
          (∀ p : E3, p 2 ≤ shortTop → A (vertical φ p) ∈ N ∨ A (vertical φ p) 2 < 4 * η) ∧
          (∀ p : E3, p 2 ≤ η → A (vertical φ p) 2 ≤ η) ∧
          ∀ b, (∃ b', A (vertical φ (arch b)) = arch b') ∧
            fderiv ℝ (⇑A ∘ vertical φ) (arch b) acrossDir = acrossDir) ∧
      ∀ (δ : ℝ), 4 * η ≤ δ → δ ≤ 1 / 4 → ∀ (B F : Set E3), IsOpen B →
        (!₂[0, 0, 2 / 3] : E3) ∈ B → IsClosed F → ∀ (ι : Type) [Countable ι] (D : ι → Set ℝ),
        (∀ i, IsOpen (D i)) → ∀ c : ι → ℝ → E3, (∀ i, ContDiffOn ℝ 1 (c i) (D i)) →
        (∀ p ∈ F, 0 < p 2 → p 2 < 2 / 3 → ∃ i, ∃ s ∈ D i, c i s = p) →
        ∃ (R : ℝ) (A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3) (k : ℝ → ℝ), IsCompact K ∧
          (∀ p ∈ K, p 2 ∈ Icc (η / 4) moveTop ∧ ‖planePart p‖ ≤ R) ∧ (∀ p ∉ K, A p = p) ∧
          (∀ b, arch b 2 ≤ longTop → ‖planePart (arch b)‖ ≤ R) ∧
          (∀ p : E3, p 2 ≤ shortTop → A (vertical φ p) 2 < δ ∨ A (vertical φ p) ∈ B ∨
            (A (vertical φ p) ∉ F ∧ A (vertical φ p) 2 < 2 / 3 ∧
              ‖planePart (A (vertical φ p))‖ < 2)) ∧
          (∀ p : E3, p 2 ≤ η → A (vertical φ p) 2 ≤ η) ∧
          (ContDiff ℝ ∞ k ∧ (∀ b, 0 < deriv k b) ∧ Surjective k) ∧
          (∀ b, A (vertical φ (arch b)) = arch (k b)) ∧
          (∀ b, fderiv ℝ (⇑A ∘ vertical φ) (arch b) acrossDir = acrossDir) ∧
          ∀ b, arch b 2 ≤ shortTop → arch (k b) ∈ B := by
  obtain ⟨φ, hφd, hφfix, hφle, hA⟩ := exists_windowSqueeze hη hη1
  refine ⟨φ, hφd, hφfix, hφle, hA, fun δ hηδ hδ1 B F hB hmid hF ι _ D hD c hc hFc => ?_⟩
  have hδ : 0 < δ := by linarith
  have h5 := five_le_shortTop
  have hsm := shortTop_lt_moveTop
  have hml := moveTop_lt_longTop
  obtain ⟨τ, hi, hhi, hτz, hτbox, hτcore⟩ := exists_coreShift hδ hδ1 hB hmid hD hc hFc
  have hτfix : ∀ p, hi < p 2 ∨ p 2 < δ / 2 → τ p = p := fun p hp =>
    (hτbox p).resolve_left fun h => by rcases hp with hp | hp <;> linarith [h.2.2.1, h.2.2.2]
  have hcz : Continuous fun p : E3 => p 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  set N : Set E3 := τ ⁻¹' (B ∪ ((Fᶜ ∪ {p | p 2 < δ}) ∩
    {p | p 2 < 2 / 3 ∧ ‖planePart p‖ < 2})) with hN
  have hNo : IsOpen N := (hB.union ((hF.isOpen_compl.union (isOpen_lt hcz continuous_const)).inter
    ((isOpen_lt hcz continuous_const).inter
      (isOpen_lt planePart.continuous.norm continuous_const)))).preimage τ.continuous
  have hNc : core ⊆ N := fun p hp => by
    obtain ⟨h3, h12⟩ := hτcore p hp
    rcases le_or_gt δ (p 2) with h | h
    · rcases h12 h with h' | ⟨h1, h2⟩
      exacts [Or.inl h', Or.inr ⟨Or.inl h1, h2, h3⟩]
    · exact Or.inr ⟨Or.inr (show τ p 2 < δ by rwa [hτz]), show τ p 2 < 2 / 3 by
        rw [hτz]; linarith, h3⟩
  obtain ⟨R, A, K, hK, hKb, hAK, harchR, hAmain, hAlow, hAarch⟩ := hA N hNo hNc
  have harch_hi : ∀ b, hi < arch b 2 := fun b => hhi.trans_le (two_thirds_le_arch_height b)
  have hτarch : ∀ b, τ (arch b) = arch b := fun b => hτfix _ (Or.inl (harch_hi b))
  have hFfix : ∀ p : E3, longTop ≤ p 2 → A (vertical φ p) = p := fun p hp => by
    have e : vertical φ p = p := by
      ext i; fin_cases i <;>
        simp [vertical_apply, hφfix _ (fun h => by linarith [h.2] : p 2 ∉ Ioo (η / 4) moveTop)]
    rw [e]
    exact hAK p fun h => by linarith [(hKb p h).1.2]
  obtain ⟨k, hks, hkd, hksurj, hk, -⟩ := exists_archReparam ((vertical φ).trans A)
    (fun b => (hAarch b).1) hFfix
  have hk' : ∀ b, τ (A (vertical φ (arch b))) = arch (k b) := fun b => by
    rw [show A (vertical φ (arch b)) = arch (k b) from hk b, hτarch]
  have hmain : ∀ p : E3, p 2 ≤ shortTop → τ (A (vertical φ p)) 2 < δ ∨
      τ (A (vertical φ p)) ∈ B ∨ (τ (A (vertical φ p)) ∉ F ∧ τ (A (vertical φ p)) 2 < 2 / 3 ∧
        ‖planePart (τ (A (vertical φ p)))‖ < 2) := fun p hp => by
    rcases hAmain p hp with h | h
    · rcases h with h | ⟨h1 | h1, h2, h3⟩
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr ⟨h1, h2, h3⟩), Or.inl h1]
    · exact Or.inl (by rw [hτz]; linarith)
  refine ⟨max R 4, A.trans τ,
    K ∪ {q | ∀ i, q i ∈ Icc ((![-2, -3, δ / 2] : Fin 3 → ℝ) i) ((![2, 3, hi] : Fin 3 → ℝ) i)},
    k, hK.union (isCompact_box _ _), ?_, fun p hp => ?_,
    fun b hb => (harchR b hb).trans (le_max_left _ _), hmain,
    fun p hp => (hτz _).trans_le (hAlow p hp), ⟨hks, hkd, hksurj⟩, hk', fun b => ?_,
    fun b hb => ?_⟩
  · rintro p (hp | hp)
    · exact ⟨(hKb p hp).1, (hKb p hp).2.trans (le_max_left _ _)⟩
    · have h2 : δ / 2 ≤ p 2 ∧ p 2 ≤ hi := by simpa using hp 2
      refine ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, le_trans ?_ (le_max_right _ _)⟩
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
      have h0 := abs_le.2 (show -2 ≤ p 0 ∧ p 0 ≤ 2 by simpa using hp 0)
      have h1 := abs_le.2 (show -3 ≤ p 1 ∧ p 1 ≤ 3 by simpa using hp 1)
      simp only [planePart_apply_zero, planePart_apply_one, Real.norm_eq_abs]
      exact ⟨by norm_num, by nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]⟩
  · simp only [mem_union, not_or] at hp
    show τ (A p) = p
    rw [hAK p hp.1]
    exact (hτbox p).resolve_left fun h => hp.2 fun i => by
      fin_cases i <;> simp
      exacts [abs_le.1 h.1, abs_le.1 h.2.1, h.2.2]
  · have hloc : ⇑(A.trans τ) ∘ vertical φ =ᶠ[𝓝 (arch b)] ⇑A ∘ vertical φ := by
      obtain ⟨b', hb'⟩ := (hAarch b).1
      filter_upwards [(hcz.comp (A.continuous.comp (vertical φ).continuous)).continuousAt.eventually
        (Ioi_mem_nhds (show hi < A (vertical φ (arch b)) 2 from hb' ▸ harch_hi b'))] with p hp
      exact hτfix _ (Or.inl hp)
    rw [hloc.fderiv_eq]
    exact (hAarch b).2
  · rcases hmain (arch b) hb with h | h | ⟨-, h, -⟩ <;> rw [hk'] at h
    · linarith [two_thirds_le_arch_height (k b)]
    · exact h
    · linarith [two_thirds_le_arch_height (k b)]

end FieldTheoryResults.DGGPR

end
