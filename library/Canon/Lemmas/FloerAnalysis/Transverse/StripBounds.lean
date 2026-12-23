/-
Bounded and exponentially decaying derivatives on the closed strip.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.REG.BoundedDerivs
import Canon.Lemmas.FloerAnalysis.REG.DecayTransfer
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Decay

/-!
# Bounded and decaying derivatives on the strip

A map of the strip whose derivatives of all orders are bounded and whose values decay
exponentially at an end has all derivatives decaying there, so it is an admitted right-hand side
of a Cauchy-Riemann operator when both ends decay.

## Main results

* `FloerAnalysis.Transverse.mem_stripTargets_of_decay`: such a map is an admitted right-hand side.
* `FloerAnalysis.Transverse.convergesAtEnd_of_decay`: convergence to a function of `s` at an end.
* `FloerAnalysis.Transverse.hasBoundedDerivs_comp_static`: composition at an end.
* `FloerAnalysis.Transverse.hasUniformDerivBounds_strip_of_ends`: bounds from bounds at both ends.
* `FloerAnalysis.Transverse.hasUniformDerivBounds_of_mem_stripTargets`: the converse direction.
-/

open Set HeegaardFloer
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Transverse

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The reflection `(s, t) ↦ (s, -t)` of the plane. -/
def timeFlip : ℝ × ℝ ≃ₗᵢ[ℝ] ℝ × ℝ where
  toLinearEquiv := (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ)
  norm_map' _ := by simp [Prod.norm_def]

theorem timeFlip_apply (p : ℝ × ℝ) : timeFlip p = (p.1, -p.2) := rfl

theorem timeFlip_mem_strip {p : ℝ × ℝ} (hp : p ∈ strip) : timeFlip p ∈ strip :=
  ⟨hp.1, mem_univ _⟩

theorem preimage_timeFlip_strip : timeFlip ⁻¹' strip = strip :=
  Set.ext fun p => ⟨fun h => ⟨h.1, mem_univ _⟩, timeFlip_mem_strip⟩

/-- The reflection in time keeps the norms of all derivatives. -/
theorem norm_iteratedFDerivWithin_timeFlip (f : ℝ × ℝ → F) (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ strip) :
    ‖iteratedFDerivWithin ℝ n (f ∘ timeFlip) strip p‖ =
      ‖iteratedFDerivWithin ℝ n f strip (timeFlip p)‖ := by
  conv_lhs => rw [← preimage_timeFlip_strip]
  exact timeFlip.norm_iteratedFDerivWithin_comp_right f TR.uniqueDiffOn_strip
    (timeFlip_mem_strip hp) n

/-- The reflection in time keeps uniform bounds on the derivatives. -/
theorem hasUniformDerivBounds_timeFlip {f : ℝ × ℝ → F}
    (hf : HasUniformDerivBounds ⊤ (fun _ : Unit => f) strip) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => f ∘ timeFlip) strip := by
  refine ⟨fun _ => (hf.1 ()).comp timeFlip.toContinuousLinearEquiv.contDiff.contDiffOn
    fun p hp => timeFlip_mem_strip hp, fun k hk => (hf.2 k hk).imp fun C hC _ p hp => ?_⟩
  rw [norm_iteratedFDerivWithin_timeFlip f k hp]
  exact hC () _ (timeFlip_mem_strip hp)

/-- The identity or the reflection in time: it carries large times to the end `σ`. -/
def endMap (σ : ℤˣ) : ℝ × ℝ ≃ₗᵢ[ℝ] ℝ × ℝ :=
  if σ = 1 then LinearIsometryEquiv.refl ℝ _ else timeFlip

theorem endMap_apply (σ : ℤˣ) (p : ℝ × ℝ) : endMap σ p = (p.1, ((σ : ℤ) : ℝ) * p.2) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp [endMap]
  · simp [endMap, timeFlip_apply]

theorem endMap_endMap (σ : ℤˣ) (p : ℝ × ℝ) : endMap σ (endMap σ p) = p := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply]

theorem endMap_mem_strip (σ : ℤˣ) {p : ℝ × ℝ} (hp : p ∈ strip) : endMap σ p ∈ strip := by
  rw [endMap_apply]
  exact ⟨hp.1, mem_univ _⟩

/-- Reading at an end keeps the norms of all derivatives. -/
theorem norm_iteratedFDerivWithin_endMap (f : ℝ × ℝ → F) (σ : ℤˣ) (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ strip) : ‖iteratedFDerivWithin ℝ n (f ∘ endMap σ) strip p‖ =
      ‖iteratedFDerivWithin ℝ n f strip (endMap σ p)‖ := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp [endMap]
  · simpa [endMap] using norm_iteratedFDerivWithin_timeFlip f n hp

/-- A half strip lies in the strip. -/
theorem halfStrip_subset_strip (R : ℝ) : halfStrip R ⊆ strip :=
  prod_mono Subset.rfl (subset_univ _)

/-- Bounded derivatives pass to a smaller half strip. -/
theorem hasBoundedDerivs_mono {f : ℝ × ℝ → F} {T T' : ℝ} (hT : T ≤ T')
    (hf : HasBoundedDerivs f T) : HasBoundedDerivs f T' := by
  have hsub : halfStrip T' ⊆ halfStrip T := prod_mono Subset.rfl (Ici_subset_Ici.2 hT)
  refine ⟨hf.1.mono hsub, fun k => (hf.2 k).imp fun c hc p hp => ?_⟩
  rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_halfStrip T') (uniqueDiffOn_halfStrip T)
    (hf.1.of_le (by exact_mod_cast le_top)) hp]
  exact hc p (hsub hp)

/-- Bounded derivatives pass to a map that agrees on the half strip. -/
theorem hasBoundedDerivs_congr {f g : ℝ × ℝ → F} {T : ℝ} (hf : HasBoundedDerivs f T)
    (h : EqOn g f (halfStrip T)) : HasBoundedDerivs g T :=
  ⟨hf.1.congr h, fun k => (hf.2 k).imp fun c hc p hp => by
    rw [iteratedFDerivWithin_congr h hp]
    exact hc p hp⟩

/-- A map with bounded derivatives on the strip has them at each end. -/
theorem hasBoundedDerivs_end {f : ℝ × ℝ → F}
    (hf : HasUniformDerivBounds ⊤ (fun _ : Unit => f) strip) (σ : ℤˣ) (T : ℝ) :
    HasBoundedDerivs (f ∘ endMap σ) T := by
  have h : HasUniformDerivBounds ⊤ (fun _ : Unit => f ∘ endMap σ) strip := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa [endMap] using hf
    · simpa [endMap] using hasUniformDerivBounds_timeFlip hf
  have hu := h.mono (halfStrip_subset_strip T) (uniqueDiffOn_halfStrip T) TR.uniqueDiffOn_strip
  exact ⟨(hu.1 ()).of_le le_rfl, fun k => (hu.2 k le_top).imp fun c hc p hp => hc () p hp⟩

/-- The derivatives of a map that decays exponentially at the end `σ`, where its derivatives are
bounded, decay there too. -/
theorem exists_decay_end {f : ℝ × ℝ → F} (σ : ℤˣ) {T : ℝ}
    (hf : HasBoundedDerivs (f ∘ endMap σ) T) {δ C : ℝ} (hδ : 0 < δ)
    (hdec : ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → ‖f p‖ ≤ C * Real.exp (-δ * |p.2|)) (n : ℕ) :
    ∃ δ' > 0, ∃ C' R' : ℝ, ∀ p ∈ strip, R' ≤ ((σ : ℤ) : ℝ) * p.2 →
      ‖iteratedFDerivWithin ℝ n f strip p‖ ≤ C' * Real.exp (-δ' * |p.2|) := by
  set T₁ := max T 0
  have hb : HasBoundedDerivs (f ∘ endMap σ) T₁ := hasBoundedDerivs_mono (le_max_left _ _) hf
  have habs : ∀ q : ℝ × ℝ, 0 ≤ ((σ : ℤ) : ℝ) * q.2 → |q.2| = ((σ : ℤ) : ℝ) * q.2 := fun q hq => by
    rw [← abs_of_nonneg hq, abs_mul]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have h₀ : ∀ p ∈ halfStrip T₁,
      ‖(f ∘ endMap σ) p‖ ≤ |C| * Real.exp (-δ * (p.2 - T₁)) := by
    intro p hp
    have hs := endMap_mem_strip σ (halfStrip_subset_strip T₁ hp)
    have he : ((σ : ℤ) : ℝ) * (endMap σ p).2 = p.2 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply]
    have ht : T₁ ≤ p.2 := hp.2
    refine (hdec _ hs (he.symm ▸ (le_max_left _ _).trans ht)).trans ?_
    rw [habs _ (he.symm ▸ (le_max_right T 0).trans ht), he]
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
        nlinarith [le_max_right T 0])) (abs_nonneg C))
  obtain ⟨δ', hδ', h⟩ := exists_rate_forall_iteratedFDerivWithin_le hb hδ h₀
  obtain ⟨D, hD⟩ := h n
  refine ⟨δ', hδ', D, T₁ + 1, fun p hp hpT => ?_⟩
  have hT : T₁ < (endMap σ p).2 := by rw [endMap_apply]; linarith
  have h0 : 0 ≤ ((σ : ℤ) : ℝ) * p.2 := by linarith [le_max_right T 0]
  have h1 := hD (endMap σ p) ⟨hp.1 |> fun h => by simpa [endMap_apply] using h, hT.le⟩
  rw [iteratedFDerivWithin_halfStrip _ n hT, show (Icc 0 1 ×ˢ univ : Set (ℝ × ℝ)) = strip from rfl,
    norm_iteratedFDerivWithin_endMap f σ n (endMap_mem_strip σ hp), endMap_endMap] at h1
  rw [habs _ h0]
  simpa [endMap_apply] using h1

/-- A map that vanishes off the strip, has bounded derivatives of all orders and decays
exponentially at both ends is an admitted right-hand side. -/
theorem mem_stripTargets_of_decay {d : ℕ} {f : ℝ × ℝ → Fin d → ℂ}
    (h0 : ∀ p ∉ strip, f p = 0) (hf : HasUniformDerivBounds ⊤ (fun _ : Unit => f) strip)
    {δ C : ℝ} (hδ : 0 < δ) (hdec : ∀ p ∈ strip, ‖f p‖ ≤ C * Real.exp (-δ * |p.2|)) :
    f ∈ stripTargets d := by
  refine ⟨h0, (hf.1 ()).of_le le_rfl, fun n => ?_⟩
  obtain ⟨δ₁, hδ₁, C₁, R₁, h₁⟩ := exists_decay_end 1 (hasBoundedDerivs_end hf 1 0) hδ
    (fun p hp _ => hdec p hp) n
  obtain ⟨δ₂, hδ₂, C₂, R₂, h₂⟩ := exists_decay_end (-1) (hasBoundedDerivs_end hf (-1) 0) hδ
    (fun p hp _ => hdec p hp) n
  obtain ⟨C₀, hC₀⟩ := hf.2 n le_top
  set δ' := min δ₁ δ₂
  set T := max (max R₁ R₂) 0
  refine ⟨δ', lt_min hδ₁ hδ₂, |C₁| + |C₂| + |C₀| * Real.exp (δ' * T), fun p hp => ?_⟩
  have hweak : ∀ {c e : ℝ}, δ' ≤ e → c * Real.exp (-e * |p.2|) ≤
      |c| * Real.exp (-δ' * |p.2|) := fun {c e} he =>
    (mul_le_mul_of_nonneg_right (le_abs_self c) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [abs_nonneg p.2]))
        (abs_nonneg c))
  have he := Real.exp_pos (-δ' * |p.2|)
  rcases le_or_gt |p.2| T with ht | ht
  · calc ‖iteratedFDerivWithin ℝ n f strip p‖ ≤ |C₀| := (hC₀ () p hp).trans (le_abs_self C₀)
      _ ≤ |C₀| * Real.exp (δ' * T + -δ' * |p.2|) :=
        le_mul_of_one_le_right (abs_nonneg _)
          (Real.one_le_exp (by nlinarith [lt_min hδ₁ hδ₂]))
      _ = |C₀| * Real.exp (δ' * T) * Real.exp (-δ' * |p.2|) := by rw [mul_assoc, Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he.le
  · rcases le_or_gt 0 p.2 with hs | hs
    · rw [abs_of_nonneg hs] at ht
      refine (h₁ p hp (by simpa using (((le_max_left _ _).trans (le_max_left _ _)).trans
        ht.le))).trans ((hweak (min_le_left _ _)).trans ?_)
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [abs_nonneg C₂, abs_nonneg C₀, Real.exp_pos (δ' * T)]) he.le
    · rw [abs_of_neg hs] at ht
      refine (h₂ p hp (by simpa using (((le_max_right _ _).trans (le_max_left _ _)).trans
        ht.le))).trans ((hweak (min_le_right _ _)).trans ?_)
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [abs_nonneg C₁, abs_nonneg C₀, Real.exp_pos (δ' * T)]) he.le

/-- A function of `s` that is smooth on `[0, 1]` has bounded derivatives on the strip. -/
theorem hasUniformDerivBounds_comp_fst {l : ℝ → F} (hl : ContDiffOn ℝ ∞ l (Icc 0 1)) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => fun q : ℝ × ℝ => l q.1) strip := by
  have hfst : HasUniformDerivBounds ⊤ (fun _ : Unit => (Prod.fst : ℝ × ℝ → ℝ)) strip := by
    refine (HasUniformDerivBounds.of_fderivWithin (n := ⊤) TR.uniqueDiffOn_strip (C := 1)
      (fun _ p hp => by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hp.1.1, hp.1.2])
      (fun _ => differentiable_fst.differentiableOn)
      ((HasUniformDerivBounds.of_const (c := fun _ : Unit => ContinuousLinearMap.fst ℝ ℝ ℝ)
        (C := ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖) fun _ => le_rfl).congr fun _ p hp =>
          fderivWithin_fst (TR.uniqueDiffOn_strip p hp))).of_le le_top
  have hlb : HasUniformDerivBounds ⊤ (fun _ : Unit => l) (Icc 0 1) :=
    .of_contDiffOn_isCompact (hl.of_le le_rfl) (uniqueDiffOn_Icc zero_lt_one) isCompact_Icc
      Subset.rfl Subset.rfl (uniqueDiffOn_Icc zero_lt_one)
  exact hlb.comp hfst (uniqueDiffOn_Icc zero_lt_one) TR.uniqueDiffOn_strip fun _ p hp => hp.1

/-- A map with bounded derivatives at an end whose difference from a smooth function of `s`
decays exponentially there converges to it with all derivatives. -/
theorem convergesAtEnd_of_decay {f : ℝ × ℝ → F} {l : ℝ → F} (σ : ℤˣ) {T : ℝ}
    (hf : HasBoundedDerivs (f ∘ endMap σ) T) (hl : ContDiffOn ℝ ∞ l (Icc 0 1)) {δ C : ℝ}
    (hδ : 0 < δ) (hdec : ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 →
      ‖f p - l p.1‖ ≤ C * Real.exp (-δ * |p.2|)) :
    ConvergesAtEnd f l σ := by
  have hlb := hasBoundedDerivs_end (hasUniformDerivBounds_comp_fst hl) σ T
  refine exists_decay_end σ ⟨hf.1.sub hlb.1, fun n => ?_⟩ hδ hdec
  obtain ⟨C₁, hC₁⟩ := hf.2 n
  obtain ⟨C₂, hC₂⟩ := hlb.2 n
  refine ⟨C₁ + C₂, fun p hp => ?_⟩
  rw [show ((fun q : ℝ × ℝ => f q - l q.1) ∘ endMap σ) =
      (f ∘ endMap σ) - (fun q : ℝ × ℝ => l q.1) ∘ endMap σ from rfl,
    iteratedFDerivWithin_sub_apply ((hf.1 p hp).of_le (by exact_mod_cast le_top))
      ((hlb.1 p hp).of_le (by exact_mod_cast le_top)) (uniqueDiffOn_halfStrip T) hp]
  exact (norm_sub_le _ _).trans (add_le_add (hC₁ p hp) (hC₂ p hp))

/-- A function of `s` and of a map with bounded derivatives into a ball about `c` has bounded
derivatives, and differs from its value at `c` by at most a multiple of the distance to `c`. -/
theorem hasBoundedDerivs_comp_static {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : ℝ × E → F} {c : E} {ρ r : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ)
    (hG : ContDiffOn ℝ ∞ G (Icc (0 : ℝ) 1 ×ˢ Metric.ball c ρ)) :
    (∀ {f : ℝ × ℝ → E} {T : ℝ}, HasBoundedDerivs f T → (∀ p ∈ halfStrip T, ‖f p - c‖ ≤ r) →
      HasBoundedDerivs (fun p => G (p.1, f p)) T) ∧
    ∃ L : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : E, ‖v - c‖ ≤ r → ‖G (s, v) - G (s, c)‖ ≤ L * ‖v - c‖ := by
  obtain ⟨r', hrr', hr'ρ⟩ := exists_between hrρ
  have ht : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Metric.ball c ρ) :=
    (uniqueDiffOn_Icc zero_lt_one).prod Metric.isOpen_ball.uniqueDiffOn
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Metric.ball c r') :=
    (uniqueDiffOn_Icc zero_lt_one).prod Metric.isOpen_ball.uniqueDiffOn
  have hGb : HasUniformDerivBounds ⊤ (fun _ : Unit => G) (Icc (0 : ℝ) 1 ×ˢ Metric.ball c r') :=
    .of_contDiffOn_isCompact (hG.of_le le_rfl) ht (isCompact_Icc.prod (isCompact_closedBall c r'))
      (prod_mono Subset.rfl (Metric.closedBall_subset_ball hr'ρ))
      (prod_mono Subset.rfl Metric.ball_subset_closedBall) hs
  refine ⟨fun {f T} hf hfr => ?_, ?_⟩
  · have hu := uniqueDiffOn_halfStrip T
    have hfu : HasUniformDerivBounds ⊤ (fun _ : Unit => f) (halfStrip T) :=
      ⟨fun _ => hf.1.of_le le_rfl, fun k _ => (hf.2 k).imp fun C hC _ p hp => hC p hp⟩
    have hfst := (hasUniformDerivBounds_comp_fst (l := id) contDiffOn_id).mono
      (halfStrip_subset_strip T) hu TR.uniqueDiffOn_strip
    have h := hGb.comp (hfst.prodMk hfu hu) hs hu fun _ p hp =>
      (⟨hp.1, mem_ball_iff_norm.2 ((hfr p hp).trans_lt hrr')⟩ :
        (p.1, f p) ∈ Icc (0 : ℝ) 1 ×ˢ Metric.ball c r')
    exact ⟨(h.1 ()).of_le le_rfl, fun k => (h.2 k le_top).imp fun C hC p hp => hC () p hp⟩
  · obtain ⟨L, -, hL⟩ := hGb.exists_norm_fderivWithin_le le_top hs
    refine ⟨L, fun s hs' v hv => ?_⟩
    have h := ((convex_Icc (0 : ℝ) 1).prod (convex_ball c r'))
      |>.norm_image_sub_le_of_norm_fderivWithin_le ((hGb.1 ()).differentiableOn (by simp))
        (fun z hz => hL () z hz) (x := (s, c)) (y := (s, v))
        ⟨hs', Metric.mem_ball_self (hr.trans_lt hrr')⟩
        ⟨hs', mem_ball_iff_norm.2 (hv.trans_lt hrr')⟩
    simpa [Prod.norm_def] using h

/-- A smooth map of the strip with bounded derivatives at both ends has bounded derivatives. -/
theorem hasUniformDerivBounds_strip_of_ends {f : ℝ × ℝ → F} (hsm : ContDiffOn ℝ ∞ f strip) {T : ℝ}
    (hpos : HasBoundedDerivs f T) (hneg : HasBoundedDerivs (f ∘ timeFlip) T) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => f) strip := by
  refine ⟨fun _ => hsm.of_le le_rfl, fun n _ => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hpos.2 n
  obtain ⟨C₂, hC₂⟩ := hneg.2 n
  obtain ⟨C₀, hC₀⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -(|T| + 1)) (b := |T| + 1))).exists_bound_of_continuousOn
    ((hsm.continuousOn_iteratedFDerivWithin (m := n) (by exact_mod_cast le_top)
      TR.uniqueDiffOn_strip).mono fun p hp => ⟨hp.1, mem_univ _⟩)
  refine ⟨max C₀ (max C₁ C₂), fun _ p hp => ?_⟩
  rcases le_or_gt |p.2| (|T| + 1) with ht | ht
  · exact (hC₀ p ⟨hp.1, abs_le.1 ht⟩).trans (le_max_left _ _)
  · have hT := le_abs_self T
    refine le_trans ?_ (le_max_right _ _)
    rcases le_or_gt 0 p.2 with hs | hs
    · rw [abs_of_nonneg hs] at ht
      refine le_trans ?_ (le_max_left _ _)
      rw [show (strip : Set (ℝ × ℝ)) = Icc 0 1 ×ˢ univ from rfl,
        ← iteratedFDerivWithin_halfStrip f n (show T < p.2 by linarith)]
      exact hC₁ p ⟨hp.1, by show T ≤ p.2; linarith⟩
    · rw [abs_of_neg hs] at ht
      refine le_trans ?_ (le_max_right _ _)
      have hp' := timeFlip_mem_strip hp
      have h := hC₂ (timeFlip p) ⟨hp.1, by show T ≤ -p.2; linarith⟩
      rw [iteratedFDerivWithin_halfStrip (f ∘ timeFlip) n
          (show T < (timeFlip p).2 by show T < -p.2; linarith)] at h
      rw [show (Icc 0 1 ×ˢ univ : Set (ℝ × ℝ)) = strip from rfl,
        norm_iteratedFDerivWithin_timeFlip f n hp'] at h
      simpa [timeFlip_apply] using h

/-- An admitted right-hand side has bounded derivatives of all orders. -/
theorem hasUniformDerivBounds_of_mem_stripTargets {d : ℕ} {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ stripTargets d) : HasUniformDerivBounds ⊤ (fun _ : Unit => f) strip := by
  refine ⟨fun _ => hf.2.1.of_le le_rfl, fun n _ => ?_⟩
  obtain ⟨δ, hδ, C, hC⟩ := hf.2.2 n
  exact ⟨|C|, fun _ p hp => ((hC p hp).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)).trans
    (mul_le_of_le_one_right (abs_nonneg C)
      (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg p.2])))⟩

end FloerAnalysis.Transverse
