/-
Two systems of periodic tubes with the same cores and homotopic framings.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.AxisBlend
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.PeriodicCarried
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.Chart

/-!
# Comparing periodic tubes

Two systems of periodic tubes are immersed along the same cores, differently parametrised, and
agree on discs of radius `3 / 2` over an open set of parameters containing those left out.  If the
framings are homotopic and the orientations agree, a homeomorphism supported in the tubes carries
the closed unit tubes of the first to those of the second point by point: both are squeezed into a
small neighbourhood of the cores, where the change of coordinates is blended with the identity.

## Main results

* `FiniteTypeFoundations.IsPeriodicTubes.exists_homeomorph_compare`
-/

open Set Filter Topology Metric Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FiniteTypeFoundations

/-- The factor of a squeeze of the disc of radius `3 / 2`: `r` up to radius one, then growing to
`1` at radius `3 / 2`. -/
private def squeeze (r ρ : ℝ) : ℝ := r + (1 - r) * max 0 (min 1 (2 * (ρ - 1)))

/-- A radial squeeze of the discs. -/
private theorem exists_squeeze {κ : ℝ → ℝ} (hc : Continuous κ) (h01 : ∀ t, κ t ∈ Ioc (0 : ℝ) 1)
    (hper : Periodic κ 1) :
    ∃ Λ : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ p, Λ (p + (1, 0)) = Λ p + (1, 0)) ∧
      (∀ p, κ p.1 = 1 ∨ 3 / 2 ≤ ‖p.2‖ → Λ p = p) ∧
      ∀ p, ‖p.2‖ ≤ 1 → Λ p = (p.1, κ p.1 • p.2) := by
  let G : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, squeeze (κ p.1) ‖p.2‖ • p.2)
  have hG : Continuous G := by
    unfold G squeeze
    fun_prop
  have hm : ∀ t ρ, squeeze (κ t) ρ ∈ Ioc (0 : ℝ) 1 := fun t ρ => by
    have h0 : 0 ≤ max 0 (min 1 (2 * (ρ - 1))) := le_max_left _ _
    have h1 : max 0 (min 1 (2 * (ρ - 1))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    obtain ⟨a, b⟩ := h01 t
    constructor <;> simp only [squeeze] <;> nlinarith
  have hone : ∀ p : ℝ × ℂ, κ p.1 = 1 ∨ 3 / 2 ≤ ‖p.2‖ → squeeze (κ p.1) ‖p.2‖ = 1 := by
    rintro p (h | h)
    · simp [squeeze, h]
    · rw [squeeze, min_eq_left (by linarith), max_eq_right zero_le_one]
      ring
  have hnorm : ∀ p, ‖(G p).2‖ = squeeze (κ p.1) ‖p.2‖ * ‖p.2‖ := fun p => by
    rw [show (G p).2 = squeeze (κ p.1) ‖p.2‖ • p.2 from rfl, norm_smul,
      Real.norm_of_nonneg (hm _ _).1.le]
  obtain ⟨Λ, hΛ⟩ := Canon.exists_homeomorph_of_bounded_displacement hG (C := 3 / 2)
    (fun p q e => by
      have e1 : p.1 = q.1 := congrArg (fun x => x.1) e
      have e2 : squeeze (κ p.1) ‖p.2‖ • p.2 = squeeze (κ q.1) ‖q.2‖ • q.2 :=
        congrArg (fun x => x.2) e
      have en : squeeze (κ q.1) ‖p.2‖ * ‖p.2‖ = squeeze (κ q.1) ‖q.2‖ * ‖q.2‖ := by
        rw [← hnorm q, ← e, hnorm p, e1]
      have hmono : StrictMonoOn (fun ρ => squeeze (κ q.1) ρ * ρ) (Ici 0) := fun a ha b hb hab => by
        have h' : squeeze (κ q.1) a ≤ squeeze (κ q.1) b := by
          simp only [squeeze]
          gcongr
          linarith [(h01 q.1).2]
        calc squeeze (κ q.1) a * a ≤ squeeze (κ q.1) b * a :=
              mul_le_mul_of_nonneg_right h' ha
          _ < squeeze (κ q.1) b * b := mul_lt_mul_of_pos_left hab (hm _ _).1
      have e3 : ‖p.2‖ = ‖q.2‖ := hmono.injOn (norm_nonneg _) (norm_nonneg _) en
      rw [e1, e3] at e2
      exact Prod.ext e1 (smul_right_injective ℂ (hm _ _).1.ne' e2))
    fun p => by
      rw [Prod.norm_def]
      refine max_le (by simp [G]; norm_num) ?_
      rw [Prod.snd_sub, show (G p).2 - p.2 = (squeeze (κ p.1) ‖p.2‖ - 1) • p.2 by
        simp [G, sub_smul], norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.2 (hm _ _).2)]
      rcases le_total (3 / 2) ‖p.2‖ with h | h
      · rw [hone p (Or.inr h)]
        norm_num
      · exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hm p.1 ‖p.2‖).1])).trans h
  refine ⟨Λ, fun p => ?_, fun p hp => ?_, fun p hp => ?_⟩ <;> rw [hΛ]
  · ext <;> simp [G, hper p.1]
  · simp [G, hone p hp]
  · simp only [G, squeeze]
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, add_zero]

variable {ι : Type*} [Finite ι] {F F' : ι → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {T : ι → Set ℝ}

omit [Finite ι] in
/-- **The change of coordinates along a core.** -/
private theorem exists_change (hF : IsPeriodicTubes F T 2) (hF' : IsPeriodicTubes F' T 2) (i : ι)
    {A : Set ℝ} (hA : IsOpen A) (hTA : (T i)ᶜ ⊆ A)
    (heq : ∀ t ∈ A ∩ T i, ∀ w : ℂ, ‖w‖ < 3 / 2 → F i (t, w) = F' i (t, w))
    (hd : ∀ t ∈ T i, ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ (F i) p)
    (hd' : ∀ t ∈ T i, (∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ (F' i) p) ∧
      Bijective (fderiv ℝ (F' i) (t, 0)))
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ : ∀ t, φ (t + 1) = φ t + 1) (hφA : ∀ t ∈ A, φ t = t)
    (hφT : ∀ t ∈ T i, φ t ∈ T i) (hcore : ∀ t ∈ T i, F i (t, 0) = F' i (φ t, 0)) :
    ∃ (ψ : ℝ × ℂ → ℝ × ℂ) (ε : ℝ), 0 < ε ∧ ε < 1 ∧
      (∀ p, ‖p.2‖ < ε → ContDiffAt ℝ ∞ ψ p ∧ ψ (p + (1, 0)) = ψ p + (1, 0)) ∧
      (∀ t, ψ (t, 0) = (φ t, 0)) ∧ (∀ t ∈ A, ∀ w : ℂ, ‖w‖ < 3 / 2 → ψ (t, w) = (t, w)) ∧
      (∀ p, p.1 ∈ T i → ‖p.2‖ < ε → ψ p ∈ T i ×ˢ ball 0 2 ∧ F' i (ψ p) = F i p) ∧
      ∀ t ∈ T i,
        fderiv ℝ ψ (t, 0) = (fderiv ℝ (F' i) (φ t, 0)).inverse.comp (fderiv ℝ (F i) (t, 0)) := by
  classical
  let W : ℝ → Set (ℝ × ℂ) := fun t => (T i ∩ Ioo (φ t - 1 / 2) (φ t + 1 / 2)) ×ˢ ball 0 2
  have hWinj : ∀ t, InjOn (F' i) (W t) := by
    intro t p hp q hq e
    obtain ⟨-, n, rfl⟩ := hF'.inj i i p ⟨hp.1.1, hp.2⟩ q ⟨hq.1.1, hq.2⟩ e
    have h1 : (n : ℝ) < 1 := by
      linarith [hp.1.2.1, (show p.1 + n < φ t + 1 / 2 from hq.1.2.2)]
    have h2 : -1 < (n : ℝ) := by
      linarith [hp.1.2.2, (show φ t - 1 / 2 < p.1 + n from hq.1.2.1)]
    obtain rfl : n = 0 :=
      Int.abs_lt_one_iff.1 (abs_lt.2 ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩)
    simp
  have hT1 := hF.add_one_mem i
  have hWsh : ∀ t q, q + ((1 : ℝ), (0 : ℂ)) ∈ W (t + 1) ↔ q ∈ W t := by
    intro t q
    simp only [W, mem_prod, mem_inter_iff, Prod.fst_add, Prod.snd_add, add_zero, hT1, hφ, mem_Ioo]
    constructor <;> rintro ⟨⟨a, b, c⟩, d⟩ <;> exact ⟨⟨a, by linarith, by linarith⟩, d⟩
  let ψ : ℝ × ℂ → ℝ × ℂ := fun p =>
    if p.1 ∈ T i then invFunOn (F' i) (W p.1) (F i p) else p
  let Good : ℝ × ℂ → Prop := fun p => p.1 ∈ T i → ∃ q ∈ W p.1, F' i q = F i p
  have hval : ∀ p q, p.1 ∈ T i → q ∈ W p.1 → F' i q = F i p → ψ p = q := fun p q hp hq e => by
    simp only [ψ, if_pos hp, ← e]
    exact (hWinj p.1).leftInvOn_invFunOn hq
  have hfix : ∀ t ∈ A, ∀ w : ℂ, ‖w‖ < 3 / 2 → ψ (t, w) = (t, w) ∧ Good (t, w) := by
    intro t ht w hw
    have hmem : t ∈ T i → ((t, w) : ℝ × ℂ) ∈ W t := fun hT =>
      ⟨⟨hT, by rw [hφA t ht]; constructor <;> linarith⟩, mem_ball_zero_iff.2 (by linarith)⟩
    refine ⟨?_, fun hT => ⟨_, hmem hT, (heq t ⟨ht, hT⟩ w hw).symm⟩⟩
    by_cases hT : t ∈ T i
    · exact hval _ _ hT (hmem hT) (heq t ⟨ht, hT⟩ w hw).symm
    · exact if_neg hT
  have hax : ∀ t, ψ (t, 0) = (φ t, 0) := by
    intro t
    by_cases hT : t ∈ T i
    · exact hval _ _ hT ⟨⟨hφT t hT, by constructor <;> linarith⟩, by simp⟩ (hcore t hT).symm
    · rw [(hfix t (hTA hT) 0 (by norm_num)).1, hφA t (hTA hT)]
  -- near the axis
  have hnear : ∀ t, ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ ψ p ∧ Good p := by
    intro t
    by_cases htA : t ∈ A
    · have hU : A ×ˢ ball (0 : ℂ) (3 / 2) ∈ 𝓝 ((t, 0) : ℝ × ℂ) :=
        (hA.prod isOpen_ball).mem_nhds ⟨htA, by simp⟩
      filter_upwards [eventually_mem_nhds_iff.2 hU] with p hp
      refine ⟨contDiffAt_id.congr_of_eventuallyEq (mem_of_superset hp fun q hq =>
        (hfix q.1 hq.1 q.2 (mem_ball_zero_iff.1 hq.2)).1), ?_⟩
      exact (hfix p.1 (mem_of_mem_nhds hp).1 p.2 (mem_ball_zero_iff.1 (mem_of_mem_nhds hp).2)).2
    have hT : t ∈ T i := by_contra fun h => htA (hTA h)
    set q₀ : ℝ × ℂ := (φ t, 0)
    set N : Set (ℝ × ℂ) := (T i ∩ Ioo (φ t - 1 / 4) (φ t + 1 / 4)) ×ˢ ball 0 2
    obtain ⟨hs', hb'⟩ := hd' (φ t) (hφT t hT)
    obtain ⟨V, hV, hqV, hVN, hVi, hVo, -, hVs, -⟩ :=
      RelativeKirby.exists_chart_nhdsSet (O := N) isCompact_singleton
        (by rw [nhdsSet_singleton]; exact hs') (fun x hx => by rw [hx]; exact hb')
        (injOn_singleton _ q₀) (((hF.isOpen i).inter isOpen_Ioo).prod isOpen_ball)
        (singleton_subset_iff.2 (show q₀ ∈ N from
          ⟨⟨hφT t hT, by constructor <;> linarith⟩, by simp [q₀]⟩))
    have hp0 : F i (t, 0) ∈ F' i '' V := ⟨q₀, hqV rfl, (hcore t hT).symm⟩
    have hloc : ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), F i p ∈ F' i '' V ∧ ContDiffAt ℝ ∞ (F i) p ∧
        p.1 ∈ T i ∧ invFunOn (F' i) V (F i p) ∈ W p.1 ∧
          F' i (invFunOn (F' i) V (F i p)) = F i p := by
      filter_upwards [(hd t hT).self_of_nhds.continuousAt.preimage_mem_nhds (hVo.mem_nhds hp0),
        hd t hT, (continuous_fst.tendsto ((t, 0) : ℝ × ℂ)).eventually ((hF.isOpen i).mem_nhds hT),
        ((hφc.comp continuous_fst).tendsto ((t, 0) : ℝ × ℂ)).eventually
          (isOpen_Ioo.mem_nhds (show φ t ∈ Ioo (φ t - 1 / 4) (φ t + 1 / 4) by
            constructor <;> linarith))] with p hp hps hpT hpφ
      refine ⟨hp, hps, hpT, ?_, invFunOn_eq hp⟩
      have hq := hVN (invFunOn_mem hp)
      simp only [Function.comp_apply] at hpφ
      exact ⟨⟨hq.1.1, by constructor <;> linarith [hq.1.2.1, hq.1.2.2, hpφ.1, hpφ.2]⟩, hq.2⟩
    filter_upwards [hloc.eventually_nhds] with p hp
    obtain ⟨hpV, hps, hpT, hpW, hpe⟩ := hp.self_of_nhds
    refine ⟨((hVs.contDiffAt (hVo.mem_nhds hpV)).comp p hps).congr_of_eventuallyEq ?_,
      fun _ => ⟨_, hpW, hpe⟩⟩
    filter_upwards [hp] with q hq
    exact hval q _ hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2
  -- a uniform radius
  obtain ⟨U, hU, hKU, hgood⟩ := eventually_nhdsSet_iff_exists.1
    (show ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℂ)}), ContDiffAt ℝ ∞ ψ p ∧ Good p from
      eventually_nhdsSet_iff_forall.2 fun ⟨t, w⟩ ⟨_, hw⟩ => by
        obtain rfl : w = 0 := hw
        exact hnear t)
  obtain ⟨u, v, -, hv, hIu, h0, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hU hKU
  obtain ⟨ε₀, hε₀, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  set ε := min ε₀ (1 / 2)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ < ε → ContDiffAt ℝ ∞ ψ (s, w) ∧ Good (s, w) :=
    fun s hs w hw => hgood _ (huv ⟨hIu hs, hεv (mem_ball_zero_iff.2 (hw.trans_le (min_le_left _ _)))⟩)
  have hGood : ∀ p : ℝ × ℂ, ‖p.2‖ < ε → Good p := by
    intro p hp
    have hper : Periodic (fun t => Good (t, p.2)) 1 := by
      intro t
      have hp2 : p.2 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.2 (by linarith)
      refine propext ⟨fun h hT => ?_, fun h hT => ?_⟩
      · obtain ⟨q, hq, e⟩ := h ((hT1 t).2 hT)
        have hq' : q - (1, 0) ∈ W t := by rw [← hWsh, sub_add_cancel]; exact hq
        refine ⟨_, hq', ?_⟩
        rw [← hF'.periodic i _ ⟨hq'.1.1, hq'.2⟩, ← hF.periodic i (t, p.2) ⟨hT, hp2⟩]
        refine Eq.trans ?_ e
        congr 1
        ext <;> simp
      · obtain ⟨q, hq, e⟩ := h ((hT1 t).1 hT)
        refine ⟨q + (1, 0), (hWsh t q).2 hq, ?_⟩
        have e1 := hF.periodic i (t, p.2) ⟨(hT1 t).1 hT, hp2⟩
        have e2 := hF'.periodic i q ⟨hq.1.1, hq.2⟩
        rw [show q + (1, 0) = ((q.1 + 1, q.2) : ℝ × ℂ) by ext <;> simp, e2, e, e1]
    obtain ⟨s, hs, e⟩ := hper.exists_mem_Ico₀ one_pos p.1
    exact cast e.symm (hI s (Ico_subset_Icc_self hs) p.2 hp).2
  have hinv : ∀ p : ℝ × ℂ, p.1 ∈ T i → ‖p.2‖ < ε → ψ p ∈ W p.1 ∧ F' i (ψ p) = F i p := by
    intro p hT hp
    obtain ⟨q, hq, e⟩ := hGood p hp hT
    rw [hval p q hT hq e]
    exact ⟨hq, e⟩
  have hsh : ∀ p : ℝ × ℂ, ‖p.2‖ < ε → ψ (p + (1, 0)) = ψ p + (1, 0) := by
    intro p hp
    have e1 : (p + ((1 : ℝ), (0 : ℂ))).1 = p.1 + 1 := rfl
    by_cases hT : p.1 ∈ T i
    · obtain ⟨hq, e⟩ := hinv p hT hp
      refine hval _ _ ((hT1 p.1).2 hT) ((hWsh _ _).2 hq) ?_
      have h2 := hF'.periodic i _ ⟨hq.1.1, hq.2⟩
      have h3 := hF.periodic i p ⟨hT, mem_ball_zero_iff.2 (by linarith)⟩
      rw [show ψ p + (1, 0) = (((ψ p).1 + 1, (ψ p).2) : ℝ × ℂ) by ext <;> simp, h2, e,
        show p + (1, 0) = ((p.1 + 1, p.2) : ℝ × ℂ) by ext <;> simp, h3]
    · simp only [ψ, e1, if_neg hT, if_neg (fun h => hT ((hT1 p.1).1 h))]
  have hshn : ∀ (n : ℤ) (p : ℝ × ℂ), ‖p.2‖ < ε → ψ (p + ((n : ℝ), 0)) = ψ p + ((n : ℝ), 0) := by
    intro n p hp
    have hper : Periodic (fun s : ℝ => ψ (p + (s, 0)) - (s, 0)) 1 := fun s => by
      simp only
      rw [show p + (s + 1, (0 : ℂ)) = p + (s, 0) + (1, 0) by simp [add_assoc],
        hsh _ (by simpa using hp), show ((s + 1 : ℝ), (0 : ℂ)) = (s, 0) + (1, 0) by simp,
        add_sub_add_right_eq_sub]
    have h := hper.int_mul_eq n
    simp only [mul_one, Prod.mk_zero_zero, add_zero, sub_zero] at h
    exact sub_eq_iff_eq_add.1 h
  have hsmooth : ∀ p : ℝ × ℂ, ‖p.2‖ < ε → ContDiffAt ℝ ∞ ψ p := by
    intro p hp
    set n : ℤ := -⌊p.1⌋
    have hmem : (p + ((n : ℝ), 0)).1 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> simp [n] <;> linarith [Int.floor_le p.1, Int.lt_floor_add_one p.1]
    have h1 : ContDiffAt ℝ ∞ ψ (p + ((n : ℝ), 0)) :=
      (hI _ hmem (p + ((n : ℝ), 0)).2 (by simpa using hp)).1
    refine (((h1.comp p (contDiffAt_id.add contDiffAt_const)).sub
      (contDiffAt_const (c := ((n : ℝ), (0 : ℂ))))).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
    exact eq_sub_of_add_eq (hshn n q hq).symm
  refine ⟨ψ, ε, hε, by linarith, fun p hp => ⟨hsmooth p hp, hsh p hp⟩, hax,
    fun t ht w hw => (hfix t ht w hw).1, fun p hT hp => ?_, fun t hT => ?_⟩
  · obtain ⟨hq, e⟩ := hinv p hT hp
    exact ⟨⟨hq.1.1, hq.2⟩, e⟩
  · have he : F' i ∘ ψ =ᶠ[𝓝 ((t, 0) : ℝ × ℂ)] F i := by
      filter_upwards [((hF.isOpen i).prod isOpen_ball).mem_nhds
        (show ((t, 0) : ℝ × ℂ) ∈ T i ×ˢ ball (0 : ℂ) ε from ⟨hT, by simpa⟩)] with p hp
      exact (hinv p hp.1 (mem_ball_zero_iff.1 hp.2)).2
    obtain ⟨hs', hb'⟩ := hd' (φ t) (hφT t hT)
    have hψd : DifferentiableAt ℝ ψ (t, 0) := (hsmooth _ (by simpa)).differentiableAt (by simp)
    have hFd : DifferentiableAt ℝ (F' i) (ψ (t, 0)) := by
      rw [hax]; exact hs'.self_of_nhds.differentiableAt (by simp)
    rw [← he.fderiv_eq, fderiv_comp (t, 0) hFd hψd, hax]
    obtain ⟨L, hL⟩ : ∃ L : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
        (L : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (F' i) (φ t, 0) :=
      ⟨(LinearEquiv.ofBijective (fderiv ℝ (F' i) (φ t, 0)).toLinearMap hb').toContinuousLinearEquiv,
        ContinuousLinearMap.ext fun x => rfl⟩
    rw [← hL, ContinuousLinearMap.inverse_equiv, ← ContinuousLinearMap.comp_assoc,
      ContinuousLinearEquiv.coe_symm_comp_coe, ContinuousLinearMap.id_comp]

/-- **Tubes with the same cores and homotopic framings.** -/
theorem IsPeriodicTubes.exists_homeomorph_compare (hF : IsPeriodicTubes F T 2)
    (hF' : IsPeriodicTubes F' T 2) {A : ι → Set ℝ} (hA : ∀ i, IsOpen (A i))
    (hA1 : ∀ i t, t + 1 ∈ A i ↔ t ∈ A i) (hTA : ∀ i, (T i)ᶜ ⊆ A i) {κ : ι → ℝ → ℝ}
    (hκ : ∀ i, Continuous (κ i)) (hκ01 : ∀ i t, κ i t ∈ Icc (0 : ℝ) 1)
    (hκper : ∀ i, Periodic (κ i) 1) (hκT : ∀ i, (T i)ᶜ ⊆ interior (κ i ⁻¹' {1}))
    (hκA : ∀ i t, t ∉ A i → κ i t = 0)
    (heq : ∀ i, ∀ t ∈ A i ∩ T i, ∀ w : ℂ, ‖w‖ < 3 / 2 → F i (t, w) = F' i (t, w))
    (hd : ∀ i, ∀ t ∈ T i, ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ (F i) p)
    (hd' : ∀ i, ∀ t ∈ T i, (∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ (F' i) p) ∧
      Bijective (fderiv ℝ (F' i) (t, 0)))
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, TangleB.IsIncrDiffeo (φ i)) (hφ1 : ∀ i t, φ i (t + 1) = φ i t + 1)
    (hφA : ∀ i, ∀ t ∈ A i, φ i t = t) (hφT : ∀ i, ∀ t ∈ T i, φ i t ∈ T i)
    (hcore : ∀ i, ∀ t ∈ T i, F i (t, 0) = F' i (φ i t, 0))
    (hdet : ∀ i, ∀ t ∈ T i,
      0 < (conj ((fderiv ℝ (F' i) (φ i t, 0)).inverse (fderiv ℝ (F i) (t, 0) (0, 1))).2 *
        ((fderiv ℝ (F' i) (φ i t, 0)).inverse (fderiv ℝ (F i) (t, 0) (0, Complex.I))).2).im)
    {Z : ι → ℝ → ℝ → ℂ} (hZ : ∀ i, ContinuousOn (uncurry (Z i)) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hZ0 : ∀ i u t, u ∈ Icc (0 : ℝ) 1 → Z i u t ≠ 0) (hZper : ∀ i u, Periodic (Z i u) 1)
    (hZstart : ∀ i t, ∃ c : ℝ, 0 < c ∧ Z i 0 t = c)
    (hZend : ∀ i, ∀ t ∈ T i, ∃ c : ℝ, 0 < c ∧ Z i 1 t =
      c • ((fderiv ℝ (F' i) (φ i t, 0)).inverse (fderiv ℝ (F i) (t, 0) (0, 1))).2)
    (hZA : ∀ i, ∀ t ∈ A i, ∀ u ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ Z i u t = c) :
    ∃ Θ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      (∀ y, (∀ i, ∀ p ∈ T i ×ˢ ball (0 : ℂ) 2, F i p ≠ y ∧ F' i p ≠ y) → Θ y = y) ∧
      ∀ i, ∀ p ∈ T i ×ˢ closedBall (0 : ℂ) 1, Θ (F i p) = F' i p := by
  classical
  choose ψ ε hε hε1 hψ hax hψA hψF hψd using fun i => exists_change hF hF' i (hA i) (hTA i)
    (heq i) (hd i) (hd' i) (hφ i).contDiff.continuous (hφ1 i) (hφA i) (hφT i) (hcore i)
  -- the germs blended with the identity
  have hblend : ∀ i, ∃ (Λ : ℝ × ℂ ≃ₜ ℝ × ℂ) (δ : ℝ), 0 < δ ∧ δ < ε i ∧
      (∀ p, Λ (p + (1, 0)) = Λ p + (1, 0)) ∧ (∀ p, ε i ≤ ‖p.2‖ → Λ p = p) ∧
      (∀ p, p.1 ∈ A i → Λ p = p) ∧ ∀ p, ‖p.2‖ ≤ δ → Λ p = ψ i p := by
    intro i
    have hAd : ∀ t ∈ A i, fderiv ℝ (ψ i) (t, 0) = ContinuousLinearMap.id ℝ (ℝ × ℂ) := by
      intro t ht
      rw [Filter.EventuallyEq.fderiv_eq (f := id) ?_, fderiv_id]
      filter_upwards [((hA i).prod isOpen_ball).mem_nhds
        (show ((t, 0) : ℝ × ℂ) ∈ A i ×ˢ ball (0 : ℂ) (3 / 2) from ⟨ht, by simp⟩)] with p hp
      exact hψA i p.1 hp.1 p.2 (mem_ball_zero_iff.1 hp.2)
    refine exists_homeomorph_of_axis_germ (T := A i) (Z := Z i) (hε i)
      (fun p hp => (hψ i p hp).1) (fun p hp => (hψ i p hp).2) (hφ i) (hφ1 i) (hax i)
      (fun t => ?_) (hZ i) (hZ0 i) (hZper i) (hZstart i) (fun t => ?_)
      (fun t ht w hw => hψA i t ht w (by linarith [hε1 i])) (hZA i)
    · by_cases hT : t ∈ T i
      · rw [hψd i t hT]
        exact hdet i t hT
      · simp [hAd t (hTA i hT)]
    · by_cases hT : t ∈ T i
      · rw [hψd i t hT]
        exact hZend i t hT
      · obtain ⟨c, hc, e⟩ := hZA i t (hTA i hT) 1 (right_mem_Icc.2 zero_le_one)
        exact ⟨c, hc, by simp [hAd t (hTA i hT), e]⟩
  choose Λ δ hδ hδε hΛ1 hΛout hΛA hΛψ using hblend
  obtain ⟨e, he, hel⟩ : ∃ e > 0, ∀ i, e ≤ min (δ i) 1 := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => min (δ i) 1
      exact ⟨min (δ i₀) 1, lt_min (hδ i₀) one_pos, hi₀⟩
  -- the squeezes
  have hrad : ∀ i t, e + (1 - e) * κ i t ∈ Ioc (0 : ℝ) 1 := fun i t => by
    have h1 : e ≤ 1 := (hel i).trans (min_le_right _ _)
    obtain ⟨a, b⟩ := hκ01 i t
    constructor <;> nlinarith
  choose Q hQ1 hQfix hQin using fun i => exists_squeeze
    (κ := fun t => e + (1 - e) * κ i t) (continuous_const.add (continuous_const.mul (hκ i)))
    (hrad i) (fun t => by simp [hκper i t])
  let T' : ι → Set ℝ := fun i => (interior (κ i ⁻¹' {1}))ᶜ
  have hT'1 : ∀ i t, t + 1 ∈ T' i ↔ t ∈ T' i := fun i t => by
    refine not_congr ?_
    have e1 : κ i ⁻¹' {1} = (Homeomorph.addRight (1 : ℝ)) ⁻¹' (κ i ⁻¹' {1}) := by
      ext s; simp [hκper i s]
    conv_rhs => rw [e1, ← Homeomorph.preimage_interior]
    rfl
  have hTT : ∀ i, T' i ⊆ T i := fun i t ht => not_not.1 fun h => ht (hκT i h)
  have hQsupp : ∀ i, ∀ p ∉ T' i ×ˢ closedBall (0 : ℂ) (3 / 2), Q i p = p := fun i p hp => by
    refine hQfix i p ?_
    by_cases h : p.1 ∈ T' i
    · exact Or.inr (not_le.1 fun hle => hp ⟨h, mem_closedBall_zero_iff.2 hle⟩).le
    · refine Or.inl ?_
      have h' : p.1 ∈ interior (κ i ⁻¹' {1}) := not_not.1 h
      have : κ i p.1 = 1 := (interior_subset h' : p.1 ∈ κ i ⁻¹' {1})
      simp [this]
  have hΛsupp : ∀ i, ∀ p ∉ (A i)ᶜ ×ˢ closedBall (0 : ℂ) 1, Λ i p = p := fun i p hp => by
    by_cases h : p.1 ∈ A i
    · exact hΛA i p h
    · exact hΛout i p ((hε1 i).le.trans
        (not_le.1 fun hle => hp ⟨h, mem_closedBall_zero_iff.2 hle⟩).le)
  obtain ⟨H, hH, hHfix⟩ := hF.exists_homeomorph_carried (fun i => isOpen_interior.isClosed_compl)
    hTT hT'1 (by norm_num) Q hQ1 hQsupp
  obtain ⟨H', hH', hH'fix⟩ := hF'.exists_homeomorph_carried (fun i => isOpen_interior.isClosed_compl)
    hTT hT'1 (by norm_num) Q hQ1 hQsupp
  obtain ⟨P, hP, hPfix⟩ := hF'.exists_homeomorph_carried (fun i => (hA i).isClosed_compl)
    (fun i t ht => not_not.1 fun h => ht (hTA i h)) (fun i t => not_congr (hA1 i t)) one_lt_two Λ
    hΛ1 hΛsupp
  refine ⟨H.trans (P.symm.trans H'.symm), fun y hy => ?_, fun i p hp => ?_⟩
  · have hsub : ∀ i, ∀ p ∈ T' i ×ˢ closedBall (0 : ℂ) (3 / 2), F i p ≠ y ∧ F' i p ≠ y :=
      fun i p hp => hy i p ⟨hTT i hp.1, closedBall_subset_ball (by norm_num) hp.2⟩
    have e1 : H' y = y := hH'fix y fun i p hp => (hsub i p hp).2
    have e2 : P y = y := hPfix y fun i p hp =>
      (hy i p ⟨not_not.1 fun h => hp.1 (hTA i h), closedBall_subset_ball one_lt_two hp.2⟩).2
    show H'.symm (P.symm (H y)) = y
    rw [hHfix y fun i p hp => (hsub i p hp).1, P.symm_apply_eq.2 e2.symm, H'.symm_apply_eq, e1]
  · obtain ⟨t, w⟩ := p
    have hw : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hp.2
    have hp2 : ((t, w) : ℝ × ℂ) ∈ T i ×ˢ ball (0 : ℂ) 2 :=
      ⟨hp.1, mem_ball_zero_iff.2 (by linarith)⟩
    set r := e + (1 - e) * κ i t
    have hr : r ∈ Ioc (0 : ℝ) 1 := hrad i t
    have hrw : ‖r • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans hw
    have hq : ((t, r • w) : ℝ × ℂ) ∈ T i ×ˢ ball (0 : ℂ) 2 :=
      ⟨hp.1, mem_ball_zero_iff.2 (by linarith)⟩
    show H'.symm (P.symm (H (F i (t, w)))) = F' i (t, w)
    rw [H'.symm_apply_eq, P.symm_apply_eq, hH i _ hp2, hH' i _ hp2, hQin i (t, w) hw,
      hP i _ hq]
    by_cases hAt : t ∈ A i
    · rw [hΛA i (t, r • w) hAt]
      exact heq i t ⟨hAt, hp.1⟩ _ (by linarith)
    · have hre : r = e := by simp [r, hκA i t hAt]
      have hsmall : ‖r • w‖ ≤ δ i := by
        rw [hre, norm_smul, Real.norm_of_nonneg he.le]
        exact (mul_le_of_le_one_right he.le hw).trans ((hel i).trans (min_le_left _ _))
      rw [hΛψ i (t, r • w) hsmall]
      exact (hψF i (t, r • w) hp.1 (hsmall.trans_lt (hδε i))).2.symm

end FiniteTypeFoundations

end
