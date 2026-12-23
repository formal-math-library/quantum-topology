/-
The small triangle of three waves in one positive band, with the directions along its edges.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandTriangleModel
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandRegion
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.RectangleCharts
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandTriangle.Basic

/-!
# The triangle of three waves

In a positive band let the wave `u` be negative at the angle zero and let `r > 0`.  Between the
core, `r sin` and `u` there is a triangle with its vertices at the phases of the three pairs.  It
lies in one chart, and there the directions of the three edges have continuous arguments with all
three differences at the vertices between zero and a half turn.

## Main results

* `FloerAnalysis.Isotopy.waveTriangle`: the triangle in band coordinates.
* `FloerAnalysis.Isotopy.IsBand.exists_waveTriangle`: the region, the chart and the directions.
-/

open Set Metric Function HeegaardFloer HeegaardFloer.ClassMaslov
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The triangle between the core, `r sin` and the wave `u`, in band coordinates. -/
def waveTriangle (r : ℝ) (u : ℝ × ℝ) : Set (ℝ × ℝ) :=
  betweenGraphs 0 (waveArg (r, 0) u) (fun t => max 0 (wave u t)) (wave (r, 0))

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

variable {r : ℝ} {u : ℝ × ℝ}

/-- The phases are in order and the graphs close up over the ends. -/
theorem waveTriangle_spec (hr : 0 < r) (hu : u.2 < 0) :
    (0 < waveArg 0 u ∧ waveArg 0 u < waveArg (r, 0) u ∧ waveArg (r, 0) u < π) ∧
      max 0 (wave u 0) = wave (r, 0) 0 ∧
      max 0 (wave u (waveArg (r, 0) u)) = wave (r, 0) (waveArg (r, 0) u) ∧
      max 0 (wave u (waveArg 0 u)) = 0 ∧
      ∀ t ∈ Ioo 0 (waveArg (r, 0) u), max 0 (wave u t) < wave (r, 0) t := by
  have h0 : (u - 0).2 < 0 := by simpa using hu
  have hr' : (u - (r, 0)).2 < 0 := by simpa using hu
  obtain ⟨hm0, hmπ⟩ := waveArg_mem_Ioo h0
  obtain ⟨hτ0, hτπ⟩ := waveArg_mem_Ioo hr'
  have hs : ∀ t, wave (r, 0) t = r * Real.sin t := fun t => by simp [wave]
  have hpos : ∀ {t}, t ∈ Ioo 0 π → 0 < r * Real.sin t := fun ht =>
    mul_pos hr (Real.sin_pos_of_mem_Ioo ht)
  have hm : wave u (waveArg 0 u) = 0 := by rw [wave_waveArg]; simp [wave]
  refine ⟨⟨hm0, ((wave_lt_iff hr' ⟨hm0.le, hmπ.le⟩).1).1 ?_, hτπ⟩, ?_, ?_, by simp [hm],
    fun t ht => max_lt ?_ ?_⟩
  · rw [hm, hs]
    exact hpos ⟨hm0, hmπ⟩
  · simp [wave, hu.le]
  · rw [wave_waveArg, hs, max_eq_right (hpos ⟨hτ0, hτπ⟩).le]
  · rw [hs]
    exact hpos ⟨ht.1, ht.2.trans hτπ⟩
  · exact ((wave_lt_iff hr' ⟨ht.1.le, (ht.2.trans hτπ).le⟩).1).2 ht.2

/-- A point of the triangle has height below one and is not strictly between zero and `u`. -/
theorem mem_waveTriangle_spec (hr : 0 < r) (hr1 : r < 1) (hu : u.2 < 0) {p : ℝ × ℝ}
    (hp : p ∈ waveTriangle r u) :
    p.1 ∈ Icc 0 π ∧ |p.2| ≤ r ∧ |p.2| < 1 ∧
      ¬((0 < p.2 ∧ p.2 < wave u p.1) ∨ (wave u p.1 < p.2 ∧ p.2 < 0)) := by
  obtain ⟨⟨h0, hτ⟩, hlo, hhi⟩ := hp
  have h1 : 0 ≤ p.2 := (le_max_left _ _).trans hlo
  have h2 : p.2 ≤ r := hhi.trans (by
    simpa [wave] using mul_le_of_le_one_right hr.le (Real.sin_le_one p.1))
  rw [abs_of_nonneg h1]
  refine ⟨⟨h0, hτ.trans (waveTriangle_spec hr hu).1.2.2.le⟩, h2, h2.trans_lt hr1, ?_⟩
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · exact ((le_max_right _ _).trans hlo).not_gt h
  · exact h1.not_gt h

/-- The double argument does not see a sign. -/
theorem turn_sign_mul {σ : ℝ} (hσ : σ * σ = 1) (z : ℂ) : turn (σ * z) = turn z := by
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simp [turn, neg_div]

variable [RiemannSurface S] [PreconnectedSpace S] {G : ℝ × ℝ → S}

/-- **The triangle of three waves in a positive band.**  With sets `A`, `B` that meet the band
only in the core, respectively the two waves, it is a triangular region with its vertices at the
phases, it lies in a chart, and the curves `ca`, `cb`, `cc` along the graphs have continuous
directions along its edges. -/
theorem IsBand.exists_waveTriangle (hG : IsBand G) (hpos : IsPositiveAt G 0) (hr : 0 < r)
    (hr1 : r < 1) (hu : u.2 < 0) (hu1 : |u.1| + |u.2| < 1) {A B : Set S}
    (hA : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∈ A → p.2 = 0)
    (hB : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∈ B → p.2 = wave (r, 0) p.1 ∨ p.2 = wave u p.1)
    {ca cb cc : Circle → S} {σ b : ℝ} (hσ : σ * σ = 1)
    (ha : ∀ t, ca (Circle.exp (σ * t + b)) = G (t, 0))
    (hb : ∀ t, cb (Circle.exp (σ * t + b)) = G (t, wave (r, 0) t))
    (hc : ∀ t, cc (Circle.exp (σ * t + b)) = G (t, wave u t)) :
    ∃ (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ) (σa σb σc : ℝ → Circle)
      (La Lb Lc : ℝ → ℝ),
      IsTriangleRegion (G '' waveTriangle r u) A B Φ Ψ ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ G '' waveTriangle r u ⊆ φ.source ∧
      Ψ (-Complex.I) = G (0, 0) ∧ Ψ Complex.I = G (waveArg 0 u, 0) ∧
      Ψ (-1) = G (waveArg (r, 0) u, wave (r, 0) (waveArg (r, 0) u)) ∧
      IsEdgeTurns φ Ψ ca cb cc σa σb σc La Lb Lc := by
  obtain ⟨⟨hm0, hmτ, hτπ⟩, hL, hR, hm, hlt⟩ := waveTriangle_spec hr hu
  set m := waveArg 0 u
  set τ := waveArg (r, 0) u
  set lo : ℝ → ℝ := fun t => max 0 (wave u t)
  set hi : ℝ → ℝ := wave (r, 0)
  have hpi := Real.pi_pos
  have hIcc : ∀ {t}, t ∈ Icc 0 τ → t ∈ Icc 0 π := fun ht => ⟨ht.1, ht.2.trans hτπ.le⟩
  have hu0 : (u - 0).2 < 0 := by simpa using hu
  have hsign : ∀ t ∈ Icc 0 τ, (wave u t ≤ 0 ↔ t ≤ m) := fun t ht => by
    have h := (wave_lt_iff hu0 (hIcc ht)).2
    rw [show wave 0 t = 0 by simp [wave]] at h
    exact not_lt.symm.trans (h.not.trans not_lt)
  have hlo0 : ∀ t ∈ Icc 0 τ, t ≤ m → lo t = 0 := fun t ht h => max_eq_left ((hsign t ht).2 h)
  have hlou : ∀ t ∈ Icc 0 τ, m ≤ t → lo t = wave u t := fun t ht h => max_eq_right <| by
    rcases h.lt_or_eq with h | rfl
    · exact le_of_not_ge fun h' => h.not_ge ((hsign t ht).1 h')
    · rw [wave_waveArg]; simp [wave]
  -- the region
  obtain ⟨Φ, Ψ, hreg, hvx, hvv, hvy, hrightArc, hupperArc, hlowerArc⟩ :=
    hG.exists_isTriangleRegion hpos (lo := lo) (hi := hi) (L := 0) (R := τ) hm0 hmτ
      (by linarith) (continuous_const.max (contDiff_wave u).continuous).continuousOn
      (contDiff_wave _).continuous.continuousOn
      (fun t _ => ⟨by
          rw [abs_of_nonneg (le_max_left _ _)]
          exact max_lt one_pos ((le_abs_self _).trans_lt ((abs_wave_le u t).trans_lt hu1)),
        (abs_wave_le _ t).trans_lt (by simpa [abs_of_pos hr] using hr1)⟩)
      hL hR hlt (t₀ := m / 2) ⟨div_pos hm0 zero_lt_two, (half_le_self hm0.le).trans_lt hmτ⟩
      ((differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds (a := 0) (b := m) (div_pos hm0 zero_lt_two) (half_lt_self hm0)]
            with t ht
        exact hlo0 t ⟨ht.1.le, ht.2.le.trans hmτ.le⟩ ht.2.le))
      ((contDiff_wave _).differentiable (by simp) _) (A := A) (B := B)
      (fun p hp hpA => by
        have h2 := hA p (mem_waveTriangle_spec hr hr1 hu hp).2.2.1 hpA
        have h3 : lo p.1 ≤ 0 := h2 ▸ hp.2.1
        exact ⟨h2.trans (le_antisymm h3 (le_max_left _ _)).symm,
          (hsign _ hp.1).1 ((le_max_right _ _).trans h3)⟩)
      (fun p hp hpB => by
        rcases hB p (mem_waveTriangle_spec hr hr1 hu hp).2.2.1 hpB with h | h
        · exact Or.inr h
        have h0 : 0 ≤ wave u p.1 := h ▸ (le_max_left _ _).trans hp.2.1
        refine Or.inl ⟨h.trans (max_eq_right h0).symm, le_of_not_gt fun hlt' => ?_⟩
        have := (wave_lt_iff hu0 (hIcc hp.1)).1.2 hlt'
        rw [show wave 0 p.1 = 0 by simp [wave]] at this
        exact this.not_ge h0)
  change IsTriangleRegion (G '' waveTriangle r u) A B Φ Ψ at hreg
  -- the chart and the directions
  set Kr : Set (ℝ × ℝ) := Icc (-(π / 4)) (5 * π / 4) ×ˢ Icc (-((1 + r) / 2)) ((1 + r) / 2)
  set P : Set (ℝ × ℝ) := Icc 0 π ×ˢ Icc (-r) r
  have hPK : P ⊆ interior Kr := by
    rintro p ⟨⟨h1, h2⟩, h3, h4⟩
    simp only [Kr, interior_prod_eq, interior_Icc, mem_prod, mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hKs : ∀ p ∈ Kr, |p.2| < 1 := fun p hp => abs_lt.2 ⟨by linarith [hp.2.1], by
    linarith [hp.2.2]⟩
  have hTP : waveTriangle r u ⊆ P := fun p hp =>
    have h := mem_waveTriangle_spec hr hr1 hu hp
    ⟨h.1, abs_le.1 h.2.1⟩
  have hinjK : InjOn G Kr := hG.injOn hKs fun p hp q hq => abs_lt.2
    ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩
  obtain ⟨φ, hφ, hsrc⟩ := exists_chart_of_injOn (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _))
    ⟨(0, 0), hPK ⟨⟨le_rfl, hpi.le⟩, neg_nonpos.2 hr.le, hr.le⟩⟩ hG.contMDiff.continuous.continuousOn
        hinjK
  obtain ⟨L, hLc, hLt, hLd⟩ := exists_directions hφ isOpen_interior hPK
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _))
    (hG.contMDiff.of_le (by simp)).contMDiffOn (fun p hp => hsrc (mem_image_of_mem G hp))
    fun p hp => hG.bandArea_pos hpos (hKs p (interior_subset (hPK hp)))
  have hd : ∀ p ∈ P, DifferentiableAt ℝ (fun q => φ (G q)) p := fun p hp =>
    (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)
      (hsrc (mem_image_of_mem G (hPK hp)))).comp p hG.contMDiff.contMDiffAt)
      ).differentiableAt (by simp)
  -- the coordinates along the edges
  set Y := Function.invFunOn G (waveTriangle r u)
  set s : ℝ → ℝ × ℝ := fun t => Y (Ψ (Complex.exp (t * Complex.I)))
  have hinj : InjOn G (waveTriangle r u) := hinjK.mono fun p hp => interior_subset (hPK (hTP hp))
  have hcircle : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hYc : ContinuousOn Y (G '' waveTriangle r u) := by
    refine continuousOn_invFunOn ?_ hG.contMDiff.continuous.continuousOn hinj
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_fst).inter ((isClosed_le
        ((continuous_const.max (contDiff_wave u).continuous).comp continuous_fst)
        continuous_snd).inter (isClosed_le continuous_snd
          ((contDiff_wave _).continuous.comp continuous_fst)))) hTP
  have hsmem : ∀ t, s t ∈ waveTriangle r u ∧ G (s t) = Ψ (Complex.exp (t * Complex.I)) := fun t =>
    Function.invFunOn_pos (hreg.inv_mapsTo (hcircle t))
  have hsc : Continuous s := hYc.comp_continuous
    (hreg.inv_continuousOn.comp_continuous (by fun_prop) hcircle) fun t =>
      hreg.inv_mapsTo (hcircle t)
  have hs : ∀ (t : ℝ) {w : ℝ → ℝ} {I : Set ℝ}, I ⊆ Icc 0 τ →
      (∀ x ∈ I, lo x ≤ w x ∧ w x ≤ hi x) →
      Ψ (Complex.exp (t * Complex.I)) ∈ (fun x => G (x, w x)) '' I →
      (s t).2 = w (s t).1 := by
    rintro t w I hI hw ⟨x, hx, e⟩
    rw [hinj (hsmem t).1 (⟨hI hx, hw x hx⟩ : (x, w x) ∈ waveTriangle r u)
      ((hsmem t).2.trans e.symm)]
  have hexp : ∀ t : ℝ, (Complex.exp (t * Complex.I)).re = Real.cos t ∧
      (Complex.exp (t * Complex.I)).im = Real.sin t := fun t =>
    ⟨Complex.exp_ofReal_mul_I_re t, Complex.exp_ofReal_mul_I_im t⟩
  have hlh : ∀ x ∈ Icc 0 τ, lo x ≤ hi x := fun x hx => by
    rcases hx.1.eq_or_lt with rfl | h
    · exact hL.le
    · rcases hx.2.eq_or_lt with rfl | h'
      · exact hR.le
      · exact (hlt x ⟨h, h'⟩).le
  have hIa : Icc 0 m ⊆ Icc 0 τ := Icc_subset_Icc_right hmτ.le
  have hIc : Icc m τ ⊆ Icc 0 τ := Icc_subset_Icc_left hm0.le
  have hea : ∀ t ∈ Icc (-(π / 2)) (π / 2), (s t).2 = 0 := fun t ht => by
    refine hs t (w := fun _ => 0) hIa (fun x hx => ?_) ?_
    · exact ⟨(hlo0 x (hIa hx) hx.2).le, (hlo0 x (hIa hx) hx.2) ▸ hlh x (hIa hx)⟩
    · obtain ⟨x, hx, e⟩ := hrightArc _ (Complex.norm_exp_ofReal_mul_I t)
        ((hexp t).1.symm ▸ Real.cos_nonneg_of_mem_Icc ht)
      exact ⟨x, hx, by rw [← e]; simp only [hlo0 x (hIa hx) hx.2]⟩
  have hec : ∀ t ∈ Icc (π / 2) π, (s t).2 = wave u (s t).1 := fun t ht => by
    refine hs t (w := wave u) hIc (fun x hx => ?_) ?_
    · rw [← hlou x (hIc hx) hx.1]
      exact ⟨le_rfl, hlh x (hIc hx)⟩
    · obtain ⟨x, hx, e⟩ := hupperArc _ (Complex.norm_exp_ofReal_mul_I t)
        ((hexp t).1.symm ▸ Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
        ((hexp t).2.symm ▸ Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)
      exact ⟨x, hx, by rw [← e]; simp only [hlou x (hIc hx) hx.1]⟩
  have heb : ∀ t ∈ Icc π (3 * π / 2), (s t).2 = hi (s t).1 := fun t ht => by
    refine hs t (w := hi) Subset.rfl (fun x hx => ⟨hlh x hx, le_rfl⟩) (hlowerArc _
      (Complex.norm_exp_ofReal_mul_I t)
      ((hexp t).1.symm ▸ Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1])
        (by linarith [ht.2])) ((hexp t).2.symm ▸ ?_))
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - π) (sub_nonneg.2 ht.1)
      (by linarith [ht.2])
    rw [Real.sin_sub_pi] at this
    exact sub_nonneg.1 (sub_nonneg.1 (this.trans (le_sub_iff_add_le'.2 le_rfl)))
  set σs : ℝ → Circle := fun t => Circle.exp (σ * (s t).1 + b)
  set ψ : ℝ × ℝ → ℝ × ℝ := fun v => (-v.2, v.1)
  have hdir : ∀ {t : ℝ} {c : Circle → S} {v : ℝ × ℝ},
      (∀ x, c (Circle.exp (σ * x + b)) = G (x, wave v x)) → (s t).2 = wave v (s t).1 →
      c (σs t) = Ψ (Complex.exp (t * Complex.I)) ∧ turn (chartVelocity φ c (σs t)) =
        Complex.exp ((2 * L (s t) (wave (ψ v) (s t).1) : ℝ) * Complex.I) := fun {t c v} hcv e => by
    have e' : ((s t).1, wave v (s t).1) = s t := Prod.ext rfl e.symm
    refine ⟨by rw [hcv, e']; exact (hsmem t).2, ?_⟩
    rw [chartVelocity_of_graph hσ hcv (hasDerivAt_wave v _) (e'.symm ▸ hd _ (hTP (hsmem t).1)),
      turn_sign_mul hσ, e']
    exact hLt _ (hTP (hsmem t).1) _
  have ha' : ∀ x, ca (Circle.exp (σ * x + b)) = G (x, wave 0 x) := fun x => by
    rw [ha]; simp [wave]
  have hcont : ∀ v (I : Set ℝ), ContinuousOn (fun t => L (s t) (wave (ψ v) (s t).1)) I :=
    fun v I => (hLc.comp_continuous (hsc.prodMk ((contDiff_wave (ψ v)).continuous.comp
      (continuous_fst.comp hsc))) fun t => ⟨hTP (hsmem t).1, mem_univ _⟩).continuousOn
  have hz0 : ∀ t ∈ Icc (-(π / 2)) (π / 2), (s t).2 = wave 0 (s t).1 := fun t ht => by
    simp [hea t ht, wave]
  have hvert : ∀ {t : ℝ} {w : ℂ} {p : ℝ × ℝ}, Complex.exp (t * Complex.I) = w → Ψ w = G p →
      p ∈ waveTriangle r u → s t = p := fun {t w p} h1 h2 h3 =>
    hinj (hsmem t).1 h3 ((hsmem t).2.trans (by rw [h1, h2]))
  have hexpI : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by
    rw [Complex.ext_iff, (hexp _).1, (hexp _).2]; simp
  have e3 : 3 * π / 2 = π + π / 2 := by ring
  have hexp3 : Complex.exp ((3 * π / 2 : ℝ) * Complex.I) = -Complex.I := by
    rw [Complex.ext_iff, (hexp _).1, (hexp _).2]
    simp [e3, Real.cos_add, Real.sin_add]
  have hexpn : Complex.exp ((-(π / 2) : ℝ) * Complex.I) = -Complex.I := by
    rw [Complex.ext_iff, (hexp _).1, (hexp _).2]; simp
  have hmemL : ((0 : ℝ), (0 : ℝ)) ∈ waveTriangle r u :=
    ⟨⟨le_rfl, (hm0.trans hmτ).le⟩, (hlo0 0 ⟨le_rfl, (hm0.trans hmτ).le⟩ hm0.le).le,
      by simp [wave]⟩
  have hmemR : (τ, hi τ) ∈ waveTriangle r u :=
    ⟨⟨(hm0.trans hmτ).le, le_rfl⟩, hR.le, le_rfl⟩
  have hmemm : (m, (0 : ℝ)) ∈ waveTriangle r u :=
    ⟨⟨hm0.le, hmτ.le⟩, hm.le, hm.symm.trans_le (hlh m ⟨hm0.le, hmτ.le⟩)⟩
  rw [hlo0 0 ⟨le_rfl, (hm0.trans hmτ).le⟩ hm0.le] at hvx
  rw [show lo m = 0 from hm] at hvv
  rw [show lo τ = hi τ from hR] at hvy
  have hr0 : u ≠ (r, 0) := fun e => by rw [e] at hu; exact lt_irrefl _ hu
  refine ⟨Φ, Ψ, φ, σs, σs, σs, fun t => L (s t) (wave (ψ 0) (s t).1),
    fun t => L (s t) (wave (ψ (r, 0)) (s t).1), fun t => L (s t) (wave (ψ u) (s t).1), hreg, hφ,
    ?_, hvx, hvv, hvy, ⟨fun t ht => (hdir ha' (hz0 t ht)).1, fun t ht => (hdir hc (hec t ht)).1,
      fun t ht => (hdir hb (heb t ht)).1, hcont _ _, hcont _ _, hcont _ _,
      fun t ht => (hdir ha' (hz0 t ht)).2, fun t ht => (hdir hc (hec t ht)).2,
      fun t ht => (hdir hb (heb t ht)).2, ?_, ?_, ?_⟩⟩
  · exact (image_mono (hTP.trans hPK)).trans hsrc
  · rw [hvert hexp3 hvx hmemL, hvert hexpn hvx hmemL]
    exact hLd _ (hTP hmemL) _ _ (by simpa [wave, ψ] using hr)
  · rw [hvert (by simp) hvy hmemR]
    refine hLd _ (hTP hmemR) _ _ (sub_pos.1 ?_)
    rw [slope_waveArg]
    exact waveNorm_pos hr0.symm
  · rw [hvert hexpI hvv hmemm]
    refine hLd _ (hTP hmemm) _ _ (sub_pos.1 ?_)
    rw [slope_waveArg]
    exact waveNorm_pos fun e => by simp [← e] at hu

end FloerAnalysis.Isotopy

end
