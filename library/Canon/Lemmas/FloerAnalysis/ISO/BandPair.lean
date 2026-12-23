/-
A diagram whose families meet twice in every band: the table of its regions.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HS.OutsideBands
import Canon.Lemmas.FloerAnalysis.HS.RegionTable
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Lemmas.FloerAnalysis.ISO.BandTops
import Canon.Lemmas.FloerAnalysis.ISO.LensFamily

/-!
# Band pairs

In a band pair the lower circles are the cores of disjoint, positively oriented bands off the
basepoints and the upper circles are the graphs of `sin / 4` in them.  The graphs of two different
waves in common bands form such a pair in other coordinates, with the corners at angle zero at
their top crossings.  The regions without a basepoint are the two lenses of every band: every
other point
is joined off the circles to an edge of a band of half width and from there, pushing the bands
outwards, to a basepoint.

## Main results

* `FloerAnalysis.Isotopy.IsBandPair`: the band pairs.
* `FloerAnalysis.Isotopy.IsBandFamily.exists_waveBands`: two waves in other bands, with what lies
  between them within half width.
* `FloerAnalysis.Isotopy.exists_isBandPair_wave`: two waves form a band pair.
* `FloerAnalysis.Isotopy.IsBandPair.exists_table`: the table of regions.
-/

open Set Filter Topology Metric Function HeegaardFloer Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

variable {D : PointedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- The lower circles of `D` are the cores of the positive bands `G` off the basepoints, the
upper ones the graphs of `sin / 4` in them. -/
structure IsBandPair (D : PointedDiagram) (G : Fin D.d → ℝ × ℝ → D.Surface) : Prop where
  /-- The bands avoid the basepoints. -/
  bands : IsBandFamily (range D.w) G
  /-- They are positively oriented. -/
  positive : ∀ i, IsPositiveAt (G i) 0
  /-- The lower circles are the cores. -/
  lower : ∀ i, range (D.lower i) = range fun u => G i (u, 0)
  /-- The upper circles are the graphs. -/
  upper : ∀ i, range (D.upper i) = range fun u => G i (u, lensHeight u)

/-- A change of coordinates with positive determinant at the origin keeps the orientation. -/
theorem IsBand.isPositiveAt_comp {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {G : ℝ × ℝ → S} (hG : IsBand G) {A : ℝ × ℝ → ℝ × ℝ}
    (hA : DifferentiableAt ℝ A (0, 0)) (hb : |(A (0, 0)).2| < 1)
    (hdet : 0 < (fderiv ℝ A (0, 0) (1, 0)).1 * (fderiv ℝ A (0, 0) (0, 1)).2 -
      (fderiv ℝ A (0, 0) (1, 0)).2 * (fderiv ℝ A (0, 0) (0, 1)).1) :
    IsPositiveAt (G ∘ A) 0 ↔ IsPositiveAt G 0 := by
  have hd := ((HS.contDiffAt_chart_band hG (mem_chart_source ℂ (G (A (0, 0))))).differentiableAt
    one_ne_zero).hasFDerivAt
  have h := hd.comp ((0, 0) : ℝ × ℝ) hA.hasFDerivAt
  rw [IsPositiveAt, HS.bandArea]
  simp only [comp_apply]
  rw [show (fun r => chartAt ℂ (G (A (0, 0))) (G (A r))) =
      (fun r => chartAt ℂ (G (A (0, 0))) (G r)) ∘ A from rfl, h.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, signedArea_map,
    ← hG.bandArea_pos_iff hb]
  exact mul_pos_iff_of_pos_left hdet

/-- The difference of two waves has two simple zeros in a period, rising at its phase. -/
theorem isTwoCrossing_wave {v v' : ℝ × ℝ} (h : v ≠ v') :
    IsTwoCrossing (fun t => wave v' t - wave v t) (waveArg v v') (waveArg v v' + π) := by
  have he : (fun t => wave v' t - wave v t) =
      fun t => waveNorm v v' * Real.sin (t - waveArg v v') := funext (wave_sub_eq_sin v v')
  have hc0 := waveNorm_pos h
  have hd : ∀ t, deriv (fun t => waveNorm v v' * Real.sin (t - waveArg v v')) t =
      waveNorm v v' * Real.cos (t - waveArg v v') := fun t => by
    simp [(((hasDerivAt_id' t).sub_const (waveArg v v')).sin.const_mul (waveNorm v v')).deriv]
  refine he ▸ ⟨contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_id.sub contDiff_const)), fun t => by simp [add_sub_right_comm, Real.sin_add_two_pi],
    by linarith [Real.pi_pos], by linarith [Real.pi_pos], by simp, by simp, ?_, ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · simp [hd, hc0.ne']
  · simp [hd, hc0.ne']
  · exact mul_pos hc0 (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))
  · refine mul_neg_of_pos_of_neg hc0 ?_
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1])

/-- **Bands of two waves.**  In other bands off the same set the graphs of two different small
waves are the cores and the graphs of `sin / 4`, with the corners at angle zero at their top
crossings and with positive orientation. -/
theorem IsBandFamily.exists_waveBands {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {n : Type*} {K : Set S} {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G)
    {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v') :
    ∃ G', IsBandFamily K G' ∧ (∀ i, IsPositiveAt (G' i) 0) ∧
      (∀ i, (range fun u => G' i (u, 0)) = range (bandCurve G v i)) ∧
      (∀ i, (range fun u => G' i (u, lensHeight u)) = range (bandCurve G v' i)) ∧
      (∀ i, G' i (0, 0) = topPoint G v v' i) ∧
      ∀ i s, ∀ y ∈ uIcc (wave v s) (wave v' s), ∃ p : ℝ × ℝ, |p.2| < 1 / 2 ∧
        G' i p = G i (s, y) := by
  classical
  have hvb : ∀ t, |wave v t| < 1 := fun t => (abs_wave_le v t).trans_lt hv
  obtain ⟨Φ, A, hΦ, -, hsurj, hΦd, -, hΦ0, hΦπ, hA, hfst, hAb, hAp, hAi, -, hAd, hA0, hAr⟩ :=
    exists_sineCoordinates (contDiff_wave v) (contDiff_wave v') (periodic_wave v)
      (periodic_wave v') hvb (fun t => (abs_wave_le v' t).trans_lt hv')
      (isTwoCrossing_wave hne) (c := 1 / 4) (by norm_num)
  set a := waveArg v v'
  -- the determinant of the coordinates at the origin
  have hdet : 0 < (fderiv ℝ A (0, 0) (1, 0)).1 * (fderiv ℝ A (0, 0) (0, 1)).2 -
      (fderiv ℝ A (0, 0) (1, 0)).2 * (fderiv ℝ A (0, 0) (0, 1)).1 := by
    set L := fderiv ℝ A (0, 0)
    have hAdiff : HasFDerivAt A L (0, 0) :=
      (hA.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hΦ' : HasDerivAt Φ (deriv Φ 0) 0 := ((hΦ.differentiable (by simp)) 0).hasDerivAt
    have hcurve : ∀ {k : ℝ → ℝ} {k' : ℝ} {w : ℝ × ℝ}, k 0 = 0 → HasDerivAt k k' 0 →
        (∀ u, A (u, k u) = (Φ u, wave w (Φ u))) →
        L (1, k') = (deriv Φ 0, wave (-w.2, w.1) a * deriv Φ 0) := fun {k k' w} hk0 hk he => by
      have h1 := hAdiff.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).prodMk hk)
        (by simp [hk0])
      have h2 : HasDerivAt (fun u => (Φ u, wave w (Φ u)))
          (deriv Φ 0, wave (-w.2, w.1) a * deriv Φ 0) 0 :=
        hΦ'.prodMk ((hasDerivAt_wave w a).comp_of_eq 0 hΦ' hΦ0.symm)
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun u => (he u).symm)).unique h2
    have e0 := hcurve (k := fun _ => 0) rfl (hasDerivAt_const 0 0) hA0
    have e1 := hcurve (k := fun u => 1 / 4 * Real.sin u) (by simp)
      ((Real.hasDerivAt_sin 0).const_mul (1 / 4)) hAr
    rw [Real.cos_zero, mul_one] at e1
    have e2 : L (0, 1) = (4 : ℝ) • (L (1, 1 / 4) - L (1, 0)) := by
      rw [← map_sub, ← map_smul]
      norm_num
    have hrise : wave (-v'.2, v'.1) a - wave (-v.2, v.1) a = waveNorm v v' := by
      have h1 := (hasDerivAt_wave v' a).sub (hasDerivAt_wave v a)
      have h2 : HasDerivAt (fun t => waveNorm v v' * Real.sin (t - a)) (waveNorm v v') a :=
        (((hasDerivAt_id' a).sub_const a).sin.const_mul _).congr_deriv (by simp)
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t =>
        (wave_sub_eq_sin v v' t).symm)).unique h2
    rw [e2, e0, e1]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, sub_self,
      mul_zero, sub_zero, ← sub_mul, hrise]
    have := hΦd 0
    have := waveNorm_pos hne
    positivity
  have hpos : ∀ i, IsPositiveAt (G i ∘ A) 0 ↔ IsPositiveAt (G i) 0 := fun i =>
    (hG.isBand i).isPositiveAt_comp (hA.differentiable (by simp)).differentiableAt (hAb _) hdet
  have hHb : ∀ i, IsBand (G i ∘ A) := fun i => (hG.isBand i).comp hA hAb hAp hAi hAd
  refine ⟨fun i => if IsPositiveAt (G i) 0 then G i ∘ A else flipBand (G i ∘ A),
    ⟨fun i => ?_, fun i j p q _ _ he => ?_, fun i p _ => ?_⟩, fun i => ?_, fun i => ?_,
      fun i => ?_, fun i => ?_, fun i s y hy => ?_⟩
  · split_ifs
    exacts [hHb i, (hHb i).flipBand]
  · split_ifs at he <;> exact hG.eq_of_apply_eq i j _ _ (hAb _) (hAb _) he
  · split_ifs <;> exact hG.notMem i _ (hAb _)
  · dsimp only
    split_ifs with h
    exacts [(hpos i).2 h, (hHb i).isPositive_flipBand.2 fun h' => h ((hpos i).1 h')]
  · have e : (range fun u => (G i ∘ A) (u, 0)) = range (bandCurve G v i) := by
      simp only [comp_apply, hA0]
      rw [hG.range_bandCurve]
      exact hsurj.range_comp fun t => G i (t, wave v t)
    rw [← e]
    dsimp only
    split_ifs
    exacts [rfl, range_flipBand (k := fun _ => 0) fun _ => neg_zero]
  · have e : (range fun u => (G i ∘ A) (u, lensHeight u)) = range (bandCurve G v' i) := by
      simp only [comp_apply, show ∀ u, lensHeight u = 1 / 4 * Real.sin u from fun u => by
        rw [lensHeight]; ring, hAr]
      rw [hG.range_bandCurve]
      exact hsurj.range_comp fun t => G i (t, wave v' t)
    rw [← e]
    dsimp only
    split_ifs
    exacts [rfl, range_flipBand fun u => (lensHeight_add_pi u).symm]
  · simp only [topPoint, topAngle]
    split_ifs
    · simp [hA0, hΦ0, a]
    · simp [flipBand, hA0, hΦπ, a]
  · obtain ⟨u, rfl⟩ := hsurj s
    obtain ⟨τ, hτ, hτy⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1 / 4 * Real.sin u)
      (continuous_snd.comp (hA.continuous.comp
        (continuous_const.prodMk continuous_id (f := fun _ => u)))).continuousOn
      (show y ∈ uIcc (A (u, 0)).2 (A (u, 1 / 4 * Real.sin u)).2 by rwa [hA0, hAr])
    have hτ2 : |τ| < 1 / 2 := by
      have := abs_sub_left_of_mem_uIcc hτ
      rw [sub_zero, sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this
      linarith [Real.abs_sin_le_one u]
    have he : (G i ∘ A) (u, τ) = G i (Φ u, y) := congrArg (G i) (Prod.ext (hfst u τ) hτy)
    dsimp only
    split_ifs
    exacts [⟨(u, τ), hτ2, he⟩, ⟨(u - π, -τ), by simpa using hτ2, by
      simpa [flipBand] using he⟩]

/-- **Two waves form a band pair.**  When the circles of the two families are the graphs of two
different small waves in common bands off the basepoints, they are a band pair in other bands,
whose corners at angle zero are the top crossings of the waves. -/
theorem exists_isBandPair_wave (hG : IsBandFamily (range D.w) G) {v v' : ℝ × ℝ}
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')
    (hl : ∀ i, range (D.lower i) = range (bandCurve G v i))
    (hu : ∀ i, range (D.upper i) = range (bandCurve G v' i)) :
    ∃ G', IsBandPair D G' ∧ ∀ i, G' i (0, 0) = topPoint G v v' i := by
  obtain ⟨G', hG', hpos, h0, h1, htop, -⟩ := hG.exists_waveBands hv hv' hne
  exact ⟨G', ⟨hG', hpos, fun i => (hl i).trans (h0 i).symm, fun i => (hu i).trans (h1 i).symm⟩,
    htop⟩

namespace IsBandPair

variable (h : IsBandPair D G)
include h

/-- A point of a band of half width is on the lower circles exactly on the core. -/
theorem mem_lower_iff (i : Fin D.d) {p : ℝ × ℝ} (hp : |p.2| ≤ 1 / 2) :
    G i p ∈ curveUnion (range ∘ D.lower) ↔ p.2 = 0 := by
  simp only [curveUnion, mem_iUnion, comp_apply, h.lower, mem_range]
  refine ⟨?_, fun hp0 => ⟨i, p.1, by rw [← hp0]⟩⟩
  rintro ⟨j, u, hu⟩
  obtain rfl := h.bands.eq_of_apply_eq j i (u, 0) p (by simp) (hp.trans_lt (by norm_num)) hu
  exact ((h.bands.isBand j).injective (u, 0) p (by simp) (hp.trans_lt (by norm_num)) hu).1.symm

/-- A point of a band of half width is on the upper circles exactly on the graph. -/
theorem mem_upper_iff (i : Fin D.d) {p : ℝ × ℝ} (hp : |p.2| ≤ 1 / 2) :
    G i p ∈ curveUnion (range ∘ D.upper) ↔ p.2 = lensHeight p.1 := by
  simp only [curveUnion, mem_iUnion, comp_apply, h.upper, mem_range]
  refine ⟨?_, fun hp0 => ⟨i, p.1, by rw [← hp0]⟩⟩
  rintro ⟨j, u, hu⟩
  have hlu : |lensHeight u| < 1 := (abs_lensHeight_lt u).trans (by norm_num)
  obtain rfl := h.bands.eq_of_apply_eq j i (u, lensHeight u) p hlu (hp.trans_lt (by norm_num)) hu
  obtain ⟨h2, k, hk⟩ := (h.bands.isBand j).injective (u, lensHeight u) p hlu
    (hp.trans_lt (by norm_num)) hu
  simp only at h2 hk
  rw [← h2, show u = p.1 + k * (2 * π) by linarith, lensHeight, lensHeight,
    Real.sin_add_int_mul_two_pi]

/-- The bands are lens bands of the two families of circles. -/
theorem isLensFamily :
    IsLensFamily (curveUnion (range ∘ D.lower)) (curveUnion (range ∘ D.upper)) G :=
  ⟨h.bands.isBand, h.bands.eq_of_apply_eq, h.positive, fun i _ hp => h.mem_lower_iff i hp,
    fun i _ hp => h.mem_upper_iff i hp⟩

/-- Off the bands of half width every point is joined to a basepoint off all the circles. -/
theorem exists_w_mem_component {x : D.Surface}
    (hx : ∀ i, ∀ p : ℝ × ℝ, |p.2| < 1 / 2 → G i p ≠ x) :
    x ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ∧
      ∃ m, D.w m ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) x := by
  set F : (Fin D.d × Icc (0 : ℝ) (2 * π)) × ℝ → D.Surface := fun q => G q.1.1 (q.1.2, q.2)
  have hband := fun i => h.bands.isBand i
  have hFc : Continuous F := by
    have h2 : Continuous fun q : Fin D.d × (Icc (0 : ℝ) (2 * π) × ℝ) => G q.1 (q.2.1, q.2.2) :=
      continuous_prod_of_discrete_left.2 fun i => (hband i).contMDiff.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact h2.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hIcc : ∀ (i : Fin D.d) (p : ℝ × ℝ), ∃ θ : Icc (0 : ℝ) (2 * π), F ((i, θ), p.2) = G i p :=
    fun i p => by
      have hper : Periodic (fun θ => G i (θ, p.2)) (2 * π) := fun θ => (hband i).periodic θ p.2
      obtain ⟨θ, hθ, he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos p.1
      exact ⟨⟨θ, Ico_subset_Icc_self hθ⟩, he.symm⟩
  have hO : F '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) =
      ⋃ i, G i '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) := by
    ext y
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨⟨⟨i, θ⟩, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨i, ((θ : ℝ), t), ⟨trivial, ht⟩, rfl⟩
    · rintro ⟨i, p, ⟨-, hp⟩, rfl⟩
      obtain ⟨θ, hθ⟩ := hIcc i p
      exact ⟨((i, θ), p.2), ⟨trivial, hp⟩, hθ⟩
  have hhalf : ∀ {t : ℝ}, t ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → |t| < 1 := fun ht =>
    (abs_le.2 ht).trans_lt (by norm_num)
  obtain ⟨r, hr, hfix, hout, -⟩ := HS.exists_band_push (F := F) hFc.continuousOn
    (fun ⟨i, θ⟩ ⟨j, θ'⟩ t ht t' ht' he => by
      obtain rfl := h.bands.eq_of_apply_eq i j ((θ : ℝ), t) ((θ' : ℝ), t') (hhalf ht) (hhalf ht') he
      obtain ⟨h2, k, hk⟩ :=
        (hband i).injective ((θ : ℝ), t) ((θ' : ℝ), t') (hhalf ht) (hhalf ht') he
      refine ⟨h2, fun s _ => ?_⟩
      show G i ((θ : ℝ), s) = G i ((θ' : ℝ), s)
      rw [show (θ : ℝ) = θ' + k * (2 * π) by simp only at hk; linarith, (hband i).periodic_int])
    (by
      rw [hO]
      exact isOpen_iUnion fun i => (hband i).isOpen_image (isOpen_univ.prod isOpen_Ioo)
        fun p hp => hhalf (Ioo_subset_Icc_self hp.2))
  have hoff : ∀ y, y ∉ F '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) →
      y ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    intro y hy
    simp only [offCurves, mem_compl_iff, mem_union, curveUnion, mem_iUnion, comp_apply, h.lower,
      h.upper, mem_range, hO, mem_image, not_or, not_exists, not_and] at hy ⊢
    refine ⟨fun i u he => hy i (u, 0) ⟨trivial, by norm_num⟩ he,
      fun i u he => hy i (u, lensHeight u) ⟨trivial, abs_lt.1 (abs_lensHeight_lt u)⟩ he⟩
  have hxO : x ∉ F '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) := by
    rw [hO]
    simp only [mem_iUnion, mem_image, not_exists, not_and]
    exact fun i p hp => hx i p (abs_lt.2 hp.2)
  have hxl : x ∉ ⋃ i, range (D.lower i) := fun hm => (hoff x hxO) (Or.inl hm)
  obtain ⟨m, hm, -⟩ := D.lower_component x hxl
  have hcore : (F '' (univ ×ˢ {(0 : ℝ)}))ᶜ = (⋃ i, range (D.lower i))ᶜ := by
    rw [compl_inj_iff]
    ext y
    simp only [mem_image, mem_iUnion, h.lower, mem_range]
    constructor
    · rintro ⟨⟨⟨i, θ⟩, t⟩, ⟨-, ht⟩, rfl⟩
      obtain rfl : t = 0 := ht
      exact ⟨i, θ, rfl⟩
    · rintro ⟨i, u, rfl⟩
      obtain ⟨θ, hθ⟩ := hIcc i (u, 0)
      exact ⟨((i, θ), 0), ⟨trivial, rfl⟩, hθ⟩
  rw [hcore] at hr
  refine ⟨hoff x hxO, m, (isPreconnected_connectedComponentIn.image r
    (hr.mono (connectedComponentIn_subset _ x))).subset_connectedComponentIn
    ⟨x, mem_connectedComponentIn hxl, hfix x hxO⟩ (by rintro _ ⟨y, -, rfl⟩; exact hoff _ (hout y))
    ⟨D.w m, hm, hfix _ ?_⟩⟩
  rw [hO]
  simp only [mem_iUnion, mem_image, not_exists, not_and]
  exact fun i p hp he => h.bands.notMem i p (hhalf (Ioo_subset_Icc_self hp.2)) ⟨m, he.symm⟩

/-- **The table of a band pair**: the lenses, their corners and the quarters there. -/
theorem exists_table : ∃ T : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w)
    (Fin D.d × Bool) (Fin D.d × Bool),
    (∀ c, (T.crossing c : D.Surface) ∈ range (D.lower c.1) ∩ range (D.upper c.1)) ∧
      (∀ c, (T.crossing c : D.Surface) = G c.1 (cornerAngle c.2, 0)) ∧
      (∀ c, T.region c = bandLenses (G c.1) c.2) ∧
      ∀ c j, T.quarter c j = (lensQuarter c.2 j).map (Prod.mk c.1) := by
  obtain ⟨T, hreg, hcr, -, hquart, -⟩ := h.isLensFamily.exists_table (W := range D.w)
    h.bands.notMem (fun x _ hb => by
      obtain ⟨-, m, hm⟩ := h.exists_w_mem_component hb
      exact ⟨_, mem_range_self m, hm⟩) (fun u : Empty => u.elim) (fun u => u.elim) (fun x => by
      refine ⟨fun ⟨u, _⟩ => u.elim, fun ⟨hx, hb⟩ => ?_⟩
      simp only [curveUnion, mem_inter_iff, mem_iUnion, comp_apply, h.lower, mem_range] at hx
      obtain ⟨i, v, rfl⟩ := hx.1
      exact absurd rfl (hb i (v, 0) (by norm_num))) (fun u => u.elim)
  refine ⟨
    { T with
      crossing := (Equiv.sumEmpty (Fin D.d × Bool) Empty).symm.trans T.crossing
      chart := fun c => T.chart (.inl c)
      straightening := fun c => T.straightening (.inl c)
      axes := fun c => T.axes (.inl c)
      quarter := fun c => T.quarter (.inl c)
      quarter_some := fun c => T.quarter_some (.inl c)
      quarter_none := fun c => T.quarter_none (.inl c) },
    fun c => ?_, hcr, hreg, hquart⟩
  show (T.crossing (.inl c) : D.Surface) ∈ _
  rw [hcr]
  refine ⟨?_, ?_⟩
  · rw [h.lower]
    exact mem_range_self _
  · rw [h.upper]
    refine ⟨cornerAngle c.2, ?_⟩
    obtain ⟨i, s⟩ := c
    cases s <;> simp [cornerAngle, lensHeight]

end IsBandPair

end FloerAnalysis.Isotopy
