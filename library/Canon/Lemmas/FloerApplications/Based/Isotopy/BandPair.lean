/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerAnalysis.ISO.BandPair

/-!
# Band pairs, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.ISO.BandPair`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Filter Topology Metric Function HeegaardFloer Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Based.Isotopy

open FloerAnalysis FloerAnalysis.Isotopy

variable {D : BasedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- The lower circles of `D` are the cores of the positive bands `G` off the basepoints, the
upper ones the graphs of `sin / 4` in them. -/
structure IsBandPair (D : BasedDiagram) (G : Fin D.d → ℝ × ℝ → D.Surface) : Prop where
  /-- The bands avoid the basepoints. -/
  bands : IsBandFamily (range D.w) G
  /-- They are positively oriented. -/
  positive : ∀ i, IsPositiveAt (G i) 0
  /-- The lower circles are the cores. -/
  lower : ∀ i, range (D.lower i) = range fun u => G i (u, 0)
  /-- The upper circles are the graphs. -/
  upper : ∀ i, range (D.upper i) = range fun u => G i (u, lensHeight u)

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
      (∀ c, (T.crossing c : D.Surface) = G c.1 (Isotopy.cornerAngle c.2, 0)) ∧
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
    refine ⟨Isotopy.cornerAngle c.2, ?_⟩
    obtain ⟨i, s⟩ := c
    cases s <;> simp [Isotopy.cornerAngle, lensHeight]

end IsBandPair

end FarFloer.Based.Isotopy

end
