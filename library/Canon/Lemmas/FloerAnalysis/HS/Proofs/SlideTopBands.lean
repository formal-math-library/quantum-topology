/-
The triangular regions at the tops in the bands off the pants.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideTopRegion
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.ISO.BandTriangleModel

/-!
# The triangles at the tops in the bands

In a band off the pants the core, the slid circle and a small translate are three waves, so there
is a small triangle at their tops.  It lies between the core and the slid wave and outside the
strip between the core and the translate, so it misses two opposite fibres on which the three
waves are apart: those just before the slid wave returns to the translate.  The cores meet it
only in its short side.

## Main results

* `FloerAnalysis.HS.SlideBase.exists_bandTopRegion`: the region and the free fibres.
-/

noncomputable section

open Set Function Complex HeegaardFloer HeegaardFloer.ClassMaslov Manifold3
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FloerAnalysis.HS.SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- A point of a band off the pants on one of the graphs of a family, when the circles of the
family on the pants lie in the window. -/
theorem height_eq_of_mem_band {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1)
    {f : Fin D.d → Circle → D.Surface}
    (hf : ∀ m, f m = bandCurve B.band v m ∨ range (f m) ⊆ B.chart '' B.window) {l : Fin D.d}
    (h1 : l ≠ B.kept) (h2 : l ≠ B.slid) {p : ℝ × ℝ} (hp : |p.2| < 1)
    (hmem : B.band l p ∈ circleSet f) : p.2 = wave v p.1 := by
  obtain ⟨m, hm⟩ := mem_iUnion.1 hmem
  rcases hf m with e | e
  swap
  · exact absurd (e hm) (B.band_window l h1 h2 p hp)
  rw [e, B.isBandFamily.range_bandCurve] at hm
  obtain ⟨t, ht⟩ := hm
  have hv' : |wave v t| < 1 := (abs_wave_le v t).trans_lt hv
  obtain rfl := B.isBandFamily.eq_of_apply_eq m l _ _ hv' hp ht
  obtain ⟨h, k, hk⟩ := (B.isBandFamily.isBand m).injective _ _ hv' hp ht
  simp only at h hk
  rw [← h, show t = p.1 + k * (2 * π) by linarith, (periodic_wave v).int_mul k _]

/-- **The triangle in a band off the pants**, with two opposite fibres off it on which the three
graphs are apart. -/
theorem exists_bandTopRegion {η : ℝ} (hη : η ∈ Ioc 0 (1 / 16)) {l : Fin D.d} (h1 : l ≠ B.kept)
    (h2 : l ≠ B.slid) :
    ∃ (X E : Set D.Surface) (Φ : D.Surface → ℂ) (Ψ : ℂ → D.Surface)
      (φ : OpenPartialHomeomorph D.Surface ℂ), B.IsTopRegion η l X E Φ Ψ φ ∧
      circleSet B.coreCurve ∩ X ⊆ E ∧ Ψ (-I) = topPoint B.band 0 (1 / 8, 0) l ∧
      ∃ α : ℝ, Injective (fun c => modelHeight η c α) ∧
        ∀ θ ∈ ({α, α + π} : Set ℝ), ∀ y : ℝ, |y| < 1 → B.band l (θ, y) ∉ X := by
  set r : ℝ := 1 / 8 with hrdef
  have hr : 0 < r := by norm_num [hrdef]
  have hr1 : r < 1 := by norm_num [hrdef]
  set u : ℝ × ℝ := (0, η) with hudef
  have hu1 : |u.1| + |u.2| < 1 := by
    simp [hudef, abs_of_pos hη.1]; linarith [hη.2]
  have hu0 : u.2 ≠ 0 := hη.1.ne'
  set u' := foldWave u u
  have hu' : u'.2 < 0 := foldWave_self_neg hu0
  have hu'1 : |u'.1| + |u'.2| < 1 := by rwa [abs_foldWave]
  obtain ⟨G, σ, c, ε, hG, hpos, hσ, hε, hGe, hwave, htop⟩ :=
    exists_normalBand (B.isBandFamily.isBand l) u
  have habs : ∀ y, |ε * y| = |y| := fun y => by
    rcases mul_self_eq_one_iff.1 hε with e | e <;> simp [e]
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hε
  have h0 : wave (0 : ℝ × ℝ) = fun _ => 0 := funext fun t => by simp [wave]
  have hs : |((r, 0) : ℝ × ℝ).1| + |((r, 0) : ℝ × ℝ).2| < 1 := by simpa [abs_of_pos hr] using hr1
  -- a point of the normal band on a family
  have hheight : ∀ {v : ℝ × ℝ}, |v.1| + |v.2| < 1 → ∀ {f : Fin D.d → Circle → D.Surface},
      (∀ m, f m = bandCurve B.band v m ∨ range (f m) ⊆ B.chart '' B.window) →
      ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∈ circleSet f → p.2 = wave (foldWave u v) p.1 := by
    intro v hv f hf p hp hmem
    rw [hGe] at hmem
    have := B.height_eq_of_mem_band hv hf h1 h2 (by rwa [habs]) hmem
    simp only at this
    exact mul_left_cancel₀ hε0 (this.trans (hwave v p.1).symm)
  have hfam : ∀ m, B.slidFamily m = bandCurve B.band (r, 0) m ∨
      range (B.slidFamily m) ⊆ B.chart '' B.window := fun m => by
    by_cases hm : m = B.kept ∨ m = B.slid
    · right
      rw [B.slidFamily_eq hm, ← range_roundCurve (B.movingLeft_spec 1 m).1]
      exact image_mono (B.range_moving_subset 1 m)
    · left
      rw [slidFamily, movingFamily, if_neg hm, Real.smoothTransition.one, one_mul, hrdef]
  have hslid : B.slidFamily l = bandCurve B.band (r, 0) l := by
    rw [slidFamily, movingFamily, if_neg (not_or.2 ⟨h1, h2⟩), Real.smoothTransition.one, one_mul,
      hrdef]
  have hcurve : ∀ v : ℝ × ℝ, |v.1| + |v.2| < 1 → ∀ t,
      bandCurve B.band v l (Circle.exp (σ * t + c)) = G (t, wave (foldWave u v) t) := by
    intro v hv t
    rw [B.isBandFamily.bandCurve_exp hv, hGe, ← hwave]
  obtain ⟨Φ, Ψ, φ, σa, σb, σc, La, Lb, Lc, hreg, hφ, hsrc, hx, hv, -, hedge⟩ :=
    hG.exists_waveTriangle hpos hr hr1 hu' hu'1 (A := circleSet B.coreCurve)
      (B := circleSet B.slidFamily ∪ circleSet (B.translateCurve η))
      (fun p hp hA => by
        simpa [foldWave_zero, h0] using hheight (v := 0) (by simp) (fun m => Or.inl rfl) p hp hA)
      (fun p hp hB => hB.imp
        (fun hB => by simpa [foldWave_sine] using hheight hs hfam p hp hB)
        (hheight hu1 (fun m => Or.inl rfl) p hp))
      (ca := B.coreCurve l) (cb := B.slidFamily l) (cc := B.translateCurve η l) hσ
      (fun t => by simpa [coreCurve, foldWave_zero, h0] using hcurve 0 (by simp) t)
      (fun t => by rw [hslid]; simpa [foldWave_sine] using hcurve (r, 0) hs t)
      (fun t => hcurve u hu1 t)
  set X : Set D.Surface := G '' waveTriangle r u'
  -- the fibres
  obtain ⟨⟨hm0, hmτ, hτπ⟩, -⟩ := waveTriangle_spec hr hu'
  set τ := waveArg (r, 0) u'
  set t₀ := (τ + π) / 2 with ht₀def
  have ht₀ : τ < t₀ ∧ t₀ < π := ⟨by linarith, by linarith⟩
  set α := σ * t₀ + c with hαdef
  have hsin : 0 < wave (r, 0) t₀ := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := t₀) (by linarith) ht₀.2
    simp [wave]; positivity
  have hlt : wave (r, 0) t₀ < wave u' t₀ :=
    (wave_lt_iff (v := (r, 0)) (v' := u') (by simpa using hu') ⟨by linarith, ht₀.2.le⟩).2.2 ht₀.1
  have hh : ∀ k, modelHeight η k α = ε * ![0, wave (r, 0) t₀, wave u' t₀] k := by
    intro k
    fin_cases k
    · simp [modelHeight]
    · show wave (1 / 8, 0) α = ε * wave (r, 0) t₀
      have h := hwave (1 / 8, 0) t₀
      rw [foldWave_sine] at h
      rw [hrdef, hαdef, h]
    · exact (hwave u t₀).symm
  refine ⟨X, circleSet B.coreCurve ∩ X, Φ, Ψ, φ,
    { subset_band := ?_
      subset_skeleton := ?_
      region :=
        { hreg with side_right := fun p hp hA => hreg.side_right p hp hA.1 }
      isCompact_side := ?_
      side_subset := ?_
      vertex_mem := ⟨?_, hreg.inv_mapsTo (by simp)⟩
      isClosed_rest := by simp
      mem_maximalAtlas := hφ
      subset_source := hsrc
      top := ?_
      edges := ⟨σa, σb, σc, La, Lb, Lc, hedge⟩ }, subset_rfl, ?_, α, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(σ * p.1 + c, ε * p.2), ?_, by rw [hGe, B.band_of_ne h2]⟩
    show |ε * p.2| < 1
    rw [habs]
    exact (mem_waveTriangle_spec hr hr1 hu' hp).2.2.1
  · rintro _ ⟨p, hp, rfl⟩
    rw [hGe, B.band_of_ne h2]
    refine B.shell_mem_skeleton ?_
    rw [habs]
    exact (mem_waveTriangle_spec hr hr1 hu' hp).2.1.trans (by norm_num [hrdef])
  · have hc : IsCompact X :=
      hreg.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hreg.inv_continuousOn
    refine hc.inter_left (isClosed_iUnion_of_finite fun m => ?_)
    exact (isCompact_range
      ((B.isBandFamily.isCircleSystem_waveGraph (v := 0) (by simp)).isSmoothEmbedding_circleDescent
        m).isEmbedding.continuous).isClosed
  · rintro _ ⟨hA, p, hp, rfl⟩
    refine ⟨?_, mem_image_of_mem _ hp⟩
    have h := hheight (v := 0) (by simp) (fun m => Or.inl rfl) p
      (mem_waveTriangle_spec hr hr1 hu' hp).2.2.1 hA
    rw [foldWave_zero, h0] at h
    refine ⟨_, (hcurve 0 (by simp) p.1).trans ?_⟩
    rw [foldWave_zero, h0, ← h]
  · rw [hx]
    refine mem_iUnion.2 ⟨l, Circle.exp (σ * 0 + c), ?_⟩
    rw [coreCurve, hcurve 0 (by simp), foldWave_zero, h0]
  · show Ψ I = topPoint B.band 0 u l
    rw [hv, topPoint, htop 0 u fun e => hu0 (by simpa using (Complex.arg_eq_pi_iff.1 e).2), hGe,
      foldWave_zero, h0, mul_zero]
  · rw [hx, topPoint, htop 0 (1 / 8, 0) (by rw [waveArg_zero_sine (by norm_num)]; exact
      Real.pi_pos.ne), hGe, foldWave_zero, foldWave_sine, waveArg_zero_sine (by norm_num), h0,
      mul_zero]
    simp
  · intro i j hij
    simp only [hh] at hij
    have hij' := mul_left_cancel₀ hε0 hij
    fin_cases i <;> fin_cases j <;> simp at hij' ⊢ <;> linarith
  · rintro θ hθ y hy ⟨p, hp, e⟩
    have hp1 := hp.1
    rw [hGe] at e
    obtain ⟨-, k, hk⟩ := (B.isBandFamily.isBand l).injective _ _
      (by rw [habs]; exact (mem_waveTriangle_spec hr hr1 hu' hp).2.2.1) hy e
    simp only at hk
    -- the angle in the normal band
    obtain ⟨m, hm⟩ : ∃ m : ℤ, p.1 = t₀ + m * π := by
      rcases hθ with rfl | rfl <;> rcases mul_self_eq_one_iff.1 hσ with e | e <;>
        simp only [hαdef, e] at hk
      exacts [⟨2 * k, by push_cast; linarith⟩, ⟨-2 * k, by push_cast; linarith⟩,
        ⟨1 + 2 * k, by push_cast; linarith⟩, ⟨-1 - 2 * k, by push_cast; linarith⟩]
    have h3 : (-1 : ℤ) < m ∧ m < 0 := by
      have h4 : (m : ℝ) < 0 := by
        by_contra hc
        nlinarith [hp1.2, Real.pi_pos]
      have h5 : (-1 : ℝ) < m := by
        by_contra hc
        nlinarith [hp1.1, Real.pi_pos]
      exact ⟨by exact_mod_cast h5, by exact_mod_cast h4⟩
    omega

end FloerAnalysis.HS.SlideBase

end
