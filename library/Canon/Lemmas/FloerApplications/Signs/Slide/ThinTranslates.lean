/-
The crossings of the lower circles with the thin slid family.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.NearCircles
import Canon.Lemmas.FloerApplications.Signs.Slide.SmallGraphs
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinZone
import Canon.Lemmas.FloerAnalysis.HS.SlideCore
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings

/-!
# Translates and copies

Circles `a` cross the circles before a slide and avoid a neighbourhood of its arc.  For small
parameters they meet the thin family in translates of their crossings with those circles and,
on the slid circle, in copies of the crossings with the kept one besides, all transverse, in the
same windows and near the old ones.

## Main results

* `FarFloer.Signs.IsThinTranslates`: the two maps of the crossings.
* `FarFloer.Signs.exists_thinTranslates`: they exist for small parameters.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] {d : ℕ} {K : Set S}

/-- Window data depend on the point sets of the upper circles only. -/
theorem IsWindowData.of_circleSet_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {a b b' : Fin d → Circle → S} {Q Kw : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (h : IsWindowData a b Q Kw circ lo hi ch q) (e : circleSet b' = circleSet b) :
    IsWindowData a b' Q Kw circ lo hi ch q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  rw [← e] at *
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- On a round band the circle near the core is the graph of its height. -/
theorem eventually_range_shiftHeight {S : Type*} (ψ : ℂ → S) {k R δ : ℝ} (p q : ℝ) (hR : 0 < R)
    (hδ : 0 < δ) : ∀ᶠ η in 𝓝 (0 : ℝ),
      range (fun θ => roundBand ψ k R δ (θ, shiftHeight R δ p q (η, θ))) =
        ψ '' roundCircle (k + p * η - (R + q * η)) (k + p * η + (R + q * η)) := by
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), |p * η| < R + q * η := by
    refine (continuous_const.mul continuous_id).abs.continuousAt.eventually_lt
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt ?_
    simpa using hR
  filter_upwards [h1, eventually_small_family isOpen_shiftDomain (zero_mem_shiftDomain hR)
    (contDiffOn_shiftHeight hδ) (periodic_shiftHeight (R := R) (δ := δ) (p := p) (q := q))
    (shiftHeight_zero hR) one_pos] with η h2 h3
  rw [← range_roundPoint_shiftHeight hR hδ h2, ← range_comp]
  congr 1
  funext θ
  simp [roundBand, heightClamp_of_abs_le (h3.2.1 θ).le]

variable (B : SlideFrame S d K)

variable {B} in
omit [CompactSpace S] in
/-- The circles before the slide on the pants. -/
theorem range_coreCurve_round :
    range (B.coreCurve B.slid) = B.chart '' roundCircle B.shape.oldLeft B.shape.oldRight ∧
      range (B.coreCurve B.kept) = B.chart '' roundCircle B.shape.keptLeft B.shape.keptRight := by
  constructor <;> rw [B.range_coreCurve]
  · rw [B.shell_slid, range_roundBand_core _ B.shape.old_lt B.δ_pos]
  · rw [B.shell_kept, range_roundBand_core _ B.shape.kept_lt B.δ_pos]

/-- The thin kept circle. -/
theorem thinFamily_kept (ν η : ℝ) : thinFamily B ν η B.kept =
    B.chart ∘ roundCurve (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) := by
  simp [thinFamily, thinFamilyAt, B.kept_ne]

/-- The other thin circles. -/
theorem thinFamily_other (ν η : ℝ) {l : Fin d} (hs : l ≠ B.slid) (hk : l ≠ B.kept) :
    thinFamily B ν η l = bandCurve B.shell (η, 0) l := by
  simp [thinFamily, thinFamilyAt, hs, hk]

/-- **The crossings of a thin slide**: `T` carries the crossings of `a` and the cores to those of
`a` and the thin family, and `T'` those on the kept core to the further ones on the slid circle;
both keep the circle of `a` and the windows and stay in `W`. -/
structure IsThinTranslates (ν η : ℝ) (a : Fin d → Circle → S) (Kw : Set S)
    (circ : S → Fin d) (lo hi : S → ℝ) (W : S → Set S)
    (T T' : S → S) : Prop where
  /-- The thin family is a family of circles. -/
  isCurveFamily : IsCurveFamily (thinFamily B ν η)
  /-- It crosses `a` transversally. -/
  crosses : Crosses a (thinFamily B ν η)
  /-- It misses the compact set of the windows. -/
  disjoint : Disjoint (circleSet (thinFamily B ν η)) Kw
  /-- Translates of crossings with a circle lie on the thin circle of the same index. -/
  bijOn : ∀ i ≠ B.slid, BijOn T (circleSet a ∩ range (B.coreCurve i))
    (circleSet a ∩ range (thinFamily B ν η i))
  /-- The slid circle has translates and copies. -/
  inter_slid : circleSet a ∩ range (thinFamily B ν η B.slid) =
    T '' (circleSet a ∩ range (B.coreCurve B.slid)) ∪
      T' '' (circleSet a ∩ range (B.coreCurve B.kept))
  /-- These are distinct. -/
  disjoint_copy : Disjoint (T '' (circleSet a ∩ range (B.coreCurve B.slid)))
    (T' '' (circleSet a ∩ range (B.coreCurve B.kept)))
  /-- The translation is injective. -/
  injOn : InjOn T (circleSet a ∩ circleSet B.coreCurve)
  /-- So is the copying. -/
  injOn' : InjOn T' (circleSet a ∩ range (B.coreCurve B.kept))
  /-- Translates on the slid circle are left of the band. -/
  left : ∀ p ∈ circleSet a ∩ range (B.coreCurve B.slid),
    ∃ z ∈ B.window, z.re ≤ B.shape.oldRight + ν * η ∧ B.chart z = T p
  /-- Copies are right of it. -/
  right : ∀ p ∈ circleSet a ∩ range (B.coreCurve B.kept),
    ∃ z ∈ B.window, B.shape.keptLeft - η ≤ z.re ∧ B.chart z = T' p
  /-- A translate is near, on the same circle of `a` and in the same windows. -/
  near : ∀ p ∈ circleSet a ∩ circleSet B.coreCurve, T p ∈ W p ∧ ∀ k,
    (p ∈ range (a k) → T p ∈ range (a k)) ∧
    ∀ θ θ', a k (Circle.exp θ) = p → a k (Circle.exp θ') = T p →
      ∀ p' ∈ circleSet a ∩ circleSet B.coreCurve, circ p' = k →
        windowCount (lo p') (hi p') θ' = windowCount (lo p') (hi p') θ
  /-- So is a copy. -/
  near' : ∀ p ∈ circleSet a ∩ range (B.coreCurve B.kept), T' p ∈ W p ∧ ∀ k,
    (p ∈ range (a k) → T' p ∈ range (a k)) ∧
    ∀ θ θ', a k (Circle.exp θ) = p → a k (Circle.exp θ') = T' p →
      ∀ p' ∈ circleSet a ∩ circleSet B.coreCurve, circ p' = k →
        windowCount (lo p') (hi p') θ' = windowCount (lo p') (hi p') θ

variable {B} in
/-- Translates in smaller sets are translates in larger ones. -/
theorem IsThinTranslates.mono {ν η : ℝ} {a : Fin d → Circle → S} {Kw : Set S} {circ : S → Fin d}
    {lo hi : S → ℝ} {W W' : S → Set S} {T T' : S → S}
    (H : IsThinTranslates B ν η a Kw circ lo hi W T T') (h : ∀ p, W p ⊆ W' p) :
    IsThinTranslates B ν η a Kw circ lo hi W' T T' :=
  { H with
    near := fun p hp => ⟨h p (H.near p hp).1, (H.near p hp).2⟩
    near' := fun p hp => ⟨h p (H.near' p hp).1, (H.near' p hp).2⟩ }

/-- The heights of the circles near the cores: the displaced old circle, the kept circle moved by
`p η` and enlarged by `q η`, sines elsewhere. -/
def translateHeight (ν p q : ℝ) (l : Fin d) : ℝ × ℝ → ℝ :=
  if l = B.slid then shiftHeight ((B.shape.oldRight - B.shape.oldLeft) / 2) B.δ ((1 + ν) / 2)
    (-((1 - ν) / 2))
  else if l = B.kept then shiftHeight ((B.shape.keptRight - B.shape.keptLeft) / 2) B.δ p q
  else fun w => wave (w.1, 0) w.2

/-- Their domains. -/
def translateDomain (ν p q : ℝ) (l : Fin d) : Set (ℝ × ℝ) :=
  if l = B.slid then shiftDomain ((B.shape.oldRight - B.shape.oldLeft) / 2) ((1 + ν) / 2)
    (-((1 - ν) / 2))
  else if l = B.kept then shiftDomain ((B.shape.keptRight - B.shape.keptLeft) / 2) p q
  else univ

/-- The heights are smooth periodic families that vanish at zero. -/
theorem translateHeight_spec (ν p q : ℝ) (l : Fin d) :
    IsOpen (translateDomain B ν p q l) ∧ (∀ θ, ((0 : ℝ), θ) ∈ translateDomain B ν p q l) ∧
      ContDiffOn ℝ ∞ (translateHeight B ν p q l) (translateDomain B ν p q l) ∧
      (∀ η, Periodic (fun θ => translateHeight B ν p q l (η, θ)) (2 * π)) ∧
      ∀ θ, translateHeight B ν p q l (0, θ) = 0 := by
  have h1 : 0 < (B.shape.oldRight - B.shape.oldLeft) / 2 := by linarith [B.shape.old_lt]
  have h2 : 0 < (B.shape.keptRight - B.shape.keptLeft) / 2 := by linarith [B.shape.kept_lt]
  unfold translateHeight translateDomain
  split_ifs with hs hk
  · exact ⟨isOpen_shiftDomain, zero_mem_shiftDomain h1, contDiffOn_shiftHeight B.δ_pos,
      periodic_shiftHeight, shiftHeight_zero h1⟩
  · exact ⟨isOpen_shiftDomain, zero_mem_shiftDomain h2, contDiffOn_shiftHeight B.δ_pos,
      periodic_shiftHeight, shiftHeight_zero h2⟩
  · refine ⟨isOpen_univ, fun _ => trivial, ?_, fun η θ => periodic_wave (η, 0) θ,
      fun θ => by simp [wave]⟩
    refine ContDiff.contDiffOn ?_
    unfold wave
    fun_prop

variable {B}

/-- **The crossings of a thin slide exist.** -/
theorem exists_thinTranslates {a : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hae : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k))
    (hcross : Crosses a B.coreCurve) {U : Set ℂ} (hU : IsOpen U)
    (hseg : segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ U)
    (haU : Disjoint (B.chart '' U) (circleSet a)) {Q Kw : Set S}
    {circ : S → Fin d} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ}
    {q : S → ZMod 4 → S}
    (hfar : IsWindowData a B.coreCurve Q Kw circ lo hi ch q) (hKU : Disjoint (B.chart '' U) Kw)
    {W : S → Set S}
    (hW : ∀ p ∈ circleSet a ∩ circleSet B.coreCurve, W p ∈ 𝓝 p) :
    ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
      ∃ T T', IsThinTranslates B ν η a Kw circ lo hi W T T' := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : Nonempty (Fin d) := ⟨B.slid⟩
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  -- the cores in the bands about the circles
  set b := bandCurve B.shell 0
  have hsys := B.isBandFamily_shell.isCircleSystem_waveGraph (v := 0) (by simp)
  have hbe : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i) :=
    hsys.isSmoothEmbedding_circleDescent
  have hbr : ∀ i, range (b i) = range (B.coreCurve i) := fun i =>
    (B.isBandFamily_shell.range_bandCurve_zero i).trans (B.range_coreCurve i).symm
  have hbset : circleSet b = circleSet B.coreCurve := iUnion_congr hbr
  have hcore : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B.coreCurve i) :=
    B.isSmoothEmbedding_coreCurve
  have hab : Crosses a b := fun j i s t hst =>
    transverse_of_range_eq (hae j) (hcore i) (hbe i) (hbr i) (hcross j i) hst
  have hb : IsCurveFamily b := Diag.isCurveFamily_of_isSmoothEmbedding hbe fun i j hij => by
    simp only [b, B.isBandFamily_shell.range_bandCurve_zero]
    have := hsys.disjoint hij
    unfold waveGraph at this
    simpa [wave] using this
  have hGb : ∀ i s, b i (Circle.exp s) = B.shell i (s, 0) := fun i s => by
    rw [show b i = Manifold.circleDescent (waveGraph B.shell 0 i) from rfl,
      Manifold.circleDescent_exp (hsys.periodic i)]
    simp [waveGraph, wave]
  have haux := fun ν p q => eventually_translate_graphs ha
    (fun k => (hae k).isImmersion.contMDiff.comp contMDiff_circleExp) hb hab
    B.isBandFamily_shell hGb (hfar.of_circleSet_eq hbset) (hbset.symm ▸ hW)
    (fun i => (translateHeight_spec B ν p q i).1) (fun i => (translateHeight_spec B ν p q i).2.1)
    (fun i => (translateHeight_spec B ν p q i).2.2.1)
    (fun i => (translateHeight_spec B ν p q i).2.2.2.1)
    (fun i => (translateHeight_spec B ν p q i).2.2.2.2)
  obtain ⟨ν₀, hν₀, hzone⟩ := exists_thinZone hU hseg
  refine ⟨ν₀, hν₀, fun ν hν => ?_⟩
  have hring := fun p q => (eventually_range_shiftHeight B.chart
    (k := (B.shape.keptLeft + B.shape.keptRight) / 2) p q
    (show 0 < (B.shape.keptRight - B.shape.keptLeft) / 2 by linarith) B.δ_pos)
  filter_upwards [hzone ν hν, (haux ν (1 / 2) 0).filter_mono nhdsWithin_le_nhds,
    (haux ν 0 1).filter_mono nhdsWithin_le_nhds,
    (eventually_range_shiftHeight B.chart (k := (B.shape.oldLeft + B.shape.oldRight) / 2)
      ((1 + ν) / 2) (-((1 - ν) / 2))
      (show 0 < (B.shape.oldRight - B.shape.oldLeft) / 2 by linarith) B.δ_pos).filter_mono
        nhdsWithin_le_nhds,
    (hring (1 / 2) 0).filter_mono nhdsWithin_le_nhds, (hring 0 1).filter_mono nhdsWithin_le_nhds]
    with η ⟨P, hz⟩ ⟨c, hc, hce, hac, hcr, hcK, T, hT, hTW, hTk⟩
      ⟨c', hc', hce', hac', hcr', hcK', T', hT', hTW', hTk'⟩ hold hkept hcopy
  refine ⟨P, T, T', ?_⟩
  have := P.η_pos; have := P.η_le
  have hνη : ν * η ≤ η := by nlinarith [P.ν_le, P.η_pos]
  have hνη0 : 0 ≤ ν * η := mul_nonneg P.ν_pos.le P.η_pos.le
  set l₁ := B.shape.oldLeft + η
  set r₁ := B.shape.oldRight + ν * η
  set l₂ := B.shape.keptLeft - η
  set r₂ := B.shape.keptRight + η
  have hcs : range (c B.slid) = B.chart '' roundCircle l₁ r₁ := by
    rw [hcr]
    simp only [translateHeight, if_true, B.shell_slid]
    rw [hold]
    congr 2 <;> simp only [l₁, r₁] <;> ring
  have hck : range (c B.kept) = range (thinFamily B ν η B.kept) := by
    rw [hcr, thinFamily_kept, range_comp,
      range_roundCurve (show B.shape.keptLeft + η / 2 < B.shape.keptRight + η / 2 by linarith)]
    simp only [translateHeight, if_neg B.kept_ne, if_true, B.shell_kept]
    rw [hkept]
    congr 2 <;> ring
  have hcc : range (c' B.kept) = B.chart '' roundCircle l₂ r₂ := by
    rw [hcr']
    simp only [translateHeight, if_neg B.kept_ne, if_true, B.shell_kept]
    rw [hcopy]
    congr 2 <;> simp only [l₂, r₂] <;> ring
  have hco : ∀ i, i ≠ B.slid → range (c i) = range (thinFamily B ν η i) := fun i hi => by
    by_cases hk : i = B.kept
    · rw [hk]; exact hck
    · rw [hcr, thinFamily_other B ν η hi hk, B.isBandFamily_shell.range_bandCurve]
      simp only [translateHeight, if_neg hi, if_neg hk]
  have hspec := thinFamilyAt_spec P (s := 1) ⟨zero_le_one, le_rfl⟩
  have hthin : IsCurveFamily (thinFamily B ν η) :=
    Diag.isCurveFamily_of_isSmoothEmbedding (fun l => (hspec.1 l).1) hspec.2
  -- the plane circles lie in the window
  have hwin : ∀ {l r : ℝ}, l < r → l ∈ B.shape.axis (8 * B.δ) → r ∈ B.shape.axis (8 * B.δ) →
      range (roundCurve l r) ⊆ B.domain ∧ roundCircle l r ⊆ B.domain := fun hlr hl hr => by
    have := (B.range_roundCurve_subset_window hlr hl hr).trans B.window_subset
    exact ⟨this, range_roundCurve hlr ▸ this⟩
  have hl1 : l₁ < r₁ := by linarith
  have hl2 : l₂ < r₂ := by linarith
  have hold' := hwin hl1 (Or.inl (Or.inl ⟨by linarith [B.shape.outLeft_lt], by linarith⟩))
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
  have hcopy' := hwin hl2 (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
    (Or.inr ⟨by linarith, by linarith⟩)
  have hcurve : range (thinCurve B ν η) ⊆ B.window := by
    have e : movingProfile B ν η 1 = slidProfile B ν η := funext fun x => by simp [movingProfile]
    simpa [thinCurve, e] using P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩
  -- the crossings with the slid circle lie on the two circles that it follows
  have hnotU : ∀ {z : ℂ}, B.chart z ∈ circleSet a → z ∉ U := fun hx hzU =>
    disjoint_left.1 haU (mem_image_of_mem _ hzU) hx
  have hslid : circleSet a ∩ range (thinFamily B ν η B.slid) =
      circleSet a ∩ (range (c B.slid) ∪ range (c' B.kept)) := by
    rw [thinFamily_slid, range_comp, hcs, hcc, ← image_union]
    ext x
    refine and_congr_right fun hx => ⟨?_, ?_⟩ <;> rintro ⟨z, hzm, rfl⟩
    · exact ⟨z, (hz z (hnotU hx)).1.1 hzm, rfl⟩
    · exact ⟨z, (hz z (hnotU hx)).1.2 hzm, rfl⟩
  have hdisj : Disjoint (range (c B.slid)) (range (c' B.kept)) := by
    rw [hcs, hcc, disjoint_left]
    rintro _ ⟨z, hzm, rfl⟩ ⟨z', hzm', he⟩
    obtain rfl := B.isDisc.injOn (hcopy'.2 hzm') (hold'.2 hzm) he
    have e1 : (z'.re - l₁) * (z'.re - r₁) + z'.im ^ 2 = 0 := (roundForm_eq _ _ z').symm.trans hzm
    have e2 : (z'.re - l₂) * (z'.re - r₂) + z'.im ^ 2 = 0 := (roundForm_eq _ _ z').symm.trans hzm'
    linarith [(mem_Icc_of_form_nonpos hl1.le e1.le).2, (mem_Icc_of_form_nonpos hl2.le e2.le).1]
  -- the parts of the translation on each circle
  have hbij : ∀ {c : Fin d → Circle → S} {T : S → S},
      IsCurveFamily c → BijOn T (circleSet a ∩ circleSet b) (circleSet a ∩ circleSet c) →
      (∀ p ∈ circleSet a ∩ circleSet b, ∀ k, p ∈ range (b k) → T p ∈ range (c k)) →
      ∀ i, BijOn T (circleSet a ∩ range (B.coreCurve i)) (circleSet a ∩ range (c i)) := by
    intro c T hc hT hTk i
    rw [← hbr]
    have hsub : circleSet a ∩ range (b i) ⊆ circleSet a ∩ circleSet b :=
      inter_subset_inter_right _ (subset_iUnion (fun k => range (b k)) i)
    refine ⟨fun p hp => ⟨(hT.mapsTo (hsub hp)).1, hTk p (hsub hp) i hp.2⟩, hT.injOn.mono hsub,
      fun y hy => ?_⟩
    obtain ⟨p, hp, rfl⟩ := hT.surjOn ⟨hy.1, mem_iUnion.2 ⟨i, hy.2⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp.2
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (hc.disjoint hne) (hTk p hp j hj) hy.2
    exact ⟨p, ⟨hp.1, hj⟩, rfl⟩
  have hb1 := hbij hc hT fun p hp k => (hTk p hp k).2.1
  have hb2 := hbij hc' hT' fun p hp k => (hTk' p hp k).2.1
  have hX : circleSet a ∩ circleSet b = circleSet a ∩ circleSet B.coreCurve := by rw [hbset]
  rw [hX] at hT hTW hTk hT' hTW' hTk'
  have hk : circleSet a ∩ range (B.coreCurve B.kept) ⊆ circleSet a ∩ circleSet B.coreCurve :=
    inter_subset_inter_right _ (subset_iUnion (fun k => range (B.coreCurve k)) B.kept)
  have hside : ∀ {l r : ℝ}, l < r → ∀ z ∈ roundCircle l r, z.re ∈ Icc l r := fun hlr z hzm =>
    mem_Icc_of_form_nonpos hlr.le ((roundForm_eq _ _ z).symm.trans hzm).le
  have hold₂ : range (roundCurve l₁ r₁) ⊆ B.window := B.range_roundCurve_subset_window hl1
    (Or.inl (Or.inl ⟨by linarith [B.shape.outLeft_lt], by linarith⟩))
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
  have hcopy₂ : range (roundCurve l₂ r₂) ⊆ B.window := B.range_roundCurve_subset_window hl2
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)
  refine ⟨hthin, fun j i s t hst => ?_, ?_, fun i hi => hco i hi ▸ hb1 i, ?_, ?_, hT.injOn,
    hT'.injOn.mono hk, fun p hp => ?_, fun p hp => ?_, fun p hp =>
      ⟨hTW p hp, fun k => ⟨(hTk p hp k).1,
      hbset ▸ (hTk p hp k).2.2⟩⟩,
    fun p hp => ⟨hTW' p (hk hp), fun k => ⟨(hTk' p (hk hp) k).1,
      hbset ▸ (hTk' p (hk hp) k).2.2⟩⟩⟩
  · by_cases hi : i = B.slid
    swap
    · exact transverse_of_range_eq (hae j) (hce i) (hspec.1 i).1 (hco i hi).symm (hac j i) hst
    subst hi
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
    have hf := thinFamily_slid B ν η
    have hne := hthin.velocity_ne_zero B.slid (Circle.exp θ)
    rw [hf] at hst hne ⊢
    have hzU := hnotU (z := thinCurve B ν η (Circle.exp θ)) (mem_iUnion.2 ⟨j, s, hst⟩)
    have hmem : ∀ u, (thinCurve B ν η u).re ∈ Icc l₁ r₂ ∧ (thinCurve B ν η u).im ^ 2 =
        ((thinCurve B ν η u).re - l₁) * (r₂ - (thinCurve B ν η u).re) *
          slidProfile B ν η (thinCurve B ν η u).re := fun u =>
      (mem_range_profileCurve_iff (by linarith) (fun x _ => P.slidProfile_pos x) _).1 ⟨u, rfl⟩
    have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1
        fun u : ℝ => B.chart (thinCurve B ν η (Circle.exp u)) := by
      have := hthin.contMDiff B.slid
      rwa [hf] at this
    have hdiff : Differentiable ℝ fun u : ℝ => thinCurve B ν η (Circle.exp u) := fun u => by
      have h1 : DifferentiableAt ℝ (fun u : ℝ => roundCurve l₁ r₂ (Circle.exp u)) u := by
        simp only [roundCurve, Circle.coe_exp]
        fun_prop
      exact DifferentiableAt.comp (g := profileMap (slidProfile B ν η))
        (f := fun u : ℝ => roundCurve l₁ r₂ (Circle.exp u)) u
        (((contDiffOn_profileMap' P.contDiff_slidProfile).differentiableOn (by simp)
          _ (P.slidProfile_pos _)).differentiableAt
            ((isOpen_lt continuous_const
              (P.contDiff_slidProfile.continuous.comp Complex.continuous_re)).mem_nhds
                (P.slidProfile_pos _))) h1
    have hre : Continuous fun u : ℝ => (thinCurve B ν η (Circle.exp u)).re :=
      Complex.continuous_re.comp hdiff.continuous
    -- near the crossing the slid circle is one of the two
    have key : ∀ {l r : ℝ}, l < r → range (roundCurve l r) ⊆ B.domain →
        ∀ (e : Fin d → Circle → S) (i : Fin d),
          Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e i) →
          range (e i) = B.chart '' roundCircle l r → Crosses a e →
          (∀ᶠ u in 𝓝 θ, thinCurve B ν η (Circle.exp u) ∈ roundCircle l r) →
          ((starRingEnd ℂ) (velocity (a j) s) *
            velocity (B.chart ∘ thinCurve B ν η) (Circle.exp θ)).im ≠ 0 :=
      fun {l r} hlr hsub e i hei her hcr hform => im_conj_velocity_ne_zero_of_form B.isDisc
        (B.window_subset (hcurve ⟨_, rfl⟩)) hsmooth (hdiff θ) hlr hform hne fun v hv hvO =>
        transverse_of_range_eq (hae j) hei (isSmoothEmbedding_comp_roundCurve B.isDisc hlr hsub)
          (by rw [range_comp, range_roundCurve hlr, her]) (hcr j i) (hst.trans hv.symm)
    rcases (hz _ hzU).2 ⟨_, rfl⟩ with h | h
    · refine key hl1 hold'.1 c B.slid (hce _) hcs hac
        ((hre.continuousAt.eventually (eventually_lt_nhds h)).mono fun u hu => ?_)
      show roundForm l₁ r₁ _ = 0
      rw [roundForm_eq, (hmem _).2]
      have := P.isThinShape.mul_thinProfile_of_le (h := √ν * outWidth B) hu.le
      unfold slidProfile
      linarith
    · refine key hl2 hcopy'.1 c' B.kept (hce' _) hcc hac'
        ((hre.continuousAt.eventually (eventually_gt_nhds h)).mono fun u hu => ?_)
      show roundForm l₂ r₂ _ = 0
      rw [roundForm_eq, (hmem _).2]
      have := P.isThinShape.mul_thinProfile_of_ge (h := √ν * outWidth B) hu.le
      unfold slidProfile
      linarith
  · rw [disjoint_left]
    intro x hx hxK
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    by_cases his : i = B.slid
    · subst his
      rw [thinFamily_slid, range_comp] at hi
      obtain ⟨z, hzm, rfl⟩ := hi
      have hzU : z ∉ U := fun h => disjoint_left.1 hKU (mem_image_of_mem _ h) hxK
      rcases (hz z hzU).1.1 hzm with h | h
      · exact disjoint_left.1 hcK (mem_iUnion.2 ⟨B.slid, hcs ▸ mem_image_of_mem _ h⟩) hxK
      · exact disjoint_left.1 hcK' (mem_iUnion.2 ⟨B.kept, hcc ▸ mem_image_of_mem _ h⟩) hxK
    · exact disjoint_left.1 hcK (mem_iUnion.2 ⟨i, hco i his ▸ hi⟩) hxK
  · rw [hslid, inter_union_distrib_left, (hb1 B.slid).image_eq, (hb2 B.kept).image_eq]
  · rw [(hb1 B.slid).image_eq, (hb2 B.kept).image_eq]
    exact hdisj.mono inter_subset_right inter_subset_right
  · obtain ⟨z, hzm, he⟩ := hcs ▸ ((hb1 B.slid).mapsTo hp).2
    exact ⟨z, hold₂ (range_roundCurve hl1 ▸ hzm), (hside hl1 z hzm).2, he⟩
  · obtain ⟨z, hzm, he⟩ := hcc ▸ ((hb2 B.kept).mapsTo hp).2
    exact ⟨z, hcopy₂ (range_roundCurve hl2 ▸ hzm), (hside hl2 z hzm).1, he⟩

end FarFloer.Signs
