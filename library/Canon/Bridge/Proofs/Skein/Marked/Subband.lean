/-
Thin bands inside good bands of a marked surface, with the same axis.
-/
import Canon.Bridge.Proofs.Skein.Marked.Curves
import Canon.Bridge.Proofs.Skein.Marked.Untwisted
import Canon.Lemmas.Skein.BandGerm

/-!
# Thin bands along an axis

The bands of a good parametrised link, cut down to thinner bands which still contain the middle
lines, form a good parametrised link again, and curves along the middle lines which are an axis
of the first link are an axis of the second.  The middle line of the first band may become an
edge of the second.

## Main definitions and results

* `Skein.MarkedBridge.thinArc`: the thinner rectangles.
* `Skein.MarkedBridge.isGoodParam_thin`: they form a good parametrised link.
* `Skein.MarkedBridge.isAxis_thin`: they have the same axis.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- The rectangles with half widths `r` and their middle lines at the levels `r * e j`. -/
def thinArc (r : ℝ) (e : Fin m → ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (j : Fin m) : ℝ × ℝ → F × ℝ :=
  a j ∘ widthAffine (r * e j) r

omit [ChartedSpace (EuclideanHalfSpace 2) F] [TopologicalSpace F] in
theorem thinArc_apply (r : ℝ) (e : Fin m → ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (j : Fin m) (t s : ℝ) :
    thinArc r e a j (t, s) = a j (t, r * e j + r * s) := rfl

/-- The levels of a thinner band lie among the levels of the band. -/
theorem mem_Icc_thin {r e s : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) (he : |e| ≤ 1)
    (hs : s ∈ Icc (-1 : ℝ) 1) : r * e + r * s ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 he
  constructor <;> nlinarith [hs.1, hs.2]

/-- The reparametrisation of a thinner band sends the rectangle into itself. -/
theorem mapsTo_widthAffine_bandRect {r e : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) (he : |e| ≤ 1) :
    MapsTo (widthAffine (r * e) r) bandRect bandRect :=
  fun _ hp => ⟨hp.1, mem_Icc_thin hr hr2 he hp.2⟩

/-- Three independent vectors stay independent when the middle one is scaled. -/
theorem linearIndependent_smul_middle {u v w : Vec3} (h : LinearIndependent ℝ ![u, v, w]) {r : ℝ}
    (hr : r ≠ 0) : LinearIndependent ℝ ![u, r • v, w] := by
  convert h.units_smul ![1, Units.mk0 r hr, 1] using 1
  ext i : 1
  fin_cases i <;> simp

variable [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of a thinner band. -/
theorem mfderivWithin_thinArc {g : ℝ × ℝ → F × ℝ} {r e : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    (he : |e| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) (v : ℝ × ℝ) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (g ∘ widthAffine (r * e) r) bandRect p v =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect (widthAffine (r * e) r p)
        (v.1, r * v.2) := by
  have hΛ := hasFDerivAt_widthAffine (r * e) r p
  have hu := TangleStack.uniqueMDiffOn_bandRect p hp
  rw [mfderivWithin_comp p (hg.mdifferentiableOn (by simp) _
      (mapsTo_widthAffine_bandRect hr hr2 he hp))
      hΛ.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
      (mapsTo_widthAffine_bandRect hr hr2 he) hu,
    mfderivWithin_eq_fderivWithin, hΛ.hasFDerivWithinAt.fderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 hu)]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity along a thinner band. -/
theorem bandVel_thinArc {g : ℝ × ℝ → F × ℝ} {r e : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    (he : |e| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) :
    bandVel (g ∘ widthAffine (r * e) r) p = bandVel g (widthAffine (r * e) r p) :=
  (mfderivWithin_thinArc hr hr2 he hp hg _).trans
    (congrArg (fun v => mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect
      (widthAffine (r * e) r p) v) (Prod.ext rfl (mul_zero r)))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity across a thinner band. -/
theorem bandAcross_thinArc {g : ℝ × ℝ → F × ℝ} {r e : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    (he : |e| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) :
    bandAcross (g ∘ widthAffine (r * e) r) p = r • bandAcross g (widthAffine (r * e) r p) := by
  have h : ((0 : ℝ), r * 1) = r • ((0 : ℝ), (1 : ℝ)) := by simp
  exact (mfderivWithin_thinArc hr hr2 he hp hg _).trans
    ((congrArg (fun v => mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect
      (widthAffine (r * e) r p) v) h).trans (map_smul _ r _))

omit [IsManifold (𝓡∂ 2) ∞ F] [ChartedSpace (EuclideanHalfSpace 2) F] [TopologicalSpace F] in
/-- When the middle line ends over marked points, the middle line of a thinner band is found at
the level which the middle of the band has in it. -/
theorem coreLevel_thinArc {g : ℝ × ℝ → F × ℝ} {r e : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    (he : |e| ≤ 1) (hend : ∀ b : Bool, (g (endTime b, 0)).1 ∈ B)
    (huniq : ∀ t ∈ ({0, 1} : Set ℝ), ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (g p).1 ∈ B) (t : ℝ) :
    coreLevel B (g ∘ widthAffine (r * e) r) t = -e := by
  have key : ∀ b : Bool, endLevel B (g ∘ widthAffine (r * e) r) (endTime b) = -e := by
    intro b
    have hmem : -e ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [(abs_le.1 he).2], by linarith [(abs_le.1 he).1]⟩
    have hex : ∃ s, s ∈ Icc (-1 : ℝ) 1 ∧
        ((g ∘ widthAffine (r * e) r) (endTime b, s)).1 ∈ B := by
      refine ⟨-e, hmem, ?_⟩
      rw [comp_apply, widthAffine_apply, show r * e + r * -e = 0 by ring]
      exact hend b
    obtain ⟨h1, h2⟩ := Classical.epsilon_spec hex
    have hb : endTime b ∈ ({0, 1} : Set ℝ) := by cases b <;> simp [endTime]
    have hb' : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
    have e0 := (huniq _ hb).unique
      ⟨⟨hb', mem_Icc_thin hr hr2 he h1⟩, rfl, h2⟩ ⟨⟨hb', by norm_num⟩, rfl, hend b⟩
    have := congrArg Prod.snd e0
    simp only [widthAffine_apply] at this
    unfold endLevel
    exact mul_left_cancel₀ hr.ne' (by linarith)
  have h0 := key false
  have h1 := key true
  simp only [endTime, cond_false, cond_true] at h0 h1
  rw [coreLevel, levelLine, h0, h1]
  ring

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The thinner bands form a system of bands. -/
theorem isBandSystem_thin (h : IsBandSystem thickeningModel c a) {r : ℝ} (hr : 0 < r)
    (hr2 : r ≤ 1 / 2) {e : Fin m → ℝ} (he : ∀ j, |e j| ≤ 1) :
    IsBandSystem thickeningModel (thinBand r c) (thinArc r e a) := by
  obtain ⟨hc, hs, hd, hi, hb, hdis⟩ := h
  have hm := fun j => mapsTo_widthAffine_bandRect hr hr2 (he j)
  refine ⟨hc.thinBand hr (by linarith), fun j => ?_, fun j p hp => ?_,
    fun j j' p hp p' hp' e' => ?_, fun j p hp => hb j _ (hm j hp), hdis.mono ?_ ?_⟩
  · exact (hs j).comp (contDiff_widthAffine _ r).contMDiff.contMDiffOn (hm j)
  · intro v w hvw
    have := hd j _ (hm j hp) <| (mfderivWithin_thinArc hr hr2 (he j) hp (hs j) v).symm.trans
      (hvw.trans (mfderivWithin_thinArc hr hr2 (he j) hp (hs j) w))
    exact Prod.ext (congrArg Prod.fst this :) (mul_left_cancel₀ hr.ne' (congrArg Prod.snd this :))
  · obtain ⟨rfl, e''⟩ := hi j j' _ (hm j hp) _ (hm j' hp') e'
    exact ⟨rfl, Prod.ext (congrArg Prod.fst e'' :)
      (mul_left_cancel₀ hr.ne' (add_left_cancel (congrArg Prod.snd e'' :)))⟩
  · rintro _ ⟨i, s, t, ht, rfl⟩
    refine ⟨i, s, r * t, ?_, (thinBand_apply r c i s t).symm⟩
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le ht).trans (by linarith)
  · refine iUnion_mono fun j => ?_
    rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem _ (hm j hp)

/-- Thinner bands which still contain the middle lines of a good parametrised link form such a
link, if the middle lines end over marked points. -/
theorem isGoodParam_thin (h : IsGoodParam B c a) (hend : ∀ j b, (a j (endTime b, 0)).1 ∈ B)
    {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) {e : Fin m → ℝ} (he : ∀ j, |e j| ≤ 1) :
    IsGoodParam B (thinBand r c) (thinArc r e a) := by
  obtain ⟨⟨hbs, hlev, huniq, hunt⟩, hgood⟩ := h
  have hm := fun j => mapsTo_widthAffine_bandRect hr hr2 (he j)
  refine ⟨⟨isBandSystem_thin hbs hr hr2 he,
    fun j p hp q hq hpq hp' => hlev j _ (hm j hp) _ (hm j hq) hpq hp', fun j t ht => ?_,
    fun j => ?_⟩, fun j p hp hp' => ?_⟩
  · have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hmid : (a j (t, 0)).1 ∈ B := by
      rcases ht with rfl | rfl
      · simpa [endTime] using hend j false
      · simpa [endTime] using hend j true
    have h0 : r * e j + r * -e j = 0 := by ring
    refine ⟨(t, -e j), ⟨⟨ht', by linarith [(abs_le.1 (he j)).2], by
      linarith [(abs_le.1 (he j)).1]⟩, rfl, ?_⟩, ?_⟩
    · show (a j (t, r * e j + r * -e j)).1 ∈ B
      rwa [h0]
    · rintro ⟨t', s⟩ ⟨hp, he', hB⟩
      obtain rfl : t' = t := he'
      have := congrArg Prod.snd ((huniq j _ ht).unique (y₁ := widthAffine (r * e j) r (t', s))
        (y₂ := (t', 0)) ⟨hm j hp, rfl, hB⟩ ⟨⟨ht', by norm_num⟩, rfl, hmid⟩)
      simp only [widthAffine_apply] at this
      exact Prod.ext rfl (mul_left_cancel₀ hr.ne' (by linarith : r * s = r * -e j))
  · refine isUntwistedBand_comp (hunt j) (contDiff_widthAffine _ r).contDiffOn (hm j)
      (fun p _ q _ hpq => Prod.ext (congrArg Prod.fst hpq :)
        (mul_left_cancel₀ hr.ne' (add_left_cancel (congrArg Prod.snd hpq :))))
      (fun p hp => ?_) fun p _ => Iff.rfl
    rw [(hasFDerivAt_widthAffine _ r p).hasFDerivWithinAt.fderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 (TangleStack.uniqueMDiffOn_bandRect p hp))]
    exact injective_fderiv_widthAffine hr.ne'
  · exact fun h0 => hgood j _ (hm j hp) hp'
      ((congrArg (fun v : Vec3 => v.1 0)
        (bandVel_thinArc hr hr2 (he j) hp (hbs.2.1 j))).symm.trans h0)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocities along and across a thinner annulus, on its core. -/
theorem loopVel_loopAcross_thinBand {i : Fin n}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (c i)) (r t : ℝ) :
    loopVel (thinBand r c i) (t, 0) = loopVel (c i) (t, 0) ∧
      loopAcross (thinBand r c i) (t, 0) = r • loopAcross (c i) (t, 0) := by
  have hd : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (thinBand r c i) (t, 0) v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0) (v.1, r * v.2) := fun v => by
    have hΛ := hasFDerivAt_widthAffine 0 r (t, (0 : ℝ))
    have e0 : widthAffine 0 r (t, (0 : ℝ)) = (t, 0) := by simp
    show mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i ∘ widthAffine 0 r) (t, 0) v = _
    rw [mfderiv_comp (t, (0 : ℝ)) (hc.mdifferentiableAt (by simp))
      hΛ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hΛ.fderiv, e0]
    rfl
  exact ⟨(hd _).trans (congrArg (fun v => mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0) v)
      (Prod.ext rfl (mul_zero r))),
    (hd _).trans ((congrArg (fun v => mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0) v)
      (by simp : ((0 : ℝ), r * 1) = r • ((0 : ℝ), (1 : ℝ)))).trans (map_smul _ r _))⟩

/-- Framed curves in the middle of bands are an axis of thinner bands, provided that the middle
lines of the thinner bands are at the level which the middle of the bands has in them. -/
theorem isAxis_thin_of_middle (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (c i))
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a j) bandRect)
    {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    (hmc : IsMarkedCurves B loop arc) (hl : ∀ i t, (loop i t).proj = c i (t, 0))
    (hli : ∀ i t, LinearIndependent ℝ
      ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), (loop i t).vector])
    (hp : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a j (t, 0))
    (hind : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![bandVel (a j) (t, 0), bandAcross (a j) (t, 0), (arc j t).vector])
    {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) {e : Fin m → ℝ} (he : ∀ j, |e j| ≤ 1)
    (hcl : ∀ j t, coreLevel B (thinArc r e a j) t = -e j) :
    IsAxis B (thinBand r c) (thinArc r e a) loop arc := by
  have hz : ∀ j, r * e j + r * -e j = 0 := fun j => by ring
  refine ⟨hmc, fun i t => ?_, fun i t => ?_, fun j t ht => ?_, fun j => ⟨?_, fun t ht => ?_,
    hmc.vertical j⟩⟩
  · rw [hl i t, thinBand_apply, mul_zero]
  · rw [(loopVel_loopAcross_thinBand (hc i) r t).1, (loopVel_loopAcross_thinBand (hc i) r t).2]
    exact linearIndependent_smul_middle (hli i t) hr.ne'
  · rw [hcl, thinArc_apply, hz, hp j t ht]
  · refine (hmc.smooth j).congr fun t ht => ?_
    rw [hcl, thinArc_apply, hz, ← hp j t ht]
    rfl
  · have hmem : (t, -e j) ∈ bandRect :=
      ⟨ht, by linarith [(abs_le.1 (he j)).2], by linarith [(abs_le.1 (he j)).1]⟩
    have hΛ : widthAffine (r * e j) r (t, -e j) = (t, 0) := by rw [widthAffine_apply, hz]
    rw [hcl, thinArc, bandVel_thinArc hr hr2 (he j) hmem (ha j),
      bandAcross_thinArc hr hr2 (he j) hmem (ha j), hΛ]
    exact linearIndependent_smul_middle (hind j t ht) hr.ne'

/-- An axis along the middle lines of good bands is an axis of the thinner bands. -/
theorem isAxis_thin (h : IsGoodParam B c a) {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (hT : IsAxis B c a loop arc)
    (h0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, coreLevel B (a j) t = 0) {r : ℝ} (hr : 0 < r)
    (hr2 : r ≤ 1 / 2) {e : Fin m → ℝ} (he : ∀ j, |e j| ≤ 1) :
    IsAxis B (thinBand r c) (thinArc r e a) loop arc := by
  obtain ⟨⟨hbs, -, huniq, -⟩, -⟩ := h
  obtain ⟨hmc, hl, hli, hp, hn⟩ := hT
  have hpr : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a j (t, 0) := fun j t ht => by
    rw [hp j t ht, h0 j t ht]
  refine isAxis_thin_of_middle hbs.1.1 hbs.2.1 hmc hl hli hpr (fun j t ht => ?_) hr hr2 he
    fun j => coreLevel_thinArc hr hr2 (he j) (fun b => by
      rw [← hpr j _ (by cases b <;> simp [endTime])]
      exact hmc.end_mem j b) (huniq j)
  have := (hn j).2.1 t ht
  rwa [h0 j t ht] at this

end Skein.MarkedBridge
