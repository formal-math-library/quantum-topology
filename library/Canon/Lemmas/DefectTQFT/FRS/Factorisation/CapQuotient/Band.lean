/-
Bands of the glued surface along the rims.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Space
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.CollarShape

/-!
# Bands along the rims

The top of the glued cylinder off the open caps is the glued surface.  Along each rim a band of
the glued surface is read by a band of the sphere about the equator.

## Main definitions

* `DefectTQFT.FRS.CapModel.bandPlane`: the plane coordinate of a point of a band.
* `DefectTQFT.FRS.CapCharts.topEnd`: the glued surface as the top of the glued cylinder.

## Main results

* `DefectTQFT.FRS.CapCharts.exists_bandWidth`: bands on which the rim maps are local
  diffeomorphisms.
* `DefectTQFT.FRS.CapCharts.band_injective`: the bands are disjoint and embedded.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Filter Manifold Function
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

open CapModel HalfAngle

namespace CapModel

theorem norm_inv_norm_smul {v : Plane} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- The plane coordinate of a point of a band: the direction along the rim times one minus the
height. -/
def bandPlane (p : ℝ × ℝ × ℝ) : Plane :=
  (1 - p.2.2) • ‖planePart p‖⁻¹ • planePart p

/-- The seam coordinate of a point of a band on the top. -/
def bandCoord (p : ℝ × ℝ × ℝ) : Model :=
  (halfLineMk 0, bandPlane p)

/-- The point of a band of a plane coordinate. -/
def bandPoint (v : Plane) : S2 :=
  ofSpace (rimPoint true (1 - ‖v‖) (‖v‖⁻¹ • v))

theorem planePart_ne_zero {p : ℝ × ℝ × ℝ} (hp : p ∈ roundSphere) (hz : |p.2.2| < 1) :
    planePart p ≠ 0 := fun h => by
  have := norm_planePart_sq hp
  rw [h, norm_zero, ← sq_abs p.2.2] at this
  nlinarith [abs_nonneg p.2.2]

theorem norm_bandPlane {p : ℝ × ℝ × ℝ} (hp : p ∈ roundSphere) (hz : |p.2.2| < 1) :
    ‖bandPlane p‖ = 1 - p.2.2 ∧ ‖bandPlane p‖⁻¹ • bandPlane p = ‖planePart p‖⁻¹ • planePart p := by
  have h1 : 0 < 1 - p.2.2 := by linarith [(abs_lt.1 hz).2]
  have hn : ‖bandPlane p‖ = 1 - p.2.2 := by
    rw [bandPlane, norm_smul, norm_inv_norm_smul (planePart_ne_zero hp hz), mul_one,
      Real.norm_eq_abs, abs_of_pos h1]
  refine ⟨hn, ?_⟩
  rw [hn, bandPlane, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]

theorem bandPlane_ne_zero {p : ℝ × ℝ × ℝ} (hp : p ∈ roundSphere) (hz : |p.2.2| < 1) :
    bandPlane p ≠ 0 := fun h => by
  have := (norm_bandPlane hp hz).1
  rw [h, norm_zero] at this
  linarith [(abs_lt.1 hz).2]

theorem bandPoint_bandPlane {x : S2} (hz : |(spacePoint x).2.2| < 1) :
    bandPoint (bandPlane (spacePoint x)) = x := by
  have hp := spacePoint_mem_roundSphere x
  obtain ⟨h1, h2⟩ := norm_bandPlane hp hz
  rw [bandPoint, h2, h1, sub_sub_cancel]
  have := rimPoint_normalize true hp (by rw [← sq_abs]; nlinarith [abs_nonneg (spacePoint x).2.2])
  simp only [side, if_true, one_mul] at this
  rw [this, RoundSheets.ofSpace_spacePoint]

theorem spacePoint_bandPoint {v : Plane} (hv : v ≠ 0) (h : |1 - ‖v‖| < 1) :
    spacePoint (bandPoint v) = rimPoint true (1 - ‖v‖) (‖v‖⁻¹ • v) :=
  spacePoint_ofSpace (rimPoint_mem (norm_inv_norm_smul hv) (by
    rw [← sq_abs]; nlinarith [abs_nonneg (1 - ‖v‖)]))

theorem bandPlane_bandPoint {v : Plane} (hv : v ≠ 0) (h : |1 - ‖v‖| < 1) :
    bandPlane (spacePoint (bandPoint v)) = v ∧
      (spacePoint (bandPoint v)).2.2 = 1 - ‖v‖ := by
  have hz : (spacePoint (bandPoint v)).2.2 = 1 - ‖v‖ := by
    rw [spacePoint_bandPoint hv h]
    simp [rimPoint, side]
  refine ⟨?_, hz⟩
  rw [bandPlane, hz, spacePoint_bandPoint hv h, planePart_rimPoint, norm_smul,
    norm_inv_norm_smul hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    smul_smul _ (√(1 - (1 - ‖v‖) ^ 2)), inv_mul_cancel₀, one_smul, sub_sub_cancel, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  exact (Real.sqrt_pos.2 (by nlinarith [sq_abs (1 - ‖v‖), abs_nonneg (1 - ‖v‖)])).ne'

theorem contMDiffAt_bandPlane {p : ℝ × ℝ × ℝ} (h : planePart p ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ bandPlane p :=
  (contMDiffAt_const.sub (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt).smul
    ((((contDiffAt_norm ℝ h).contMDiffAt.comp p contMDiff_planePart.contMDiffAt).inv₀
      (norm_ne_zero_iff.2 h)).smul contMDiff_planePart.contMDiffAt)

/-- The band coordinate is a local diffeomorphism of the band into the plane. -/
theorem isLocalDiffeomorphAt_bandPlane {x : S2} (hx : |(spacePoint x).2.2| < 1) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (bandPlane ∘ spacePoint) x := by
  refine isLocalDiffeomorphAt_of_inverseOn (g := bandPoint)
    (isOpen_lt contMDiff_spacePoint.continuous.snd.snd.abs continuous_const)
    (V := {v : Plane | v ≠ 0 ∧ |1 - ‖v‖| < 1})
    (isOpen_ne.inter (isOpen_lt (continuous_const.sub continuous_norm).abs continuous_const))
    (fun y hy => ?_) (fun v hv => ?_) hx
  · have hp := spacePoint_mem_roundSphere y
    refine ⟨⟨bandPlane_ne_zero hp hy, ?_⟩, bandPoint_bandPlane hy,
      (contMDiffAt_bandPlane (planePart_ne_zero hp hy)).comp y (contMDiff_spacePoint _)⟩
    show |1 - ‖bandPlane (spacePoint y)‖| < 1
    rw [(norm_bandPlane hp hy).1, sub_sub_cancel]
    exact hy
  · obtain ⟨h1, h2⟩ := bandPlane_bandPoint hv.1 hv.2
    refine ⟨show |(spacePoint (bandPoint v)).2.2| < 1 by rw [h2]; exact hv.2, h1, ?_⟩
    have hn : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun w : Plane => ‖w‖) v :=
      (contDiffAt_norm ℝ hv.1).contMDiffAt
    have hq : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (fun w : Plane => rimPoint true (1 - ‖w‖) (‖w‖⁻¹ • w)) v :=
      contMDiffAt_rimPoint true (contMDiffAt_const.sub hn)
        ((hn.inv₀ (norm_ne_zero_iff.2 hv.1)).smul contMDiffAt_id)
        (by rw [← sq_abs]; nlinarith [abs_nonneg (1 - ‖v‖), show |1 - ‖v‖| < 1 from hv.2])
    exact (contMDiffAt_ofSpace (sqLength_pos_of_mem_roundSphere (rimPoint_mem
      (norm_inv_norm_smul hv.1) (by
        rw [← sq_abs]; nlinarith [abs_nonneg (1 - ‖v‖), show |1 - ‖v‖| < 1 from hv.2])))).comp v hq

theorem isPreconnected_band (η : ℝ) :
    IsPreconnected {x : S2 | |(spacePoint x).2.2| < min η 1} := by
  have e : {x : S2 | |(spacePoint x).2.2| < min η 1} =
      bandPoint '' ((fun a : ℝ × Plane => (1 - a.1) • a.2) ''
        ({z | |z| < min η 1} ×ˢ Metric.sphere (0 : Plane) 1)) := by
    ext x
    constructor
    · intro hx
      have hz : |(spacePoint x).2.2| < 1 :=
        lt_of_lt_of_le (show |(spacePoint x).2.2| < min η 1 from hx) (min_le_right _ _)
      exact ⟨_, ⟨((spacePoint x).2.2, ‖planePart (spacePoint x)‖⁻¹ • planePart (spacePoint x)),
        ⟨hx, mem_sphere_zero_iff_norm.2
          (norm_inv_norm_smul (planePart_ne_zero (spacePoint_mem_roundSphere x) hz))⟩, rfl⟩,
        bandPoint_bandPlane hz⟩
    · rintro ⟨_, ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩, rfl⟩
      have hz' : |z| < 1 := lt_of_lt_of_le (show |z| < min η 1 from hz) (min_le_right _ _)
      have h1 : 0 < 1 - z := by linarith [(abs_lt.1 hz').2]
      have hn : ‖(1 - z) • w‖ = 1 - z := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hw, mul_one, Real.norm_eq_abs, abs_of_pos h1]
      have hne : (1 - z) • w ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact h1)
      show |(spacePoint (bandPoint ((1 - z) • w))).2.2| < min η 1
      rw [(bandPlane_bandPoint hne (by rw [hn, sub_sub_cancel]; exact hz')).2, hn, sub_sub_cancel]
      exact hz
  rw [e]
  have hI : _root_.IsPreconnected {z : ℝ | |z| < min η 1} := by
    rw [show {z : ℝ | |z| < min η 1} = Ioo (-(min η 1)) (min η 1) from
      Set.ext fun z => abs_lt (a := z) (b := min η 1)]
    exact isPreconnected_Ioo
  have hS : IsPreconnected (Metric.sphere (0 : Plane) 1) :=
    (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one).isPreconnected
  refine ((hI.prod hS).image _ (by fun_prop)).image _ ?_
  rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
  have hz' : |z| < 1 := lt_of_lt_of_le (show |z| < min η 1 from hz) (min_le_right _ _)
  have h1 : 0 < 1 - z := by linarith [(abs_lt.1 hz').2]
  have hn : ‖(1 - z) • w‖ = 1 - z := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hw, mul_one, Real.norm_eq_abs, abs_of_pos h1]
  have hne : (1 - z) • w ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact h1)
  refine ContinuousAt.continuousWithinAt ?_
  have hn' : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun y : Plane => ‖y‖) ((1 - z) • w) :=
    (contDiffAt_norm ℝ hne).contMDiffAt
  have hsq : (1 - ‖(1 - z) • w‖) ^ 2 < 1 := by
    rw [hn, sub_sub_cancel, ← sq_abs]
    nlinarith [abs_nonneg z]
  have hq : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun y : Plane => rimPoint true (1 - ‖y‖) (‖y‖⁻¹ • y)) ((1 - z) • w) :=
    contMDiffAt_rimPoint true (contMDiffAt_const.sub hn')
      ((hn'.inv₀ (norm_ne_zero_iff.2 hne)).smul contMDiffAt_id) hsq
  exact ((contMDiffAt_ofSpace (sqLength_pos_of_mem_roundSphere
    (rimPoint_mem (norm_inv_norm_smul hne) hsq.le))).comp
      (f := fun y : Plane => rimPoint true (1 - ‖y‖) (‖y‖⁻¹ • y)) _ hq).continuousAt

end CapModel

namespace CapCharts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  (K : CapCharts P glue)

/-- The top point over a point of the surface. -/
def atTop (s : S.surface.carrier) : Icc (0 : ℝ) 1 × S.surface.carrier :=
  (⟨1, right_mem_Icc.2 zero_le_one⟩, s)

/-- The rims of the bands are local diffeomorphisms on bands of some width. -/
theorem exists_bandWidth : ∃ η, 0 < η ∧ η ≤ K.width ∧ ∀ i, ∀ x : S2,
    |(spacePoint x).2.2| < η →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (K.rim i ∘ spacePoint) x := by
  set G : Set (Fin P.num × S2) :=
    {a | IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (K.rim a.1 ∘ spacePoint) a.2}
  have hG : IsOpen G := isOpen_iff_mem_nhds.2 fun a ⟨Φ, hx, hΦ⟩ => by
    filter_upwards [prod_mem_nhds ((isOpen_discrete _).mem_nhds rfl : {a.1} ∈ 𝓝 a.1)
      (Φ.open_source.mem_nhds hx)] with ⟨k, y⟩ hb
    obtain ⟨rfl : k = a.1, hy⟩ := hb
    exact ⟨Φ, hy, hΦ⟩
  have hc : Continuous fun a : Fin P.num × S2 => |(spacePoint a.2).2.2| :=
    (contMDiff_spacePoint.continuous.snd.snd.comp continuous_snd).abs
  obtain ⟨δ, hδ, hsub⟩ := exists_sublevel_subset hc hG fun a (ha : |_| ≤ (0 : ℝ)) => by
    have he : spacePoint a.2 ∈ equator :=
      ⟨spacePoint_mem_roundSphere _, abs_nonpos_iff.1 ha⟩
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ (K.preservesAt_rim a.1 a.2 he).bijective_mfderiv
    filter_upwards [(isOpen_lt contMDiff_spacePoint.continuous.snd.snd.abs
      continuous_const).mem_nhds (show |(spacePoint a.2).2.2| < K.width by
        rw [he.2, abs_zero]; exact K.width_mem.1)] with y hy
    exact (K.contMDiffAt_rim a.1 _ ⟨spacePoint_mem_roundSphere _, hy⟩).comp y
      (contMDiff_spacePoint _)
  exact ⟨min δ K.width, lt_min hδ K.width_mem.1, min_le_right _ _, fun i x hx =>
    hsub (show (i, x) ∈ {a : Fin P.num × S2 | |(spacePoint a.2).2.2| < δ} from
      lt_of_lt_of_le hx (min_le_left _ _))⟩

include K

theorem eq_or_identified_of_glue_eq (h : IsFolded P glue) {s s' : S.surface.carrier}
    (hs : s ∉ P.openCaps) (hs' : s' ∉ P.openCaps) (e : glue s = glue s') :
    s = s' ∨ P.Identified s s' := by
  have hrim : ∀ {s : S.surface.carrier}, s ∈ P.closedCaps → s ∉ P.openCaps →
      ∃ i b, ∃ p ∈ equator, P.cap i b p = s ∧ glue s = K.rim i p := by
    intro s hs hso
    obtain ⟨i, b, p, hp, hps⟩ := P.exists_of_mem_closedCaps hs
    have hz : p.2.2 = 0 := by
      by_contra hn
      exact hso (ArcPairs.openCaps_iff.2 ⟨i, b, p, hp, hn, hps⟩)
    refine ⟨i, b, p, ⟨hp.1, hz⟩, hps, ?_⟩
    rw [← hps]
    exact K.glue_cap i b p ⟨hp.1, by rw [hz, abs_zero]; exact K.width_mem.1⟩ (by simp [hz])
  by_cases hc : s ∈ P.closedCaps <;> by_cases hc' : s' ∈ P.closedCaps
  · obtain ⟨i, b, p, hp, rfl, e1⟩ := hrim hc hs
    obtain ⟨j, c, q, hq, rfl, e2⟩ := hrim hc' hs'
    obtain ⟨rfl, rfl⟩ := K.rim_injective i j p hp q hq (e1.symm.trans (e.trans e2))
    rcases eq_or_ne b c with rfl | hbc
    · exact Or.inl rfl
    · refine Or.inr ?_
      have hpb : p ∈ hemisphere b := ⟨hp.1, by simp [hp.2]⟩
      have hf : flipZ p = p := Prod.ext rfl (Prod.ext rfl (by simp [flipZ, hp.2]))
      have := ArcPairs.identified_cap (P := P) (i := i) hpb
      rwa [hf, show (!b) = c by cases b <;> cases c <;> simp_all] at this
  · obtain ⟨i, b, p, hp, rfl, e1⟩ := hrim hc hs
    exact absurd (e.symm.trans e1) (K.glue_ne_rim i p hp s' hc')
  · obtain ⟨i, b, p, hp, rfl, e1⟩ := hrim hc' hs'
    exact absurd (e.trans e1) (K.glue_ne_rim i p hp s hc)
  · exact Or.inl (h.injOn hc hc' e)

theorem glued_atTop_eq_iff (h : IsFolded P glue) {s s' : S.surface.carrier}
    (hs : s ∉ P.openCaps) (hs' : s' ∉ P.openCaps) :
    P.glued (atTop s) = P.glued (atTop s') ↔ glue s = glue s' := by
  constructor
  · intro e
    rcases P.glued_eq_iff.1 e with e | ⟨-, -, e⟩
    · rw [show s = s' from congrArg Prod.snd e]
    obtain ⟨i, p, hp, hc⟩ := (e : P.Identified s s')
    have hz : p.2.2 = 0 := by
      by_contra hn
      rcases hc with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hs (ArcPairs.openCaps_iff.2 ⟨i, true, p, hp, hn, h1.symm⟩)
      · exact hs' (ArcPairs.openCaps_iff.2 ⟨i, true, p, hp, hn, h1.symm⟩)
    have hf : flipZ p = p := Prod.ext rfl (Prod.ext rfl (by simp [flipZ, hz]))
    have hg : ∀ b, glue (P.cap i b p) = K.rim i p := fun b =>
      K.glue_cap i b p ⟨hp.1, by rw [hz, abs_zero]; exact K.width_mem.1⟩ (by simp [hz])
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hf, hg, hg]
  · intro e
    refine P.glued_eq_iff.2 ?_
    rcases K.eq_or_identified_of_glue_eq h hs hs' e with rfl | e
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl, e⟩

/-- A chosen point of the top over a point of the glued surface. -/
def topPreimage (h : IsFolded P glue) (t : T.surface.carrier) : S.surface.carrier :=
  (h.surj t).choose

/-- The glued surface as the top of the glued cylinder. -/
def topEnd (h : IsFolded P glue) (t : T.surface.carrier) : P.Glued :=
  P.glued (atTop (topPreimage h t))

theorem topEnd_glue (h : IsFolded P glue) {s : S.surface.carrier} (hs : s ∉ P.openCaps) :
    topEnd h (glue s) = P.glued (atTop s) :=
  (K.glued_atTop_eq_iff h (h.surj (glue s)).choose_spec.1 hs).2 (h.surj (glue s)).choose_spec.2

theorem topEnd_injective (h : IsFolded P glue) : Injective (topEnd (T := T) h) := fun t t' e => by
  rw [← (h.surj t).choose_spec.2, ← (h.surj t').choose_spec.2]
  exact (K.glued_atTop_eq_iff h (h.surj t).choose_spec.1 (h.surj t').choose_spec.1).1 e

theorem cap_notMem_openCaps {i : Fin P.num} {b : Bool} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ sphereCap K.width b) (hb : side b * p.2.2 ≤ 0) : P.cap i b p ∉ P.openCaps := by
  intro ho
  obtain ⟨hm, he⟩ := K.cap_mem i b p hp
  have h := K.height_pos_of_mem_openCaps hm ho
  rw [height, he] at h
  linarith

theorem height_cap {i : Fin P.num} {b : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ sphereCap K.width b) :
    K.height i b (P.cap i b p) = side b * p.2.2 := by
  rw [height, (K.cap_mem i b p hp).2]

/-- The seam coordinate of a band point is that of its point on the top. -/
theorem seamInv_atTop {i : Fin P.num} {b : Bool} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ equatorialAnnulus K.width) (hb : side b * p.2.2 ≤ 0) :
    atTop (P.cap i b p) ∈ K.seamZone i b ∧ K.seamInv i b (atTop (P.cap i b p)) = bandCoord p := by
  have hp' := equatorialAnnulus_subset_sphereCap _ b hp
  have hm := K.cap_mem i b p hp'
  have hh := K.height_cap (i := i) hp'
  have hr : radius (side b * p.2.2, 0) = -(side b * p.2.2) := by
    rw [radius]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hb]
  refine ⟨⟨hm.1, ?_⟩, ?_⟩
  · show radius (K.height i b (P.cap i b p), 1 - 1) < K.width
    rw [hh, sub_self, hr, ← abs_of_nonpos hb, abs_side_mul]
    exact hp.2
  · show seamCoord (halveAngle b (K.height i b (P.cap i b p), 1 - 1))
      (‖planePart (K.coord i b (P.cap i b p))‖⁻¹ • planePart (K.coord i b (P.cap i b p))) = _
    rw [hh, sub_self, hm.2, halveAngle, hr, quadrantSign_eq_side]
    simp only [neg_add_cancel, mul_zero, zero_div, Real.sqrt_zero]
    rw [show -(side b * p.2.2) * (-(side b * p.2.2) - side b * p.2.2) / 2 =
      (-(side b * p.2.2)) ^ 2 by ring, Real.sqrt_sq (by linarith), mul_neg, side_mul_side_mul]
    simp only [seamCoord, bandCoord, bandPlane, ← sub_eq_add_neg]

theorem bandCoord_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ equatorialAnnulus K.width) :
    bandCoord p ∈ seamDomain K.width := by
  have hz : |p.2.2| < 1 := hp.2.trans_le (K.width_le_half.trans (by norm_num))
  show radius (halfLineCoord (halfLineMk 0), ‖bandPlane p‖ - 1) < K.width
  rw [halfLineCoord_mk_of_nonneg le_rfl, (norm_bandPlane hp.1 hz).1, sub_sub_cancel_left, radius]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, neg_sq]
  rw [Real.sqrt_sq_eq_abs]
  exact hp.2

/-- The top end of a band is read by the seam coordinates. -/
theorem topEnd_rim (h : IsFolded P glue) {i : Fin P.num} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ equatorialAnnulus K.width) :
    topEnd h (K.rim i p) = K.seamQ i (bandCoord p) := by
  obtain ⟨b, hb⟩ := exists_side_mul_nonneg (-p.2.2)
  rw [mul_neg, neg_nonneg] at hb
  obtain ⟨hz, he⟩ := K.seamInv_atTop (i := i) hp hb
  obtain ⟨h1, h2, h3, -⟩ := K.seamInv_mem hz
  rw [← K.glue_cap i b p hp hb,
    K.topEnd_glue h (K.cap_notMem_openCaps (equatorialAnnulus_subset_sphereCap _ b hp) hb),
    ← he, K.seamQ_eq h1 h2, h3]

/-- The bands are disjoint and embedded. -/
theorem band_injective (h : IsFolded P glue) {i j : Fin P.num} {x y : S2}
    (hx : |(spacePoint x).2.2| < K.width) (hy : |(spacePoint y).2.2| < K.width)
    (e : K.rim i (spacePoint x) = K.rim j (spacePoint y)) : i = j ∧ x = y := by
  have hx' : spacePoint x ∈ equatorialAnnulus K.width := ⟨spacePoint_mem_roundSphere x, hx⟩
  have hy' : spacePoint y ∈ equatorialAnnulus K.width := ⟨spacePoint_mem_roundSphere y, hy⟩
  have e' : K.seamQ i (bandCoord (spacePoint x)) = K.seamQ j (bandCoord (spacePoint y)) := by
    rw [← K.topEnd_rim h hx', ← K.topEnd_rim h hy', e]
  obtain ⟨h1, h2⟩ := K.seamQ_injective (K.bandCoord_mem hx') (K.bandCoord_mem hy') e'
  have hone : K.width ≤ 1 := K.width_le_half.trans (by norm_num)
  refine ⟨h1, ?_⟩
  rw [← bandPoint_bandPlane (hx.trans_le hone), ← bandPoint_bandPlane (hy.trans_le hone),
    show bandPlane (spacePoint x) = bandPlane (spacePoint y) from congrArg Prod.snd h2]

end CapCharts

end DefectTQFT.FRS

end
