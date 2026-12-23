/-
The edge between two disk-leaves as a clasper for a link of a link pattern.
-/
import Canon.Lemmas.Clasper.BandEnd
import Canon.Topology.Knot.Clasper.Basic
import Canon.Topology.Knot.Clasper.BandKit
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The edge between two disk-leaves over a link pattern

The library has two families of claspers: the graph claspers `Clasper.GraphClasper o γ` for a
subset `γ` of a manifold, whose pieces are subsets fitted together by an atlas of star charts,
and the claspers `Clasper γ` for a link `γ` of a link pattern, whose pieces are parametrised by
the round disc, the round annulus and the square.  This file builds one surface in both: the
edge between two disk-leaves `Clasper.edgeTree` of the first family is, for a link in standard
position, also a clasper of the second family, with the same disk-leaves and the same edge.

## Main definitions

* `Clasper.discHomeo`: a homeomorphism of the plane which maps the standard disc onto the closed
  unit disc.
* `Clasper.edgeBand`: the standard band as a smooth band.
* `Clasper.patternEdge γ hγ`: the edge between two disk-leaves as a clasper for the link `γ` of
  a link pattern on `ℝ × ℂ`.
* `Clasper.rectLink`: a rectangular loop which runs once through each of the two disk-leaves, as
  a link of a link pattern.
* `Clasper.freeLink`: the empty link of `ℝ × ℂ`.

## Main results

* `Clasper.range_patternEdge_piece`, `Clasper.range_patternEdge_band`: the disk-leaves and the
  edge of `Clasper.patternEdge` are those of `Clasper.edgeTree`.
* `Clasper.mem_range_rectLink_iff`, `Clasper.stdFlip_mem_range_rectLink_iff`: the rectangular
  loop meets the chart domain of each disk-leaf in the vertical segment over its centre.
-/

open Set unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### The standard disc as an image of the round disc -/

/-- The standard disc as a subset of the plane. -/
def planeDisc : Set ℂ := {ζ | ((0 : ℝ), ζ) ∈ stdDisc}

/-- The standard disc is convex. -/
theorem convex_planeDisc : Convex ℝ planeDisc :=
  convex_stdDisc.linear_preimage (LinearMap.inr ℝ ℝ ℂ)

/-- The standard disc is closed. -/
theorem isClosed_planeDisc : IsClosed planeDisc :=
  isCompact_stdDisc.isClosed.preimage (by fun_prop)

/-- The standard disc lies in the closed disc of radius `29/10`. -/
theorem planeDisc_subset_closedBall : planeDisc ⊆ Metric.closedBall 0 (29 / 10) :=
  fun _ hζ => mem_closedBall_zero_iff.2 hζ.2.1

/-- The open disc of radius `2` lies in the standard disc. -/
theorem ball_subset_planeDisc : Metric.ball (0 : ℂ) 2 ⊆ planeDisc := fun ζ hζ => by
  rw [mem_ball_zero_iff] at hζ
  refine ⟨rfl, hζ.le.trans (by norm_num), fun k => ?_⟩
  calc ((starRingEnd ℂ) (slotDir k) * ζ).re
      ≤ ‖(starRingEnd ℂ) (slotDir k) * ζ‖ := Complex.re_le_norm _
    _ = ‖ζ‖ := by rw [norm_mul, Complex.norm_conj, norm_slotDir, one_mul]
    _ ≤ 2 := hζ.le

/-- The points of the standard disc have real part at most `2`. -/
theorem re_le_two_of_mem_planeDisc {ζ : ℂ} (h : ζ ∈ planeDisc) : ζ.re ≤ 2 := by
  have h2 := h.2.2 0
  rwa [slotDir_zero, map_one, one_mul] at h2

/-- The interior points of the standard disc have real part less than `2`. -/
theorem re_lt_two_of_mem_interior_planeDisc {ζ : ℂ} (h : ζ ∈ interior planeDisc) : ζ.re < 2 := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior ζ h
  have hm : ζ + ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball ζ ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have h2 := re_le_two_of_mem_planeDisc (interior_subset (hb hm))
  rw [Complex.add_re, Complex.ofReal_re] at h2
  linarith

/-- There is a homeomorphism of the plane which maps the standard disc onto the closed unit
disc, its interior onto the open unit disc and its boundary onto the unit circle. -/
theorem exists_discHomeo : ∃ h : ℂ ≃ₜ ℂ, h '' interior planeDisc = Metric.ball 0 1 ∧
    h '' planeDisc = Metric.closedBall 0 1 ∧ h '' frontier planeDisc = Metric.sphere 0 1 := by
  have h := exists_homeomorph_image_interior_closure_frontier_eq_unitBall convex_planeDisc
    ⟨0, interior_maximal ball_subset_planeDisc Metric.isOpen_ball
      (Metric.mem_ball_self (by norm_num))⟩
    (Metric.isBounded_closedBall.subset planeDisc_subset_closedBall)
  rwa [isClosed_planeDisc.closure_eq] at h

/-- A homeomorphism of the plane which maps the standard disc onto the closed unit disc. -/
def discHomeo : ℂ ≃ₜ ℂ := exists_discHomeo.choose

/-- The parametrisation of the standard disc by the closed unit disc takes its values in the
standard disc. -/
theorem discHomeo_symm_mem_planeDisc {z : ℂ} (hz : ‖z‖ ≤ 1) : discHomeo.symm z ∈ planeDisc := by
  have h : z ∈ discHomeo '' planeDisc := by
    rw [discHomeo, exists_discHomeo.choose_spec.2.1]
    exact mem_closedBall_zero_iff.2 hz
  obtain ⟨ζ, hζ, rfl⟩ := h
  rwa [Homeomorph.symm_apply_apply]

/-- The standard disc goes into the closed unit disc. -/
theorem norm_discHomeo_le {ζ : ℂ} (hζ : ζ ∈ planeDisc) : ‖discHomeo ζ‖ ≤ 1 := by
  have h : discHomeo ζ ∈ discHomeo '' planeDisc := mem_image_of_mem _ hζ
  rw [discHomeo, exists_discHomeo.choose_spec.2.1] at h
  exact mem_closedBall_zero_iff.1 h

/-- The open disc of radius `2` goes into the open unit disc. -/
theorem norm_discHomeo_lt {ζ : ℂ} (hζ : ‖ζ‖ < 2) : ‖discHomeo ζ‖ < 1 := by
  have hi : ζ ∈ interior planeDisc :=
    interior_maximal ball_subset_planeDisc Metric.isOpen_ball (mem_ball_zero_iff.2 hζ)
  have h : discHomeo ζ ∈ discHomeo '' interior planeDisc := mem_image_of_mem _ hi
  rw [discHomeo, exists_discHomeo.choose_spec.1] at h
  exact mem_ball_zero_iff.1 h

/-- The points of the standard disc with real part `2`, those of the chord along which the
standard band is attached, go onto the unit circle. -/
theorem norm_discHomeo_eq_one {ζ : ℂ} (hζ : ζ ∈ planeDisc) (hre : ζ.re = 2) :
    ‖discHomeo ζ‖ = 1 := by
  have hf : ζ ∈ frontier planeDisc :=
    ⟨subset_closure hζ, fun hi => (re_lt_two_of_mem_interior_planeDisc hi).ne hre⟩
  have h : discHomeo ζ ∈ discHomeo '' frontier planeDisc := mem_image_of_mem _ hf
  rw [discHomeo, exists_discHomeo.choose_spec.2.2] at h
  exact mem_sphere_zero_iff_norm.1 h

/-- A point of the plane with real part `2` and imaginary part at most `21/10` in absolute value
lies in the standard disc. -/
theorem mem_planeDisc_of_re_eq_two {ζ : ℂ} (hre : ζ.re = 2) (him : |ζ.im| ≤ 21 / 10) :
    ζ ∈ planeDisc := by
  have h := slotRot_mem_stdDisc_of_mem_stdChord 0 (q := ((0 : ℝ), ζ)) ⟨rfl, hre, him⟩
  rwa [slotRot_zero] at h

/-! ### The charts of the two disk-leaves -/

/-- The chart of the disk-leaf `c` of the edge between two disk-leaves: the identity for the
first and the half turn of the band for the second. -/
def edgeChart (c : Fin 2) (p : ℝ × ℂ) : ℝ × ℂ := if c = 0 then p else (p.1, 26 / 5 - p.2)

/-- The charts of `Clasper.edgeTree` are the maps `Clasper.edgeChart`. -/
theorem exChart_eq_edgeChart (c : Fin 2) : exChart (Sum.inr (Sum.inl c)) = edgeChart c := by
  funext p
  fin_cases c
  · simp [exChart, edgeChart]
  · simp [exChart, edgeChart, stdFlip_false]

/-- The charts are continuous. -/
theorem continuous_edgeChart (c : Fin 2) : Continuous (edgeChart c) := by
  unfold edgeChart
  split_ifs <;> fun_prop

/-- The charts are injective. -/
theorem edgeChart_injective (c : Fin 2) : Function.Injective (edgeChart c) := by
  intro p q h
  unfold edgeChart at h
  split_ifs at h
  · exact h
  · simp only [Prod.mk.injEq, sub_right_inj] at h
    exact Prod.ext h.1 h.2

/-! ### The standard band as a smooth band -/

/-- The affine map of the plane onto the plane of height `0` which carries the unit square
onto the standard band: `(s, t) ↦ (0, 2 + 6 s / 5 + i (21 t / 5 - 21/10))`. -/
def edgeBandPlane (q : ℝ × ℝ) : ℝ × ℂ :=
  (0, (2 + 6 / 5 * q.1) • (1 : ℂ) + (21 / 5 * q.2 - 21 / 10) • Complex.I)

/-- The real part of a point of the band. -/
theorem edgeBandPlane_re (q : ℝ × ℝ) : (edgeBandPlane q).2.re = 2 + 6 / 5 * q.1 := by
  simp [edgeBandPlane]

/-- The imaginary part of a point of the band. -/
theorem edgeBandPlane_im (q : ℝ × ℝ) : (edgeBandPlane q).2.im = 21 / 5 * q.2 - 21 / 10 := by
  simp [edgeBandPlane]

/-- The coordinates of the band, read off a point of the plane of height `0`. -/
def edgeBandInv (p : ℝ × ℂ) : ℝ × ℝ :=
  ((Complex.reCLM p.2 - 2) * (5 / 6), (Complex.imCLM p.2 + 21 / 10) * (5 / 21))

/-- The coordinates of a point of the band are its coordinates. -/
theorem edgeBandInv_edgeBandPlane (q : ℝ × ℝ) : edgeBandInv (edgeBandPlane q) = q := by
  refine Prod.ext ?_ ?_
  · show ((edgeBandPlane q).2.re - 2) * (5 / 6) = q.1
    rw [edgeBandPlane_re]
    ring
  · show ((edgeBandPlane q).2.im + 21 / 10) * (5 / 21) = q.2
    rw [edgeBandPlane_im]
    ring

/-- The map onto the band is smooth. -/
theorem contDiff_edgeBandPlane : ContDiff ℝ ∞ edgeBandPlane := by
  unfold edgeBandPlane
  fun_prop

/-- The map onto the band has injective derivative. -/
theorem fderiv_edgeBandPlane_injective (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ edgeBandPlane q) := by
  have hg : HasFDerivAt edgeBandPlane (fderiv ℝ edgeBandPlane q) q :=
    (contDiff_edgeBandPlane.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hr : DifferentiableAt ℝ edgeBandInv (edgeBandPlane q) := by
    unfold edgeBandInv
    fun_prop
  have hid : HasFDerivAt (edgeBandInv ∘ edgeBandPlane) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := by
    rw [show edgeBandInv ∘ edgeBandPlane = id from funext edgeBandInv_edgeBandPlane]
    exact hasFDerivAt_id q
  have he := (hr.hasFDerivAt.comp q hg).unique hid
  intro v w hvw
  have hv : ∀ u, fderiv ℝ edgeBandInv (edgeBandPlane q) (fderiv ℝ edgeBandPlane q u) = u :=
    fun u => DFunLike.congr_fun he u
  rw [← hv v, ← hv w, hvw]

/-- The standard band as a smooth band: the unit square carried onto it by
`Clasper.edgeBandPlane`. -/
def edgeBand : EmbeddedBand 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) :=
  SmoothBandKit.ofPlaneMap edgeBandPlane (fun _ => contDiff_edgeBandPlane.contDiffAt)
    (fun _ => fderiv_edgeBandPlane_injective _) fun p q h => by
      have h2 := congrArg edgeBandInv h
      simp only [Function.comp_apply, edgeBandInv_edgeBandPlane] at h2
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h2)) (Subtype.ext (congrArg Prod.snd h2))

/-- The points of the smooth band. -/
theorem edgeBand_apply (p : I × I) :
    edgeBand.toFun p = edgeBandPlane ((p.1 : ℝ), (p.2 : ℝ)) := rfl

/-- The smooth band lies in the standard band. -/
theorem edgeBand_mem_stdBand (p : I × I) : edgeBand.toFun p ∈ stdBand := by
  have h1 := p.1.2.1
  have h2 := p.1.2.2
  have h3 := p.2.2.1
  have h4 := p.2.2.2
  rw [edgeBand_apply]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [edgeBandPlane_re]
    show 2 ≤ 2 + 6 / 5 * (p.1 : ℝ)
    linarith
  · rw [edgeBandPlane_re]
    show 2 + 6 / 5 * (p.1 : ℝ) ≤ 16 / 5
    linarith
  · rw [edgeBandPlane_im, abs_le]
    show -(21 / 10) ≤ 21 / 5 * (p.2 : ℝ) - 21 / 10 ∧ 21 / 5 * (p.2 : ℝ) - 21 / 10 ≤ 21 / 10
    constructor <;> linarith

/-- The smooth band is the standard band. -/
theorem range_edgeBand : range edgeBand.toFun = stdBand := by
  refine Subset.antisymm (range_subset_iff.2 edgeBand_mem_stdBand) fun p hp => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hp
  rw [abs_le] at h4
  refine ⟨(⟨(p.2.re - 2) * (5 / 6), by constructor <;> linarith⟩,
    ⟨(p.2.im + 21 / 10) * (5 / 21), by constructor <;> linarith⟩), ?_⟩
  rw [edgeBand_apply]
  refine Prod.ext h1.symm (Complex.ext ?_ ?_)
  · rw [edgeBandPlane_re]
    show 2 + 6 / 5 * ((p.2.re - 2) * (5 / 6)) = p.2.re
    ring
  · rw [edgeBandPlane_im]
    show 21 / 5 * ((p.2.im + 21 / 10) * (5 / 21)) - 21 / 10 = p.2.im
    ring

/-! ### The clasper -/

/-- The disc number `c` of the edge between two disk-leaves, pushed to the height `t` and
parametrised through the closed unit disc. -/
def edgePieceFun (c : Fin 2) (t : ℝ) (z : ℂ) : ℝ × ℂ := edgeChart c (t, discHomeo.symm z)

/-- The parametrised discs are continuous in the height and the point. -/
theorem continuous_edgePieceFun (c : Fin 2) :
    Continuous fun q : ℝ × ℂ => edgePieceFun c q.1 q.2 :=
  (continuous_edgeChart c).comp (continuous_fst.prodMk (discHomeo.symm.continuous.comp
    continuous_snd))

/-- The parametrised discs are injective in the height and the point. -/
theorem edgePieceFun_injective (c : Fin 2) {t t' : ℝ} {z z' : ℂ}
    (h : edgePieceFun c t z = edgePieceFun c t' z') : t = t' ∧ z = z' := by
  have h2 := edgeChart_injective c h
  exact ⟨congrArg Prod.fst h2, discHomeo.symm.injective (congrArg Prod.snd h2)⟩

/-- The parametrised disc at height `0` lies in the disk-leaf. -/
theorem edgePieceFun_zero_mem (c : Fin 2) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    edgePieceFun c 0 z ∈ exChart (Sum.inr (Sum.inl c)) '' stdDisc := by
  rw [exChart_eq_edgeChart]
  exact ⟨_, discHomeo_symm_mem_planeDisc hz, rfl⟩

section PatternEdge

variable {P : LinkPattern 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)} (γ : P.Link)
  (hγ : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ range γ.toFun ↔ p.2 ∈ F)

/-- The edge between two disk-leaves as a clasper for a link `γ` of a link pattern on `ℝ × ℂ`
in standard position: the two disk-leaves and the edge of `Clasper.edgeTree`, the discs
parametrised by the closed unit disc and the band by the unit square. -/
def patternEdge : Clasper γ where
  Constituent := Fin 2
  kind _ := .diskLeaf
  Edge := Unit
  target x := if x.2 then 1 else 0
  piece c := ⟨fun z => edgePieceFun c 0 z,
    (continuous_edgePieceFun c).comp (continuous_const.prodMk continuous_subtype_val)⟩
  piece_tame c := ⟨⟨fun q => edgePieceFun c ((q.2 : ℝ) - 1 / 2) q.1,
      (continuous_edgePieceFun c).comp (((continuous_subtype_val.comp continuous_snd).sub
        continuous_const).prodMk (continuous_subtype_val.comp continuous_fst))⟩, by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    obtain ⟨h1, h2⟩ := edgePieceFun_injective c h
    exact Prod.ext (Subtype.ext h2) (Subtype.ext (by linarith)), fun z => by
    show edgePieceFun c ((1 / 2 : ℝ) - 1 / 2) z = edgePieceFun c 0 z
    rw [sub_self]⟩
  band _ := edgeBand
  piece_injective := by
    rintro ⟨c, z⟩ ⟨c', z'⟩ h
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have hz' : ‖(z' : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z'.2
    have h1 := re_le_two_of_mem_planeDisc (discHomeo_symm_mem_planeDisc hz)
    have h2 := re_le_two_of_mem_planeDisc (discHomeo_symm_mem_planeDisc hz')
    have h' : edgePieceFun c 0 z = edgePieceFun c' 0 z' := h
    fin_cases c <;> fin_cases c'
    · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (edgePieceFun_injective _ h').2))
    · have h3 := congrArg (fun p : ℝ × ℂ => p.2.re) h'
      simp only [edgePieceFun, edgeChart, Fin.zero_eta, Fin.mk_one, if_true, one_ne_zero,
        if_false, Complex.sub_re] at h3
      norm_num at h3
      linarith
    · have h3 := congrArg (fun p : ℝ × ℂ => p.2.re) h'
      simp only [edgePieceFun, edgeChart, Fin.zero_eta, Fin.mk_one, if_true, one_ne_zero,
        if_false, Complex.sub_re] at h3
      norm_num at h3
      linarith
    · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (edgePieceFun_injective _ h').2))
  band_injective := by
    rintro ⟨⟨⟩, p⟩ ⟨⟨⟩, q⟩ h
    exact Prod.ext rfl (edgeBand.isEmbedding.injective h)
  end_mem e b t := by
    have ht1 := t.2.1
    have ht2 := t.2.2
    cases b
    · have hre : (edgeBand.toFun (0, t)).2.re = 2 := by
        rw [edgeBand_apply, edgeBandPlane_re]
        simp
      have hm : (edgeBand.toFun (0, t)).2 ∈ planeDisc :=
        mem_planeDisc_of_re_eq_two hre (edgeBand_mem_stdBand (0, t)).2.2.2
      refine ⟨⟨discHomeo (edgeBand.toFun (0, t)).2,
        mem_closedBall_zero_iff.2 (norm_discHomeo_le hm)⟩, norm_discHomeo_eq_one hm hre, ?_⟩
      show edgeChart 0 (0, discHomeo.symm (discHomeo (edgeBand.toFun (0, t)).2)) = _
      rw [Homeomorph.symm_apply_apply]
      exact Prod.ext (edgeBand_mem_stdBand (0, t)).1.symm rfl
    · have hre : ((26 / 5 : ℂ) - (edgeBand.toFun (1, t)).2).re = 2 := by
        rw [Complex.sub_re, edgeBand_apply, edgeBandPlane_re]
        norm_num
      have him : |((26 / 5 : ℂ) - (edgeBand.toFun (1, t)).2).im| ≤ 21 / 10 := by
        have h := (edgeBand_mem_stdBand (1, t)).2.2.2
        rw [Complex.sub_im]
        norm_num
        exact h
      have hm := mem_planeDisc_of_re_eq_two hre him
      refine ⟨⟨discHomeo ((26 / 5 : ℂ) - (edgeBand.toFun (1, t)).2),
        mem_closedBall_zero_iff.2 (norm_discHomeo_le hm)⟩, norm_discHomeo_eq_one hm hre, ?_⟩
      show edgeChart 1 (0, discHomeo.symm (discHomeo ((26 / 5 : ℂ) - (edgeBand.toFun (1, t)).2)))
        = _
      rw [Homeomorph.symm_apply_apply]
      refine Prod.ext (edgeBand_mem_stdBand (1, t)).1.symm ?_
      simp [edgeChart]
  band_meets e p c z h := by
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h1 := re_le_two_of_mem_planeDisc (discHomeo_symm_mem_planeDisc hz)
    have h' : edgeBand.toFun p = edgePieceFun c 0 z := h
    have h3 := congrArg (fun q : ℝ × ℂ => q.2.re) h'
    have hp1 := p.1.2.1
    have hp2 := p.1.2.2
    simp only [edgeBand_apply, edgeBandPlane_re] at h3
    fin_cases c
    · simp only [edgePieceFun, edgeChart, Fin.zero_eta, if_true] at h3
      exact Or.inl ⟨Subtype.ext (by show (p.1 : ℝ) = 0; linarith), rfl⟩
    · simp only [edgePieceFun, edgeChart, Fin.mk_one, one_ne_zero, if_false,
        Complex.sub_re] at h3
      norm_num at h3
      exact Or.inr ⟨Subtype.ext (by show (p.1 : ℝ) = 1; linarith), rfl⟩
  mem_interior := by
    rw [ModelWithCorners.interior_eq_univ]
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  disjoint_link := by
    refine ⟨fun c z x h => absurd rfl h, fun e p x h => ?_⟩
    obtain ⟨F, hF, hiff⟩ := hγ 0
    have hb := edgeBand_mem_stdBand p
    have hd : edgeBand.toFun p ∈ diskLeafDomain := by
      obtain ⟨h1, h2, h3, h4⟩ := hb
      refine Or.inr ⟨by rw [h1]; simp, by linarith, by linarith, lt_of_le_of_lt h4 (by norm_num)⟩
    have hm : (edgeBand.toFun p).2 ∈ F := by
      refine (hiff _ hd).1 ?_
      rw [exChart_eq_edgeChart]
      exact ⟨x, h.symm⟩
    have hn := hF _ hm
    have hre := Complex.re_le_norm (edgeBand.toFun p).2
    linarith [hb.2.1]
  diskLeaf_meets c _ := by
    obtain ⟨F, hF, hiff⟩ := hγ c
    have key : ∀ z : Metric.closedBall (0 : ℂ) 1, (∃ x, edgePieceFun c 0 z = γ.toFun x) →
        discHomeo.symm (z : ℂ) ∈ F := by
      rintro z ⟨x, hx⟩
      have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
      have hd : ((0 : ℝ), discHomeo.symm (z : ℂ)) ∈ diskLeafDomain :=
        stdDisc_subset_diskLeafDomain (discHomeo_symm_mem_planeDisc hz)
      refine (hiff _ hd).1 ?_
      rw [exChart_eq_edgeChart]
      exact ⟨x, hx.symm⟩
    refine ⟨?_, fun z x hx => ?_⟩
    · refine ((F.finite_toSet.preimage (f := fun z : Metric.closedBall (0 : ℂ) 1 =>
        discHomeo.symm (z : ℂ)) ?_)).subset fun z hz => key z hz
      exact fun z _ z' _ h => Subtype.ext (discHomeo.symm.injective h)
    · have hm := key z ⟨x, hx⟩
      have h2 := norm_discHomeo_lt ((hF _ hm).trans (by norm_num))
      rw [Homeomorph.apply_symm_apply] at h2
      refine ⟨h2, ⟨fun q => edgePieceFun c ((q.2 : ℝ) - 1 / 2) q.1,
        (continuous_edgePieceFun c).comp (((continuous_subtype_val.comp continuous_snd).sub
          continuous_const).prodMk (continuous_subtype_val.comp continuous_fst))⟩,
        ?_, fun w => ?_, fun s => ?_⟩
      · rintro ⟨w, u⟩ ⟨w', u'⟩ h
        obtain ⟨h1, h2⟩ := edgePieceFun_injective c h
        exact Prod.ext (Subtype.ext h2) (Subtype.ext (by linarith))
      · show edgePieceFun c ((1 / 2 : ℝ) - 1 / 2) w = edgePieceFun c 0 w
        rw [sub_self]
      · have hd : (((s : ℝ) - 1 / 2), discHomeo.symm (z : ℂ)) ∈ diskLeafDomain :=
          Or.inl ⟨abs_lt.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩,
            (hF _ hm).trans (by norm_num)⟩
        have h3 := (hiff _ hd).2 hm
        rwa [exChart_eq_edgeChart] at h3
  card_ends c := by
    rw [Nat.card_eq_fintype_card]
    fin_cases c <;> rfl
  output c := absurd c.2 (by simp)
  target_output c := absurd c.2 (by simp)

/-- Both constituents of `Clasper.patternEdge` are disk-leaves. -/
theorem patternEdge_kind (c : (patternEdge γ hγ).Constituent) :
    (patternEdge γ hγ).kind c = .diskLeaf := rfl

/-- The disk-leaves of `Clasper.patternEdge` are those of `Clasper.edgeTree`. -/
theorem range_patternEdge_piece (c : Fin 2) :
    range ((patternEdge γ hγ).piece c) = exChart (Sum.inr (Sum.inl c)) '' stdDisc := by
  refine Subset.antisymm (range_subset_iff.2 fun z =>
    edgePieceFun_zero_mem c (mem_closedBall_zero_iff.1 z.2)) ?_
  rintro _ ⟨p, hp, rfl⟩
  have hm : p.2 ∈ planeDisc := by
    show ((0 : ℝ), p.2) ∈ stdDisc
    rw [← hp.1]
    exact hp
  refine ⟨⟨discHomeo p.2, mem_closedBall_zero_iff.2 (norm_discHomeo_le hm)⟩, ?_⟩
  show edgeChart c (0, discHomeo.symm (discHomeo p.2)) = _
  rw [Homeomorph.symm_apply_apply, exChart_eq_edgeChart, ← hp.1]

/-- The edge of `Clasper.patternEdge` is that of `Clasper.edgeTree`. -/
theorem range_patternEdge_band (e : (patternEdge γ hγ).Edge) :
    range ((patternEdge γ hγ).band e).toFun = stdBand :=
  range_edgeBand

end PatternEdge

/-! ### A link in standard position -/

/-- The pattern on `ℝ × ℂ` with one circle and no arcs. -/
def loopPattern : LinkPattern 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) where
  circles := Unit
  arcs := Empty
  endpoint e := e.1.elim
  endpoint_injective e := e.1.elim
  endpoint_mem e := e.1.elim

/-- The projection of the source of `Clasper.loopPattern` onto its one circle. -/
def loopProj : C(loopPattern.Source, Circle) :=
  ⟨Sum.elim (fun x => x.2) (fun x => x.1.elim),
    continuous_sum_dom.2 ⟨continuous_sigma fun _ => continuous_id, continuous_sigma (·.elim)⟩⟩

/-- The projection onto the circle is injective. -/
theorem loopProj_injective : Function.Injective loopProj := by
  rintro (⟨⟨⟩, ζ⟩ | ⟨a, _⟩) (⟨⟨⟩, ζ'⟩ | ⟨a', _⟩) h
  · cases h; rfl
  · exact a'.elim
  · exact a.elim
  · exact a.elim

/-- The rectangle `|Re w| ≤ 2`, `0 ≤ Im w ≤ 26/5` of the plane. -/
def loopRect : Set ℂ := Icc (-2 : ℝ) 2 ×ℂ Icc (0 : ℝ) (26 / 5)

/-- The rectangle is convex. -/
theorem convex_loopRect : Convex ℝ loopRect :=
  ((convex_Icc (-2 : ℝ) 2).linear_preimage Complex.reLm).inter
    ((convex_Icc (0 : ℝ) (26 / 5)).linear_preimage Complex.imLm)

/-- The boundary of the rectangle: its two horizontal and its two vertical sides. -/
theorem mem_frontier_loopRect {w : ℂ} : w ∈ frontier loopRect ↔
    (w.re ∈ Icc (-2 : ℝ) 2 ∧ (w.im = 0 ∨ w.im = 26 / 5)) ∨
      ((w.re = -2 ∨ w.re = 2) ∧ w.im ∈ Icc (0 : ℝ) (26 / 5)) := by
  rw [loopRect, Complex.frontier_reProdIm, closure_Icc, closure_Icc,
    frontier_Icc (by norm_num), frontier_Icc (by norm_num)]
  simp only [mem_union, Complex.mem_reProdIm, mem_insert_iff, mem_singleton_iff]

/-- There is a homeomorphism of the plane which maps the boundary of the rectangle onto the unit
circle. -/
theorem exists_loopHomeo : ∃ h : ℂ ≃ₜ ℂ, h '' frontier loopRect = Metric.sphere 0 1 := by
  have hi : (interior loopRect).Nonempty := by
    rw [loopRect, Complex.interior_reProdIm, interior_Icc, interior_Icc]
    refine ⟨⟨0, 1⟩, ?_⟩
    rw [Complex.mem_reProdIm]
    constructor <;> constructor <;> norm_num
  obtain ⟨h, -, -, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_loopRect hi ((Metric.isBounded_Icc _ _).reProdIm (Metric.isBounded_Icc _ _))
  exact ⟨h, h3⟩

/-- A homeomorphism of the plane which maps the boundary of the rectangle onto the unit
circle. -/
def loopHomeo : ℂ ≃ₜ ℂ := exists_loopHomeo.choose

/-- The point of `ℝ × ℂ` at the height `Re w` over the point `Im w` of the real axis. -/
def loopEmbed (w : ℂ) : ℝ × ℂ := (w.re, (w.im : ℂ))

/-- The thickened loop: the circles of radius `1/2 + s` about `0` carried onto rectangles in the
plane `Im ζ = 0` and moved by `u - 1/2` along the imaginary axis. -/
def loopThick (x : Circle × I × I) : ℝ × ℂ :=
  ((loopHomeo.symm (((1 / 2 + (x.2.1 : ℝ) : ℝ) : ℂ) * (x.1 : ℂ))).re,
    ((loopHomeo.symm (((1 / 2 + (x.2.1 : ℝ) : ℝ) : ℂ) * (x.1 : ℂ))).im : ℂ) +
      (((x.2.2 : ℝ) - 1 / 2 : ℝ) : ℂ) * Complex.I)

/-- The thickened loop is continuous. -/
theorem continuous_loopThick : Continuous loopThick := by
  have h : Continuous fun x : Circle × I × I =>
      loopHomeo.symm (((1 / 2 + (x.2.1 : ℝ) : ℝ) : ℂ) * (x.1 : ℂ)) :=
    loopHomeo.symm.continuous.comp (by fun_prop)
  unfold loopThick
  exact (Complex.continuous_re.comp h).prodMk
    ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp h)).add (by fun_prop))

/-- The thickened loop is injective. -/
theorem loopThick_injective : Function.Injective loopThick := by
  rintro ⟨ζ, s, u⟩ ⟨ζ', s', u'⟩ h
  simp only [loopThick, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, add_zero, zero_add] at hre him
  have hw := loopHomeo.symm.injective (Complex.ext h1 hre)
  have hs1 := s.2.1
  have hs1' := s'.2.1
  have hn := congrArg norm hw
  rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)] at hn
  have hss : (s : ℝ) = s' := by linarith
  rw [hss] at hw
  have hne : (((1 / 2 + (s' : ℝ) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by linarith)
  exact Prod.ext (Circle.coe_inj.1 (mul_left_cancel₀ hne hw))
    (Prod.ext (Subtype.ext hss) (Subtype.ext (by linarith)))

/-- The loop: the unit circle carried onto the boundary of the rectangle in the plane
`Im ζ = 0`. -/
def loopFun (ζ : Circle) : ℝ × ℂ := loopEmbed (loopHomeo.symm (ζ : ℂ))

/-- The core of the thickened loop is the loop. -/
theorem loopThick_half (ζ : Circle) :
    loopThick (ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) =
      loopFun ζ := by
  simp only [loopThick, loopFun, loopEmbed]
  norm_num

/-- The rectangular loop in the plane `Im ζ = 0` of `ℝ × ℂ` through the points `(h, 0)` and
`(h, 26/5)` with `|h| ≤ 2`, a link of `Clasper.loopPattern`. -/
def rectLink : loopPattern.Link where
  toFun := ⟨fun x => loopFun (loopProj x), by
    have h : Continuous fun ζ : Circle => loopHomeo.symm (ζ : ℂ) :=
      loopHomeo.symm.continuous.comp (by fun_prop)
    unfold loopFun loopEmbed
    exact ((Complex.continuous_re.comp h).prodMk
      (Complex.continuous_ofReal.comp (Complex.continuous_im.comp h))).comp loopProj.continuous⟩
  toFun_boundaryPoint e := e.1.elim
  mem_interior _ _ := by rw [ModelWithCorners.interior_eq_univ]; trivial
  tame := ⟨⟨fun q => loopThick (loopProj q.1, q.2), continuous_loopThick.comp (by fun_prop)⟩,
    fun q q' hq => by
      have h' := loopThick_injective hq
      simp only [Prod.mk.injEq] at h'
      exact Prod.ext (loopProj_injective h'.1) h'.2,
    fun x => loopThick_half (loopProj x), fun e => e.1.elim⟩

/-- The loop is the boundary of the rectangle, in the plane `Im ζ = 0`. -/
theorem range_rectLink : range rectLink.toFun = loopEmbed '' frontier loopRect := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨loopHomeo.symm ((loopProj x : Circle) : ℂ), ?_, rfl⟩
    have h : ((loopProj x : Circle) : ℂ) ∈ loopHomeo '' frontier loopRect := by
      rw [loopHomeo, exists_loopHomeo.choose_spec]
      exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
    obtain ⟨w, hw, hw'⟩ := h
    rw [← hw', Homeomorph.symm_apply_apply]
    exact hw
  · rintro ⟨w, hw, rfl⟩
    have h : loopHomeo w ∈ Metric.sphere (0 : ℂ) 1 := by
      have h2 : loopHomeo w ∈ loopHomeo '' frontier loopRect := mem_image_of_mem _ hw
      rwa [loopHomeo, exists_loopHomeo.choose_spec] at h2
    refine ⟨Sum.inl ⟨(), ⟨loopHomeo w, h⟩⟩, ?_⟩
    show loopEmbed (loopHomeo.symm (loopHomeo w)) = loopEmbed w
    rw [Homeomorph.symm_apply_apply]

/-- The loop meets the chart domain of each of the two disk-leaves of the edge between two
disk-leaves in the vertical segment over the centre. -/
theorem edgeChart_mem_range_rectLink_iff (d : Fin 2) {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    edgeChart d p ∈ range rectLink.toFun ↔ p.2 = 0 := by
  rw [range_rectLink]
  have hh : |p.1| < 1 ∧ p.2.re < 7 / 2 := by
    rcases hp with ⟨h1, h2⟩ | ⟨h1, -, h3, -⟩
    · exact ⟨h1, lt_of_le_of_lt (Complex.re_le_norm _) (h2.trans (by norm_num))⟩
    · exact ⟨h1, h3⟩
  obtain ⟨hh1, hh2⟩ := hh
  rw [abs_lt] at hh1
  constructor
  · rintro ⟨w, hw, he⟩
    rw [mem_frontier_loopRect] at hw
    have he1 : w.re = (edgeChart d p).1 := congrArg Prod.fst he
    have he2 : (w.im : ℂ) = (edgeChart d p).2 := congrArg Prod.snd he
    fin_cases d
    · simp only [edgeChart, Fin.zero_eta, if_true] at he1 he2
      have him : w.im = p.2.re := by rw [← he2, Complex.ofReal_re]
      rcases hw with ⟨-, h0 | h0⟩ | ⟨h0 | h0, -⟩
      · rw [← he2, h0, Complex.ofReal_zero]
      · linarith
      · linarith
      · linarith
    · simp only [edgeChart, Fin.mk_one, one_ne_zero, if_false] at he1 he2
      have him : w.im = 26 / 5 - p.2.re := by
        have := congrArg Complex.re he2
        rw [Complex.ofReal_re, Complex.sub_re] at this
        rw [this]
        norm_num
      rcases hw with ⟨-, h0 | h0⟩ | ⟨h0 | h0, -⟩
      · linarith
      · have h3 : p.2 = 26 / 5 - (w.im : ℂ) := by rw [he2]; ring
        rw [h3, h0]
        push_cast
        ring
      · linarith
      · linarith
  · intro h0
    fin_cases d
    · refine ⟨⟨p.1, 0⟩, mem_frontier_loopRect.2 (Or.inl ⟨⟨by show -2 ≤ p.1; linarith,
        by show p.1 ≤ 2; linarith⟩, Or.inl rfl⟩), ?_⟩
      simp only [edgeChart, Fin.zero_eta, if_true, loopEmbed]
      exact Prod.ext rfl (by rw [h0]; rfl)
    · refine ⟨⟨p.1, 26 / 5⟩, mem_frontier_loopRect.2 (Or.inl ⟨⟨by show -2 ≤ p.1; linarith,
        by show p.1 ≤ 2; linarith⟩, Or.inr rfl⟩), ?_⟩
      simp only [edgeChart, Fin.mk_one, one_ne_zero, if_false, loopEmbed, h0, sub_zero]
      refine Prod.ext rfl ?_
      show ((26 / 5 : ℝ) : ℂ) = 26 / 5
      push_cast
      ring

/-- The loop meets the chart domain of the first disk-leaf in the vertical segment over its
centre. -/
theorem mem_range_rectLink_iff {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    p ∈ range rectLink.toFun ↔ p.2 = 0 :=
  edgeChart_mem_range_rectLink_iff 0 hp

/-- The loop meets the chart domain of the second disk-leaf in the vertical segment over its
centre. -/
theorem stdFlip_mem_range_rectLink_iff {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    stdFlip false p ∈ range rectLink.toFun ↔ p.2 = 0 := by
  rw [stdFlip_false]
  exact edgeChart_mem_range_rectLink_iff 1 hp

/-! ### The empty link -/

/-- The pattern on `ℝ × ℂ` without circles and arcs. -/
def freePattern : LinkPattern 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) where
  circles := Empty
  arcs := Empty
  endpoint e := e.1.elim
  endpoint_injective e := e.1.elim
  endpoint_mem e := e.1.elim

/-- The pattern without circles and arcs has an empty source. -/
instance isEmpty_freePattern_source : IsEmpty freePattern.Source :=
  ⟨fun x => by rcases x with ⟨c, _⟩ | ⟨a, _⟩; exacts [Empty.elim c, Empty.elim a]⟩

/-- The empty link of `ℝ × ℂ`. -/
def freeLink : freePattern.Link where
  toFun := ⟨isEmptyElim, continuous_iff_continuousAt.2 fun x => isEmptyElim x⟩
  toFun_boundaryPoint e := e.1.elim
  mem_interior x _ := isEmptyElim x
  tame := ⟨⟨fun x => isEmptyElim x.1, continuous_iff_continuousAt.2 fun x => isEmptyElim x.1⟩,
    fun x => isEmptyElim x.1, fun x => isEmptyElim x, fun e => e.1.elim⟩

/-- The empty link has no points. -/
theorem range_freeLink : range freeLink.toFun = ∅ := range_eq_empty _

/-- The empty link is in standard position for the two charts of the edge between two
disk-leaves. -/
theorem exChart_mem_range_freeLink (d : Fin 2) : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ range freeLink.toFun ↔ p.2 ∈ F :=
  ⟨∅, by simp, fun p _ => by simp [range_freeLink]⟩

end Clasper
