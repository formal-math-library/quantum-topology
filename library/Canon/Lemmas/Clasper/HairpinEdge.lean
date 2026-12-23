/-
The hairpin edge: an edge between two disk-leaves that lie above each other on the vertical axis
of `ℝ × ℂ`, and the squeezes of the heights.
-/
import Canon.Lemmas.Clasper.PushedEdge
import Canon.Lemmas.Clasper.DiskLeafCrossing

/-!
# The hairpin edge

The two disk-leaves of the standard edge lie side by side, so that no line crosses both.  The
hairpin map is a diffeomorphism of `ℝ × ℂ`, made of two shears, which lifts the second
disk-leaf to the height `6` and then moves it back over the first one, around the vertical
axis.  The image of the standard edge is a graph clasper for the vertical axis whose two
disk-leaves, at the heights `0` and `6`, are both crossed by the axis.

The squeeze at the time `t` multiplies the heights by `cos (2 π t)`.  It fixes the lower
disk-leaf and moves the upper one along the axis: down to the height `0` at the time `1/4`,
where its centre meets the centre of the lower one, further down to the height `-6`, and back.

## Main definitions and results

* `Clasper.vertAxis`: the vertical axis.
* `Clasper.hairpinMap`: the hairpin map.
* `Clasper.hairpinEdge`, `Clasper.hairpinEdge_spec`: the hairpin edge, a strict and simple tree
  clasper for the axis.
* `Clasper.fst_eq_of_mem_diskLeaf_hairpinEdge`, `Clasper.zero_mem_diskLeaf_hairpinEdge`,
  `Clasper.six_mem_diskLeaf_hairpinEdge`: the heights and the centres of its two disk-leaves.
* `Clasper.hairpinSqueeze`: the squeezes of the heights.
* `Clasper.exists_crossing_hairpinSqueeze`: at every time the image of each disk-leaf of the
  hairpin edge meets the axis in one point, the image of an interior point, and there are
  coordinates around it in which the image is a plane and the axis a line across it.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Clasper

/-! ### Three smooth steps -/

/-- A smooth function which vanishes up to `11/5` and equals `6` from `3` on: the height by which
the hairpin map lifts the points over the real part `x`. -/
def liftStep (x : ℝ) : ℝ := 6 * Real.smoothTransition ((x - 11 / 5) * (5 / 4))

/-- A smooth function which vanishes up to `5/2` and equals `26/5` from `7/2` on: the amount by
which the hairpin map moves the points of height `h` back along the real axis. -/
def backStep (h : ℝ) : ℝ := 26 / 5 * Real.smoothTransition (h - 5 / 2)

/-- A smooth function which vanishes up to `3/2` and from `9/2` on and equals `5` between `5/2`
and `7/2`: the amount by which the hairpin map moves the points of height `h` aside. -/
def sideBump (h : ℝ) : ℝ :=
  5 * Real.smoothTransition (h - 3 / 2) * Real.smoothTransition (9 / 2 - h)

/-- The first step is smooth. -/
theorem contDiff_liftStep : ContDiff ℝ ∞ liftStep :=
  contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const))

/-- The second step is smooth. -/
theorem contDiff_backStep : ContDiff ℝ ∞ backStep :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The bump is smooth. -/
theorem contDiff_sideBump : ContDiff ℝ ∞ sideBump :=
  (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The first step vanishes up to `11/5`. -/
theorem liftStep_of_le {x : ℝ} (h : x ≤ 11 / 5) : liftStep x = 0 := by
  unfold liftStep
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), mul_zero]

/-- The first step equals `6` from `3` on. -/
theorem liftStep_of_ge {x : ℝ} (h : 3 ≤ x) : liftStep x = 6 := by
  unfold liftStep
  rw [Real.smoothTransition.one_of_one_le (by nlinarith), mul_one]

/-- The second step vanishes up to `5/2`. -/
theorem backStep_of_le {h : ℝ} (hh : h ≤ 5 / 2) : backStep h = 0 := by
  unfold backStep
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The second step equals `26/5` from `7/2` on. -/
theorem backStep_of_ge {h : ℝ} (hh : 7 / 2 ≤ h) : backStep h = 26 / 5 := by
  unfold backStep
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The bump vanishes up to `3/2`. -/
theorem sideBump_of_le {h : ℝ} (hh : h ≤ 3 / 2) : sideBump h = 0 := by
  unfold sideBump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_mul]

/-- The bump vanishes from `9/2` on. -/
theorem sideBump_of_ge {h : ℝ} (hh : 9 / 2 ≤ h) : sideBump h = 0 := by
  unfold sideBump
  rw [Real.smoothTransition.zero_of_nonpos (x := 9 / 2 - h) (by linarith), mul_zero]

/-- The bump equals `5` between `5/2` and `7/2`. -/
theorem sideBump_mid {h : ℝ} (h1 : 5 / 2 ≤ h) (h2 : h ≤ 7 / 2) : sideBump h = 5 := by
  unfold sideBump
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_one]

/-! ### The hairpin map -/

/-- The vertical axis of `ℝ × ℂ`. -/
def vertAxis : Set (ℝ × ℂ) := {p | p.2 = 0}

/-- The curve of the first shear of the hairpin map: upwards, by the first step. -/
def liftCurve (x : ℝ) : ℝ × ℂ := (liftStep x, 0)

/-- The curve of the second shear of the hairpin map: back along the real axis by the second
step, and aside by the bump. -/
def backCurve (h : ℝ) : ℝ × ℂ := (0, (sideBump h : ℂ) * Complex.I - (backStep h : ℂ))

/-- The curve of the first shear is smooth. -/
theorem contDiff_liftCurve : ContDiff ℝ ∞ liftCurve :=
  contDiff_liftStep.prodMk contDiff_const

/-- The curve of the second shear is smooth. -/
theorem contDiff_backCurve : ContDiff ℝ ∞ backCurve :=
  contDiff_const.prodMk
    (((Complex.ofRealCLM.contDiff.comp contDiff_sideBump).mul contDiff_const).sub
      (Complex.ofRealCLM.contDiff.comp contDiff_backStep))

/-- The vectors of the first shear have real part `0`. -/
theorem reSnd_liftCurve (x : ℝ) : reSnd (liftCurve x) = 0 := by
  rw [reSnd_apply]
  simp [liftCurve]

/-- The vectors of the second shear have height `0`. -/
theorem fst_backCurve (h : ℝ) : ContinuousLinearMap.fst ℝ ℝ ℂ (backCurve h) = 0 := rfl

/-- The hairpin map: the shear that lifts the points over the real parts from `3` on by `6`,
followed by the shear that moves the points of the heights from `9/2` on back by `26/5` along
the real axis, passing the vertical axis on the side of the positive imaginary axis. -/
def hairpinMap : ℝ × ℂ → ℝ × ℂ :=
  shearAlong (ContinuousLinearMap.fst ℝ ℝ ℂ) backCurve ∘ shearAlong reSnd liftCurve

/-- The hairpin map in coordinates. -/
theorem hairpinMap_apply (p : ℝ × ℂ) :
    hairpinMap p = (p.1 + liftStep p.2.re,
      p.2 + ((sideBump (p.1 + liftStep p.2.re) : ℂ) * Complex.I -
        (backStep (p.1 + liftStep p.2.re) : ℂ))) := by
  refine Prod.ext ?_ ?_
  · simp [hairpinMap, shearAlong, liftCurve, backCurve, reSnd_apply]
  · simp [hairpinMap, shearAlong, liftCurve, backCurve, reSnd_apply]

/-- The hairpin map is a smooth map of the manifold `ℝ × ℂ`. -/
theorem contMDiff_hairpinMap : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ hairpinMap :=
  (contMDiff_shearAlong contDiff_backCurve).comp (contMDiff_shearAlong contDiff_liftCurve)

/-- The hairpin map is injective. -/
theorem injective_hairpinMap : Function.Injective hairpinMap :=
  (injective_shearAlong fst_backCurve).comp (injective_shearAlong reSnd_liftCurve)

/-- The hairpin map is a topological embedding. -/
theorem isEmbedding_hairpinMap : Topology.IsEmbedding hairpinMap :=
  (isEmbedding_shearAlong contDiff_backCurve.continuous fst_backCurve).comp
    (isEmbedding_shearAlong contDiff_liftCurve.continuous reSnd_liftCurve)

/-- The hairpin map preserves the standard orientation of `ℝ × ℂ`. -/
theorem preserves_hairpinMap : stdOr.Preserves stdOr hairpinMap := fun z =>
  Manifold.Orientation.PreservesAt.comp
    (preserves_shearAlong contDiff_backCurve fst_backCurve _)
    (preserves_shearAlong contDiff_liftCurve reSnd_liftCurve z)
    ((contMDiff_shearAlong contDiff_backCurve).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_shearAlong contDiff_liftCurve).contMDiffAt.mdifferentiableAt (by simp))

/-! ### The axis in the charts of the standard edge -/

/-- A point of the domain of the chart of a disk-leaf has height less than `1` in absolute
value. -/
theorem abs_fst_lt_of_mem_diskLeafDomain {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) : |p.1| < 1 := by
  rcases hp with hp | hp
  · exact hp.1
  · exact hp.1

/-- The hairpin map carries a point onto the vertical axis exactly when its real part is the
second step and its imaginary part the negative of the bump, both at the lifted height. -/
theorem hairpinMap_mem_vertAxis_iff (p : ℝ × ℂ) :
    hairpinMap p ∈ vertAxis ↔ p.2.re = backStep (p.1 + liftStep p.2.re) ∧
      p.2.im = -sideBump (p.1 + liftStep p.2.re) := by
  show (hairpinMap p).2 = 0 ↔ _
  rw [hairpinMap_apply, Complex.ext_iff]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_sub, Complex.zero_re,
    Complex.add_im, Complex.sub_im, Complex.mul_im, add_zero, sub_zero, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Where the second step takes a value between `0` and `26/5`, the height lies between `5/2`
and `7/2`, and the bump equals `5`. -/
theorem sideBump_of_backStep_eq {H x : ℝ} (h : x = backStep H) (h1 : 0 < x)
    (h2 : x < 26 / 5) : sideBump H = 5 := by
  have hH1 : 5 / 2 < H := by
    by_contra hc
    rw [backStep_of_le (not_lt.1 hc)] at h
    linarith
  have hH2 : H < 7 / 2 := by
    by_contra hc
    rw [backStep_of_ge (not_lt.1 hc)] at h
    linarith
  exact sideBump_mid hH1.le hH2.le

/-- The hairpin map carries a point of the domain of the chart of the first disk-leaf onto the
vertical axis exactly when the point lies over the centre. -/
theorem hairpinMap_mem_vertAxis_iff_of_mem {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    hairpinMap p ∈ vertAxis ↔ p.2 = 0 := by
  obtain ⟨hre, him⟩ := re_lt_of_mem_diskLeafDomain hp
  have hh := abs_lt.1 (abs_fst_lt_of_mem_diskLeafDomain hp)
  rw [hairpinMap_mem_vertAxis_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hx : p.2.re ≤ 11 / 5
    · rw [liftStep_of_le hx, add_zero] at h1 h2
      rw [backStep_of_le (by linarith)] at h1
      rw [sideBump_of_le (by linarith), neg_zero] at h2
      exact Complex.ext h1 h2
    · exfalso
      rw [sideBump_of_backStep_eq h1 (by linarith) (by linarith)] at h2
      rw [h2] at him
      norm_num at him
  · intro h
    rw [h, Complex.zero_re, Complex.zero_im, liftStep_of_le (by norm_num), add_zero,
      backStep_of_le (by linarith), sideBump_of_le (by linarith), neg_zero]
    exact ⟨rfl, rfl⟩

/-- The hairpin map carries the image under the half turn of the band of a point of the domain
of the chart of a disk-leaf onto the vertical axis exactly when the point lies over the
centre. -/
theorem hairpinMap_stdFlip_mem_vertAxis_iff_of_mem {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    hairpinMap (stdFlip false p) ∈ vertAxis ↔ p.2 = 0 := by
  obtain ⟨hre, him⟩ := re_lt_of_mem_diskLeafDomain hp
  have hh := abs_lt.1 (abs_fst_lt_of_mem_diskLeafDomain hp)
  have e1 : (stdFlip false p).2.re = 26 / 5 - p.2.re := by
    rw [stdFlip_false]
    show ((26 / 5 : ℂ) - p.2).re = _
    rw [Complex.sub_re]
    norm_num
  have e2 : (stdFlip false p).2.im = -p.2.im := by
    rw [stdFlip_false]
    show ((26 / 5 : ℂ) - p.2).im = _
    rw [Complex.sub_im]
    norm_num
  have e3 : (stdFlip false p).1 = p.1 := by rw [stdFlip_false]
  rw [hairpinMap_mem_vertAxis_iff, e1, e2, e3]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hx : 3 ≤ 26 / 5 - p.2.re
    · rw [liftStep_of_ge hx] at h1 h2
      rw [backStep_of_ge (by linarith)] at h1
      rw [sideBump_of_ge (by linarith), neg_zero] at h2
      exact Complex.ext (by simpa using (by linarith : p.2.re = 0))
        (by simpa using (by linarith : p.2.im = 0))
    · exfalso
      rw [sideBump_of_backStep_eq h1 (by linarith) (by linarith)] at h2
      have h3 : p.2.im = 5 := by linarith
      rw [h3] at him
      norm_num at him
  · intro h
    rw [h, Complex.zero_re, Complex.zero_im, sub_zero, liftStep_of_ge (by norm_num),
      backStep_of_ge (by linarith), sideBump_of_ge (by linarith), neg_zero]
    exact ⟨rfl, rfl⟩

/-! ### The hairpin edge -/

/-- The hairpin edge: the image of the standard edge under the hairpin map, a graph clasper for
the vertical axis.  Its first disk-leaf is the standard disc, at the height `0`, and its second
disk-leaf lies at the height `6`; the axis runs through the centres of both. -/
def hairpinEdge : GraphClasper stdOr vertAxis :=
  (edgeTree (hairpinMap ⁻¹' vertAxis) (exChart_mem_iff_of_segments
    (fun _ hp => hairpinMap_mem_vertAxis_iff_of_mem hp)
    (fun _ hp => hairpinMap_stdFlip_mem_vertAxis_iff_of_mem hp))).map stdOr vertAxis hairpinMap
    contMDiff_hairpinMap injective_hairpinMap preserves_hairpinMap
    (fun _ => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) fun _ => Iff.rfl

/-- The hairpin edge is a tree clasper, and it is strict and simple: each of its two disk-leaves
meets the vertical axis in one point. -/
theorem hairpinEdge_spec : hairpinEdge.IsTree ∧ hairpinEdge.IsStrict ∧ hairpinEdge.IsSimple :=
  ⟨GraphClasper.IsTree.map contMDiff_hairpinMap injective_hairpinMap preserves_hairpinMap _
      (fun _ => Iff.rfl) (isTree_edgeTree _ _) isEmbedding_hairpinMap,
    GraphClasper.IsStrict.map contMDiff_hairpinMap injective_hairpinMap preserves_hairpinMap _
      (fun _ => Iff.rfl) (isStrict_edgeTree _ _),
    GraphClasper.IsSimple.map contMDiff_hairpinMap injective_hairpinMap preserves_hairpinMap _
      (fun _ => Iff.rfl)
      (isSimple_edgeTree (fun _ hp => hairpinMap_mem_vertAxis_iff_of_mem hp)
        (fun _ hp => hairpinMap_stdFlip_mem_vertAxis_iff_of_mem hp))⟩

/-- The disk-leaves of the hairpin edge are the images under the hairpin map of the two standard
discs. -/
theorem diskLeaf_hairpinEdge (d : Fin 2) :
    hairpinEdge.diskLeaf d = hairpinMap '' (exChart (Sum.inr (Sum.inl d)) '' stdDisc) :=
  rfl

/-- The hairpin map fixes the points of the standard disc. -/
theorem hairpinMap_of_mem_stdDisc {p : ℝ × ℂ} (hp : p ∈ stdDisc) : hairpinMap p = p := by
  have hre : p.2.re ≤ 2 := by
    have := hp.2.2 0
    rwa [slotDir_zero, map_one, one_mul] at this
  rw [hairpinMap_apply, hp.1, liftStep_of_le (by linarith), add_zero,
    backStep_of_le (by norm_num), sideBump_of_le (by norm_num)]
  refine Prod.ext hp.1.symm ?_
  simp

/-- The hairpin map carries the second standard disc to the height `6`, over the reflected
standard disc. -/
theorem hairpinMap_stdFlip_of_mem_stdDisc {q : ℝ × ℂ} (hq : q ∈ stdDisc) :
    hairpinMap (stdFlip false q) = ((6 : ℝ), -q.2) := by
  have hre : q.2.re ≤ 2 := by
    have := hq.2.2 0
    rwa [slotDir_zero, map_one, one_mul] at this
  have e1 : ((26 / 5 : ℂ) - q.2).re = 26 / 5 - q.2.re := by
    rw [Complex.sub_re]
    norm_num
  rw [stdFlip_false, hairpinMap_apply]
  show (q.1 + liftStep ((26 / 5 : ℂ) - q.2).re, (26 / 5 : ℂ) - q.2 +
    ((sideBump (q.1 + liftStep ((26 / 5 : ℂ) - q.2).re) : ℂ) * Complex.I -
      (backStep (q.1 + liftStep ((26 / 5 : ℂ) - q.2).re) : ℂ))) = _
  rw [e1, hq.1, liftStep_of_ge (by linarith), zero_add, backStep_of_ge (by norm_num),
    sideBump_of_ge (by norm_num)]
  refine Prod.ext rfl ?_
  push_cast
  ring

/-- The first disk-leaf of the hairpin edge lies at the height `0` and the second one at the
height `6`. -/
theorem fst_eq_of_mem_diskLeaf_hairpinEdge :
    (∀ x ∈ hairpinEdge.diskLeaf (0 : Fin 2), x.1 = 0) ∧
      ∀ x ∈ hairpinEdge.diskLeaf (1 : Fin 2), x.1 = 6 := by
  constructor
  · rintro x ⟨p, ⟨q, hq, rfl⟩, rfl⟩
    have hq' : (exChart (Sum.inr (Sum.inl (0 : Fin 2))) q : ℝ × ℂ) = q := rfl
    rw [hq', hairpinMap_of_mem_stdDisc hq]
    exact hq.1
  · rintro x ⟨p, ⟨q, hq, rfl⟩, rfl⟩
    have hq' : (exChart (Sum.inr (Sum.inl (1 : Fin 2))) q : ℝ × ℂ) = stdFlip false q := rfl
    rw [hq', hairpinMap_stdFlip_of_mem_stdDisc hq]

/-- The origin lies on the first disk-leaf of the hairpin edge. -/
theorem zero_mem_diskLeaf_hairpinEdge :
    ((0 : ℝ), (0 : ℂ)) ∈ hairpinEdge.diskLeaf (0 : Fin 2) :=
  ⟨_, ⟨_, zero_mem_stdDisc, rfl⟩, hairpinMap_of_mem_stdDisc zero_mem_stdDisc⟩

/-- The point of the axis at the height `6` lies on the second disk-leaf of the hairpin edge. -/
theorem six_mem_diskLeaf_hairpinEdge :
    ((6 : ℝ), (0 : ℂ)) ∈ hairpinEdge.diskLeaf (1 : Fin 2) := by
  refine ⟨_, ⟨_, zero_mem_stdDisc, rfl⟩, ?_⟩
  have hq' : (exChart (Sum.inr (Sum.inl (1 : Fin 2))) ((0 : ℝ), (0 : ℂ)) : ℝ × ℂ) =
      stdFlip false ((0 : ℝ), (0 : ℂ)) := rfl
  rw [hq', hairpinMap_stdFlip_of_mem_stdDisc zero_mem_stdDisc, neg_zero]

/-- The surface of the hairpin edge is connected. -/
theorem isConnected_carrier_hairpinEdge : IsConnected hairpinEdge.carrier := by
  have hc : hairpinEdge.carrier = hairpinMap '' (edgeTree (hairpinMap ⁻¹' vertAxis)
      (exChart_mem_iff_of_segments (fun _ hp => hairpinMap_mem_vertAxis_iff_of_mem hp)
        (fun _ hp => hairpinMap_stdFlip_mem_vertAxis_iff_of_mem hp))).carrier :=
    GraphClasper.carrier_map _ contMDiff_hairpinMap injective_hairpinMap preserves_hairpinMap _
      fun _ => Iff.rfl
  rw [hc]
  exact (isConnected_edgeTree_carrier _ _).image _ contMDiff_hairpinMap.continuous.continuousOn

/-! ### The squeezes of the heights -/

/-- The squeeze of the heights at the time `t`: the heights are multiplied by `cos (2 π t)`. -/
def hairpinSqueeze (t : ℝ) (p : ℝ × ℂ) : ℝ × ℂ := (Real.cos (2 * Real.pi * t) * p.1, p.2)

/-- The squeezes depend smoothly on the time and the point together. -/
theorem contMDiff_hairpinSqueeze :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × (ℝ × ℂ) => hairpinSqueeze q.1 q.2) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => (Real.cos (2 * Real.pi * q.1) * q.2.1, q.2.2) :=
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).mul
      (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  have h2 : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × (ℝ × ℂ) => (Real.cos (2 * Real.pi * q.1) * q.2.1, q.2.2)) := h.contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
  exact h2

/-- The squeeze at the time `0` is the identity. -/
theorem hairpinSqueeze_zero (p : ℝ × ℂ) : hairpinSqueeze 0 p = p := by
  simp [hairpinSqueeze]

/-- The squeeze at the time `1` is the identity. -/
theorem hairpinSqueeze_one (p : ℝ × ℂ) : hairpinSqueeze 1 p = p := by
  simp [hairpinSqueeze]

/-- The squeezes fix the points of height `0`. -/
theorem hairpinSqueeze_of_fst_eq_zero (t : ℝ) {p : ℝ × ℂ} (h : p.1 = 0) :
    hairpinSqueeze t p = p := by
  refine Prod.ext ?_ rfl
  show Real.cos (2 * Real.pi * t) * p.1 = p.1
  rw [h, mul_zero]

/-- The squeeze at the time `t` moves the points of height `6` by the vector of height
`6 cos (2 π t) - 6`. -/
theorem hairpinSqueeze_of_fst_eq_six (t : ℝ) {p : ℝ × ℂ} (h : p.1 = 6) :
    hairpinSqueeze t p = p + (6 * Real.cos (2 * Real.pi * t) - 6, 0) := by
  refine Prod.ext ?_ ?_
  · show Real.cos (2 * Real.pi * t) * p.1 = p.1 + (6 * Real.cos (2 * Real.pi * t) - 6)
    rw [h]
    ring
  · show p.2 = p.2 + 0
    rw [add_zero]

/-- At the time `1/4` the squeeze moves the point of the axis at the height `6` to the
origin. -/
theorem hairpinSqueeze_quarter_six : hairpinSqueeze (1 / 4) ((6 : ℝ), (0 : ℂ)) = (0, 0) := by
  have e : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  show (Real.cos (2 * Real.pi * (1 / 4)) * 6, (0 : ℂ)) = (0, 0)
  rw [e, Real.cos_pi_div_two, zero_mul]

/-! ### Translates of a disk-leaf along the set -/

/-- Let a disk-leaf of a graph clasper for `γ` in `ℝ × ℂ` meet `γ` in one point, and let a map
translate the disk-leaf by a vector whose translation leaves `γ` invariant.  Then the image of
the disk-leaf meets `γ` in one point, the image of a point around which the disk-leaf is
homeomorphic to an open subset of the plane, and around this point there are coordinates in
which the image of the disk-leaf is the plane of height `0` and `γ` is the vertical axis. -/
theorem GraphClasper.exists_crossing_of_translate {γ : Set (ℝ × ℂ)} (G : GraphClasper stdOr γ)
    (d : Fin G.numDiskLeaves) (hs : ∃ x, G.diskLeaf d ∩ γ = {x}) {φ : ℝ × ℂ → ℝ × ℂ}
    {v : ℝ × ℂ} (hφ : ∀ x ∈ G.diskLeaf d, φ x = x + v) (hv : ∀ p, p + v ∈ γ ↔ p ∈ γ) :
    ∃ x, (∃ hx : x ∈ G.diskLeaf d, ∃ e : OpenPartialHomeomorph (G.diskLeaf d) ℂ,
        (⟨x, hx⟩ : G.diskLeaf d) ∈ e.source) ∧
      φ '' G.diskLeaf d ∩ γ = {φ x} ∧
      ∃ κ : ℝ × ℂ → ℝ × ℂ, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ κ (Metric.ball 0 1) ∧
        InjOn κ (Metric.ball 0 1) ∧
        (∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1,
          Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) κ q)) ∧
        κ 0 = φ x ∧
        ∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1,
          (κ q ∈ φ '' G.diskLeaf d ↔ q.1 = 0) ∧ (κ q ∈ γ ↔ q.2 = 0) := by
  obtain ⟨x, hx⟩ := hs
  have hxm : x ∈ G.diskLeaf d ∩ γ := by
    rw [hx]
    exact mem_singleton x
  obtain ⟨κ, hκ, hinj, hbij, hκ0, hκS⟩ := G.exists_crossing_coordinates d hxm
  have hmem : ∀ y, y + v ∈ φ '' G.diskLeaf d ↔ y ∈ G.diskLeaf d := by
    intro y
    constructor
    · rintro ⟨z, hz, hzy⟩
      rw [hφ z hz] at hzy
      rwa [← add_right_cancel hzy]
    · intro hy
      exact ⟨y, hy, hφ y hy⟩
  refine ⟨x, ⟨hxm.1, G.exists_openPartialHomeomorph_of_mem_inter d hxm⟩, ?_,
    fun q => κ q + v, ?_, ?_, ?_, ?_, ?_⟩
  · ext y
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzγ⟩
      rw [hφ z hz] at hzγ
      have : z ∈ G.diskLeaf d ∩ γ := ⟨hz, (hv z).1 hzγ⟩
      rw [hx] at this
      rw [mem_singleton_iff.1 this]
    · rintro rfl
      refine ⟨⟨x, hxm.1, rfl⟩, ?_⟩
      rw [hφ x hxm.1]
      exact (hv x).2 hxm.2
  · exact ((contMDiffOn_iff_contDiffOn.1 hκ).add contDiffOn_const).contMDiffOn
  · exact fun a ha b hb hab => hinj ha hb (add_right_cancel hab)
  · intro q hq
    have := hbij q hq
    rw [mfderiv_eq_fderiv] at this ⊢
    rwa [fderiv_add_const]
  · show κ 0 + v = φ x
    rw [hκ0, hφ x hxm.1]
  · intro q hq
    exact ⟨(hmem (κ q)).trans (hκS q hq).1, (hv (κ q)).trans (hκS q hq).2⟩

/-- At every time the image under the squeeze of each disk-leaf of the hairpin edge meets the
vertical axis in one point, the image of a point around which the disk-leaf is homeomorphic to
an open subset of the plane, and around this point there are coordinates in which the image of
the disk-leaf is the plane of height `0` and the axis is the vertical axis. -/
theorem exists_crossing_hairpinSqueeze (t : ℝ) (d : Fin 2) :
    ∃ x, (∃ hx : x ∈ hairpinEdge.diskLeaf d,
        ∃ e : OpenPartialHomeomorph (hairpinEdge.diskLeaf d) ℂ,
          (⟨x, hx⟩ : hairpinEdge.diskLeaf d) ∈ e.source) ∧
      hairpinSqueeze t '' hairpinEdge.diskLeaf d ∩ vertAxis = {hairpinSqueeze t x} ∧
      ∃ κ : ℝ × ℂ → ℝ × ℂ, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ κ (Metric.ball 0 1) ∧
        InjOn κ (Metric.ball 0 1) ∧
        (∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1,
          Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) κ q)) ∧
        κ 0 = hairpinSqueeze t x ∧
        ∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1,
          (κ q ∈ hairpinSqueeze t '' hairpinEdge.diskLeaf d ↔ q.1 = 0) ∧
            (κ q ∈ vertAxis ↔ q.2 = 0) := by
  have hax : ∀ (a : ℝ) (p : ℝ × ℂ), p + (a, (0 : ℂ)) ∈ vertAxis ↔ p ∈ vertAxis := by
    intro a p
    show p.2 + 0 = 0 ↔ p.2 = 0
    rw [add_zero]
  fin_cases d
  · refine hairpinEdge.exists_crossing_of_translate (0 : Fin 2) (hairpinEdge_spec.2.2 _)
      (v := ((0 : ℝ), (0 : ℂ))) (fun x hx => ?_) (hax 0)
    rw [hairpinSqueeze_of_fst_eq_zero t (fst_eq_of_mem_diskLeaf_hairpinEdge.1 x hx)]
    exact (add_zero x).symm
  · exact hairpinEdge.exists_crossing_of_translate (1 : Fin 2) (hairpinEdge_spec.2.2 _)
      (fun x hx => hairpinSqueeze_of_fst_eq_six t (fst_eq_of_mem_diskLeaf_hairpinEdge.2 x hx))
      (hax _)

end Clasper
