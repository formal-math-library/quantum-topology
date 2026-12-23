/-
The edge between two disk-leaves with its band pushed to one side of a vertical line through the
middle of the band: two graph claspers for three vertical lines in `ℝ × ℂ`.
-/
import Canon.Lemmas.Clasper.PlaneShear
import Canon.Lemmas.Clasper.SphereEdge

/-!
# The edge with its band pushed aside

The standard edge joins two disk-leaves with centres `0` and `26/5` by a band along the real
axis.  A vertical line over the midpoint `13/5` would run through the band.  The push by `s` is
the shear `(h, ζ) ↦ (h, ζ + s b(Re ζ) i)`, where `b` is a bump over the middle of the band; it
fixes the two disk-leaves and moves the middle of the band by `s` in the direction of the
imaginary axis.  For `|s| ≥ 3` the pushed edge is a graph clasper for the three vertical lines
over `0`, `13/5` and `26/5`, whose band runs behind the middle line for `s > 0` and in front of
it for `s < 0`.  The pushes by `-6 t`, for `t` from `0` to `1`, move the first onto the second,
and at the time `1/2` the band meets the middle line.

## Main definitions and results

* `Clasper.reSnd`, `Clasper.bandBump`, `Clasper.pushMap`: the push.
* `Clasper.barLines`: the three vertical lines.
* `Clasper.pushedEdge s hs`: the pushed edge, for `3 ≤ |s|`; `Clasper.edgeBehindLine` and
  `Clasper.edgeBeforeLine` are the edges pushed by `3` and by `-3`.
* `Clasper.pushedEdge_spec`: it is a strict and simple tree clasper.
* `Clasper.pushMap_eq_self_of_mem_diskLeaf`: the pushes fix the disk-leaves of a pushed edge.
* `Clasper.mid_mem_edge_pushedEdge`, `Clasper.pushMap_neg_mid`: the band of the pushed edge
  contains the point over `13/5 + s i`, which the push by `-s` moves onto the middle line.
* `Clasper.mid_notMem_carrier_pushedEdge_neg`: the edges pushed by `s` and by `-s` are
  different.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Clasper

/-! ### The push -/

/-- The real part of the point of the plane, as a linear functional on `ℝ × ℂ`. -/
def reSnd : ℝ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)

/-- The value of the functional `reSnd`. -/
theorem reSnd_apply (p : ℝ × ℂ) : reSnd p = p.2.re := rfl

/-- A smooth function on the line which vanishes up to `21/10` and from `31/10` on and equals
`1` between `5/2` and `27/10`: a bump over the middle of the standard band. -/
def bandBump (x : ℝ) : ℝ :=
  Real.smoothTransition ((x - 21 / 10) * (5 / 2)) *
    Real.smoothTransition ((31 / 10 - x) * (5 / 2))

/-- The bump is smooth. -/
theorem contDiff_bandBump : ContDiff ℝ ∞ bandBump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const))

/-- The bump vanishes up to `21/10`. -/
theorem bandBump_of_le {x : ℝ} (h : x ≤ 21 / 10) : bandBump x = 0 := by
  unfold bandBump
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul]

/-- The bump vanishes from `31/10` on. -/
theorem bandBump_of_ge {x : ℝ} (h : 31 / 10 ≤ x) : bandBump x = 0 := by
  unfold bandBump
  rw [Real.smoothTransition.zero_of_nonpos (x := (31 / 10 - x) * (5 / 2)) (by nlinarith),
    mul_zero]

/-- The bump equals `1` at the midpoint `13/5` of the band. -/
theorem bandBump_mid : bandBump (13 / 5) = 1 := by
  unfold bandBump
  rw [Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), one_mul]

/-- The curve of the vectors by which the push moves the points: the bump times the imaginary
unit of the plane. -/
def pushCurve (x : ℝ) : ℝ × ℂ := (0, (bandBump x : ℂ) * Complex.I)

/-- The curve of the push is smooth. -/
theorem contDiff_pushCurve : ContDiff ℝ ∞ pushCurve :=
  contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.comp contDiff_bandBump).mul contDiff_const)

/-- The vectors of the push have real part `0`. -/
theorem reSnd_smul_pushCurve (s x : ℝ) : reSnd (s • pushCurve x) = 0 := by
  rw [map_smul, reSnd_apply]
  simp [pushCurve]

/-- The push by `s`: the shear `(h, ζ) ↦ (h, ζ + s b(Re ζ) i)` of `ℝ × ℂ`, where `b` is the bump
over the middle of the standard band. -/
def pushMap (s : ℝ) : ℝ × ℂ → ℝ × ℂ := shearAlong reSnd fun x => s • pushCurve x

/-- The push in coordinates. -/
theorem pushMap_apply (s : ℝ) (p : ℝ × ℂ) :
    pushMap s p = (p.1, p.2 + ((s * bandBump p.2.re : ℝ) : ℂ) * Complex.I) := by
  refine Prod.ext ?_ ?_
  · simp [pushMap, shearAlong, pushCurve]
  · simp [pushMap, shearAlong, pushCurve, reSnd_apply, mul_assoc]

/-- The push does not change the real part of the point of the plane. -/
theorem pushMap_re (s : ℝ) (p : ℝ × ℂ) : (pushMap s p).2.re = p.2.re :=
  apply_shearAlong (reSnd_smul_pushCurve s) p

/-- The push by `a` after the push by `b` is the push by `a + b`. -/
theorem pushMap_pushMap (a b : ℝ) (p : ℝ × ℂ) : pushMap a (pushMap b p) = pushMap (a + b) p := by
  rw [pushMap_apply, pushMap_re, pushMap_apply b, pushMap_apply]
  refine Prod.ext rfl ?_
  push_cast
  ring

/-- The push by `0` is the identity. -/
theorem pushMap_zero (p : ℝ × ℂ) : pushMap 0 p = p := by
  rw [pushMap_apply]
  simp

/-- The push fixes the points where the bump vanishes. -/
theorem pushMap_eq_self (s : ℝ) {p : ℝ × ℂ} (h : bandBump p.2.re = 0) : pushMap s p = p := by
  rw [pushMap_apply, h]
  simp

/-- The push is a smooth map of the manifold `ℝ × ℂ`. -/
theorem contMDiff_pushMap (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (pushMap s) :=
  contMDiff_shearAlong (contDiff_pushCurve.const_smul s)

/-- The push is injective. -/
theorem injective_pushMap (s : ℝ) : Function.Injective (pushMap s) :=
  injective_shearAlong (reSnd_smul_pushCurve s)

/-- The push is a topological embedding. -/
theorem isEmbedding_pushMap (s : ℝ) : Topology.IsEmbedding (pushMap s) :=
  isEmbedding_shearAlong (contDiff_pushCurve.continuous.const_smul s)
    (reSnd_smul_pushCurve s)

/-- The push preserves the standard orientation of `ℝ × ℂ`. -/
theorem preserves_pushMap (s : ℝ) : stdOr.Preserves stdOr (pushMap s) :=
  preserves_shearAlong (contDiff_pushCurve.const_smul s) (reSnd_smul_pushCurve s)

/-- The pushes by `c t` depend smoothly on `t` and the point together. -/
theorem contMDiff_pushMap_family {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × (ℝ × ℂ) => pushMap (c q.1) q.2) :=
  contMDiff_shearAlong_smul reSnd contDiff_pushCurve hc

/-! ### The three lines -/

/-- The vertical lines of `ℝ × ℂ` over the points `0`, `13/5` and `26/5` of the real axis: the
lines through the centres of the two disk-leaves of the standard edge, and a line through the
middle of its band. -/
def barLines : Set (ℝ × ℂ) := {p | p.2 = 0 ∨ p.2 = 13 / 5 ∨ p.2 = 26 / 5}

/-- A point of the domain of the chart of a disk-leaf has real part less than `7/2`, and
imaginary part less than `3` in absolute value. -/
theorem re_lt_of_mem_diskLeafDomain {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    p.2.re < 7 / 2 ∧ |p.2.im| < 3 := by
  rcases hp with hp | hp
  · exact ⟨lt_of_le_of_lt (Complex.re_le_norm _) (hp.2.trans (by norm_num)),
      lt_of_le_of_lt (Complex.abs_im_le_norm _) hp.2⟩
  · exact ⟨hp.2.2.1, hp.2.2.2.trans (by norm_num)⟩

/-- For `3 ≤ |s|` the push by `s` carries a point of the domain of the chart of the first
disk-leaf onto one of the three lines exactly when the point lies over the centre. -/
theorem pushMap_mem_barLines_iff {s : ℝ} (hs : 3 ≤ |s|) {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    pushMap s p ∈ barLines ↔ p.2 = 0 := by
  obtain ⟨hre, him⟩ := re_lt_of_mem_diskLeafDomain hp
  rw [pushMap_apply]
  constructor
  · rintro (h | h | h)
    · have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re,
        Complex.add_im, Complex.mul_im, Complex.zero_im] at h1 h2
      rw [h1, bandBump_of_le (by norm_num), mul_zero, add_zero] at h2
      exact Complex.ext h1 h2
    · have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im] at h1 h2
      have h3 : ((13 / 5 : ℂ)).re = 13 / 5 := by norm_num
      have h4 : ((13 / 5 : ℂ)).im = 0 := by norm_num
      rw [h3] at h1
      rw [h4, h1, bandBump_mid, mul_one] at h2
      have h5 : p.2.im = -s := by linarith
      rw [h5, abs_neg] at him
      exact absurd hs (not_le.2 him)
    · have h1 := congrArg Complex.re h
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at h1
      have h3 : ((26 / 5 : ℂ)).re = 26 / 5 := by norm_num
      rw [h3] at h1
      rw [h1] at hre
      norm_num at hre
  · intro h
    refine Or.inl ?_
    rw [h]
    simp only [Complex.zero_re, bandBump_of_le (show (0 : ℝ) ≤ 21 / 10 by norm_num), mul_zero,
      Complex.ofReal_zero, zero_mul, add_zero]

/-- For `3 ≤ |s|` the push by `s` carries the image under the half turn of the band of a point
of the domain of the chart of a disk-leaf onto one of the three lines exactly when the point
lies over the centre. -/
theorem pushMap_stdFlip_mem_barLines_iff {s : ℝ} (hs : 3 ≤ |s|) {p : ℝ × ℂ}
    (hp : p ∈ diskLeafDomain) : pushMap s (stdFlip false p) ∈ barLines ↔ p.2 = 0 := by
  obtain ⟨hre, him⟩ := re_lt_of_mem_diskLeafDomain hp
  rw [stdFlip_false, pushMap_apply]
  have e1 : ((26 / 5 : ℂ) - p.2).re = 26 / 5 - p.2.re := by
    rw [Complex.sub_re]
    norm_num
  have e2 : ((26 / 5 : ℂ) - p.2).im = -p.2.im := by
    rw [Complex.sub_im]
    norm_num
  show (26 / 5 - p.2 + ((s * bandBump ((26 / 5 : ℂ) - p.2).re : ℝ) : ℂ) * Complex.I = 0 ∨
    26 / 5 - p.2 + ((s * bandBump ((26 / 5 : ℂ) - p.2).re : ℝ) : ℂ) * Complex.I = 13 / 5 ∨
    26 / 5 - p.2 + ((s * bandBump ((26 / 5 : ℂ) - p.2).re : ℝ) : ℂ) * Complex.I = 26 / 5) ↔
    p.2 = 0
  rw [e1]
  constructor
  · rintro (h | h | h)
    · have h1 := congrArg Complex.re h
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re, e1] at h1
      linarith
    · have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, e1, e2,
        Complex.add_im, Complex.mul_im] at h1 h2
      have h3 : ((13 / 5 : ℂ)).re = 13 / 5 := by norm_num
      have h4 : ((13 / 5 : ℂ)).im = 0 := by norm_num
      rw [h3] at h1
      rw [h4, h1, bandBump_mid, mul_one] at h2
      have h5 : p.2.im = s := by linarith
      rw [h5] at him
      exact absurd hs (not_le.2 him)
    · have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, e1, e2,
        Complex.add_im, Complex.mul_im] at h1 h2
      have h3 : ((26 / 5 : ℂ)).re = 26 / 5 := by norm_num
      have h4 : ((26 / 5 : ℂ)).im = 0 := by norm_num
      rw [h3] at h1
      rw [h4, h1, bandBump_of_ge (by norm_num), mul_zero, add_zero] at h2
      exact Complex.ext (by simpa using h1) (by simpa using h2)
  · intro h
    refine Or.inr (Or.inr ?_)
    rw [h, Complex.zero_re, sub_zero, sub_zero,
      bandBump_of_ge (show (31 / 10 : ℝ) ≤ 26 / 5 by norm_num), mul_zero, Complex.ofReal_zero,
      zero_mul, add_zero]

/-! ### The pushed edge -/

/-- The edge between two disk-leaves with its band pushed by `s`, for `3 ≤ |s|`, as a graph
clasper for the three lines: the image under the push of the standard edge.  The lines over `0`
and `26/5` run through the centres of its two disk-leaves, and its band passes the line over
`13/5` on the side of the positive imaginary axis for `s > 0`, of the negative one for
`s < 0`. -/
def pushedEdge (s : ℝ) (hs : 3 ≤ |s|) : GraphClasper stdOr barLines :=
  (edgeTree (pushMap s ⁻¹' barLines) (exChart_mem_iff_of_segments
    (fun _ hp => pushMap_mem_barLines_iff hs hp)
    (fun _ hp => pushMap_stdFlip_mem_barLines_iff hs hp))).map stdOr barLines (pushMap s)
    (contMDiff_pushMap s) (injective_pushMap s) (preserves_pushMap s)
    (shearAlong_mem_interior _ _) fun _ => Iff.rfl

/-- The pushed edge is a tree clasper, and it is strict and simple: each of its two disk-leaves
meets the three lines in one point. -/
theorem pushedEdge_spec (s : ℝ) (hs : 3 ≤ |s|) :
    (pushedEdge s hs).IsTree ∧ (pushedEdge s hs).IsStrict ∧ (pushedEdge s hs).IsSimple :=
  ⟨GraphClasper.IsTree.map (contMDiff_pushMap s) (injective_pushMap s) (preserves_pushMap s)
      (shearAlong_mem_interior _ _) (fun _ => Iff.rfl) (isTree_edgeTree _ _)
      (isEmbedding_pushMap s),
    GraphClasper.IsStrict.map (contMDiff_pushMap s) (injective_pushMap s) (preserves_pushMap s)
      (shearAlong_mem_interior _ _) (fun _ => Iff.rfl) (isStrict_edgeTree _ _),
    GraphClasper.IsSimple.map (contMDiff_pushMap s) (injective_pushMap s) (preserves_pushMap s)
      (shearAlong_mem_interior _ _) (fun _ => Iff.rfl)
      (isSimple_edgeTree (fun _ hp => pushMap_mem_barLines_iff hs hp)
        (fun _ hp => pushMap_stdFlip_mem_barLines_iff hs hp))⟩

/-- The disk-leaves of the pushed edge are the images under the push of the two standard
discs. -/
theorem diskLeaf_pushedEdge (s : ℝ) (hs : 3 ≤ |s|) (d : Fin 2) :
    (pushedEdge s hs).diskLeaf d = pushMap s '' (exChart (Sum.inr (Sum.inl d)) '' stdDisc) :=
  rfl

/-- The edge of the pushed edge is the image under the push of the standard band. -/
theorem edge_pushedEdge (s : ℝ) (hs : 3 ≤ |s|) (e : Fin 1) :
    (pushedEdge s hs).edge e = pushMap s '' stdBand :=
  rfl

/-- The bump vanishes over the two standard discs. -/
theorem bandBump_of_mem_exChart_image (d : Fin 2) {p : ℝ × ℂ}
    (hp : p ∈ exChart (Sum.inr (Sum.inl d)) '' stdDisc) : bandBump p.2.re = 0 := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hre : q.2.re ≤ 2 := by
    have := hq.2.2 0
    rwa [slotDir_zero, map_one, one_mul] at this
  fin_cases d
  · exact bandBump_of_le (by show q.2.re ≤ 21 / 10; linarith)
  · refine bandBump_of_ge ?_
    show 31 / 10 ≤ (stdFlip false q).2.re
    rw [stdFlip_false]
    have e : ((26 / 5 : ℂ) - q.2).re = 26 / 5 - q.2.re := by
      rw [Complex.sub_re]
      norm_num
    show 31 / 10 ≤ ((26 / 5 : ℂ) - q.2).re
    rw [e]
    linarith

/-- The disk-leaves of the pushed edge are the two standard discs themselves. -/
theorem diskLeaf_pushedEdge_eq (s : ℝ) (hs : 3 ≤ |s|) (d : Fin 2) :
    (pushedEdge s hs).diskLeaf d = exChart (Sum.inr (Sum.inl d)) '' stdDisc := by
  rw [diskLeaf_pushedEdge]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [pushMap_eq_self s (bandBump_of_mem_exChart_image d hq)]
  · intro hp
    exact ⟨p, hp, pushMap_eq_self s (bandBump_of_mem_exChart_image d hp)⟩

/-- Every push fixes the points of the disk-leaves of a pushed edge. -/
theorem pushMap_eq_self_of_mem_diskLeaf (s : ℝ) (hs : 3 ≤ |s|) (r : ℝ) (d : Fin 2) {x : ℝ × ℂ}
    (hx : x ∈ (pushedEdge s hs).diskLeaf d) : pushMap r x = x := by
  rw [diskLeaf_pushedEdge_eq] at hx
  exact pushMap_eq_self r (bandBump_of_mem_exChart_image d hx)

/-- The band of the edge pushed by `s` contains the point over `13/5 + s i`. -/
theorem mid_mem_edge_pushedEdge (s : ℝ) (hs : 3 ≤ |s|) :
    ((0 : ℝ), (13 / 5 : ℂ) + (s : ℂ) * Complex.I) ∈ (pushedEdge s hs).edge (0 : Fin 1) := by
  rw [edge_pushedEdge]
  refine ⟨((0 : ℝ), (13 / 5 : ℂ)), ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
  · show (2 : ℝ) ≤ ((13 / 5 : ℂ)).re
    norm_num
  · show ((13 / 5 : ℂ)).re ≤ 16 / 5
    norm_num
  · show |((13 / 5 : ℂ)).im| ≤ 21 / 10
    norm_num
  · rw [pushMap_apply]
    have e : ((13 / 5 : ℂ)).re = 13 / 5 := by norm_num
    show ((0 : ℝ), (13 / 5 : ℂ) + ((s * bandBump ((13 / 5 : ℂ)).re : ℝ) : ℂ) * Complex.I) = _
    rw [e, bandBump_mid, mul_one]

/-- The push by `-s` moves the point over `13/5 + s i` onto the point over `13/5`, which lies
on the middle line. -/
theorem pushMap_neg_mid (s : ℝ) :
    pushMap (-s) ((0 : ℝ), (13 / 5 : ℂ) + (s : ℂ) * Complex.I) = ((0 : ℝ), (13 / 5 : ℂ)) ∧
      ((0 : ℝ), (13 / 5 : ℂ)) ∈ barLines := by
  refine ⟨?_, Or.inr (Or.inl rfl)⟩
  rw [pushMap_apply]
  have e : ((13 / 5 : ℂ) + (s : ℂ) * Complex.I).re = 13 / 5 := by
    simp
  show ((0 : ℝ), (13 / 5 : ℂ) + (s : ℂ) * Complex.I +
    ((-s * bandBump ((13 / 5 : ℂ) + (s : ℂ) * Complex.I).re : ℝ) : ℂ) * Complex.I) = _
  rw [e, bandBump_mid, mul_one]
  refine Prod.ext rfl ?_
  push_cast
  ring

/-- The edge pushed by `-s` does not contain the point over `13/5 + s i`, which lies on the edge
pushed by `s`: the two pushed edges are different. -/
theorem mid_notMem_carrier_pushedEdge_neg (s : ℝ) (hs : 3 ≤ |-s|) :
    ((0 : ℝ), (13 / 5 : ℂ) + (s : ℂ) * Complex.I) ∉ (pushedEdge (-s) hs).carrier := by
  have hs' : 3 ≤ |s| := by rwa [abs_neg] at hs
  intro h
  have hc : (pushedEdge (-s) hs).carrier =
      pushMap (-s) '' (stdDisc ∪ stdFlip false '' stdDisc ∪ stdBand) := by
    rw [← edgeTree_carrier (pushMap (-s) ⁻¹' barLines) (exChart_mem_iff_of_segments
      (fun _ hp => pushMap_mem_barLines_iff hs hp)
      (fun _ hp => pushMap_stdFlip_mem_barLines_iff hs hp))]
    exact GraphClasper.carrier_map _ (contMDiff_pushMap _) (injective_pushMap _)
      (preserves_pushMap _) (shearAlong_mem_interior _ _) fun _ => Iff.rfl
  rw [hc] at h
  obtain ⟨q, hq, hqe⟩ := h
  have hq2 : q = ((0 : ℝ), (13 / 5 : ℂ) + ((2 * s : ℝ) : ℂ) * Complex.I) := by
    have h1 := congrArg (pushMap s) hqe
    rw [pushMap_pushMap, add_neg_cancel, pushMap_zero] at h1
    rw [h1, pushMap_apply]
    have e : ((13 / 5 : ℂ) + (s : ℂ) * Complex.I).re = 13 / 5 := by
      simp
    show ((0 : ℝ), (13 / 5 : ℂ) + (s : ℂ) * Complex.I +
      ((s * bandBump ((13 / 5 : ℂ) + (s : ℂ) * Complex.I).re : ℝ) : ℂ) * Complex.I) = _
    rw [e, bandBump_mid, mul_one]
    refine Prod.ext rfl ?_
    push_cast
    ring
  have him : |q.2.im| = 2 * |s| := by
    rw [hq2]
    simp [abs_mul]
  have hD : ∀ r ∈ stdDisc, |r.2.im| ≤ 29 / 10 := fun r hr =>
    (Complex.abs_im_le_norm _).trans hr.2.1
  rcases hq with (hq | ⟨r, hr, rfl⟩) | hq
  · have := hD q hq
    rw [him] at this
    linarith
  · have h1 := hD r hr
    have e : (stdFlip false r).2.im = -r.2.im := by
      rw [stdFlip_false]
      show ((26 / 5 : ℂ) - r.2).im = -r.2.im
      rw [Complex.sub_im]
      norm_num
    rw [e, abs_neg] at him
    rw [him] at h1
    linarith
  · have := hq.2.2.2
    rw [him] at this
    linarith

/-- The edge whose band passes the middle line on the side of the positive imaginary axis:
the edge pushed by `3`. -/
def edgeBehindLine : GraphClasper stdOr barLines := pushedEdge 3 (by norm_num)

/-- The edge whose band passes the middle line on the side of the negative imaginary axis:
the edge pushed by `-3`. -/
def edgeBeforeLine : GraphClasper stdOr barLines := pushedEdge (-3) (by norm_num)

end Clasper
