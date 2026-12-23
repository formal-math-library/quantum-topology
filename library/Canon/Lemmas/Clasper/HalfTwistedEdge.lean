/-
The edge between two disk-leaves with one half-twist in its band.
-/
import Canon.Clasper.TwistWindow
import Canon.Lemmas.Clasper.PushedEdge
import Canon.Lemmas.Clasper.ShiftedEdges

/-!
# The edge with a half-twist

The map `twistMap` turns the plane transverse to the real axis over the point `x` of it through
the angle `π · σ(2 (x - 13/5) + 1/2)`: it is the identity up to the real part `47/20`, and the half
turn about the real axis from the real part `57/20` on.  It preserves the periodic lines and maps
the edge between two disk-leaves onto the same two disk-leaves joined by a band with one
half-twist, `twistedEdge`.

## Main definitions and results

* `Clasper.twistMap`, `Clasper.TreeClasper.twistedEdge`, `Clasper.twistCoords`.
* `Clasper.TreeClasper.disjoint_twistWindow`, `twistWindow_inter_periodicEdge`,
  `twistWindow_inter_twistedEdge`, `edge_twistedEdge_diff`, `slice_separates`: in the window the
  two edges are the straight and the twisted strip, and outside it they agree.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### The map -/

/-- The angle through which the plane over the real part `x` is turned. -/
def edgeTwistAngle (x : ℝ) : ℝ := Real.pi * Real.smoothTransition (2 * (x - 13 / 5) + 1 / 2)

/-- The map that turns the transverse plane over `x` through the angle `a x`. -/
def turnMap (a : ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 * Real.cos (a p.2.re) + p.2.im * Real.sin (a p.2.re),
    ⟨p.2.re, p.2.im * Real.cos (a p.2.re) - p.1 * Real.sin (a p.2.re)⟩)

/-- The half twist of space in the middle of the standard band. -/
def twistMap : ℝ × ℂ → ℝ × ℂ := turnMap edgeTwistAngle

/-- The angle is smooth. -/
theorem contDiff_edgeTwistAngle : ContDiff ℝ ∞ edgeTwistAngle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const))

/-- The angle is `0` up to `47/20`. -/
theorem edgeTwistAngle_of_le {x : ℝ} (h : x ≤ 47 / 20) : edgeTwistAngle x = 0 := by
  unfold edgeTwistAngle
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The angle is `π` from `57/20` on. -/
theorem edgeTwistAngle_of_ge {x : ℝ} (h : 57 / 20 ≤ x) : edgeTwistAngle x = Real.pi := by
  unfold edgeTwistAngle
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- A turn keeps the distance from the real axis. -/
theorem radius_turnMap (a : ℝ → ℝ) (p : ℝ × ℂ) :
    (turnMap a p).1 ^ 2 + (turnMap a p).2.im ^ 2 = p.1 ^ 2 + p.2.im ^ 2 := by
  show (p.1 * Real.cos (a p.2.re) + p.2.im * Real.sin (a p.2.re)) ^ 2 +
    (p.2.im * Real.cos (a p.2.re) - p.1 * Real.sin (a p.2.re)) ^ 2 = _
  linear_combination (p.1 ^ 2 + p.2.im ^ 2) * Real.sin_sq_add_cos_sq (a p.2.re)

/-- The turn through the opposite angle undoes a turn. -/
theorem turnMap_neg_turnMap (a : ℝ → ℝ) (p : ℝ × ℂ) :
    turnMap (fun x => -a x) (turnMap a p) = p := by
  refine Prod.ext ?_ (Complex.ext rfl ?_)
  · simp only [turnMap, Real.cos_neg, Real.sin_neg]
    linear_combination p.1 * Real.sin_sq_add_cos_sq (a p.2.re)
  · simp only [turnMap, Real.cos_neg, Real.sin_neg]
    linear_combination p.2.im * Real.sin_sq_add_cos_sq (a p.2.re)

/-- A turn is injective. -/
theorem injective_turnMap (a : ℝ → ℝ) : Function.Injective (turnMap a) :=
  Function.LeftInverse.injective (turnMap_neg_turnMap a)

/-- A turn by a smooth angle is smooth. -/
theorem contDiff_turnMap {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (turnMap a) := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.cos (a p.2.re) := (ha.comp hre).cos
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.sin (a p.2.re) := (ha.comp hre).sin
  exact ((contDiff_fst.mul hc).add (him.mul hs)).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp
      (hre.prodMk ((him.mul hc).sub (contDiff_fst.mul hs))))

/-- A turn by a smooth angle is a topological embedding. -/
theorem isEmbedding_turnMap {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    Topology.IsEmbedding (turnMap a) :=
  Function.LeftInverse.isEmbedding (turnMap_neg_turnMap a)
    (contDiff_turnMap ha.neg).continuous (contDiff_turnMap ha).continuous

/-- A turn preserves the standard orientation of `ℝ × ℂ`: its Jacobian determinant is `1`. -/
theorem preserves_turnMap {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    stdOr.Preserves stdOr (turnMap a) := fun p => by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have hd := ((contDiff_turnMap ha).differentiable (by simp) p).hasFDerivAt
  set L := fderiv ℝ (turnMap a) p
  have hline : ∀ v : ℝ × ℂ, HasDerivAt (fun t : ℝ => turnMap a (p + t • v)) (L v) 0 := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    exact hd.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have e1 : L (1, 0) = (Real.cos (a p.2.re), ⟨0, -Real.sin (a p.2.re)⟩) := by
    refine (hline (1, 0)).unique ?_
    have e : (fun t : ℝ => turnMap a (p + t • ((1 : ℝ), (0 : ℂ)))) = fun t =>
        turnMap a p + t • ((Real.cos (a p.2.re), ⟨0, -Real.sin (a p.2.re)⟩) : ℝ × ℂ) := by
      funext t
      refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [turnMap] <;> ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((Real.cos (a p.2.re), ⟨0, -Real.sin (a p.2.re)⟩) : ℝ × ℂ)).const_add (turnMap a p)
  have e3 : L (0, Complex.I) = (Real.sin (a p.2.re), ⟨0, Real.cos (a p.2.re)⟩) := by
    refine (hline (0, Complex.I)).unique ?_
    have e : (fun t : ℝ => turnMap a (p + t • ((0 : ℝ), Complex.I))) = fun t =>
        turnMap a p + t • ((Real.sin (a p.2.re), ⟨0, Real.cos (a p.2.re)⟩) : ℝ × ℂ) := by
      funext t
      refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [turnMap] <;> ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((Real.sin (a p.2.re), ⟨0, Real.cos (a p.2.re)⟩) : ℝ × ℂ)).const_add (turnMap a p)
  have e2 : (L (0, 1)).2.re = 1 := by
    have h1 : HasDerivAt (fun t : ℝ => reSnd (turnMap a (p + t • ((0 : ℝ), (1 : ℂ)))))
        (reSnd (L (0, 1))) 0 := reSnd.hasFDerivAt.comp_hasDerivAt 0 (hline _)
    have e : (fun t : ℝ => reSnd (turnMap a (p + t • ((0 : ℝ), (1 : ℂ))))) =
        fun t => p.2.re + t := by
      funext t
      simp [reSnd_apply, turnMap]
    rw [e] at h1
    exact h1.unique ((hasDerivAt_id (0 : ℝ)).const_add p.2.re)
  rw [ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, e1, e2, e3]
  nlinarith [Real.sin_sq_add_cos_sq (a p.2.re)]

/-- The half twist of space maps into the interior of the model space. -/
theorem twistMap_mem_interior (p : ℝ × ℂ) :
    twistMap p ∈ 𝓘(ℝ, ℝ × ℂ).interior (ℝ × ℂ) := by
  rw [ModelWithCorners.interior_eq_univ]
  exact mem_univ _

/-- The half twist of space preserves the periodic lines. -/
theorem twistMap_mem_periodicLines (p : ℝ × ℂ) :
    twistMap p ∈ periodicLines ↔ p ∈ periodicLines := by
  have hsin : ∀ x : ℝ, (∃ n : ℤ, x = 26 / 5 * n) → Real.sin (edgeTwistAngle x) = 0 := by
    rintro x ⟨n, rfl⟩
    rcases le_or_gt n 0 with hn | hn
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      rw [edgeTwistAngle_of_le (by linarith), Real.sin_zero]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [edgeTwistAngle_of_ge (by linarith), Real.sin_pi]
  have hiff : ∀ q : ℝ × ℂ, q ∈ periodicLines ↔
      (∃ n : ℤ, q.2.re = 26 / 5 * n) ∧ q.2.im = 0 := by
    intro q
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨⟨n, by rw [hn]; norm_num [Complex.mul_re]⟩, by rw [hn]; norm_num [Complex.mul_im]⟩
    · rintro ⟨⟨n, hn⟩, hi⟩
      exact ⟨n, Complex.ext (by rw [hn]; norm_num [Complex.mul_re])
        (by rw [hi]; norm_num [Complex.mul_im])⟩
  rw [hiff, hiff]
  refine and_congr_right fun hn => ?_
  change ∃ n : ℤ, p.2.re = 26 / 5 * (n : ℝ) at hn
  have h0 := hsin _ hn
  have h1 : Real.cos (edgeTwistAngle p.2.re) ≠ 0 := fun hc => by
    nlinarith [Real.sin_sq_add_cos_sq (edgeTwistAngle p.2.re), (hsin _ hn)]
  show p.2.im * Real.cos (edgeTwistAngle p.2.re) - p.1 * Real.sin (edgeTwistAngle p.2.re) = 0 ↔ _
  change Real.sin (edgeTwistAngle p.2.re) = 0 at h0
  rw [h0, mul_zero, sub_zero, mul_eq_zero, or_iff_left h1]

/-! ### The coordinates of the window -/

/-- The coordinates of the window around the middle of the standard band: the height runs along
the real axis from `21/10` to `31/10`, and the disc is scaled by `21/5` in the transverse plane. -/
def twistCoords (q : ℝ × ℂ) : ℝ × ℂ :=
  (21 / 5 * q.2.im, ⟨13 / 5 + q.1 / 2, 21 / 5 * q.2.re⟩)

/-- The coordinates of the window are smooth. -/
theorem contMDiff_twistCoords : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ twistCoords := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have h : ContDiff ℝ ∞ twistCoords := (contDiff_const.mul him).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.add (contDiff_fst.div_const 2)).prodMk (contDiff_const.mul hre)))
  exact h.contMDiff

/-- The coordinates of the window are injective. -/
theorem injective_twistCoords : Function.Injective twistCoords := by
  intro q q' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p : ℝ × ℂ => p.2.re) h
  have h3 := congrArg (fun p : ℝ × ℂ => p.2.im) h
  simp only [twistCoords] at h1 h2 h3
  exact Prod.ext (by linarith) (Complex.ext (by linarith) (by linarith))

/-- The differential of the coordinates of the window is bijective. -/
theorem bijective_mfderiv_twistCoords (q : ℝ × ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) twistCoords q) := by
  let L : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ) :=
    { toFun := fun v => (21 / 5 * v.2.im, ⟨v.1 / 2, 21 / 5 * v.2.re⟩)
      map_add' := fun v w => by refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> ring
      map_smul' := fun c v => by refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> ring }
  have hc : twistCoords = fun q : ℝ × ℂ =>
      L.toContinuousLinearMap q + ((0 : ℝ), ⟨13 / 5, 0⟩) := by
    funext q
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [twistCoords, L] <;> ring
  have hd : HasFDerivAt twistCoords L.toContinuousLinearMap q := by
    rw [hc]
    exact L.toContinuousLinearMap.hasFDerivAt.add_const _
  have hi : Function.Injective L := by
    intro v w h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p : ℝ × ℂ => p.2.re) h
    have h3 := congrArg (fun p : ℝ × ℂ => p.2.im) h
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2 h3
    exact Prod.ext (by linarith) (Complex.ext (by linarith) (by linarith))
  rw [mfderiv_eq_fderiv, hd.fderiv]
  have hb : Function.Bijective (L : ℝ × ℂ → ℝ × ℂ) :=
    ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  exact hb

/-- The window in coordinates: the open cylinder around the middle of the band. -/
theorem image_twistWindow : twistCoords '' twistWindow =
    {p | 21 / 10 < p.2.re ∧ p.2.re < 31 / 10 ∧ p.1 ^ 2 + p.2.im ^ 2 < (21 / 5) ^ 2} := by
  have hn : ∀ z : ℂ, ‖z‖ < 1 ↔ z.re ^ 2 + z.im ^ 2 < 1 := fun z => by
    rw [Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply]
    constructor <;> intro h <;> nlinarith [h]
  ext p
  constructor
  · rintro ⟨q, ⟨ht, hz⟩, rfl⟩
    obtain ⟨ha, hb⟩ := abs_lt.1 ht
    have := (hn _).1 hz
    simp only [twistCoords, mem_setOf_eq]
    exact ⟨by linarith, by linarith, by nlinarith⟩
  · rintro ⟨ha, hb, hc⟩
    refine ⟨(2 * (p.2.re - 13 / 5), ⟨5 / 21 * p.2.im, 5 / 21 * p.1⟩), ⟨?_, (hn _).2 ?_⟩, ?_⟩
    · exact abs_lt.2 ⟨by linarith, by linarith⟩
    · nlinarith
    · refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [twistCoords] <;> ring

/-- The straight strip in coordinates: the middle of the standard band. -/
theorem image_straightStrip : twistCoords '' straightStrip =
    {p | p.1 = 0 ∧ 21 / 10 < p.2.re ∧ p.2.re < 31 / 10 ∧ |p.2.im| ≤ 21 / 10} := by
  ext p
  constructor
  · rintro ⟨q, ⟨ht, hi, hr⟩, rfl⟩
    obtain ⟨ha, hb⟩ := abs_lt.1 ht
    obtain ⟨hc, hd⟩ := abs_le.1 hr
    simp only [twistCoords, mem_setOf_eq, hi, mul_zero, true_and]
    exact ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h0, ha, hb, hc⟩
    obtain ⟨hc, hd⟩ := abs_le.1 hc
    refine ⟨(2 * (p.2.re - 13 / 5), ⟨5 / 21 * p.2.im, 0⟩), ⟨abs_lt.2 ⟨by linarith, by linarith⟩,
      rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩, ?_⟩
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [twistCoords, h0] <;> ring

/-- The middle segment of the straight strip in coordinates lies over the midpoint `13/5`. -/
theorem re_of_mem_image_slice {p : ℝ × ℂ}
    (h : p ∈ twistCoords '' {q ∈ straightStrip | q.1 = 0}) : p.2.re = 13 / 5 := by
  obtain ⟨q, ⟨-, hq⟩, rfl⟩ := h
  show 13 / 5 + q.1 / 2 = 13 / 5
  rw [hq, zero_div, add_zero]

/-- The half twist of space turns the straight strip into the twisted strip. -/
theorem twistMap_image_straightStrip :
    twistMap '' (twistCoords '' straightStrip) = twistCoords '' twistedStrip := by
  have key : ∀ (t r : ℝ), twistMap (twistCoords (t, (r : ℂ))) = twistCoords (t, (r : ℂ) *
      Complex.exp ((Real.pi * Real.smoothTransition (t + 1 / 2) : ℝ) * Complex.I)) := by
    intro t r
    have ha : edgeTwistAngle (13 / 5 + t / 2) = Real.pi * Real.smoothTransition (t + 1 / 2) := by
      unfold edgeTwistAngle
      congr 2
      ring
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [twistMap, turnMap, twistCoords, ha,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul] <;> ring
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨⟨t, z⟩, ⟨ht, hi, hr⟩, rfl⟩, rfl⟩
    have hz : z = (z.re : ℂ) := Complex.ext rfl hi
    refine ⟨(t, (z.re : ℂ) *
      Complex.exp ((Real.pi * Real.smoothTransition (t + 1 / 2) : ℝ) * Complex.I)),
      ⟨ht, z.re, hr, rfl⟩, ?_⟩
    rw [← key, ← hz]
  · rintro _ ⟨⟨t, z⟩, ⟨ht, r, hr, hz⟩, rfl⟩
    change z = (r : ℂ) *
      Complex.exp ((Real.pi * Real.smoothTransition (t + 1 / 2) : ℝ) * Complex.I) at hz
    subst hz
    exact ⟨_, ⟨(t, (r : ℂ)), ⟨ht, Complex.ofReal_im r, by rwa [Complex.ofReal_re]⟩, rfl⟩, key t r⟩

/-! ### The twisted edge -/

namespace TreeClasper

/-- The edge between two disk-leaves with one half-twist in its band, for the periodic lines. -/
def twistedEdge : TreeClasper stdOr periodicLines where
  toGraphClasper := periodicEdge.toGraphClasper.map stdOr periodicLines twistMap
    (contDiff_turnMap contDiff_edgeTwistAngle).contMDiff (injective_turnMap _)
    (preserves_turnMap contDiff_edgeTwistAngle) twistMap_mem_interior twistMap_mem_periodicLines
  isTree := GraphClasper.IsTree.map (contDiff_turnMap contDiff_edgeTwistAngle).contMDiff
    (injective_turnMap _) (preserves_turnMap contDiff_edgeTwistAngle) twistMap_mem_interior
    twistMap_mem_periodicLines periodicEdge.isTree (isEmbedding_turnMap contDiff_edgeTwistAngle)

/-- The surface of the twisted edge is the image of that of the edge. -/
theorem carrier_twistedEdge : twistedEdge.carrier = twistMap '' periodicEdge.carrier :=
  GraphClasper.carrier_map periodicEdge.toGraphClasper
    (contDiff_turnMap contDiff_edgeTwistAngle).contMDiff (injective_turnMap _)
    (preserves_turnMap contDiff_edgeTwistAngle) twistMap_mem_interior twistMap_mem_periodicLines

/-- The surface of the edge between two disk-leaves. -/
theorem carrier_periodicEdge :
    periodicEdge.carrier = stdDisc ∪ stdFlip false '' stdDisc ∪ stdBand :=
  edgeTree_carrier periodicLines (exChart_mem_iff_of_segments
    mem_periodicLines_iff_of_mem_diskLeafDomain stdFlip_mem_periodicLines_iff_of_mem_diskLeafDomain)

/-- The two disk-leaves lie on either side of the band: the real parts are at most `2` on the
first and at least `16/5` on the second. -/
theorem re_diskLeaf_periodicEdge :
    (∀ p ∈ periodicEdge.diskLeaf (0 : Fin 2), p.2.re ≤ 2) ∧
      ∀ p ∈ periodicEdge.diskLeaf (1 : Fin 2), 16 / 5 ≤ p.2.re := by
  have h2 : ∀ p ∈ stdDisc, p.2.re ≤ 2 := fun p hp => by
    simpa [slotDir_zero] using hp.2.2 0
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · have hD : periodicEdge.diskLeaf (0 : Fin 2) = stdDisc := Set.image_id _
    exact h2 p (hD ▸ hp)
  · have hD : periodicEdge.diskLeaf (1 : Fin 2) = stdFlip false '' stdDisc := rfl
    obtain ⟨q, hq, rfl⟩ := hD ▸ hp
    have := h2 q hq
    rw [stdFlip_false]
    show 16 / 5 ≤ ((26 / 5 : ℂ) - q.2).re
    norm_num [Complex.sub_re]
    linarith

/-- The half twist of space maps each disk-leaf of the edge onto itself. -/
theorem twistMap_image_diskLeaf (d : Fin 2) :
    twistMap '' periodicEdge.diskLeaf d = periodicEdge.diskLeaf d := by
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · conv_rhs => rw [← Set.image_id (periodicEdge.diskLeaf (0 : Fin 2))]
    refine Set.image_congr fun p hp => ?_
    have := re_diskLeaf_periodicEdge.1 p hp
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
      simp [twistMap, turnMap, edgeTwistAngle_of_le (show p.2.re ≤ 47 / 20 by linarith)]
  · have hD : periodicEdge.diskLeaf (1 : Fin 2) = stdFlip false '' stdDisc := rfl
    have hconj : ∀ q ∈ stdDisc, ((0 : ℝ), (starRingEnd ℂ) q.2) ∈ stdDisc := by
      rintro q ⟨-, hn, hk⟩
      refine ⟨rfl, by simpa using hn, fun k => ?_⟩
      have e0 := hk 0
      have e1 := hk 1
      have e2 := hk 2
      simp only [slotDir_one_eq, slotDir_two_eq, slotDir_zero, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, map_one, Complex.one_re, Complex.one_im] at e0 e1 e2
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals
        simp only [slotDir_one_eq, slotDir_two_eq, slotDir_zero, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, map_one, Complex.one_re, Complex.one_im]
        linarith
    have key : ∀ q ∈ stdDisc, twistMap (stdFlip false q) =
        stdFlip false (0, (starRingEnd ℂ) q.2) := by
      intro q hq
      have h := re_diskLeaf_periodicEdge.2 (stdFlip false q) (hD ▸ mem_image_of_mem _ hq)
      rw [stdFlip_false] at h ⊢
      have h' : edgeTwistAngle (26 / 5 - q.2.re) = Real.pi := edgeTwistAngle_of_ge (by
        change 16 / 5 ≤ ((26 / 5 : ℂ) - q.2).re at h
        norm_num [Complex.sub_re] at h
        linarith)
      rw [stdFlip_false]
      refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [twistMap, turnMap, h', hq.1]
    show twistMap '' periodicEdge.diskLeaf (1 : Fin 2) = periodicEdge.diskLeaf (1 : Fin 2)
    rw [hD]
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨_, hconj q hq, (key q hq).symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨_, ⟨_, hconj q hq, rfl⟩, ?_⟩
      rw [key _ (hconj q hq), Complex.conj_conj]
      exact congrArg (stdFlip false) (Prod.ext hq.1.symm rfl)

/-- The twisted edge is simple. -/
theorem isSimple_twistedEdge : twistedEdge.IsSimple := by
  refine ⟨isSimple_periodicEdge.1, fun d => ?_⟩
  obtain ⟨x, hx⟩ := isSimple_periodicEdge.2 d
  exact ⟨x, by
    show twistMap '' periodicEdge.diskLeaf d ∩ periodicLines = {x}
    rw [twistMap_image_diskLeaf d]
    exact hx⟩

/-- The window does not meet the periodic lines. -/
theorem disjoint_twistWindow : Disjoint (twistCoords '' twistWindow) periodicLines := by
  rw [image_twistWindow, disjoint_left]
  rintro p ⟨ha, hb, -⟩ ⟨n, hn⟩
  have hre : p.2.re = 26 / 5 * (n : ℝ) := by rw [hn]; norm_num [Complex.mul_re]
  rcases le_or_gt n 0 with h | h
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    linarith

/-- The surface of the edge meets the window in the straight strip. -/
theorem twistWindow_inter_periodicEdge :
    twistCoords '' twistWindow ∩ periodicEdge.carrier = twistCoords '' straightStrip := by
  rw [image_twistWindow, image_straightStrip, carrier_periodicEdge]
  ext p
  constructor
  · rintro ⟨⟨ha, hb, hc⟩, (hp | hp) | hp⟩
    · have := re_diskLeaf_periodicEdge.1 p (show p ∈ periodicEdge.diskLeaf (0 : Fin 2) from
        show p ∈ id '' stdDisc by rwa [image_id])
      linarith
    · have := re_diskLeaf_periodicEdge.2 p hp
      linarith
    · exact ⟨hp.1, ha, hb, hp.2.2.2⟩
  · rintro ⟨h0, ha, hb, hc⟩
    refine ⟨⟨ha, hb, ?_⟩, Or.inr ⟨h0, by linarith, by linarith, hc⟩⟩
    obtain ⟨hc, hd⟩ := abs_le.1 hc
    rw [h0]
    nlinarith

/-- The straight strip lies in the band of the edge. -/
theorem straightStrip_subset_edge :
    twistCoords '' straightStrip ⊆ periodicEdge.edge (0 : Fin 1) := by
  have hband : periodicEdge.edge (0 : Fin 1) = stdBand := rfl
  rw [hband, image_straightStrip]
  rintro p ⟨h0, ha, hb, hc⟩
  exact ⟨h0, by linarith, by linarith, hc⟩

/-- The half twist of space maps the window onto itself. -/
theorem twistMap_image_twistWindow :
    twistMap '' (twistCoords '' twistWindow) = twistCoords '' twistWindow := by
  rw [image_twistWindow]
  apply Subset.antisymm
  · rintro _ ⟨p, ⟨ha, hb, hc⟩, rfl⟩
    refine ⟨ha, hb, ?_⟩
    rw [twistMap, radius_turnMap]
    exact hc
  · rintro p ⟨ha, hb, hc⟩
    refine ⟨turnMap (fun x => -edgeTwistAngle x) p, ⟨ha, hb, ?_⟩, ?_⟩
    · rw [radius_turnMap]
      exact hc
    · have := turnMap_neg_turnMap (fun x => -edgeTwistAngle x) p
      simpa [twistMap] using this

/-- The surface of the twisted edge meets the window in the twisted strip, which lies in its
band. -/
theorem twistWindow_inter_twistedEdge :
    twistCoords '' twistWindow ∩ twistedEdge.carrier = twistCoords '' twistedStrip ∧
      twistCoords '' twistedStrip ⊆ twistedEdge.edge (0 : Fin 1) := by
  refine ⟨?_, ?_⟩
  · rw [carrier_twistedEdge, ← twistMap_image_straightStrip, ← twistWindow_inter_periodicEdge,
      image_inter (f := twistMap) (injective_turnMap _), twistMap_image_twistWindow]
  · rw [← twistMap_image_straightStrip]
    exact image_mono straightStrip_subset_edge

/-- Outside the window the band of the twisted edge is that of the edge. -/
theorem edge_twistedEdge_diff :
    twistedEdge.edge (0 : Fin 1) \ twistCoords '' twistWindow =
      periodicEdge.edge (0 : Fin 1) \ twistCoords '' twistWindow := by
  have hband : periodicEdge.edge (0 : Fin 1) = stdBand := rfl
  have hinv := twistMap_image_twistWindow
  show twistMap '' periodicEdge.edge (0 : Fin 1) \ twistCoords '' twistWindow =
    periodicEdge.edge (0 : Fin 1) \ twistCoords '' twistWindow
  refine (((image_sdiff (f := twistMap) (injective_turnMap _) _ _).trans
    (congrArg (fun W => twistMap '' periodicEdge.edge (0 : Fin 1) \ W) hinv)).symm).trans ?_
  have key : ∀ p ∈ periodicEdge.edge (0 : Fin 1) \ twistCoords '' twistWindow,
      twistMap p ∈ periodicEdge.edge (0 : Fin 1) \ twistCoords '' twistWindow ∧
        twistMap (twistMap p) = p := by
    rw [hband, image_twistWindow]
    rintro p ⟨⟨h0, ha, hb, hc⟩, hout⟩
    have hx : p.2.re ≤ 21 / 10 ∨ 31 / 10 ≤ p.2.re := by
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      obtain ⟨hc, hd⟩ := abs_le.1 hc
      exact hout ⟨hcon.1, hcon.2, by rw [h0]; nlinarith⟩
    rcases hx with hx | hx
    · have e : twistMap p = p := by
        ext <;> simp [twistMap, turnMap, edgeTwistAngle_of_le (show p.2.re ≤ 47 / 20 by linarith)]
      rw [e, e]
      exact ⟨⟨⟨h0, ha, hb, hc⟩, hout⟩, rfl⟩
    · have e : ∀ q : ℝ × ℂ, q.2.re = p.2.re → twistMap q = (-q.1, ⟨q.2.re, -q.2.im⟩) := by
        intro q hq
        refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [twistMap, turnMap, hq,
          edgeTwistAngle_of_ge (show 57 / 20 ≤ p.2.re by linarith)]
      refine ⟨?_, by rw [e p rfl, e (-p.1, ⟨p.2.re, -p.2.im⟩) rfl]; refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp⟩
      rw [e p rfl]
      refine ⟨⟨by show -p.1 = 0; rw [h0, neg_zero], ha, hb, ?_⟩, ?_⟩
      · show |(-p.2.im)| ≤ 21 / 10
        rw [abs_neg]
        exact hc
      · rintro ⟨-, h31, -⟩
        exact absurd h31 (not_lt.2 hx)
  refine Subset.antisymm (image_subset_iff.2 fun p hp => (key p hp).1) fun p hp => ?_
  exact ⟨twistMap p, (key p hp).1, (key p hp).2⟩

/-- The middle segment of the strip separates the two disk-leaves of the edge. -/
theorem slice_separates :
    ∀ x ∈ periodicEdge.diskLeaf (0 : Fin 2), ∀ y ∈ periodicEdge.diskLeaf (1 : Fin 2),
      connectedComponentIn
          (periodicEdge.carrier \ twistCoords '' {p ∈ straightStrip | p.1 = 0}) x ≠
        connectedComponentIn
          (periodicEdge.carrier \ twistCoords '' {p ∈ straightStrip | p.1 = 0}) y := by
  intro x hx y hy heq
  set S := periodicEdge.carrier \ twistCoords '' {q ∈ straightStrip | q.1 = 0} with hS
  have hx' := re_diskLeaf_periodicEdge.1 x hx
  have hy' := re_diskLeaf_periodicEdge.2 y hy
  have hyS : y ∈ S := ⟨periodicEdge.toGraphClasper.diskLeaf_subset_carrier _ hy, fun h => by
    have := re_of_mem_image_slice h
    linarith⟩
  have hxS : x ∈ S := ⟨periodicEdge.toGraphClasper.diskLeaf_subset_carrier _ hx, fun h => by
    have := re_of_mem_image_slice h
    linarith⟩
  have hyC : y ∈ connectedComponentIn S x := heq ▸ mem_connectedComponentIn hyS
  obtain ⟨z, hz, hz'⟩ := (isPreconnected_connectedComponentIn (F := S) (x := x)).intermediate_value
    (mem_connectedComponentIn hxS) hyC reSnd.continuous.continuousOn
    (show (13 / 5 : ℝ) ∈ Icc (reSnd x) (reSnd y) from
      ⟨by rw [reSnd_apply]; linarith, by rw [reSnd_apply]; linarith⟩)
  have hzS := connectedComponentIn_subset _ _ hz
  refine hzS.2 ?_
  rw [reSnd_apply] at hz'
  have hzc := hzS.1
  rw [carrier_periodicEdge] at hzc
  rcases hzc with (h | h) | ⟨h0, -, -, hc⟩
  · have := re_diskLeaf_periodicEdge.1 z (show z ∈ periodicEdge.diskLeaf (0 : Fin 2) from
        show z ∈ id '' stdDisc by rwa [image_id])
    linarith
  · have := re_diskLeaf_periodicEdge.2 z h
    linarith
  · obtain ⟨hc, hd⟩ := abs_le.1 hc
    refine ⟨(0, ⟨5 / 21 * z.2.im, 0⟩), ⟨⟨by norm_num, rfl,
      abs_le.2 ⟨by linarith, by linarith⟩⟩, rfl⟩, ?_⟩
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [twistCoords, h0, hz'] <;> ring

end TreeClasper

end Clasper

end
