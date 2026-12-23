/-
The Y-clasper of the flat 3-torus whose three leaves run around the three circles of the torus.
-/
import Canon.Lemmas.Clasper.TorusY.Footprint
import Canon.Lemmas.Clasper.SurgeryClopen
import Canon.Lemmas.Clasper.PairOfPants
import Canon.Lemmas.Clasper.TreeCount

/-!
# The Y-clasper of the 3-torus

The flat 3-torus carries a Y-clasper whose node and bands are those of the flat Y-clasper, in a
small ball, and whose three leaves run once around the three circles of the torus: the leaf at
slot `0` around a horizontal circle, the leaf at slot `2` around another horizontal circle, and
the leaf at slot `1`, a helicoidal ramp over a flat annulus, around the vertical circle.  Its
star charts are the covering `Clasper.TorusY.toTorus` for the node and the covering composed
with the leaf maps of `Clasper.TorusY.leafP`, `leafV`, `leafS` for the leaves
(`Clasper.TorusY.torusYChart`).

## Main definitions and results

* `Clasper.TorusY.isAtlas_torusY`: the star charts form an atlas.
* `Clasper.TorusY.torusY`: the graph clasper, with one node, three leaves and three edges.
* `Clasper.TorusY.isConnected_torusY_carrier`: its surface is connected.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper.TorusY

/-- On the left half plane the covering composed with a leaf map is the covering composed with
the corresponding smooth branch of the leaf map. -/
theorem toTorus_leafP_eq {p : ℝ × ℂ} (h : p.2.re < 0) :
    toTorus (leafP p) = toTorus (leafPLeft p) := by
  rw [leafP_eq_leafPLeft h]
  split_ifs with him
  · have e : ((0 : ℝ), ((28 * Real.pi : ℝ) : ℂ) * Complex.I) = period 0 1 0 := by
      simp [period]
    rw [e, toTorus_add_period]
  · rw [show ((0 : ℝ), (0 : ℂ)) = 0 from rfl, add_zero]

/-- On the left half plane the covering composed with the leaf map at slot `1` is the covering
composed with its smooth branch. -/
theorem toTorus_leafV_eq {p : ℝ × ℂ} (h : p.2.re < 0) :
    toTorus (leafV p) = toTorus (leafVLeft p) := by
  rw [leafV_eq_leafVLeft h]
  split_ifs with him
  · have e : leafVLeft p - ((16 : ℝ), (0 : ℂ)) = leafVLeft p + period (-1) 0 0 := by
      rw [sub_eq_add_neg]
      congr 1
      simp [period]
    rw [e, toTorus_add_period]
  · rw [show ((0 : ℝ), (0 : ℂ)) = 0 from rfl, sub_zero]

/-- On the left half plane the covering composed with the leaf map at slot `2` is the covering
composed with its smooth branch. -/
theorem toTorus_leafS_eq {p : ℝ × ℂ} (h : p.2.re < 0) :
    toTorus (leafS p) = toTorus (leafSLeft p) := by
  rw [leafS_eq_leafSLeft h]
  split_ifs with him
  · have e : ((0 : ℝ), slotDir 2 * (((28 * Real.pi : ℝ) : ℂ) * Complex.I)) = period 0 0 1 := by
      simp [period]
    rw [e, toTorus_add_period]
  · rw [show ((0 : ℝ), (0 : ℂ)) = 0 from rfl, add_zero]

/-! ### The leaf maps, uniformly in the slot -/

/-- The leaf map at slot `k`. -/
private def leafMap (k : Fin 3) : ℝ × ℂ → ℝ × ℂ := ![leafP, leafV, leafS] k

/-- The smooth branch on the left half plane of the leaf map at slot `k`. -/
private def leafMapLeft (k : Fin 3) : ℝ × ℂ → ℝ × ℂ := ![leafPLeft, leafVLeft, leafSLeft] k

/-- On the left half plane the covering composed with the leaf map at a slot is the covering
composed with its smooth branch. -/
private theorem toTorus_leafMap_eq (k : Fin 3) {p : ℝ × ℂ} (h : p.2.re < 0) :
    toTorus (leafMap k p) = toTorus (leafMapLeft k p) := by
  fin_cases k
  · exact toTorus_leafP_eq h
  · exact toTorus_leafV_eq h
  · exact toTorus_leafS_eq h

/-- The leaf map at each slot is smooth over the slit plane. -/
private theorem contDiffAt_leafMap (k : Fin 3) {p : ℝ × ℂ} (h : p.2 ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (leafMap k) p := by
  fin_cases k
  · exact contDiffAt_leafP h
  · exact contDiffAt_leafV h
  · exact contDiffAt_leafS h

/-- The smooth branch of the leaf map at each slot is smooth over the open left half plane. -/
private theorem contDiffAt_leafMapLeft (k : Fin 3) {p : ℝ × ℂ} (h : p.2.re < 0) :
    ContDiffAt ℝ ∞ (leafMapLeft k) p := by
  fin_cases k
  · exact contDiffAt_leafPLeft h
  · exact contDiffAt_leafVLeft h
  · exact contDiffAt_leafSLeft h

/-- The differential of the leaf map at each slot is bijective over the slit plane, within the
radius `7`. -/
private theorem bijective_fderiv_leafMap (k : Fin 3) {p : ℝ × ℂ} (h : p.2 ∈ Complex.slitPlane)
    (hr : ‖p.2‖ < 7) : Function.Bijective (fderiv ℝ (leafMap k) p) := by
  fin_cases k
  · exact bijective_fderiv_leafP h hr
  · exact bijective_fderiv_leafV h
  · exact bijective_fderiv_leafS h hr

/-- The differential of the smooth branch of the leaf map at each slot is bijective over the open
left half plane. -/
private theorem bijective_fderiv_leafMapLeft (k : Fin 3) {p : ℝ × ℂ} (h : p.2.re < 0) :
    Function.Bijective (fderiv ℝ (leafMapLeft k) p) := by
  fin_cases k
  · exact bijective_fderiv_leafPLeft h
  · exact bijective_fderiv_leafVLeft h
  · exact bijective_fderiv_leafSLeft h

/-- A nonzero complex number outside the slit plane has negative real part. -/
private theorem re_neg_of_notMem_slitPlane {z : ℂ} (hz : z ≠ 0) (h : z ∉ Complex.slitPlane) :
    z.re < 0 := by
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  rcases h.1.lt_or_eq with h1 | h1
  · exact h1
  · exact absurd (Complex.ext h1 h.2) hz

/-- The points of the model space over the open left half plane form an open set. -/
private theorem isOpen_re_neg : IsOpen {q : ℝ × ℂ | q.2.re < 0} :=
  isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const

/-- On the left half plane the chart of a leaf is the covering composed with the left branch of
the leaf map. -/
private theorem torusYChart_inl_eventuallyEq (k : Fin 3) {p : ℝ × ℂ} (h : p.2.re < 0) :
    torusYChart (Sum.inl k) =ᶠ[𝓝 p] fun q => toTorus (leafMapLeft k q) := by
  filter_upwards [isOpen_re_neg.mem_nhds h] with q hq
  exact toTorus_leafMap_eq k hq

/-- The planar component of a point of the domain of a leaf is not zero. -/
private theorem ne_zero_of_mem_leafDomain {p : ℝ × ℂ} (hp : p ∈ leafDomain) : p.2 ≠ 0 := by
  intro h
  have h2 : 2 / 5 < ‖p.2‖ := hp.2
  rw [h, norm_zero] at h2
  norm_num at h2

/-- The planar component of a point of the domain of a leaf has modulus less than `7`. -/
private theorem norm_lt_seven_of_mem_leafDomain {p : ℝ × ℂ} (hp : p ∈ leafDomain) :
    ‖p.2‖ < 7 := by
  rcases hp.1 with ⟨-, h⟩ | ⟨-, h1, h2, h3⟩
  · linarith
  · have := Complex.norm_le_abs_re_add_abs_im p.2
    rw [abs_of_pos h1] at this
    linarith

/-- The covering composed with a map which is smooth at a point is smooth at that point. -/
private theorem contMDiffAt_toTorus_comp {f : ℝ × ℂ → ℝ × ℂ} {p : ℝ × ℂ}
    (hf : ContDiffAt ℝ ∞ f p) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun q => toTorus (f q)) p :=
  contMDiff_toTorus.contMDiffAt.comp p hf.contMDiffAt

/-- The star chart of a leaf of the Y-clasper of the torus is smooth at every point of the domain of
a leaf. -/
private theorem contMDiffAt_torusYChart_inl (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ leafDomain) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (torusYChart (Sum.inl k)) p := by
  by_cases hs : p.2 ∈ Complex.slitPlane
  · exact contMDiffAt_toTorus_comp (contDiffAt_leafMap k hs)
  · have hre := re_neg_of_notMem_slitPlane (ne_zero_of_mem_leafDomain hp) hs
    exact (contMDiffAt_toTorus_comp (contDiffAt_leafMapLeft k hre)).congr_of_eventuallyEq
      (torusYChart_inl_eventuallyEq k hre)

/-- The star charts of the Y-clasper of the torus are smooth on their domains. -/
theorem contMDiffOn_torusYChart (c : Fin 3 ⊕ Fin 0 ⊕ Fin 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (torusYChart c) (chartDomain c) := by
  rcases c with k | d | v
  · exact fun p hp => (contMDiffAt_torusYChart_inl k hp).contMDiffWithinAt
  · exact d.elim0
  · exact contMDiff_toTorus.contMDiffOn

/-- The covering composed with a map whose differential at a point is bijective has a bijective
differential at that point. -/
private theorem bijective_mfderiv_toTorus_comp {f : ℝ × ℂ → ℝ × ℂ} {p : ℝ × ℂ}
    (hf : DifferentiableAt ℝ f p) (hb : Function.Bijective (fderiv ℝ f p)) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q => toTorus (f q)) p) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) toTorus (f p) :=
    contMDiff_toTorus.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) f p := hf.mdifferentiableAt
  have e : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q => toTorus (f q)) p =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) toTorus (f p)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) f p) :=
    mfderiv_comp p h1 h2
  rw [e, mfderiv_eq_fderiv]
  exact (bijective_mfderiv_toTorus (f p)).comp hb

/-- The differential of a star chart of the Y-clasper of the torus is bijective at every point of
its domain. -/
theorem bijective_mfderiv_torusYChart (c : Fin 3 ⊕ Fin 0 ⊕ Fin 1) {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (torusYChart c) p) := by
  rcases c with k | d | v
  · have hp' : p ∈ leafDomain := hp
    by_cases hs : p.2 ∈ Complex.slitPlane
    · exact bijective_mfderiv_toTorus_comp ((contDiffAt_leafMap k hs).differentiableAt (by simp))
        (bijective_fderiv_leafMap k hs (norm_lt_seven_of_mem_leafDomain hp'))
    · have hre := re_neg_of_notMem_slitPlane (ne_zero_of_mem_leafDomain hp') hs
      rw [(torusYChart_inl_eventuallyEq k hre).mfderiv_eq]
      exact bijective_mfderiv_toTorus_comp
        ((contDiffAt_leafMapLeft k hre).differentiableAt (by simp))
        (bijective_fderiv_leafMapLeft k hre)
  · exact d.elim0
  · exact bijective_mfderiv_toTorus p

/-! ### The domain of a leaf is connected -/

/-- The open annulus `2/5 < |z| < 3` is preconnected. -/
private theorem isPreconnected_annulus : IsPreconnected {z : ℂ | 2 / 5 < ‖z‖ ∧ ‖z‖ < 3} := by
  have h : {z : ℂ | 2 / 5 < ‖z‖ ∧ ‖z‖ < 3} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) ''
        (Set.Ioo (2 / 5) 3 ×ˢ Set.univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, z.arg), ⟨hz, Set.mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩
      have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
      have hn : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg hρ0]
      show 2 / 5 < ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ ∧
        ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ < 3
      rw [hn]
      exact hρ
  rw [h]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

/-- The domain of the star chart of a leaf is preconnected. -/
theorem isPreconnected_leafDomain : IsPreconnected leafDomain := by
  have hU : IsPreconnected {p : ℝ × ℂ | |p.1| < 1 ∧ 2 / 5 < ‖p.2‖ ∧ ‖p.2‖ < 3} := by
    have h : {p : ℝ × ℂ | |p.1| < 1 ∧ 2 / 5 < ‖p.2‖ ∧ ‖p.2‖ < 3} =
        Metric.ball (0 : ℝ) 1 ×ˢ {z : ℂ | 2 / 5 < ‖z‖ ∧ ‖z‖ < 3} := by
      ext p
      simp [Real.norm_eq_abs]
    rw [h]
    exact (convex_ball (0 : ℝ) 1).isPreconnected.prod isPreconnected_annulus
  have hV : IsPreconnected (stdStrip ∩ {p : ℝ × ℂ | 2 < p.2.re}) := by
    refine (convex_stdStrip.inter ?_).isPreconnected
    have h : {p : ℝ × ℂ | 2 < p.2.re} = Set.univ ×ˢ {z : ℂ | 2 < z.re} := by
      ext p
      simp
    rw [h]
    exact convex_univ.prod (convex_halfSpace_re_gt 2)
  have he : leafDomain = {p : ℝ × ℂ | |p.1| < 1 ∧ 2 / 5 < ‖p.2‖ ∧ ‖p.2‖ < 3} ∪
      (stdStrip ∩ {p : ℝ × ℂ | 2 < p.2.re}) := by
    ext p
    constructor
    · rintro ⟨⟨h1, h2⟩ | hs, h3⟩
      · exact Or.inl ⟨h1, h3, h2⟩
      · by_cases h4 : ‖p.2‖ < 3
        · exact Or.inl ⟨hs.1, h3, h4⟩
        · refine Or.inr ⟨hs, ?_⟩
          obtain ⟨-, hre0, -, him⟩ := hs
          have hsq : ‖p.2‖ ^ 2 = p.2.re ^ 2 + p.2.im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            ring
          have h9 : 9 ≤ ‖p.2‖ ^ 2 := by nlinarith [not_lt.1 h4]
          rw [abs_lt] at him
          show 2 < p.2.re
          nlinarith
    · rintro (⟨h1, h2, h3⟩ | ⟨hs, h2⟩)
      · exact ⟨Or.inl ⟨h1, h3⟩, h2⟩
      · refine ⟨Or.inr hs, ?_⟩
        have h5 : p.2.re ≤ ‖p.2‖ := Complex.re_le_norm _
        have h2' : 2 < p.2.re := h2
        show 2 / 5 < ‖p.2‖
        linarith
  rw [he]
  have hn : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by
    rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  have hre : (5 / 2 : ℂ).re = 5 / 2 := by
    rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_re]
  have him : (5 / 2 : ℂ).im = 0 := by
    rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_im]
  refine IsPreconnected.union ((0 : ℝ), (5 / 2 : ℂ)) ?_ ?_ hU hV
  · refine ⟨?_, ?_, ?_⟩
    · show |(0 : ℝ)| < 1
      simp
    · show 2 / 5 < ‖(5 / 2 : ℂ)‖
      rw [hn]
      norm_num
    · show ‖(5 / 2 : ℂ)‖ < 3
      rw [hn]
      norm_num
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · show |(0 : ℝ)| < 1
      simp
    · show 0 < (5 / 2 : ℂ).re
      rw [hre]
      norm_num
    · show (5 / 2 : ℂ).re < 7 / 2
      rw [hre]
      norm_num
    · show |(5 / 2 : ℂ).im| < 11 / 5
      rw [him]
      norm_num
    · show 2 < (5 / 2 : ℂ).re
      rw [hre]
      norm_num

/-! ### Orientation -/

/-- The charts of the flat Y-clasper form an atlas in the model space, in standard position with
respect to the empty set. -/
private theorem isAtlas_flatY_empty :
    IsAtlas (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (∅ : Set (ℝ × ℂ))
      (fun k : Fin 3 => (fun p => slotRot k (stdFlip false p)) '' stdAnnulus)
      (fun d : Fin 0 => d.elim0) (fun _ : Fin 1 => stdDisc)
      (fun k : Fin 3 => slotRot k '' stdBand) flatYEnds (fun _ => false) flatYChart :=
  isAtlas_flatY ∅ (fun _ _ _ => Set.notMem_empty _) (fun _ _ => Set.notMem_empty _)

/-- The point of height `0` over `2` lies in the domain of a leaf. -/
private theorem zero_two_mem_leafDomain : ((0 : ℝ), (2 : ℂ)) ∈ leafDomain :=
  stdAnnulus_union_stdBand_subset_leafDomain (Or.inr two_mem_stdBand)

/-- The star charts of the Y-clasper of the torus preserve orientation. -/
theorem preservesAt_torusYChart (c : Fin 3 ⊕ Fin 0 ⊕ Fin 1) {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.FlatTorus.orientation 3) (torusYChart c) p := by
  rcases c with k | d | v
  · have hp0 : ((0 : ℝ), (2 : ℂ)) ∈ leafDomain := zero_two_mem_leafDomain
    have hbase : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.FlatTorus.orientation 3)
        (torusYChart (Sum.inl k)) ((0 : ℝ), (2 : ℂ)) := by
      have hflat := isAtlas_flatY_empty.2.1 (Sum.inl k) (0, 2) hp0
      have hsm : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (flatYChart (Sum.inl k))
          ((0 : ℝ), (2 : ℂ)) :=
        ((isAtlas_flatY_empty.1 (Sum.inl k)).contMDiffAt
          (isOpen_leafDomain.mem_nhds hp0)).mdifferentiableAt (by simp)
      have hcomp := (preserves_toTorus (flatYChart (Sum.inl k) (0, 2))).comp hflat.2
        (contMDiff_toTorus.mdifferentiableAt (by simp)) hsm
      refine hcomp.congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : ℝ × ℂ | 11 / 20 * ‖q.2‖ < q.2.re} :=
        isOpen_lt (continuous_const.mul (continuous_norm.comp continuous_snd))
          (Complex.continuous_re.comp continuous_snd)
      have hmem : ((0 : ℝ), (2 : ℂ)) ∈ {q : ℝ × ℂ | 11 / 20 * ‖q.2‖ < q.2.re} := by
        show 11 / 20 * ‖(2 : ℂ)‖ < (2 : ℂ).re
        simp
        norm_num
      filter_upwards [hopen.mem_nhds hmem] with q hq
      show toTorus (slotRot k (stdFlip false q)) = toTorus (torusYModel (Sum.inl k) q)
      rw [torusYModel_inl_of_rigid k (le_of_lt hq)]
    exact hbase.of_isPreconnected isPreconnected_leafDomain
      (fun x hx => (contMDiffAt_torusYChart_inl k hx).of_le (by simp))
      (fun x hx => bijective_mfderiv_torusYChart (Sum.inl k) hx) hp0 hp
  · exact d.elim0
  · exact preserves_toTorus p

/-! ### The atlas -/

/-- The standard band lies in the box on which the charts at the two ends of an edge overlap. -/
private theorem stdBand_subset_stdOverlap : stdBand ⊆ stdOverlap := by
  rintro p ⟨h1, h2, h3, h4⟩
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  rw [h1]
  simp

/-- The image of the standard band under the chart of the leaf at slot `k` is the image of the
band at slot `k` of the node. -/
theorem torusYChart_inl_image_stdBand (k : Fin 3) :
    torusYChart (Sum.inl k) '' stdBand = toTorus '' (slotRot k '' stdBand) := by
  have h6 : slotRot k '' stdBand = flatYChart (Sum.inl k) '' (slotRot 0 '' stdBand) :=
    isAtlas_flatY_empty.2.2.2.2.2.1 (Sum.inl k)
  have h0 : slotRot 0 '' stdBand = stdBand := by
    rw [show slotRot 0 = id from funext slotRot_zero, Set.image_id]
  rw [h6, h0, Set.image_image]
  refine Set.image_congr fun q hq => ?_
  show toTorus (torusYModel (Sum.inl k) q) = toTorus (slotRot k (stdFlip false q))
  rw [torusYModel_inl_of_rigid k (rigid_of_mem_stdOverlap (stdBand_subset_stdOverlap hq)).1]

/-- **The star charts of the Y-clasper of the torus form an atlas**, with the incidences of the
flat Y-clasper and without twists, for the empty link. -/
theorem isAtlas_torusY :
    IsAtlas (Manifold.FlatTorus.orientation 3) (∅ : Set (Manifold.FlatTorus 3))
      (fun k : Fin 3 => torusYChart (Sum.inl k) '' stdAnnulus) (fun d : Fin 0 => d.elim0)
      (fun _ : Fin 1 => toTorus '' stdDisc) (fun k : Fin 3 => toTorus '' (slotRot k '' stdBand))
      flatYEnds (fun _ => false) torusYChart := by
  refine ⟨contMDiffOn_torusYChart, fun c p hp => ⟨?_, preservesAt_torusYChart c hp⟩,
    fun l => rfl, fun d => d.elim0, fun v => rfl, ?_, ?_, fun l p hp => Set.notMem_empty _,
    fun v p hp => Set.notMem_empty _, fun d => d.elim0⟩
  · rw [ModelWithCorners.interior_eq_univ]
    trivial
  · rintro (k | d | ⟨v, k⟩)
    · show toTorus '' (slotRot k '' stdBand) =
        torusYChart (Sum.inl k) '' (slotRot 0 '' stdBand)
      rw [show slotRot 0 = id from funext slotRot_zero, Set.image_id,
        torusYChart_inl_image_stdBand]
    · exact d.elim0
    · rfl
  · intro c c' p p' hp hp'
    rw [torusYChart_eq_iff hp hp']
    exact isAtlas_flatY_empty.2.2.2.2.2.2.1 c c' p p' hp hp'

/-- The Y-clasper of the flat 3-torus, a graph clasper for the empty link with one node, three
edges and three leaves, which run once around the three circles of the torus. -/
def torusY :
    GraphClasper (Manifold.FlatTorus.orientation 3) (∅ : Set (Manifold.FlatTorus 3)) where
  numLeaves := 3
  numDiskLeaves := 0
  numNodes := 1
  numEdges := 3
  leaf := fun k => torusYChart (Sum.inl k) '' stdAnnulus
  diskLeaf := fun d => d.elim0
  node := fun _ => toTorus '' stdDisc
  edge := fun k => toTorus '' (slotRot k '' stdBand)
  exists_atlas' := ⟨flatYEnds, fun _ => false, torusYChart, isAtlas_torusY⟩

/-- The Y-clasper of the torus has one node. -/
@[simp]
theorem torusY_numNodes : torusY.numNodes = 1 := rfl

/-- The Y-clasper of the torus has three edges. -/
@[simp]
theorem torusY_numEdges : torusY.numEdges = 3 := rfl

/-- The surface of the Y-clasper of the torus: the images of the standard disc, of the three
bands and of the three annuli. -/
private theorem torusY_carrier : torusY.carrier =
    (⋃ k : Fin 3, torusYChart (Sum.inl k) '' stdAnnulus) ∪ toTorus '' stdDisc ∪
      ⋃ k : Fin 3, toTorus '' (slotRot k '' stdBand) := by
  unfold GraphClasper.carrier
  have h1 : (⋃ d, torusY.diskLeaf d) = ∅ := by
    rw [Set.iUnion_eq_empty]
    exact fun d => d.elim0
  have h2 : (⋃ v, torusY.node v) = toTorus '' stdDisc := by
    ext p
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩
  rw [h1, h2, Set.union_empty]
  rfl

/-- The surface of the Y-clasper of the torus is connected. -/
theorem isConnected_torusY_carrier : IsConnected torusY.carrier := by
  have h0 : toTorus (0, 0) ∈ toTorus '' stdDisc := ⟨_, zero_mem_stdDisc, rfl⟩
  have hD : IsPreconnected (toTorus '' stdDisc) :=
    convex_stdDisc.isPreconnected.image _ continuous_toTorus.continuousOn
  have hB : ∀ k : Fin 3, IsPreconnected (toTorus '' (slotRot k '' stdBand)) := fun k =>
    (convex_stdBand.isPreconnected.image _ (contDiff_slotRot k).continuous.continuousOn).image _
      continuous_toTorus.continuousOn
  have hL : ∀ k : Fin 3, IsPreconnected (torusYChart (Sum.inl k) '' stdAnnulus) := fun k =>
    isPreconnected_stdAnnulus.image _ ((contMDiffOn_torusYChart (Sum.inl k)).continuousOn.mono
      fun p hp => stdAnnulus_union_stdBand_subset_leafDomain (Or.inl hp))
  have hU : ∀ k : Fin 3, IsPreconnected (toTorus '' stdDisc ∪ toTorus '' (slotRot k '' stdBand) ∪
      torusYChart (Sum.inl k) '' stdAnnulus) := by
    intro k
    have hDB : IsPreconnected (toTorus '' stdDisc ∪ toTorus '' (slotRot k '' stdBand)) :=
      IsPreconnected.union (toTorus (slotRot k (0, 2)))
        ⟨_, slotRot_mem_stdDisc_of_norm_le_two k rfl (by simp), rfl⟩
        ⟨_, ⟨_, two_mem_stdBand, rfl⟩, rfl⟩ hD (hB k)
    refine IsPreconnected.union (torusYChart (Sum.inl k) (0, 2)) (Or.inr ?_)
      ⟨_, ?_, rfl⟩ hDB (hL k)
    · rw [← torusYChart_inl_image_stdBand]
      exact ⟨_, two_mem_stdBand, rfl⟩
    · refine ⟨two_mem_stdDisc, ?_⟩
      show 1 / 2 ≤ ‖(2 : ℂ)‖
      rw [Complex.norm_ofNat]
      norm_num
  have hpre : IsPreconnected (⋃ k : Fin 3, (toTorus '' stdDisc ∪
      toTorus '' (slotRot k '' stdBand) ∪ torusYChart (Sum.inl k) '' stdAnnulus)) :=
    isPreconnected_iUnion ⟨toTorus (0, 0), Set.mem_iInter.2 fun k => Or.inl (Or.inl h0)⟩ hU
  have he : torusY.carrier = ⋃ k : Fin 3, (toTorus '' stdDisc ∪
      toTorus '' (slotRot k '' stdBand) ∪ torusYChart (Sum.inl k) '' stdAnnulus) := by
    rw [torusY_carrier]
    ext p
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ((⟨k, h⟩ | h) | ⟨k, h⟩)
      · exact ⟨k, Or.inr h⟩
      · exact ⟨0, Or.inl (Or.inl h)⟩
      · exact ⟨k, Or.inl (Or.inr h)⟩
    · rintro ⟨k, (h | h) | h⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨k, h⟩
      · exact Or.inl (Or.inl ⟨k, h⟩)
  rw [he]
  exact ⟨⟨toTorus (0, 0), Set.mem_iUnion.2 ⟨0, Or.inl (Or.inl h0)⟩⟩, hpre⟩

end Clasper.TorusY
