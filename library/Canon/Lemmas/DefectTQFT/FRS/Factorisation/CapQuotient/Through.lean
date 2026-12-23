/-
The way through the identified discs of the glued cylinder.
-/
import Canon.Lemmas.CGP.CylinderChartOrientation
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Collar
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# The way through the identified discs

Over the open discs of a pair the glued cylinder is a product of a disc and an interval, which
runs up over the lower cap, through the identified disc and down over the upper one.

## Main definitions

* `DefectTQFT.FRS.ArcPairs.through`: the map of the product, into any image of the cylinder.

## Main results

* `DefectTQFT.FRS.CapCharts.contMDiffAt_through_and_preservesAt`: it is smooth and preserves
  orientation.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Filter Manifold Function
open CGP (planeEuclid)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

open CapModel HalfAngle

namespace CapModel

/-- The point of the disc of a point `(σ, a, b)` of the product: `(a, -b)`. -/
def throughPlane (p : ℝ × ℝ × ℝ) : Plane :=
  planeEuclid (p.2.1, -p.2.2)

/-- The disc coordinate of a point of the product. -/
def throughCoord (p : ℝ × ℝ × ℝ) : Model :=
  (halfLineMk (2 + p.1), throughPlane p)

/-- The product of the open disc with the interval. -/
def throughDomain : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| < 1 ∧ ‖throughPlane p‖ < 1}

theorem continuous_throughPlane : Continuous throughPlane :=
  planeEuclid.continuous.comp (continuous_snd.fst.prodMk continuous_snd.snd.neg)

theorem contMDiff_throughPlane : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ throughPlane :=
  (planeEuclid.contDiff.comp (contDiff_snd.fst.prodMk contDiff_snd.snd.neg)).contMDiff

theorem isOpen_throughDomain : IsOpen throughDomain :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_throughPlane.norm continuous_const)

theorem isPreconnected_throughDomain : _root_.IsPreconnected throughDomain := by
  have h : Convex ℝ (Ioo (-1 : ℝ) 1 ×ˢ {q : ℝ × ℝ | ‖planeEuclid (q.1, -q.2)‖ < 1}) := by
    refine (convex_Ioo _ _).prod fun x hx y hy s t hs ht hst => ?_
    have e : planeEuclid ((s • x + t • y).1, -(s • x + t • y).2) =
        s • planeEuclid (x.1, -x.2) + t • planeEuclid (y.1, -y.2) := by
      rw [← map_smul, ← map_smul, ← map_add]
      refine congrArg planeEuclid (Prod.ext ?_ ?_) <;> simp
      ring
    show ‖planeEuclid _‖ < 1
    rw [e]
    exact mem_ball_zero_iff.1 (convex_ball (0 : Plane) 1 (mem_ball_zero_iff.2 hx)
      (mem_ball_zero_iff.2 hy) hs ht hst)
  have e : throughDomain = Ioo (-1 : ℝ) 1 ×ˢ {q : ℝ × ℝ | ‖planeEuclid (q.1, -q.2)‖ < 1} :=
    Set.ext fun p => and_congr_left fun _ => abs_lt
  rw [e]
  exact h.isPreconnected

theorem depth_throughCoord {p : ℝ × ℝ × ℝ} (hp : -2 < p.1) : depth (throughCoord p) = p.1 := by
  simp only [depth, throughCoord, halfLineCoord_mk_of_nonneg (by linarith : 0 ≤ 2 + p.1)]
  ring

theorem isLocalDiffeomorphAt_throughCoord {p : ℝ × ℝ × ℝ} (hp : -2 < p.1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 1).prod (𝓡 2)) ∞ throughCoord p := by
  refine isLocalDiffeomorphAt_of_inverseOn (g := fun x : Model => ((depth x, x.2 0, -x.2 1) : ℝ × ℝ × ℝ))
    (U := {q | -2 < q.1}) (V := {x : Model | 0 < halfLineCoord x.1})
    (isOpen_lt continuous_const continuous_fst)
    (isOpen_lt continuous_const (continuous_halfLineCoord.comp continuous_fst))
    (fun q hq => ?_) (fun x hx => ?_) hp
  · have hq' : 0 < 2 + q.1 := by linarith [show -2 < q.1 from hq]
    refine ⟨?_, ?_, ?_⟩
    · show 0 < halfLineCoord (halfLineMk (2 + q.1))
      rwa [halfLineCoord_mk_of_nonneg hq'.le]
    · refine Prod.ext (depth_throughCoord hq) (Prod.ext ?_ ?_) <;>
        simp [throughCoord, throughPlane]
    · refine ContMDiffAt.prodMk ?_ contMDiff_throughPlane.contMDiffAt
      rw [contMDiffAt_iff_halfLineCoord_comp]
      refine (((contDiff_const (c := (2 : ℝ))).add contDiff_fst).contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hq] with z hz
      exact halfLineCoord_mk_of_nonneg (by linarith [show -2 < z.1 from hz])
  · refine ⟨show -2 < halfLineCoord x.1 - 2 by linarith [show 0 < halfLineCoord x.1 from hx],
      ?_, ?_⟩
    · refine Prod.ext ?_ ?_
      · simp [throughCoord, depth]
      · ext j
        fin_cases j <;> simp [throughCoord, throughPlane]
    · exact contMDiff_depth.contMDiffAt.prodMk_space
        (((contDiff_piLp_apply 2).contMDiff.comp contMDiff_snd).contMDiffAt.prodMk_space
          ((contDiff_piLp_apply 2).neg.contMDiff.comp contMDiff_snd).contMDiffAt)

end CapModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}

/-- The way through the identified discs of the pair `i` in an image of the cylinder, at the
point `(σ, a, b)`: the height `1 - |σ|` over the point `(a, -b)` of the lower cap for `σ < 0` and
of the upper one for `σ ≥ 0`. -/
def ArcPairs.through (P : ArcPairs S) {X : Type} (q : Icc (0 : ℝ) 1 × S.surface.carrier → X)
    (i : Fin P.num) (p : ℝ × ℝ × ℝ) : X :=
  q (CapCharts.discMap i (sideOf p.1) (throughCoord p))

namespace CapCharts

variable (K : CapCharts P glue)

include K in
theorem contMDiffAt_discMap_of_lt {i : Fin P.num} {b : Bool} {x : Model} (hv : ‖x.2‖ < 1)
    (hb : 0 < side b * depth x) (hw : side b * depth x < 1) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (discMap (P := P) i b) x := by
  refine ContMDiffAt.prodMk (contMDiffAt_topHeight (contMDiffAt_const.mul
    contMDiff_depth.contMDiffAt) ?_) ?_
  · exact ((continuous_const.mul continuous_depth).continuousAt.eventually
      (isOpen_Ioo.eventually_mem (show side b * depth x ∈ Ioo 0 1 from ⟨hb, hw⟩))).mono
        fun _ h => Ioo_subset_Icc_self h
  · exact (K.contMDiffAt_cap i b _ ⟨(discPoint_mem b hv.le).1,
      (neg_neg_of_pos K.width_mem.1).trans_le (discPoint_mem b hv.le).2⟩).comp x
        ((contMDiffAt_discPoint b hv).comp x contMDiffAt_snd)

/-- Off the middle the way through is smooth with bijective differential. -/
theorem contMDiffAt_through_of_ne {i : Fin P.num} {p : ℝ × ℝ × ℝ} (hp : p ∈ throughDomain)
    (h0 : p.1 ≠ 0) :
    letI := K.chartedSpace
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 1).prod (𝓡 2)) ∞ (P.through P.glued i) p ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 1).prod (𝓡 2)) (P.through P.glued i) p) ∧
      P.through P.glued i =ᶠ[𝓝 p]
        P.glued ∘ discMap i (sideOf p.1) ∘ throughCoord := by
  let := K.chartedSpace
  have := K.isManifold
  have := K.isManifold_one
  set b := sideOf p.1 with hb
  have h1 := abs_lt.1 hp.1
  have hd : depth (throughCoord p) = p.1 := depth_throughCoord (by linarith)
  have hpos : 0 < side b * p.1 := lt_of_le_of_ne (side_sideOf_mul _)
    fun h => h0 (eq_zero_of_side_mul_eq_zero h.symm)
  have hlt : side b * p.1 < 1 := lt_of_le_of_lt (le_abs_self _) (by rw [abs_side_mul]; exact hp.1)
  have hev : P.through P.glued i =ᶠ[𝓝 p] P.glued ∘ discMap i b ∘ throughCoord := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
      (show 0 < side b * p.1 from hpos)] with z hz
    have hz' : 0 < side b * z.1 := hz
    have e : sideOf z.1 = b := by
      cases hbb : b <;> simp [hbb, side] at hz'
      · simp [sideOf, hz']
      · simp [sideOf, hz'.le]
    simp [ArcPairs.through, e]
  have hmem : discMap i b (throughCoord p) ∈ P.cylDomain := by
    rintro ⟨h, -⟩
    have h' : ((topHeight (side b * depth (throughCoord p)) : Icc (0 : ℝ) 1) : ℝ) = 1 := h
    rw [hd, topHeight, projIcc_of_mem _ ⟨by linarith, by linarith⟩] at h'
    exact h0 (eq_zero_of_side_mul_eq_zero (b := b) (by linarith))
  have hL := isLocalDiffeomorphAt_throughCoord (p := p) (by linarith)
  have hM := K.contMDiffAt_discMap_of_lt (i := i) (x := throughCoord p) hp.2
    (hd.symm ▸ hpos) (hd.symm ▸ hlt)
  have hMb := (K.preservesAt_discMap_of_lt (i := i) (x := throughCoord p) hp.2
    (hd.symm ▸ hpos) (hd.symm ▸ hlt)).bijective_mfderiv
  have hQ := K.isLocalDiffeomorphAt_glued hmem
  have hML := hM.comp p hL.contMDiffAt
  refine ⟨(hQ.contMDiffAt.comp p hML).congr_of_eventuallyEq hev, ?_, hev⟩
  rw [hev.mfderiv_eq, mfderiv_comp p (hQ.contMDiffAt.mdifferentiableAt (by simp))
    (hML.mdifferentiableAt (by simp)), mfderiv_comp p (hM.mdifferentiableAt (by simp))
    (hL.contMDiffAt.mdifferentiableAt (by simp))]
  exact (hQ.bijective_mfderiv (by simp)).comp (hMb.comp (hL.bijective_mfderiv (by simp)))

/-- **The way through the identified discs is smooth and preserves orientation.** -/
theorem contMDiffAt_through_and_preservesAt (i : Fin P.num) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ throughDomain) :
    letI := K.chartedSpace
    haveI := K.isManifold_one
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 1).prod (𝓡 2)) ∞ (P.through P.glued i) p ∧
      (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt K.orientation
        (P.through P.glued i) p := by
  let := K.chartedSpace
  have := K.isManifold
  have := K.isManifold_one
  have hall : ∀ z ∈ throughDomain,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 1).prod (𝓡 2)) ∞ (P.through P.glued i) z ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 1).prod (𝓡 2)) (P.through P.glued i) z) := by
    intro z hz
    by_cases h0 : z.1 = 0
    swap
    · exact ⟨(K.contMDiffAt_through_of_ne hz h0).1, (K.contMDiffAt_through_of_ne hz h0).2.1⟩
    have hx : throughCoord z ∈ discDomain K.width :=
      ⟨by show |depth _| < _; rw [depth_throughCoord (by linarith), h0, abs_zero]
          exact K.width_mem.1, hz.2⟩
    obtain ⟨hs, ho⟩ := K.contMDiffAt_discQ_and_preservesAt (i := i) hx
    have hL := isLocalDiffeomorphAt_throughCoord (p := z) (by linarith)
    have hev : P.through P.glued i =ᶠ[𝓝 z] K.discQ i ∘ throughCoord := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show -2 < z.1 by linarith)] with y hy
      show P.glued _ = P.glued (discMap i (sideOf (depth (throughCoord y))) (throughCoord y))
      rw [depth_throughCoord hy]
    refine ⟨(hs.comp z hL.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.mfderiv_eq, mfderiv_comp z (hs.mdifferentiableAt (by simp))
      (hL.contMDiffAt.mdifferentiableAt (by simp))]
    exact ho.bijective_mfderiv.comp (hL.bijective_mfderiv (by simp))
  refine ⟨(hall p hp).1, ?_⟩
  set p₀ : ℝ × ℝ × ℝ := (-(1 / 2), 0, 0) with hp₀
  have hp₀' : p₀ ∈ throughDomain := ⟨by norm_num [hp₀], by simp [hp₀, throughPlane, Prod.mk_zero_zero]⟩
  refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_throughDomain (fun z hz => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
      (by simp) BoundarylessManifold.isInteriorPoint
      ((isOpen_throughDomain.eventually_mem hz).mono fun y hy => (hall y hy).1) (hall z hz).2)
    hp₀' ?_ hp
  set R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z => (z.2.1, -z.2.2, 1 + z.1) with hR
  set G : ℝ × ℝ × ℝ → ℝ × Plane :=
    fun z => (z.2.2, planeEuclid ((1 : ℝ) • ((z.1, z.2.1) - 0))) with hG
  have hRd : HasFDerivAt R (frameMap (0, 0, 1) (1, 0, 0) (0, -1, 0)) p₀ := by
    have e : R = fun z => frameMap (0, 0, 1) (1, 0, 0) (0, -1, 0) z + (0, 0, 1) := by
      funext z
      rw [frameMap_apply]
      simp [R, add_comm]
    rw [e]
    exact (ContinuousLinearMap.hasFDerivAt _).add_const _
  have hRdet : det3 (fderiv ℝ R p₀ (1, 0, 0)) (fderiv ℝ R p₀ (0, 1, 0))
      (fderiv ℝ R p₀ (0, 0, 1)) < 0 := by
    rw [hRd.fderiv]
    simp [frameMap_apply, det3]
  have hRm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) R p₀ :=
    hRd.differentiableAt.mdifferentiableAt
  have hRo : (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (-Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) R p₀ := by
    refine ((Orientation.preservesAt_or_neg _ _ ?_).resolve_left
      (not_preservesAt_space_of_det3_neg hRdet))
    have hi : Injective (frameMap (0, 0, 1) (1, 0, 0) (0, -1, 0)) := fun y z h => by
      simp [frameMap_apply] at h
      exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)
    have hs : Surjective (frameMap (0, 0, 1) (1, 0, 0) (0, -1, 0)) :=
      LinearMap.injective_iff_surjective.1 hi
    rw [mfderiv_eq_fderiv, hRd.fderiv]
    exact ⟨hi, hs⟩
  have hGo := CGP.preservesAt_spaceToLinePlane (l := 1) one_pos 0 (R p₀)
  have hGm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) G (R p₀) :=
    (CGP.hasMFDerivAt_spaceToLinePlane 1 0 (R p₀)).mdifferentiableAt
  have hc := (hGo.neg_neg.comp hRo hGm hRm)
  have e₀ : G (R p₀) = (1 / 2, 0) := by
    simp [G, R, p₀]
    norm_num
  have hproj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (G (R p₀)).1 := by
    rw [e₀]
    exact ((contMDiffOn_projIcc (n := ∞) _ (by norm_num)).contMDiffAt
      (Icc_mem_nhds (by norm_num) (by norm_num))).mdifferentiableAt (by simp)
  have hv0 : ‖(G (R p₀)).2‖ < 1 := by rw [e₀]; simp
  have hcap : MDifferentiableAt (𝓡 2) (𝓡 2) (P.cap i false ∘ discPoint false) (G (R p₀)).2 :=
    ((K.contMDiffAt_cap i false _ ⟨(discPoint_mem false hv0.le).1,
      (neg_neg_of_pos K.width_mem.1).trans_le (discPoint_mem false hv0.le).2⟩).comp _
        (contMDiffAt_discPoint false hv0)).mdifferentiableAt (by simp)
  have h2 : (Manifold.lineOrientation.prod (Orientation.euclidean 2)).PreservesAt
      (-((Orientation.icc 0 1).prod S.surface.orientation))
      (Prod.map (projIcc (0 : ℝ) 1 zero_le_one) (P.cap i false ∘ discPoint false)) (G (R p₀)) := by
    have h := Orientation.PreservesAt.prodMap
      (Orientation.preservesAt_projIcc (t := (G (R p₀)).1) (by rw [e₀]; norm_num)
        (by rw [e₀]; norm_num))
      (preservesAt_cap_discPoint (P := P) (i := i) (b := false) hv0) hproj hcap
    simpa [Orientation.prod_neg] using h
  have h3 := Orientation.PreservesAt.comp (f := G ∘ R) (x := p₀) h2.neg_neg hc
    (hproj.prodMap hcap) (hGm.comp p₀ hRm)
  rw [show - -((Orientation.icc 0 1).prod S.surface.orientation) =
    (Orientation.icc 0 1).prod S.surface.orientation from
      Manifold.Orientation.ext fun x =>
        _root_.neg_neg (((Orientation.icc 0 1).prod S.surface.orientation).toFun x)] at h3
  set a := Prod.map (projIcc (0 : ℝ) 1 zero_le_one) (P.cap i false ∘ discPoint false) (G (R p₀))
  have ha : a ∉ P.seam := by
    rintro ⟨h, -⟩
    have h' : ((projIcc (0 : ℝ) 1 zero_le_one (G (R p₀)).1) : ℝ) = 1 := h
    rw [e₀, projIcc_of_mem _ (by norm_num)] at h'
    norm_num at h'
  obtain ⟨hq, hqo⟩ := K.contMDiffAt_glued_and_preservesAt ha
  refine Orientation.PreservesAt.congr_of_eventuallyEq
    (Orientation.PreservesAt.comp (g := P.glued)
      (f := Prod.map (projIcc (0 : ℝ) 1 zero_le_one) (P.cap i false ∘ discPoint false) ∘ G ∘ R)
      (x := p₀) hqo h3 (hq.mdifferentiableAt (by simp))
      ((hproj.prodMap hcap).comp p₀ (hGm.comp p₀ hRm))) ?_
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show p₀.1 < 0 by norm_num [p₀]),
    (isOpen_lt continuous_const continuous_fst).mem_nhds (show -2 < p₀.1 by norm_num [p₀])]
    with z hz hz'
  have hz0 : z.1 < 0 := hz
  show P.glued _ = P.glued _
  refine congrArg P.glued ?_
  simp [discMap, topHeight, sideOf, not_le.2 hz0, depth_throughCoord hz', G, R, side]
  rfl

end CapCharts

end DefectTQFT.FRS

end
