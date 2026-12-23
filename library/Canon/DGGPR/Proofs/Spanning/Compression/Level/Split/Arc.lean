/-
The halves of the new core in the halves of the surgered cylinder.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.ArcModel
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Pull
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Verticals

/-!
# The new core in the halves

An arc of the cube with both ends on one face, drawn along one half of the new core by the
coordinates about it, is a graph of that half of the surgered cylinder with its ends at the
centres of the caps, inside the thin tube.

## Main definitions

* `DGGPR.Spanning.BandSurgery.halfAngle`: the angle along a half of the core.
* `DGGPR.Spanning.BandSurgery.halfRibbon`: a half of the ribbon of the core.

## Main results

* `DGGPR.Spanning.BandSurgery.LevelCut.exists_lowerArc`.
* `DGGPR.Spanning.BandSurgery.LevelCut.exists_upperArc`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter BordismB CategoryTheory MonoidalCategory RibbonGraphB
open CGP.GluingExists (mfderiv_velocity)
open Canon.DecoratedSurface.BandSurgery (capTurn)
open Canon.SimpleClosedCurve.CutAndCap (capMap isLocalDiffeomorph_capMap)

noncomputable section

universe v u

namespace DGGPR.Spanning

variable {C : Type u}

/-- The end `e` of the arc as a point of the face. -/
def arcEndPoint (G : C) (top e : Bool) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((1 / 2, endHeight e), ((1 : ℝ), (0 : ℝ)), G, e == top)

/-- The two ends of the arc as the points of a face. -/
def arcBoundary (G : C) (top : Bool) : Boundary C where
  pts := range (arcEndPoint G top)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨e, rfl⟩
    cases e <;> norm_num [arcEndPoint, endHeight, openSquare]
  framing_ne_zero := by
    rintro _ ⟨e, rfl⟩
    simp [arcEndPoint]
  position_injective := by
    rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩ h
    cases e <;> cases e' <;> first | rfl | norm_num [arcEndPoint, endHeight] at h

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The arc as a drawing. -/
theorem exists_arcDiagram (G : C) (top : Bool) :
    ∃ (A B : Boundary C) (E : Diagram A B),
      E.figure = arcFigure top 0 (1 / 2, 1 / 2) (1, 0) 1 G ∧
      (if top then A else B).pts = ∅ ∧
      (if top then B else A).pts = range (arcEndPoint G top) := by
  set P := arcBoundary G top
  have hp : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ openSquare := by norm_num [openSquare]
  have hnear : ∀ Q : Boundary C, Q.pts = P.pts → Q.pts = ⋃ _ : Fin 1,
      {(((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2), G, false == top),
        (((1 / 2 : ℝ), (1 + 1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2), G, !false == top)} := by
    intro Q hQ
    rw [hQ, iUnion_const]
    ext z
    simp only [P, arcBoundary, mem_range, Bool.exists_bool, mem_insert_iff, mem_singleton_iff,
      arcEndPoint, endHeight]
    norm_num [eq_comm]
  cases top
  · exact ⟨_, _, arcsDiagram false le_rfl (fun _ : Fin 1 => ((1 / 2, 1 / 2) : ℝ × ℝ))
      (fun _ => ((1 : ℝ), (0 : ℝ))) (fun _ => hp) (fun _ => by simp) (fun _ => by norm_num)
      (fun i j _ => Subsingleton.elim i j) (fun _ => G) (fun _ => false) P Boundary.empty rfl
      (hnear P rfl), (figure_arcsDiagram ..).trans (by simp [outward]), rfl, rfl⟩
  · exact ⟨_, _, arcsDiagram true le_rfl (fun _ : Fin 1 => ((1 / 2, 1 / 2) : ℝ × ℝ))
      (fun _ => ((1 : ℝ), (0 : ℝ))) (fun _ => hp) (fun _ => by simp) (fun _ => by norm_num)
      (fun i j _ => Subsingleton.elim i j) (fun _ => G) (fun _ => false) Boundary.empty P rfl
      (hnear P rfl), (figure_arcsDiagram ..).trans (by simp [outward]), rfl, rfl⟩

namespace BandSurgery

/-- The angle along the half of the core on the side opposite to the face of the arc's ends. -/
def halfAngle (top : Bool) (s : ℝ) : ℝ :=
  π * s + if top then -π else 0

theorem halfAngle_mem {top : Bool} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    halfAngle top s ∈ Ioo (halfAngle top 0) (halfAngle top 0 + π) := by
  simp only [halfAngle, mul_zero, zero_add, mem_Ioo]
  constructor <;> nlinarith [hs.1, hs.2, Real.pi_pos]

theorem hasDerivAt_halfAngle (top : Bool) (s : ℝ) : HasDerivAt (halfAngle top) π s := by
  exact (((hasDerivAt_id s).const_mul π).add_const _).congr_deriv (mul_one π)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {S : DecoratedSurface C} (B : BandSurgery S)

/-- A half of the ribbon of the core. -/
def halfRibbon (top : Bool) (G : C) :
    Set (Σ x : B.manifold.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  {z | ∃ θ ∈ Ioo (halfAngle top 0) (halfAngle top 0 + π), ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨B.coreMap (θ, 0, 0), a • B.coreTangent θ, b • B.coreNormal θ + c • B.coreTangent θ, G⟩}

/-- The coordinates about the arc, followed by those about the core, draw the arc along the half
of the core, inside the thin tube, affinely near the two ends. -/
theorem exists_arcChart (top : Bool) :
    ∃ (N : Set (ℝ × ℝ × ℝ)) (φ : ℝ × ℝ × ℝ → B.manifold.carrier),
      IsOpen N ∧ (∀ s ∈ Ioo (0 : ℝ) 1, centreArc top s ∈ N) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N ∧ InjOn φ N ∧
      (∀ p ∈ N, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        B.manifold.orientation φ p) ∧
      (∀ p ∈ N, φ p ∈ B.thinTube ∧
        ∃ θ ∈ Ioo (halfAngle top 0) (halfAngle top 0 + π), ∃ v, φ p = B.coreMap (θ, v)) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (s, 0, 0),
        φ (arcPoint top q) = B.coreMap (halfAngle top q.1, q.2)) ∧
      ∀ e : Bool, ∃ r ∈ Ioc (0 : ℝ) (1 / 16), ∀ w ∈ Ioo (0 : ℝ) r, ∀ a y : ℝ, |a| < r → |y| < r →
        (1 / 2 + a, endHeight e + y, level top - outward top * w) ∈ N ∧
          φ (1 / 2 + a, endHeight e + y, level top - outward top * w) =
            B.coreMap (halfAngle top (arcEnd top e w a y).1, (arcEnd top e w a y).2) := by
  obtain ⟨U, κ, hU, hcore, hV, hκ, hleft, hor⟩ := exists_arcCoord top
  set W : Set (ℝ × ℝ × ℝ) :=
    {q | q.1 ∈ Ioo (0 : ℝ) 1 ∧ |q.2.1| < 1 / 8 ∧ |q.2.2| < 1 / 8}
  have hW : IsOpen W := (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt continuous_snd.fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.snd.abs continuous_const))
  set L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (halfAngle top q.1, q.2)
  have hL : ContDiff ℝ ∞ L := by
    show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (π * q.1 + (if top then -π else 0), q.2)
    fun_prop
  set N := arcPoint top '' U ∩ κ ⁻¹' W
  have hN : IsOpen N := hκ.continuousOn.isOpen_inter_preimage hV hW
  have hmem : ∀ q ∈ U, q ∈ W → arcPoint top q ∈ N := fun q hq hqW =>
    ⟨mem_image_of_mem _ hq, by rwa [mem_preimage, hleft q hq]⟩
  have hsm : ∀ p ∈ N, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (L ∘ κ) p := fun p hp =>
    (hL.contDiffAt.comp p (hκ.contDiffAt (hV.mem_nhds hp.1))).contMDiffAt
  refine ⟨N, B.coreMap ∘ L ∘ κ, hN, fun s hs => ?_, fun p hp =>
    (B.contMDiff_coreMap.contMDiffAt.comp p (hsm p hp)).contMDiffWithinAt, ?_, fun p hp => ?_,
    fun p hp => ⟨?_, _, halfAngle_mem hp.2.1, _, rfl⟩, fun s hs => ?_, fun e => ?_⟩
  · have h := hmem (s, 0, 0) (hcore s (Ioo_subset_Icc_self hs)) ⟨hs, by norm_num, by norm_num⟩
    rwa [show arcPoint top (s, 0, 0) = centreArc top s from
      (arcPoint_line top s 0).trans (by simp)] at h
  · rintro p ⟨⟨q, hq, rfl⟩, hpW⟩ p' ⟨⟨q', hq', rfl⟩, hpW'⟩ e
    simp only [Function.comp_apply, mem_preimage, hleft q hq, hleft q' hq'] at e hpW hpW'
    obtain ⟨⟨m, hm⟩, h2⟩ := B.coreMap_eq_iff.1 e
    have h1 : q.1 = q'.1 := by
      have hm' : (m : ℝ) = B.sense * (q.1 - q'.1) / 2 := by
        simp only [L, halfAngle] at hm
        have h : π * (B.sense * (q.1 - q'.1)) = π * ((m : ℝ) * 2) := by linear_combination hm
        linarith [mul_left_cancel₀ Real.pi_ne_zero h]
      have habs : |(m : ℝ)| < 1 := by
        rw [hm', abs_div, abs_mul, B.abs_sense, abs_two, one_mul, div_lt_one two_pos, abs_lt]
        constructor <;> linarith [hpW.1.1, hpW.1.2, hpW'.1.1, hpW'.1.2]
      have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast habs)
      rw [hm0, Int.cast_zero, eq_comm, div_eq_zero_iff] at hm'
      linarith [(mul_eq_zero.1 (hm'.resolve_right two_ne_zero)).resolve_left B.sense_ne_zero]
    exact congrArg _ (Prod.ext h1 h2)
  · have hLo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) L (κ p) := by
      refine preservesAt_space_of_det3_pos ?_
      have h : HasFDerivAt L ((π • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (κ p) :=
        ((hasFDerivAt_fst.const_mul π).add_const _).prodMk hasFDerivAt_snd
      rw [h.fderiv]
      simp [det3, Real.pi_pos]
    exact (B.preservesAt_coreMap _).comp
      (hLo.comp (hor p hp.1) (hL.differentiable (by simp) _).mdifferentiableAt
        ((hκ.contDiffAt (hV.mem_nhds hp.1)).differentiableAt (by simp)).mdifferentiableAt)
      (B.contMDiff_coreMap.mdifferentiableAt (by simp))
      ((hsm p hp).mdifferentiableAt (by simp))
  · refine B.coreMap_mem_thinTube ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    linarith [hp.2.2.1, hp.2.2.2]
  · filter_upwards [hU.mem_nhds (hcore s (Ioo_subset_Icc_self hs))] with q hq
    simp only [Function.comp_apply, hleft q hq, L]
  · have hc : Continuous fun q : ℝ × ℝ × ℝ => arcEnd top e q.1 q.2.1 q.2.2 := by
      cases e <;> simp only [arcEnd, Bool.false_eq_true, if_false, if_true] <;> fun_prop
    have h0 : arcEnd top e 0 0 0 ∈ U := by
      cases e
      · simpa [arcEnd] using hcore 0 (by norm_num)
      · simpa [arcEnd] using hcore 1 (by norm_num)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hc) 0 h0
    refine ⟨min r (1 / 16), ⟨lt_min hr (by norm_num), min_le_right _ _⟩,
      fun w hw a y ha hy => ?_⟩
    have h1 : w < 1 / 3 := by linarith [hw.2, min_le_right r (1 / 16)]
    have hq : arcEnd top e w a y ∈ U := hball (show (w, a, y) ∈ _ by
      rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
      simp only [Real.norm_eq_abs, abs_of_pos hw.1]
      exact max_lt (hw.2.trans_le (min_le_left _ _))
        (max_lt (ha.trans_le (min_le_left _ _)) (hy.trans_le (min_le_left _ _))))
    have hqW : arcEnd top e w a y ∈ W := by
      have ho : |outward top * y| = |y| := by cases top <;> simp [outward]
      have h8 : |a| < 1 / 8 ∧ |outward top * y| < 1 / 8 := by
        constructor <;> linarith [min_le_right r (1 / 16)]
      cases e <;>
        exact ⟨⟨by simp [arcEnd]; linarith [hw.1], by simp [arcEnd]; linarith [hw.1]⟩,
          by simpa [arcEnd] using h8.1, by simpa [arcEnd] using h8.2⟩
    rw [← arcPoint_arcEnd top e h1 a y]
    exact ⟨hmem _ hq hqW, by simp only [Function.comp_apply, hleft _ hq, L]⟩

namespace LevelCut

variable {B} {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier} {c : γ.CutAndCap}
  (K : LevelCut B c)

/-- The angle at an end of a half of the core is that of the bicollar about the centre. -/
theorem exp_halfAngle_end (top e : Bool) (u : ℝ) :
    Circle.exp (B.sense * halfAngle top (if e then 1 - Real.arcsin u / π else Real.arcsin u / π)) =
      Circle.exp (capTurn (e == top) + ((B.sign : ℤ) : ℝ) * Real.cos (capTurn (e == top)) *
        Real.arcsin (-(outward top * u))) := by
  have hw : π * (Real.arcsin u / π) = Real.arcsin u := by field_simp
  rw [Circle.exp_eq_exp]
  rcases Int.units_eq_one_or B.sign with h | h <;> cases top <;> cases e <;>
    simp [sense, h, halfAngle, capTurn, outward, mul_sub, hw] <;>
    first
      | (refine ⟨0, ?_⟩; push_cast; ring1)
      | (refine ⟨-1, ?_⟩; push_cast; ring1)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Near an end the chart of the arc is the product with the level at the centre of the cap. -/
theorem isProductEnd_arc {top : Bool} (G : C) {N : Set (ℝ × ℝ × ℝ)}
    {φ : ℝ × ℝ × ℝ → B.manifold.carrier} (e : Bool) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 16))
    (hN : ∀ w ∈ Ioo (0 : ℝ) r, ∀ a y : ℝ, |a| < r → |y| < r →
      (1 / 2 + a, endHeight e + y, level top - outward top * w) ∈ N ∧
        φ (1 / 2 + a, endHeight e + y, level top - outward top * w) =
          B.coreMap (halfAngle top (arcEnd top e w a y).1, (arcEnd top e w a y).2))
    {col : EuclideanHalfSpace 1 × (cutSurface c).carrier → B.manifold.carrier} {ε : ℝ}
    (hε : 0 < ε) (hcol : ∀ u ∈ Ioo (0 : ℝ) ε, ∀ y,
      col (Manifold.halfLineMk u, y) = K.bicollar (-(outward top * u), y)) :
    IsProductEnd col N φ top (arcEndPoint G top e) (centreMark c G (e == top)) := by
  set σ : ℝ := if e then outward top else -outward top with hσ
  set κ : ℝ := -(B.sense * σ) with hκ
  have hκ1 : |κ| = 1 := by
    rw [hκ, hσ, abs_neg, abs_mul, B.abs_sense, one_mul]
    cases e <;> cases top <;> simp [outward]
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv : ℂ →L[ℝ] _).comp
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        κ • (Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))
  have hLz : ∀ a y : ℝ, Complex.orthonormalBasisOneI.repr.symm (L (a, y)) = ⟨a, κ * y⟩ :=
    fun a y => (Complex.orthonormalBasisOneI.repr.symm_apply_apply _).trans
      (Complex.ext (by simp) (by simp))
  have hLn : ∀ a y : ℝ, ‖L (a, y)‖ ≤ |a| + |y| := fun a y => by
    rw [← Complex.orthonormalBasisOneI.repr.symm.norm_map (L (a, y)), hLz]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [abs_mul, hκ1]
  set A : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => L (q - (1 / 2, endHeight e))
  have hA : HasFDerivAt A L ((1 / 2 : ℝ), endHeight e) := by
    exact (L.hasFDerivAt.comp _
      ((hasFDerivAt_id _).sub_const ((1 / 2 : ℝ), endHeight e))).congr_fderiv L.comp_id
  have hA0 : A ((1 / 2 : ℝ), endHeight e) = 0 := by simp [A]
  have hasin : Tendsto (fun u : ℝ => Real.arcsin u / π) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun u : ℝ => Real.arcsin u / π := Real.continuous_arcsin.div_const π
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδr⟩ := Metric.tendsto_nhdsWithin_nhds.1 hasin r hr.1
  have hw : ∀ u ∈ Ioo (0 : ℝ) (min (min ε δ) K.width),
      Real.arcsin u / π ∈ Ioo (0 : ℝ) r := fun u hu => by
    have hu' : u < δ := hu.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h := hδr hu.1 (by rwa [Real.dist_eq, sub_zero, abs_of_pos hu.1])
    rw [Real.dist_eq, sub_zero] at h
    exact ⟨div_pos (Real.arcsin_pos.2 hu.1) Real.pi_pos, (abs_lt.1 h).2⟩
  refine ⟨rfl, rfl, fun q => capMap c (e == top, A q),
    fun u => level top - outward top * (Real.arcsin u / π),
    {q | |q.1 - 1 / 2| < r ∧ |q.2 - endHeight e| < r}, min (min ε δ) K.width,
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const),
    by simp [arcEndPoint, hr.1], lt_min (lt_min hε hδ) K.width_pos,
    (Continuous.continuousOn (continuous_const.sub
      (continuous_const.mul (Real.continuous_arcsin.div_const π)))), fun u hu => ?_, ?_, ?_, ?_,
    fun q hq u hu => ?_⟩
  · obtain ⟨h1, h2⟩ := hw u hu
    cases top <;> constructor <;> simp [level, outward] <;> linarith [hr.2]
  · simpa using (hasin.const_mul (outward top)).const_sub (level top)
  · show capMap c (e == top, A ((1 / 2 : ℝ), endHeight e)) = _
    rw [hA0]
    rfl
  · have hh := mfderiv_comp (((1 / 2 : ℝ), endHeight e) : ℝ × ℝ)
      (g := fun v => capMap c (e == top, v)) (f := A)
      ((isLocalDiffeomorph_capMap (c := c) (e == top) _).mdifferentiableAt (by simp))
      hA.differentiableAt.mdifferentiableAt
    refine (congrArg (fun L' => L' ((1 : ℝ), (0 : ℝ))) hh).trans ?_
    rw [mfderiv_eq_fderiv, hA.fderiv]
    show mfderiv (𝓡 2) (𝓡 2) (fun v => capMap c (e == top, v)) (A (1 / 2, endHeight e))
      (L (1, 0)) = _
    have hL1 : L (1, 0) = Complex.orthonormalBasisOneI.repr (1 : ℂ) := by
      apply Complex.orthonormalBasisOneI.repr.symm.injective
      rw [hLz, LinearIsometryEquiv.symm_apply_apply]
      exact Complex.ext (by simp) (by simp)
    rw [hA0, hL1]
    rfl
  · obtain ⟨x, y⟩ := q
    set a := x - 1 / 2 with ha
    set b := y - endHeight e with hb
    obtain ⟨hin, hval⟩ := hN _ (hw u hu) a b hq.1 hq.2
    rw [show ((1 / 2 : ℝ) + a, endHeight e + b, level top - outward top * (Real.arcsin u / π)) =
      (x, y, level top - outward top * (Real.arcsin u / π)) by simp [ha, hb]] at hin hval
    refine ⟨hin, hval.trans ?_⟩
    have huε : u ∈ Ioo 0 ε :=
      ⟨hu.1, hu.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    rw [hcol u huε]
    have hAq : A (x, y) = L (a, b) := rfl
    have hu' : |(-(outward top * u))| < K.width := by
      have : |outward top| = 1 := by cases top <;> simp [outward]
      rw [abs_neg, abs_mul, this, one_mul, abs_of_pos hu.1]
      exact hu.2.trans_le (min_le_right _ _)
    have hn : ‖L (a, b)‖ ≤ 1 / 8 := by
      linarith [hLn a b, hr.2, show |a| < r from hq.1, show |b| < r from hq.2]
    simp only [hAq]
    rw [K.bicollar_cap _ _ hn _ hu', hLz, B.coreMap_apply]
    refine congrArg B.coreTube (Prod.ext ?_ ?_)
    · rw [← exp_halfAngle_end (B := B) top e u]
      simp [arcEnd]
    · cases e <;> simp [arcEnd, hκ, hσ, mul_assoc]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem centreMarks_subset (hc : c.band = B.band) (G : C) :
    range (centreMark c G) ⊆ (K.middle hc G).marks :=
  subset_union_right

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem halfAngle_sin {top : Bool} {θ : ℝ}
    (hθ : θ ∈ Ioo (halfAngle top 0) (halfAngle top 0 + π)) : outward top * Real.sin θ < 0 := by
  cases top
  · simp only [halfAngle, mul_zero, zero_add, Bool.false_eq_true, if_false] at hθ
    simpa [outward] using Real.sin_pos_of_mem_Ioo hθ
  · simp only [halfAngle, mul_zero, zero_add, if_true, neg_add_cancel] at hθ
    simpa [outward] using Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1

/-- The image of the drawn arc is the half of the ribbon of the core. -/
theorem arcFigure_eq {top : Bool} (G : C) {A' B' : Boundary C} (E : Diagram A' B')
    (hE : E.figure = arcFigure top 0 (1 / 2, 1 / 2) (1, 0) 1 G) {N : Set (ℝ × ℝ × ℝ)}
    {φ : ℝ × ℝ × ℝ → B.manifold.carrier} (hN : IsOpen N)
    (hne : ∀ s ∈ Ioo (0 : ℝ) 1, centreArc top s ∈ N)
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N)
    (hev : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (s, 0, 0),
      φ (arcPoint top q) = B.coreMap (halfAngle top q.1, q.2)) :
    {z | ∃ _ : N.Nonempty, ∃ w ∈ E.figure.1, w.1 ∈ openCube ∧ pushPoint φ w = z} =
      B.halfRibbon top G := by
  have key : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ a b c' : ℝ,
      pushPoint φ (centreArc top s, (a * 1) • deriv (centreArc top) s,
        b • arcFraming (1, 0) s + c' • deriv (centreArc top) s, G) =
      ⟨B.coreMap (halfAngle top s, 0, 0), (a * π) • B.coreTangent (halfAngle top s),
        b • B.coreNormal (halfAngle top s) + (c' * π) • B.coreTangent (halfAngle top s), G⟩ := by
    intro s hs a b c'
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (centreArc top s) :=
      (hφ.contMDiffAt (hN.mem_nhds (hne s hs))).mdifferentiableAt (by simp)
    have hm : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap p :=
      fun p => B.contMDiff_coreMap.mdifferentiableAt (by simp)
    have hline : ∀ t, arcPoint top (t, 0, 0) = centreArc top t := fun t =>
      (arcPoint_line top t 0).trans (by simp)
    set Lφ : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (centreArc top s)
    have hT : Lφ (deriv (centreArc top) s) = π • B.coreTangent (halfAngle top s) := by
      have hl : HasDerivAt (fun t : ℝ => ((halfAngle top t, 0, 0) : ℝ × ℝ × ℝ))
          (π, 0, 0) s :=
        (hasDerivAt_halfAngle top s).prodMk
          ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_const s (0 : ℝ)))
      have he : φ ∘ centreArc top =ᶠ[𝓝 s]
          B.coreMap ∘ fun t : ℝ => ((halfAngle top t, 0, 0) : ℝ × ℝ × ℝ) := by
        filter_upwards [(show Continuous fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ) by fun_prop
          ).continuousAt.eventually (hev s hs)] with t ht
        simpa [hline] using ht
      refine (mfderiv_velocity hd
        (((contDiff_arc top 0 _).differentiable (by simp) s).hasDerivAt)).trans ?_
      rw [he.mfderiv_eq]
      refine (mfderiv_velocity (hm _) hl).symm.trans ?_
      rw [show ((π, 0, 0) : ℝ × ℝ × ℝ) = π • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp]
      exact map_smul _ π _
    have hF : Lφ ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = B.coreNormal (halfAngle top s) := by
      have hl : HasDerivAt (fun t : ℝ => ((halfAngle top s, t, 0) : ℝ × ℝ × ℝ))
          ((0 : ℝ), (1 : ℝ), (0 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) _).prodMk
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
      have hc : HasDerivAt (fun t : ℝ => centreArc top s + (t, 0, 0))
          ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).prodMk
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
            (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).const_add _
      have e0 : centreArc top s + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = centreArc top s := by simp
      have he : φ ∘ (fun t : ℝ => centreArc top s + (t, 0, 0)) =ᶠ[𝓝 0]
          B.coreMap ∘ fun t : ℝ => ((halfAngle top s, t, 0) : ℝ × ℝ × ℝ) := by
        filter_upwards [(show Continuous fun t : ℝ => ((s, t, 0) : ℝ × ℝ × ℝ) by fun_prop
          ).continuousAt.eventually (hev s hs)] with t ht
        simpa [arcPoint_line] using ht
      refine (congrArg (fun y => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ y
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1)))) e0.symm).trans ?_
      refine (mfderiv_velocity (by rw [e0]; exact hd) hc).trans ?_
      rw [he.mfderiv_eq]
      exact (mfderiv_velocity (hm _) hl).symm
    refine figurePoint_ext ?_ ?_ ?_ _
    · have h0 := (hev s hs).self_of_nhds
      rwa [hline] at h0
    · show Lφ ((a * 1) • deriv (centreArc top) s) = _
      rw [map_smul, hT, smul_smul, mul_one]
    · show Lφ (b • arcFraming (1, 0) s + c' • deriv (centreArc top) s) = _
      rw [arcFraming_one_zero, map_add, map_smul, map_smul, hT, hF, smul_smul]
  ext z
  constructor
  · rintro ⟨-, w, hw, hc', rfl⟩
    rw [hE] at hw
    obtain ⟨s, hs, a, ha, b, hb, c', rfl⟩ := hw
    have hs' : s ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨hs.1.lt_of_ne fun h0 => ?_, hs.2.lt_of_ne fun h1 => ?_⟩
      · rw [← h0, arc_start] at hc'
        cases top <;> simp [openCube, level] at hc'
      · rw [h1, arc_finish] at hc'
        cases top <;> simp [openCube, level] at hc'
    exact ⟨_, halfAngle_mem hs', a * π, mul_pos ha Real.pi_pos, b, hb, c' * π, key s hs' a b c'⟩
  · rintro ⟨θ, hθ, a, ha, b, hb, c', rfl⟩
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ioo (0 : ℝ) 1, halfAngle top s = θ := by
      refine ⟨(θ - halfAngle top 0) / π, ⟨div_pos (sub_pos.2 hθ.1) Real.pi_pos,
        (div_lt_one Real.pi_pos).2 (by linarith [hθ.2])⟩, ?_⟩
      simp only [halfAngle, mul_zero, zero_add]
      field_simp
      ring
    refine ⟨⟨_, hne s hs⟩, (centreArc top s, (a / π * 1) • deriv (centreArc top) s,
      b • arcFraming (1, 0) s + (c' / π) • deriv (centreArc top) s, G), ?_,
      arc_mem_openCube_of_mem_Ioo top le_rfl (by norm_num [openSquare]) (by norm_num) hs, ?_⟩
    · rw [hE]
      exact ⟨s, Ioo_subset_Icc_self hs, a / π, div_pos ha Real.pi_pos, b, hb, c' / π, rfl⟩
    · rw [key s hs, div_mul_cancel₀ _ Real.pi_ne_zero, div_mul_cancel₀ _ Real.pi_ne_zero]

/-- The inside points of the arc lie in the neighbourhood. -/
theorem support_subset_arc {top : Bool} (G : C) {A' B' : Boundary C} (E : Diagram A' B')
    (hE : E.figure = arcFigure top 0 (1 / 2, 1 / 2) (1, 0) 1 G) {N : Set (ℝ × ℝ × ℝ)}
    (hne : ∀ s ∈ Ioo (0 : ℝ) 1, centreArc top s ∈ N) : E.support ∩ openCube ⊆ N := by
  rintro p ⟨hp, hc'⟩
  rw [E.support_eq_figure, hE] at hp
  rcases hp with ⟨_, ⟨s, hs, a, -, b, -, c', rfl⟩, rfl⟩ | hp
  · refine hne s ⟨hs.1.lt_of_ne fun h0 => ?_, hs.2.lt_of_ne fun h1 => ?_⟩
    · rw [← h0, arc_start] at hc'
      cases top <;> simp [openCube, level] at hc'
    · rw [h1, arc_finish] at hc'
      cases top <;> simp [openCube, level] at hc'
  · simp [arcFigure] at hp

/-- **The half of the core in the half below.** -/
theorem exists_lowerArc (hc : c.band = B.band) (G : C) :
    ∃ T : CobordismGraph (S := S.unmarked)
        (S' := (K.middle hc G).withMarks (range (centreMark c G)) (K.centreMarks_subset hc G))
        K.lower,
      T.figure.map K.lowerMap = (B.halfRibbon true G, ∅) ∧
        ∀ h, ∀ a ∈ T.nhd, K.lowerMap (T.chart h a) ∈ B.thinTube := by
  obtain ⟨A', B', E, hE, hfar, hnear⟩ := exists_arcDiagram G true
  obtain ⟨N, φ, hN, hne, hφ, hinj, hor, hside, hev, hends⟩ := B.exists_arcChart true
  have hout : ∀ p ∈ N, φ p ∉ range K.upperMap := fun p hp => by
    obtain ⟨θ, hθ, v, e⟩ := (hside p hp).2
    rw [e, K.coreMap_mem_range_upperMap_iff, not_le]
    simpa [outward] using halfAngle_sin hθ
  obtain ⟨ε, hε, hcol⟩ := K.lowerMap_outCollar
  have hne' : N.Nonempty := ⟨_, hne (1 / 2) (by norm_num)⟩
  have hend : ∀ e, IsProductEnd (K.lowerMap ∘ K.lower.outCollar) N φ true
      (arcEndPoint G true e) (centreMark c G (e == true)) := fun e => by
    obtain ⟨r, hr, h⟩ := hends e
    refine K.isProductEnd_arc G e hr h hε fun u hu y => ?_
    have hcoord : (Manifold.halfLineMk u).1 0 = u :=
      Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    rw [Function.comp_apply, hcol _ (by rw [hcoord]; exact hu.2), hcoord]
    simp [outward]
  obtain ⟨T, hT, hd⟩ := CobordismGraph.exists_pull (S := S.unmarked)
    (S' := (K.middle hc G).withMarks (range (centreMark c G)) (K.centreMarks_subset hc G))
    (W := K.lower) B.manifold.orientation K.contMDiff_lowerMap K.lowerInv_lowerMap E
    (by rw [hE]; rfl) hN (support_subset_arc G E hE hne) (fun _ => φ) (fun _ => hφ)
    (fun _ => hinj) (fun _ => hor)
    (fun _ p hp => K.contMDiffAt_lowerInv_and_preservesAt (hout p hp))
    (fun _ p hp => K.lowerMap_lowerInv (K.mem_range_of_notMem_upperMap (hout p hp)))
    (fun a ha => (hfar.le ha).elim) (fun p hp => hp.elim)
    (fun a ha => by
      obtain ⟨e, rfl⟩ := hnear.le ha
      exact ⟨_, ⟨_, rfl⟩, hne', hend e⟩)
    (by
      rintro _ ⟨b, rfl⟩
      refine ⟨_, hnear.ge ⟨b, rfl⟩, hne', ?_⟩
      simpa using hend b)
  refine ⟨T, hT.trans (Prod.ext (arcFigure_eq G E hE hN hne hφ hev) rfl), fun h a ha => ?_⟩
  obtain ⟨-, b, hb, e⟩ := hd h a ha
  exact e ▸ (hside b hb).1

/-- **The half of the core in the half above.** -/
theorem exists_upperArc (hc : c.band = B.band) (G : C) :
    ∃ T : CobordismGraph
        (S := (K.middle hc G).withMarks (range (centreMark c G)) (K.centreMarks_subset hc G))
        (S' := S.unmarked) K.upper,
      T.figure.map K.upperMap = (B.halfRibbon false G, ∅) ∧
        ∀ h, ∀ a ∈ T.nhd, K.upperMap (T.chart h a) ∈ B.thinTube := by
  obtain ⟨A', B', E, hE, hfar, hnear⟩ := exists_arcDiagram G false
  obtain ⟨N, φ, hN, hne, hφ, hinj, hor, hside, hev, hends⟩ := B.exists_arcChart false
  have hout : ∀ p ∈ N, φ p ∉ range K.lowerMap := fun p hp => by
    obtain ⟨θ, hθ, v, e⟩ := (hside p hp).2
    rw [e, K.coreMap_mem_range_lowerMap_iff, not_le]
    simpa [outward] using halfAngle_sin hθ
  obtain ⟨ε, hε, hcol⟩ := K.upperMap_inCollar
  have hne' : N.Nonempty := ⟨_, hne (1 / 2) (by norm_num)⟩
  have hend : ∀ e, IsProductEnd (K.upperMap ∘ K.upper.inCollar) N φ false
      (arcEndPoint G false e) (centreMark c G (e == false)) := fun e => by
    obtain ⟨r, hr, h⟩ := hends e
    refine K.isProductEnd_arc G e hr h hε fun u hu y => ?_
    have hcoord : (Manifold.halfLineMk u).1 0 = u :=
      Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    rw [Function.comp_apply, hcol _ (by rw [hcoord]; exact hu.2), hcoord]
    simp [outward]
  obtain ⟨T, hT, hd⟩ := CobordismGraph.exists_pull
    (S := (K.middle hc G).withMarks (range (centreMark c G)) (K.centreMarks_subset hc G))
    (S' := S.unmarked) (W := K.upper) B.manifold.orientation K.contMDiff_upperMap
    K.upperInv_upperMap E
    (by rw [hE]; rfl) hN (support_subset_arc G E hE hne) (fun _ => φ) (fun _ => hφ)
    (fun _ => hinj) (fun _ => hor)
    (fun _ p hp => K.contMDiffAt_upperInv_and_preservesAt (hout p hp))
    (fun _ p hp => K.upperMap_upperInv (K.mem_range_of_notMem_lowerMap (hout p hp)))
    (fun a ha => by
      obtain ⟨e, rfl⟩ := hnear.le ha
      exact ⟨_, ⟨_, rfl⟩, hne', hend e⟩)
    (by
      rintro _ ⟨b, rfl⟩
      refine ⟨_, hnear.ge ⟨!b, rfl⟩, hne', ?_⟩
      simpa using hend (!b))
    (fun a ha => (hfar.le ha).elim) (fun p hp => hp.elim)
  refine ⟨T, hT.trans (Prod.ext (arcFigure_eq G E hE hN hne hφ hev) rfl), fun h a ha => ?_⟩
  obtain ⟨-, b, hb, e⟩ := hd h a ha
  exact e ▸ (hside b hb).1

end LevelCut

end BandSurgery

end DGGPR.Spanning

end
