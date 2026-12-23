/-
Tests for linked balls and their charts.
-/
import Canon.FoamCategories.Ball.Linked
import Canon.Lemmas.FoamCategories.Ball.ChartConnected
import Canon.Lemmas.FloerLinks.Ball.ChartPathConcat
import Canon.Lemmas.FloerLinks.Ball.ChartPaths
import Canon.Lemmas.FoamCategories.Ball.UnitBallManifold
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Knot.Standard
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Tests for linked balls

* The retraction parametrises the unit ball positively; not for the reversed orientation, and a
  map of half the radius is no parametrisation.
* Every link of `ℝ³` gives a linked ball, and stereographic projection from the north pole is a
  chart of its boundary in which that link is seen; after a reflection of `ℝ³` it is none.
* No map sees two links; one that merely carries another link of `ℝ³` to that of the ball sees none.
* The space of a linked ball is contractible.
* A chart determines the link in it; moving the chart by translations is a path of charts, which
  joins two different charts, each point moving continuously.  Every chart sees the whole link.
* A chart followed by any orientation-preserving diffeomorphism of `ℝ³` is joined to it by a path
  of charts: the space of these diffeomorphisms is connected.
* The boundary of every linked ball less any point off the link has a chart, and any two charts of
  a linked ball are joined by a path, whatever points they leave out.
* Two paths of charts can be run one after the other.
-/

namespace FoamCat.Linked.Sanity

open scoped Manifold ContDiff Topology
open Module Metric Set FoamCat.UnitBall

noncomputable section

/-- The retraction is a parametrisation of the unit ball. -/
theorem isBallParametrization_retract : IsBallParametrization orientation retract :=
  ⟨contMDiffOn_retract, injOn_retract, image_retract, fun _ hx =>
    exists_positive_basis (mem_closedBall_zero_iff.1 hx)⟩

/-- It does not parametrise the ball of reversed orientation. -/
theorem not_isBallParametrization_neg :
    ¬ IsBallParametrization (-orientation) retract := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨b, hb, hbo⟩ := h 0 (mem_closedBall_self zero_le_one)
  obtain ⟨b', hb', hbo'⟩ := exists_positive_basis (x := 0) (by simp)
  have e : b = b' := DFunLike.ext _ _ fun i => by
    obtain ⟨j, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm).surjective i
    exact (hb j).trans (hb' j).symm
  exact neg_orientation_ne _ (hbo.symm.trans (e ▸ hbo'))

/-- Halving the radius gives no parametrisation: it is not onto. -/
theorem not_isBallParametrization_half :
    ¬ IsBallParametrization orientation fun x => retract ((1 / 2 : ℝ) • x) := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨x, hx, he⟩ := h.ge (mem_univ (retract (EuclideanSpace.single 3 1)))
  have hx1 := mem_closedBall_zero_iff.1 hx
  have hn : ‖(1 / 2 : ℝ) • x‖ = ‖x‖ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  have := congrArg (fun q : Pt => ‖(q : EuclideanSpace ℝ (Fin 4))‖) he
  simp only [coe_retract (show ‖(1 / 2 : ℝ) • x‖ ≤ 1 by rw [hn]; linarith),
    coe_retract (show ‖EuclideanSpace.single (3 : Fin 4) (1 : ℝ)‖ ≤ 1 by simp), hn] at this
  rw [PiLp.norm_single, norm_one] at this
  linarith

/-- A parametrised manifold is compact. -/
theorem compactSpace_of_isBallParametrization {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W} {φ : EuclideanSpace ℝ (Fin 4) → W}
    (h : IsBallParametrization o φ) : CompactSpace W :=
  ⟨h.2.2.1 ▸ (isCompact_closedBall 0 1).image_of_continuousOn h.1.continuousOn⟩

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The unit ball with a link of `ℝ³` in its boundary. -/
def standardBall : BallLink where
  space := Pt
  orientation := orientation
  exists_parametrization' := ⟨retract, isBallParametrization_retract⟩
  numComponents := n
  link := link K
  link_subset_boundary' := link_subset_boundary K

/-- Every link of `ℝ³` gives a linked ball: it is carried to the boundary by the parametrisation
after inverse stereographic projection. -/
theorem exists_ballLink (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (X : BallLink) (φ : EuclideanSpace ℝ (Fin 4) → X.space),
      IsBallParametrization X.orientation φ ∧ ∃ h : X.numComponents = n,
        ∀ i t, X.link i t = φ (Knot.stereoInv (K (Fin.cast h i) t)) :=
  ⟨standardBall K, retract, isBallParametrization_retract, rfl,
    fun i t => (retract_stereoInv (K i t)).symm⟩

/-- The link of a linked ball consists of boundary points and the ball is compact. -/
theorem ballLink_props : ∀ X : BallLink,
    (∀ i t, (𝓡∂ 4).IsBoundaryPoint (X.link i t)) ∧ CompactSpace X.space := fun X =>
  ⟨fun i t => X.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩),
    X.exists_parametrization'.elim fun _ h => compactSpace_of_isBallParametrization h⟩

/-- **A ball and no other manifold.**  The space of a linked ball is contractible: an empty
manifold, a sphere bundle or two balls side by side are none. -/
theorem ballLink_contractible : ∀ X : BallLink, ContractibleSpace X.space := fun X => by
  obtain ⟨φ, hc, hi, hs, -⟩ := X.exists_parametrization'
  let B : Set (EuclideanSpace ℝ (Fin 4)) := closedBall 0 1
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : ContractibleSpace B :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let e : B ≃ X.space := Equiv.ofBijective (B.domRestrict φ)
    ⟨hi.injective, fun y => by
      obtain ⟨x, hx, rfl⟩ := hs.ge (mem_univ y)
      exact ⟨⟨x, hx⟩, rfl⟩⟩
  exact (Continuous.homeoOfEquivCompactToT2 (f := e)
    hc.continuousOn.domRestrict).symm.contractibleSpace

/-- The stereographic chart followed by a translation. -/
def shifted (a x : EuclideanSpace ℝ (Fin 3)) : Pt :=
  chart (x + a)

theorem mfderiv_shifted (a x : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡∂ 4) (shifted a) x = mfderiv (𝓡 3) (𝓡∂ 4) chart (x + a) := by
  have h := mfderiv_comp x ((contMDiff_chart (x + a)).mdifferentiableAt (by simp))
    ((differentiableAt_id.add_const a).mdifferentiableAt)
  refine h.trans (ContinuousLinearMap.ext fun v => ?_)
  show mfderiv (𝓡 3) (𝓡∂ 4) chart (x + a) (mfderiv (𝓡 3) (𝓡 3) (fun y => id y + a) x v) = _
  rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_id]
  rfl

/-- Translated stereographic projections from the north pole are charts of the standard ball. -/
theorem isChart_shifted (a : EuclideanSpace ℝ (Fin 3)) :
    (standardBall K).IsChart (retract (EuclideanSpace.single 3 1)) (shifted a) := by
  refine ⟨pole_mem_boundary, pole_notMem_link K,
    contMDiff_chart.comp ((contDiff_id.add contDiff_const).contMDiff),
    fun x y h => add_right_cancel (chart_injective h), fun x => ?_, ?_, fun x ν hν => ?_⟩
  · exact (mfderiv_shifted a x).symm ▸ mfderiv_chart_injective _
  · show range (chart ∘ fun x => x + a) = _
    rw [(add_right_surjective a).range_comp]
    exact range_chart
  · obtain ⟨b, hb, hbo⟩ := exists_positive_chart_basis (x + a) (ν := ν) hν
    refine ⟨b, fun i => (hb i).trans ?_, hbo⟩
    congr 1
    funext j
    exact (DFunLike.congr_fun (mfderiv_shifted a x) _).symm

/-- Stereographic projection from the north pole is a chart of the standard ball. -/
theorem isChart_chart :
    (standardBall K).IsChart (retract (EuclideanSpace.single 3 1)) chart := by
  have h := isChart_shifted K 0
  rwa [show shifted (0 : EuclideanSpace ℝ (Fin 3)) = chart from
    funext fun x => congrArg chart (add_zero x)] at h

/-- In that chart the link of the standard ball is the given link. -/
theorem isLinkInChart_chart : (standardBall K).IsLinkInChart chart K :=
  ⟨⟨_, isChart_chart K⟩, fun _ _ => rfl⟩

/-- After a reflection of `ℝ³` the projection is no chart. -/
theorem not_isChart_reflected :
    ¬ (standardBall K).IsChart (retract (EuclideanSpace.single 3 1)) fun x => chart (-x) := by
  rintro ⟨-, -, -, -, -, -, h⟩
  have h0 := h 0 (radial (chart (-0))) (isOutwardPointing_radial
    (mem_sphere_zero_iff_norm.1 (Knot.stereoInv (-0)).2))
  obtain ⟨b, hb, hbo⟩ := h0
  have hpos := det_pos_of_positive_basis hb hbo
  set r : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun j => fderiv ℝ
    (fun y : EuclideanSpace ℝ (Fin 3) => (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) (-0)
      (EuclideanSpace.single j (1 : ℝ))
  have hd : ∀ j, dVal (chart (-0)) (mfderiv (𝓡 3) (𝓡∂ 4) (fun x => chart (-x)) 0
      (EuclideanSpace.single j (1 : ℝ))) = -r j := fun j => by
    have hc := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 3))
      ((contMDiff_chart (-0)).mdifferentiableAt (by simp))
      (differentiableAt_id.neg.mdifferentiableAt)
    have hneg : mfderiv (𝓡 3) (𝓡 3) (fun x => -id x) (0 : EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace.single j (1 : ℝ)) = -EuclideanSpace.single j (1 : ℝ) := by
      rw [mfderiv_eq_fderiv, fderiv_fun_neg, fderiv_id]
      rfl
    have := congrArg (fun L => dVal (chart (-0)) (L (EuclideanSpace.single j (1 : ℝ)))) hc
    refine this.trans ?_
    show dVal (chart (-0)) (mfderiv (𝓡 3) (𝓡∂ 4) chart (-0)
      (mfderiv (𝓡 3) (𝓡 3) (fun x => -id x) 0 (EuclideanSpace.single j (1 : ℝ)))) = _
    rw [hneg]
    exact (mfderiv_val_chart (-0) _).trans (map_neg _ _)
  have hP := det_chart_frame_pos (-0) (z := (chart (-0) : EuclideanSpace ℝ (Fin 4)))
    (by show (0 : ℝ) < inner ℝ _ (Knot.stereoInv (-0) : EuclideanSpace ℝ (Fin 4))
        rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 (Knot.stereoInv (-0)).2]
        norm_num)
  set e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  set P : EuclideanSpace ℝ (Fin 4) := (chart (-0) : EuclideanSpace ℝ (Fin 4))
  have hv : (fun i => dVal (chart (-0)) ((Fin.cons (radial (chart (-0))) fun j =>
      mfderiv (𝓡 3) (𝓡∂ 4) (fun x => chart (-x)) 0 (EuclideanSpace.single j (1 : ℝ)) :
        Fin 4 → TangentSpace (𝓡∂ 4) (chart (-0))) i)) = Fin.cons P fun j => (-1 : ℝ) • r j := by
    funext i
    refine Fin.cases (mfderiv_val_radial _) (fun j => ?_) i
    rw [Fin.cons_succ, Fin.cons_succ, hd, neg_one_smul]
  have hflip : e.det (Fin.cons P fun j => (-1 : ℝ) • r j) = -e.det (Fin.cons P r) := by
    show e.det.curryLeft P (fun j => (-1 : ℝ) • r j) = -e.det.curryLeft P r
    rw [AlternatingMap.map_smul_univ]
    simp
    ring
  have hlt : 0 < e.det (Fin.cons P fun j => (-1 : ℝ) • r j) := hv ▸ hpos
  linarith

/-- A chart determines the link seen in it. -/
theorem link_eq_of_toFun_eq {X : BallLink} (c c' : LinkChart X) (h : c.toFun = c'.toFun) :
    c.link = c'.link :=
  Knot.Link.ext fun i t => c.isChart'.2.2.2.1
    ((c.isLinkInChart'.2 i t).trans ((c'.isLinkInChart'.2 i t).symm.trans
      (congrFun h.symm _)))

/-- A chart determines the point left out: the one boundary point that is none of its values. -/
theorem point_eq_of_toFun_eq {X : BallLink} (c c' : LinkChart X) (h : c.toFun = c'.toFun) :
    c.point = c'.point := by
  have hp : c.point ∉ range c'.toFun := by
    rw [← h, c.isChart'.2.2.2.2.2.1]
    exact fun hx => hx.2 rfl
  rw [c'.isChart'.2.2.2.2.2.1] at hp
  exact not_not.1 fun hne => hp ⟨c.isChart'.1, hne⟩

/-- The stereographic chart with the link in it. -/
def standardLinkChart : LinkChart (standardBall K) :=
  ⟨retract (EuclideanSpace.single 3 1), chart, isChart_chart K, K, isLinkInChart_chart K⟩

/-- A different link is not seen in the stereographic chart. -/
theorem isLinkInChart_iff (K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (standardBall K).IsLinkInChart chart K' ↔ K' = K :=
  ⟨fun h => Knot.Link.ext fun i t => chart_injective (h.2 i t),
    fun h => h ▸ isLinkInChart_chart K⟩

/-- **One link at most is seen through one map.**  A map that is no chart shows none: one that takes
a trefoil and an unknot to the same curve does not make them the same link. -/
theorem eq_of_isLinkInChart {X : BallLink} {ψ : EuclideanSpace ℝ (Fin 3) → X.space}
    {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    (h : X.IsLinkInChart ψ K) (h' : X.IsLinkInChart ψ K') : K = K' :=
  h.1.elim fun _ hψ => Knot.Link.ext fun i t => hψ.2.2.2.1 ((h.2 i t).trans (h'.2 i t).symm)

/-- **Not every map will do.**  Any link `K'` is taken to the link of the ball by some map, an
unknot to a trefoil, say; but that map is no chart, and the link seen is not `K'`. -/
theorem exists_not_isLinkInChart (K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → (standardBall K).space,
      (∀ i t, ψ (K' i t) = (standardBall K).link i t) ∧ ¬ (standardBall K).IsLinkInChart ψ K' := by
  have hK : IsCompact K'.carrier := isCompact_iUnion fun i =>
    (K'.periodic i).compact_of_continuous Real.two_pi_pos.ne' (K'.contMDiff i).continuous
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 hK.ne_univ
  let ψ : EuclideanSpace ℝ (Fin 3) → Pt :=
    Function.extend (fun q : Fin n × ℝ => K' q.1 q.2) (fun q => link K q.1 q.2) fun _ => retract 0
  refine ⟨ψ, fun (i : Fin n) t => ?_, fun ⟨⟨p, hp⟩, _⟩ => ?_⟩
  · refine Function.FactorsThrough.extend_apply (f := fun q : Fin n × ℝ => K' q.1 q.2) ?_ _ (i, t)
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    obtain ⟨rfl, k, hk⟩ := K'.injective h
    obtain rfl : s = t + k * (2 * Real.pi) := by linarith
    exact ((link K).periodic i).int_mul k t
  · have h1 : ψ x = retract 0 :=
      Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hx (mem_iUnion.2 ⟨q.1, q.2, hq⟩)
    have h2 := (isBoundaryPoint_iff _).1 (h1 ▸ (hp.2.2.2.2.2.1.subset (mem_range_self x)).1)
    simp [coe_retract] at h2

/-- The link moved by a translation. -/
def translated (a : EuclideanSpace ℝ (Fin 3)) : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
  K.map (fun x => x - a) (contDiff_id.sub contDiff_const).contMDiff
    (fun _ _ h => sub_left_injective h) fun x => by
      rw [mfderiv_eq_fderiv, fderiv_sub_const, fderiv_fun_id]
      exact fun _ _ h => h

/-- The translated chart with the link in it. -/
def shiftedLinkChart (a : EuclideanSpace ℝ (Fin 3)) : LinkChart (standardBall K) :=
  ⟨retract (EuclideanSpace.single 3 1), shifted a, isChart_shifted K a, translated K a,
    ⟨_, isChart_shifted K a⟩, fun i t => congrArg chart (sub_add_cancel (K i t) a)⟩

/-- Every linked ball that comes from a link has charts, different ones seeing different links. -/
theorem exists_two_charts : ∃ c c' : LinkChart (standardBall K), c.toFun ≠ c'.toFun := by
  refine ⟨shiftedLinkChart K 0, shiftedLinkChart K (EuclideanSpace.single 0 1), fun h => ?_⟩
  have := chart_injective (congrFun h (0 : EuclideanSpace ℝ (Fin 3)))
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) this

/-- Translating gradually is a path of charts between two charts. -/
theorem isChartPath_shift (a : EuclideanSpace ℝ (Fin 3)) :
    BallLink.IsChartPath (shiftedLinkChart K 0) (shiftedLinkChart K a)
      (fun _ => retract (EuclideanSpace.single 3 1))
      (fun t => shifted (Real.smoothTransition (3 * t - 1) • a)) := by
  refine ⟨contMDiff_const, ?_, fun t => isChart_shifted K _,
    ⟨1 / 3, by norm_num, fun t ht => ⟨rfl, ?_⟩⟩, ⟨1 / 3, by norm_num, fun t ht => ⟨rfl, ?_⟩⟩⟩
  · exact contMDiff_chart.comp (contMDiff_snd.add
      ((((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).smul contDiff_const).contMDiff).comp
        contMDiff_fst))
  · show shifted (Real.smoothTransition (3 * t - 1) • a) = shifted 0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  · show shifted (Real.smoothTransition (3 * t - 1) • a) = shifted a
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]

/-- A path that does not move joins only a chart with itself. -/
theorem isChartPath_const_iff {X : BallLink} (c c' : LinkChart X) :
    BallLink.IsChartPath c c' (fun _ => c.point) (fun _ => c.toFun) ↔
      c'.point = c.point ∧ c'.toFun = c.toFun := by
  constructor
  · rintro ⟨-, -, -, -, ε, hε, h⟩
    exact ⟨(h 1 (by linarith)).1.symm, (h 1 (by linarith)).2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨contMDiff_const, c.isChart'.2.2.1.comp contMDiff_snd, fun _ => c.isChart',
      ⟨1, one_pos, fun _ _ => ⟨rfl, rfl⟩⟩, 1, one_pos, fun _ _ => ⟨h1.symm, h2.symm⟩⟩

/-- The inverse of a chart is injective. -/
theorem linkChart_injective (X : BallLink) (c : LinkChart X) : Function.Injective c.toFun :=
  c.isChart'.2.2.2.1

/-- A chart translated by `a`. -/
theorem isChart_translate {X : BallLink} (c : LinkChart X) (a : EuclideanSpace ℝ (Fin 3)) :
    X.IsChart c.point fun x => c.toFun (x + a) := by
  obtain ⟨hp, hn, hs, hi, hd, hr, ho⟩ := c.isChart'
  have hm : ∀ x, mfderiv (𝓡 3) (𝓡∂ 4) (fun y => c.toFun (y + a)) x =
      mfderiv (𝓡 3) (𝓡∂ 4) c.toFun (x + a) := fun x => by
    refine (mfderiv_comp x ((hs (x + a)).mdifferentiableAt (by simp))
      ((differentiableAt_id.add_const a).mdifferentiableAt)).trans
      (ContinuousLinearMap.ext fun v => ?_)
    show mfderiv (𝓡 3) (𝓡∂ 4) c.toFun (x + a) (mfderiv (𝓡 3) (𝓡 3) (fun y => id y + a) x v) = _
    rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_id]
    rfl
  refine ⟨hp, hn, hs.comp ((contDiff_id.add contDiff_const).contMDiff),
    fun x y h => add_right_cancel (hi h), fun x => (hm x).symm ▸ hd (x + a), ?_,
    fun x ν hν => ?_⟩
  · show range (c.toFun ∘ fun x => x + a) = _
    rw [(add_right_surjective a).range_comp]
    exact hr
  · obtain ⟨b, hb, hbo⟩ := ho (x + a) ν hν
    refine ⟨b, fun i => (hb i).trans ?_, hbo⟩
    congr 1
    funext j
    exact (DFunLike.congr_fun (hm x) _).symm

/-- From every chart a path of charts leads to a different one. -/
theorem exists_path_moving (X : BallLink) (c : LinkChart X) :
    ∃ (c' : LinkChart X) (q : ℝ → X.space) (χ : ℝ → EuclideanSpace ℝ (Fin 3) → X.space),
      BallLink.IsChartPath c c' q χ ∧ c'.toFun ≠ c.toFun := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  refine ⟨⟨c.point, fun x => c.toFun (x + e), isChart_translate c e, translated c.link e,
      ⟨_, isChart_translate c e⟩, fun i t =>
        (congrArg c.toFun (sub_add_cancel (c.link i t) e)).trans (c.isLinkInChart'.2 i t)⟩,
    fun _ => c.point, fun t x => c.toFun (x + Real.smoothTransition (3 * t - 1) • e),
    ⟨contMDiff_const, ?_, fun t => isChart_translate c _,
      ⟨1 / 3, by norm_num, fun t ht => ⟨rfl, funext fun x => ?_⟩⟩,
      1 / 3, by norm_num, fun t ht => ⟨rfl, funext fun x => ?_⟩⟩, fun h => ?_⟩
  · exact c.isChart'.2.2.1.comp (contMDiff_snd.add
      ((((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).smul contDiff_const).contMDiff).comp
        contMDiff_fst))
  · show c.toFun (x + Real.smoothTransition (3 * t - 1) • e) = c.toFun x
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]
  · show c.toFun (x + Real.smoothTransition (3 * t - 1) • e) = c.toFun (x + e)
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  · have := c.isChart'.2.2.2.1 (congrFun h 0)
    simpa [e] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) this

/-- The first part of the lemma on connecting diffeomorphisms: a chart followed by an
orientation-preserving diffeomorphism of `ℝ³` is a chart, and a path of charts joins the two. -/
theorem exists_path_diffeo : ∀ (X : BallLink) (c : LinkChart X)
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ g →
    Function.Bijective g → (∀ x, 0 < LinearMap.det (fderiv ℝ g x :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) →
    ∃ (c' : LinkChart X) (q : ℝ → X.space) (χ : ℝ → EuclideanSpace ℝ (Fin 3) → X.space),
      c'.point = c.point ∧ c'.toFun = c.toFun ∘ g ∧ BallLink.IsChartPath c c' q χ := by
  intro X c g hs hb hd
  obtain ⟨H, hH, hHd, hH0, hH1⟩ := exists_motion_to_id ⟨hs, hb, hd⟩
  have hc := c.isChart'.comp_diffeo ⟨hs, hb, hd⟩
  obtain ⟨K, hK⟩ : ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents,
      ∀ i t, g (K i t) = c.link i t := IsPositiveDiffeo.exists_preimage_link ⟨hs, hb, hd⟩ c.link
  refine ⟨⟨c.point, c.toFun ∘ g, hc, K, ⟨_, hc⟩, fun i t =>
      (congrArg c.toFun (hK i t)).trans (c.isLinkInChart'.2 i t)⟩,
    fun _ => c.point, fun t => c.toFun ∘ H t, rfl, rfl, contMDiff_const,
    c.isChart'.2.2.1.comp (hH.contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd)), fun t => c.isChart'.comp_diffeo (hHd t),
    ⟨1 / 6, by norm_num, fun t ht => ⟨rfl, by show c.toFun ∘ H t = _; rw [hH0 t ht.le]; rfl⟩⟩,
    1 / 6, by norm_num, fun t ht =>
      ⟨rfl, by show c.toFun ∘ H t = c.toFun ∘ g; rw [hH1 t (by linarith)]⟩⟩

/-- No chart stays one after a reflection of `ℝ³`. -/
theorem linkChart_not_reflected : ∀ (X : BallLink) (c : LinkChart X),
    ¬ X.IsChart c.point fun x => c.toFun (-x) := by
  intro X c h
  obtain ⟨-, -, -, -, -, -, h'⟩ := h
  obtain ⟨hp, -, hs, -, -, hr, hb⟩ := c.isChart'
  have hbd : (𝓡∂ 4).IsBoundaryPoint (c.toFun (-0)) :=
    (hr.le (mem_range_self (-0 : EuclideanSpace ℝ (Fin 3)))).1
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing hbd
  obtain ⟨b, hb1, hbo⟩ := hb (-0) ν hν
  obtain ⟨b', hb1', hbo'⟩ := h' 0 ν hν
  let σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  have hm : ∀ j, mfderiv (𝓡 3) (𝓡∂ 4) (fun x => c.toFun (-x)) 0
      (EuclideanSpace.single j (1 : ℝ)) =
      -mfderiv (𝓡 3) (𝓡∂ 4) c.toFun (-0) (EuclideanSpace.single j (1 : ℝ)) := fun j => by
    have hc := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 3))
      ((hs (-0)).mdifferentiableAt (by simp)) (differentiableAt_id.neg.mdifferentiableAt)
    have hneg : mfderiv (𝓡 3) (𝓡 3) (fun x => -id x) (0 : EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace.single j (1 : ℝ)) = -EuclideanSpace.single j (1 : ℝ) := by
      rw [mfderiv_eq_fderiv, fderiv_fun_neg, fderiv_id]
      rfl
    refine (DFunLike.congr_fun hc (EuclideanSpace.single j (1 : ℝ))).trans ?_
    show mfderiv (𝓡 3) (𝓡∂ 4) c.toFun (-0) (mfderiv (𝓡 3) (𝓡 3) (fun x => -id x) 0
      (EuclideanSpace.single j (1 : ℝ))) = _
    rw [hneg]
    exact map_neg _ _
  have hv : ⇑b' = fun i => (if σ i = 0 then (1 : ℝ) else -1) • b i := funext fun i => by
    obtain ⟨k, rfl⟩ := σ.symm.surjective i
    rw [Equiv.apply_symm_apply]
    refine (hb1' k).trans (Eq.trans ?_ (congrArg _ (hb1 k).symm))
    refine Fin.cases ?_ (fun j => ?_) k
    · simp
    · rw [Fin.cons_succ, Fin.cons_succ, hm, if_neg (Fin.succ_ne_zero j), neg_one_smul]
  have e : (fun i => (if σ i = 0 then (1 : ℝ) else -1)) =
      fun i => (![1, -1, -1, -1] : Fin 4 → ℝ) (σ i) := funext fun i => by
    generalize σ i = k
    fin_cases k <;> simp
  have hdet : 0 < b.det b' := (b.orientation_eq_iff_det_pos b').1 (hbo.trans hbo'.symm)
  rw [hv, AlternatingMap.map_smul_univ, b.det_self, smul_eq_mul, mul_one, e,
    σ.prod_comp (fun k => (![1, -1, -1, -1] : Fin 4 → ℝ) k)] at hdet
  simp [Fin.prod_univ_four] at hdet
  linarith

/-- Every chart sees the whole link. -/
theorem link_subset_range : ∀ (X : BallLink) (p : X.space)
    (ψ : EuclideanSpace ℝ (Fin 3) → X.space), X.IsChart p ψ → X.link.carrier ⊆ range ψ :=
  fun X _ _ h _ hx => h.2.2.2.2.2.1.ge ⟨X.link_subset_boundary' hx, fun e => h.2.1 (e ▸ hx)⟩

/-- Whatever boundary point off the link is left out, the rest of the boundary is a copy of `ℝ³` in
which the link is seen. -/
theorem exists_linkChart : ∀ (X : BallLink) (p : X.space), p ∈ (𝓡∂ 4).boundary X.space →
    p ∉ X.link.carrier → ∃ c : LinkChart X, c.point = p := fun X p hp hoff => by
  obtain ⟨φ, h⟩ := X.exists_parametrization'
  obtain ⟨v, rfl⟩ := FloerLinks.Ball.exists_sphere_eq h hp
  have e : φ (FloerLinks.Ball.poleRot v (EuclideanSpace.single 3 1)) = φ v :=
    congrArg φ (FloerLinks.Ball.poleRot_pole v)
  obtain ⟨c, hc, -⟩ := FloerLinks.Ball.exists_linkChart X _ _
    (FloerLinks.Ball.isChart_rotatedChart h (FloerLinks.Ball.det_poleRot v) (e ▸ hoff))
  exact ⟨c, hc.trans e⟩

/-- Any two charts of a linked ball are joined by a path of charts. -/
theorem exists_chartPath : ∀ (X : BallLink) (c c' : LinkChart X),
    ∃ (q : ℝ → X.space) (χ : ℝ → EuclideanSpace ℝ (Fin 3) → X.space),
      BallLink.IsChartPath c c' q χ :=
  fun _ => FloerLinks.Ball.exists_chartPath

/-- Along a path of charts each point moves continuously in time. -/
theorem chartPath_continuous : ∀ (X : BallLink) (c c' : LinkChart X) (q : ℝ → X.space)
    (χ : ℝ → EuclideanSpace ℝ (Fin 3) → X.space),
    BallLink.IsChartPath c c' q χ → ∀ x, Continuous fun t => χ t x :=
  fun _ _ _ _ _ h _ => h.2.1.continuous.comp (continuous_id.prodMk continuous_const)

/-- **The point left out has a velocity.**  It cannot run into the pole on a great circle and turn
back there at once. -/
theorem not_isChartPath_kink {X : BallLink} {φ : EuclideanSpace ℝ (Fin 4) → X.space}
    (hφ : IsBallParametrization X.orientation φ) {c c' : LinkChart X} {q : ℝ → X.space}
    {χ : ℝ → EuclideanSpace ℝ (Fin 3) → X.space}
    (hq : ∀ᶠ t in 𝓝 (1 / 2 : ℝ),
      q t = φ !₂[Real.sin |t - 1 / 2|, 0, 0, Real.cos |t - 1 / 2|]) :
    ¬ BallLink.IsChartPath c c' q χ := fun h => by
  obtain ⟨f, hf, hfe⟩ := FloerLinks.Ball.exists_lift hφ h.1 fun t => (h.2.2.1 t).1
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h0 : Differentiable ℝ fun t => (f t : EuclideanSpace ℝ (Fin 4)) 0 :=
    ((EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp
      ((contMDiff_coe_sphere (n := 3) (m := ∞)).comp hf).contDiff).differentiable (by simp)
  have h1 : (fun t => (f t : EuclideanSpace ℝ (Fin 4)) 0) =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun t => Real.sin |t - 1 / 2| := hq.mono fun t ht => by
    have hn : ‖(!₂[Real.sin |t - 1 / 2|, 0, 0, Real.cos |t - 1 / 2|] :
        EuclideanSpace ℝ (Fin 4))‖ = 1 := by
      generalize |t - 1 / 2| = r
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    show (f t : EuclideanSpace ℝ (Fin 4)) 0 = _
    rw [hφ.2.1 (sphere_subset_closedBall (f t).2) (mem_closedBall_zero_iff.2 hn.le)
      ((hfe t).trans ht)]
    simp
  have h2 : DifferentiableAt ℝ (fun t => Real.sin |t - 1 / 2|) (1 / 2) :=
    (h0 (1 / 2)).congr_of_eventuallyEq h1.symm
  have h3 : DifferentiableAt ℝ (fun u : ℝ => Real.arcsin (Real.sin |u|)) 0 := by
    have h4 : DifferentiableAt ℝ (fun u : ℝ => Real.sin |u|) 0 := by
      have := DifferentiableAt.comp (g := fun t => Real.sin |t - 1 / 2|)
        (f := fun u : ℝ => u + 1 / 2) 0 (by simpa using h2) (by fun_prop)
      simpa [Function.comp_def] using this
    refine DifferentiableAt.comp (g := Real.arcsin) 0 ?_ h4
    exact Real.differentiableAt_arcsin.2 (by simp)
  refine not_differentiableAt_abs_zero (h3.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 Real.pi_div_two_pos) Real.pi_div_two_pos] with u hu
  rw [Real.arcsin_sin (by linarith [abs_nonneg u, Real.pi_pos]) (abs_lt.2 hu).le]

/-- **The charts have a velocity.**  They cannot move by translations and turn back at once. -/
theorem not_isChartPath_turnBack {X : BallLink} {c₀ c c' : LinkChart X} {q : ℝ → X.space}
    {χ : ℝ → EuclideanSpace ℝ (Fin 3) → X.space} {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0)
    (hχ : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), ∀ x, χ t x = c₀.toFun (x + |t - 1 / 2| • a)) :
    ¬ BallLink.IsChartPath c c' q χ := fun h => by
  let f : ℝ → X.space := fun s => χ (s + 1 / 2) 0
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), f s = c₀.toFun (|s| • a) := by
    have hc : Filter.Tendsto (fun s : ℝ => s + 1 / 2) (𝓝 0) (𝓝 (1 / 2)) := by
      simpa using (continuous_id.add continuous_const).tendsto (0 : ℝ) (f := fun s : ℝ => s + 1 / 2)
    filter_upwards [hc.eventually hχ] with s hs
    simpa [f] using hs 0
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) f 0
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡 3) (𝓡∂ 4) c₀.toFun 0
  have hL : ∀ y, y = 0 → HasMFDerivAt (𝓡 3) (𝓡∂ 4) c₀.toFun y L := by
    rintro _ rfl
    exact (c₀.isChart'.2.2.1.mdifferentiable (by simp) 0).hasMFDerivAt
  have hf : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 4) f 0 D :=
    ((h.2.1.comp ((contDiff_id.add contDiff_const).contMDiff.prodMk
      contMDiff_const)).mdifferentiable (by simp) 0).hasMFDerivAt
  have key : ∀ (b : EuclideanSpace ℝ (Fin 3)) (S : Set ℝ), UniqueDiffWithinAt ℝ S 0 →
      (∀ s ∈ S, |s| • a = s • b) → D 1 = L b := fun b S hS hb => by
    have hF : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun s : ℝ => c₀.toFun (s • b)) 0
        (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight b)) :=
      (hL _ (zero_smul ℝ b)).comp 0 ((hasFDerivAt_id (0 : ℝ)).smul_const b).hasMFDerivAt
    have e : f =ᶠ[𝓝[S] 0] fun s => c₀.toFun (s • b) := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hsS
      rw [hs, hb s hsS]
    have e0 : f 0 = c₀.toFun ((0 : ℝ) • b) := by
      rw [he.self_of_nhds, abs_zero, zero_smul, zero_smul]
    have := hS.uniqueMDiffWithinAt.eq hf.hasMFDerivWithinAt
      (hF.hasMFDerivWithinAt.congr_of_eventuallyEq e e0)
    rw [this]
    exact congrArg L (one_smul ℝ b)
  have h1 := key a (Ici 0) (uniqueDiffOn_Ici 0 0 self_mem_Ici) fun s hs => by rw [abs_of_nonneg hs]
  have h2 := key (-a) (Iic 0) (uniqueDiffOn_Iic 0 0 self_mem_Iic) fun s hs => by
    rw [abs_of_nonpos hs, neg_smul, smul_neg]
  have h3 : (2 : ℝ) • L a = 0 := by
    rw [two_smul, add_eq_zero_iff_eq_neg, ← map_neg, ← h2, h1]
  exact ha (c₀.isChart'.2.2.2.2.1 0
    (((smul_eq_zero.1 h3).resolve_left two_ne_zero).trans (map_zero L).symm))

/-- **Paths of charts can be run one after the other**, each at double speed, as they rest near
their ends. -/
theorem exists_path_concat {X : BallLink} {c c' c'' : LinkChart X} {q q' : ℝ → X.space}
    {χ χ' : ℝ → EuclideanSpace ℝ (Fin 3) → X.space} (h : BallLink.IsChartPath c c' q χ)
    (h' : BallLink.IsChartPath c' c'' q' χ') :
    ∃ r w, BallLink.IsChartPath c c'' r w ∧
      (∀ t ≤ 1 / 2, w t = χ (2 * t)) ∧ ∀ t, 1 / 2 ≤ t → w t = χ' (2 * t - 1) :=
  FloerLinks.Ball.exists_isChartPath_concat h h'

/-- Along a path of charts every inverse chart is injective. -/
theorem chartPath_injective : ∀ (X : BallLink) (c c' : LinkChart X) (q : ℝ → X.space)
    (χ : ℝ → EuclideanSpace ℝ (Fin 3) → X.space),
    BallLink.IsChartPath c c' q χ → ∀ t, Function.Injective (χ t) :=
  fun _ _ _ _ _ h t => (h.2.2.1 t).2.2.2.1

end

end FoamCat.Linked.Sanity
