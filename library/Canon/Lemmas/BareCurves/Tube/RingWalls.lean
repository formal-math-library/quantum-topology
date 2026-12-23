/-
Lemmas only: maps of half-lines over a thickened ring, in its coordinates as a solid torus.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.TorusWall

/-!
# Walls over thickened rings

A thickened ring is a solid torus.  Its points have the coordinates `(e, r, h)`: the direction `e`
in the plane, the distance from the axis, which is stretched to a real number `r`, and the height
`h`.  Smooth functions of these coordinates and of a parameter `k ≥ 0` are maps of the half-lines
over the solid torus.

## Main definitions

* `BareCurves.thickRing l`: the thickened ring `l < |w| < 2 l`.
* `BareCurves.ringCoord l`: the coordinates.

## Main results

* `BareCurves.isProperMap_ringWall`: maps that determine the coordinates are proper.
-/

open Manifold OpenPartialHomeomorph Set SkeinCount SkeinsOnBranes.Flat TopologicalSpace Topology
open Homfly hiding thickening
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

private theorem contDiff_shadow : ContDiff ℝ ∞ shadow := Complex.equivRealProdCLM.symm.contDiff.comp
  (by fun_prop : ContDiff ℝ ∞ fun p : R3 => (p 0, p 1))

/-- The thickened ring `l < |w| < 2 l`. -/
def thickRing (l : ℝ) : Opens R3 :=
  ⟨{m | ‖shadow m‖ ∈ Ioo l (2 * l)}, isOpen_Ioo.preimage contDiff_shadow.continuous.norm⟩

/-- The coordinates `(e, r, h)` of a thickened ring. -/
def ringCoord (l : ℝ) (m : R3) : ℂ × ℝ × ℝ :=
  (shadow m / ‖shadow m‖, univUnitBall.symm (2 * ‖shadow m‖ / l - 3), m 2)

/-- The distance from the axis for the radial coordinate `r`. -/
def ringRadius (l r : ℝ) : ℝ :=
  l * (3 + univUnitBall r) / 2

variable {l : ℝ} {m : R3}

theorem abs_univUnitBall_lt (r : ℝ) : |univUnitBall r| < 1 :=
  mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ r))

theorem ringRadius_mem (hl : 0 < l) (r : ℝ) : ringRadius l r ∈ Ioo l (2 * l) := by
  have h := abs_lt.1 (abs_univUnitBall_lt r)
  constructor <;> unfold ringRadius <;> nlinarith

theorem ringRadius_ringCoord (hl : 0 < l) (hm : m ∈ thickRing l) :
    ringRadius l (ringCoord l m).2.1 = ‖shadow m‖ := by
  obtain ⟨h1, h2⟩ := hm
  have h3 : 2 * ‖shadow m‖ / l - 3 ∈ Metric.ball (0 : ℝ) 1 := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
      lt_div_iff₀ hl, div_lt_iff₀ hl]
    constructor <;> linarith
  have h4 : univUnitBall (univUnitBall.symm (2 * ‖shadow m‖ / l - 3)) = 2 * ‖shadow m‖ / l - 3 :=
    univUnitBall.right_inv h3
  rw [ringRadius, ringCoord, h4]
  field_simp
  ring

theorem two_mul_norm_shadow_mem (hl : 0 < l) (hm : m ∈ thickRing l) :
    2 * ‖shadow m‖ / l - 3 ∈ Metric.ball (0 : ℝ) 1 := by
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hl, div_lt_iff₀ hl]
  constructor <;> linarith [hm.1, hm.2]

theorem norm_shadow_pos (hl : 0 < l) (hm : m ∈ thickRing l) : 0 < ‖shadow m‖ := hl.trans hm.1

/-- The coordinates are smooth. -/
theorem contDiffAt_ringCoord (hl : 0 < l) (hm : m ∈ thickRing l) :
    ContDiffAt ℝ ∞ (ringCoord l) m := by
  have h0 := norm_shadow_pos hl hm
  have h1 : ContDiffAt ℝ ∞ (fun m : R3 => ‖shadow m‖) m :=
    contDiff_shadow.contDiffAt.norm ℝ (norm_pos_iff.1 h0)
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ (by fun_prop))
  · exact contDiff_shadow.contDiffAt.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp m h1).inv
      (Complex.ofReal_ne_zero.2 h0.ne'))
  · exact (contDiffOn_univUnitBall_symm.contDiffAt
      (Metric.isOpen_ball.mem_nhds (two_mul_norm_shadow_mem hl hm))).comp m
        (((contDiffAt_const.mul h1).div_const l).sub contDiffAt_const)

/-- The point with given coordinates. -/
def thickRingPoint (l : ℝ) (x : ℂ × ℝ × ℝ) : R3 :=
  !₂[ringRadius l x.2.1 * (x.1.re / ‖x.1‖), ringRadius l x.2.1 * (x.1.im / ‖x.1‖), x.2.2]

theorem shadow_thickRingPoint (x : ℂ × ℝ × ℝ) :
    shadow (thickRingPoint l x) = ringRadius l x.2.1 * (x.1 / ‖x.1‖) := by
  apply Complex.ext <;> simp [shadow, thickRingPoint]

theorem thickRingPoint_mem (hl : 0 < l) {x : ℂ × ℝ × ℝ} (hx : x.1 ≠ 0) :
    thickRingPoint l x ∈ thickRing l := by
  have h := ringRadius_mem hl x.2.1
  show ‖shadow (thickRingPoint l x)‖ ∈ Ioo l (2 * l)
  rw [shadow_thickRingPoint, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 hx), mul_one, Real.norm_of_nonneg (hl.trans h.1).le]
  exact h

theorem continuousAt_thickRingPoint {x : ℂ × ℝ × ℝ} (hx : x.1 ≠ 0) :
    ContinuousAt (thickRingPoint l) x := by
  have h1 : ContinuousAt (fun x : ℂ × ℝ × ℝ => ringRadius l x.2.1) x :=
    (((contDiff_univUnitBall (n := ⊤)).continuous.comp (by fun_prop)).const_add 3 |>.const_mul l
      |>.div_const 2).continuousAt
  have h2 (f : ℂ → ℝ) (hf : Continuous f) :
      ContinuousAt (fun x : ℂ × ℝ × ℝ => ringRadius l x.2.1 * (f x.1 / ‖x.1‖)) x :=
    h1.mul ((hf.comp continuous_fst).continuousAt.div continuous_fst.norm.continuousAt
      (norm_ne_zero_iff.2 hx))
  refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun k => ?_)
  fin_cases k
  exacts [h2 _ Complex.continuous_re, h2 _ Complex.continuous_im, by fun_prop]

/-- A point has its coordinates. -/
theorem thickRingPoint_ringCoord (hl : 0 < l) (hm : m ∈ thickRing l) :
    thickRingPoint l (ringCoord l m) = m := by
  have h0 := norm_shadow_pos hl hm
  have h1 : shadow (thickRingPoint l (ringCoord l m)) = shadow m := by
    have h2 : (ringCoord l m).1 = shadow m / ‖shadow m‖ := rfl
    have h3 : (‖shadow m‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
    rw [shadow_thickRingPoint, ringRadius_ringCoord hl hm, h2, norm_div, Complex.norm_real,
      norm_norm, div_self h0.ne']
    simp
    field_simp
  refine PiLp.ext fun k => ?_
  fin_cases k
  · exact congrArg Complex.re h1
  · exact congrArg Complex.im h1
  · rfl

/-- **Proper maps of walls over rings**: on a closed set that contains the values the coordinates
are continuous functions. -/
theorem isProperMap_ringWall (hl : 0 < l) {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℝ × wall (thickRing l) → X} (hf : Continuous f) {C : Set (ℝ × X)} (hC : IsClosed C)
    (hfC : ∀ q, (q.1, f q) ∈ C) {k : ℝ × X → ℝ} {x : ℝ × X → ℂ × ℝ × ℝ} (hk : ContinuousOn k C)
    (hx : ContinuousOn x C) (hx0 : ∀ q ∈ C, (x q).1 ≠ 0) (hfk : ∀ q, k (q.1, f q) = q.2.1.1 0)
    (hfx : ∀ q, x (q.1, f q) = ringCoord l (edgeInv q.2.1)) :
    IsProperMap fun q : ℝ × wall (thickRing l) => (q.1, f q) := by
  let F (q : ℝ × wall (thickRing l)) : C := ⟨(q.1, f q), hfC q⟩
  let G (q : C) : ℝ × wall (thickRing l) := (q.1.1, ⟨aboveEdge (k q) (thickRingPoint l (x q)), by
    show edgeInv _ ∈ thickRing l
    rw [edgeInv_aboveEdge]
    exact thickRingPoint_mem hl (hx0 q q.2)⟩)
  have hG : Continuous G := by
    refine (continuous_fst.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk (Continuous.subtype_mk ((edgeLinear.continuous.comp ?_).add
        ((continuousOn_iff_continuous_domRestrict.1 hk).abs.smul continuous_const)) _) _)
    exact continuousOn_iff_continuous_domRestrict.1 (ContinuousOn.comp
      (t := {x : ℂ × ℝ × ℝ | x.1 ≠ 0})
      (fun y hy => (continuousAt_thickRingPoint hy).continuousWithinAt) hx hx0)
  have hGF : Function.LeftInverse G F := fun q => by
    refine Prod.ext rfl (Subtype.ext ?_)
    show aboveEdge (k (q.1, f q)) (thickRingPoint l (x (q.1, f q))) = q.2.1
    rw [hfk, hfx, thickRingPoint_ringCoord hl q.2.2, aboveEdge_edgeInv]
  have hF : IsClosedEmbedding F :=
    Function.LeftInverse.isClosedEmbedding hGF hG ((continuous_fst.prodMk hf).subtype_mk hfC)
  exact (hC.isClosedEmbedding_subtypeVal.comp hF).isProperMap

section Sheets

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : ℝ × ℝ × ℂ × ℝ × ℝ → V}

private theorem contDiffAt_ringWall (hl : 0 < l) (hS : ContDiff ℝ ∞ S) {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 4)} (hy : SkeinCount.floor y ∈ thickRing l) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 4) =>
      S (q.1, q.2 0, ringCoord l (SkeinCount.floor q.2))) (t, y) := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 4) =>
      ringCoord l (SkeinCount.floor q.2)) (t, y) :=
    (contDiffAt_ringCoord hl hy).comp (t, y)
      (SkeinCount.floor.contDiff.comp contDiff_snd).contDiffAt
  exact hS.contDiffAt.comp (t, y) (contDiffAt_fst.prodMk (ContDiffAt.prodMk (by fun_prop) h1))

/-- Smooth functions of the coordinates are smooth maps of the half-lines over a ring. -/
theorem contMDiff_ringWall (hl : 0 < l) (hS : ContDiff ℝ ∞ S) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, V) ∞ fun q : ℝ × wall (thickRing l) =>
      S (q.1, q.2.1.1 0, ringCoord l (edgeInv q.2.1)) := by
  intro q
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) ∞
      fun q : ℝ × wall (thickRing l) => (q.1, q.2.1.1) :=
    contMDiff_fst.prodMk_space ((ModelWithCorners.contMDiff (I := 𝓡∂ 4) (n := ∞)).comp
      (contMDiff_subtype_val.comp contMDiff_snd))
  have h2 : SkeinCount.floor q.2.1.1 ∈ thickRing l := by
    rw [floor_val]
    exact q.2.2
  have h3 := (contDiffAt_ringWall hl hS (t := q.1) h2).contMDiffAt.comp q (h1 q)
  exact h3.congr_of_eventuallyEq (.of_forall fun q => by
    rw [Function.comp_apply, floor_val])

/-- Their derivatives along the half-lines at the edge. -/
theorem mfderiv_ringWall (hl : 0 < l) (hS : ContDiff ℝ ∞ S) (t : ℝ) (m : thickRing l) {v : V}
    (h : HasDerivAt (fun k => S (t, k, ringCoord l m)) v 0) :
    (show V from mfderiv (𝓡∂ 4) 𝓘(ℝ, V) (fun p : wall (thickRing l) =>
      S (t, p.1.1 0, ringCoord l (edgeInv p.1))) (wallEdge _ m) (EuclideanSpace.single 0 1)) =
        v := by
  set p := wallEdge _ m
  have hp : SkeinCount.floor p.1.1 = m := (floor_val _).trans (edgeInv_edge _)
  have hp0 : p.1.1 0 = 0 := congrFun (edgeLinear_apply _) 0
  have h1 : DifferentiableAt ℝ (fun y => S (t, y 0, ringCoord l (SkeinCount.floor y))) p.1.1 :=
    (((contDiffAt_ringWall hl hS (t := t) (hp ▸ m.2)).comp p.1.1
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
  have h2 := (hasMFDerivAt_wall h1.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := fun p : wall (thickRing l) => S (t, p.1.1 0, ringCoord l (edgeInv p.1)))
    (.of_forall fun p => by simp only [floor_val])
  refine (DFunLike.congr_fun h2.mfderiv (EuclideanSpace.single 0 1)).trans ?_
  refine HasDerivAt.unique (F := V) (h1.hasFDerivAt.hasLineDerivAt _)
    (HasDerivAt.congr_of_eventuallyEq h (.of_forall fun s => ?_))
  simp [hp0, hp, floor_single]

end Sheets

end BareCurves
