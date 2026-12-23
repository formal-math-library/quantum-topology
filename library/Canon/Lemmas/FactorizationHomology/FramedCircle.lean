import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Canon.FactorizationHomology.RectMap
import Canon.Lemmas.FactorizationHomology.FramedManifold

/-!
# The framed circle

The unit circle of `ℝ^1 × ℝ^1` with the framing by the counterclockwise unit tangent vector, a
compact framed manifold, and the arc of the angles between `-1` and `1` on it.

## Main definitions and results

* `FactorizationHomology.isFramingGraph_of_continuous`: a submanifold with continuous
  coordinates on its tangent spaces and a continuous inverse of them gives a framing graph.
* `FactorizationHomology.FramedManifold.circle`: the framed circle, with
  `mem_graph_circle` and `isCompact_support_circle`.
* `FactorizationHomology.circleArc`: the arc of the angles in `(-1, 1)`, with
  `isOpenEmbedding_circleArc` and `circleArc_chart`.
-/

open Topology Set
open HigherBord
open scoped ContDiff

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- A submanifold `M` of `ℝ^r × ℝ^n` with linear maps `Φ y` to `ℝ^n` that restrict to the tangent
spaces as isomorphisms with the inverses `Ψ y`, both continuous in the point and the vector,
gives a framing graph. -/
theorem isFramingGraph_of_continuous {r : ℕ} {M : Set ((Fin r → ℝ) × (Fin n → ℝ))}
    (hM : IsSubmanifold n M) (Φ : M → ((Fin r → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin n → ℝ))
    (Ψ : M → (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ))
    (hΨ : ∀ (y : M) v, Ψ y v ∈ tangentSpace M (y : (Fin r → ℝ) × (Fin n → ℝ)))
    (hΦΨ : ∀ (y : M) v, Φ y (Ψ y v) = v)
    (hΨΦ : ∀ y : M, ∀ u ∈ tangentSpace M (y : (Fin r → ℝ) × (Fin n → ℝ)), Ψ y (Φ y u) = u)
    (hc : Continuous fun p : M × ((Fin r → ℝ) × (Fin n → ℝ)) => Φ p.1 p.2)
    (hc' : Continuous fun p : M × (Fin n → ℝ) => Ψ p.1 p.2) :
    IsFramingGraph {g | ∃ (y : M) (u : (Fin r → ℝ) × (Fin n → ℝ)),
      u ∈ tangentSpace M (y : (Fin r → ℝ) × (Fin n → ℝ)) ∧
        g = (toInf r n y, toInf r n u, Φ y u)} := by
  let φ : ∀ y : M, tangentSpace M (y : (Fin r → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ) := fun y =>
    { (Φ y).comp (tangentSpace M (y : (Fin r → ℝ) × (Fin n → ℝ))).subtype with
      invFun := fun v => ⟨Ψ y v, hΨ y v⟩
      left_inv := fun u => Subtype.ext (hΨΦ y u u.2)
      right_inv := fun v => hΦΨ y v }
  refine ⟨r, M, φ, hM, isHomeomorph_iff_exists_inverse.2 ⟨(continuous_fst.comp
    continuous_subtype_val).prodMk (hc.comp continuous_subtype_val),
      fun z => ⟨(z.1, Ψ z.1 z.2), hΨ z.1 z.2⟩,
      fun p => Subtype.ext (Prod.ext rfl (hΨΦ p.1.1 p.1.2 p.2)),
      fun z => Prod.ext rfl (hΦΨ z.1 z.2), ?_⟩, ?_⟩
  · exact (continuous_fst.prodMk hc').subtype_mk _
  · ext g
    exact ⟨fun ⟨y, u, hu, h⟩ => ⟨y, ⟨u, hu⟩, h⟩, fun ⟨y, u, h⟩ => ⟨y, u, u.2, h⟩⟩

/-- The point of `ℝ^1 × ℝ^1` with the coordinates `a` and `b`. -/
def planePoint (a b : ℝ) : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ => a, fun _ => b)

/-- The unit circle of `ℝ^1 × ℝ^1`. -/
def planeCircle : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := {p | p.1 0 ^ 2 + p.2 0 ^ 2 = 1}

/-- The equation of the unit circle of `ℝ^1 × ℝ^1`. -/
def planeCircleEquation (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Fin 1 → ℝ :=
  fun _ => p.1 0 ^ 2 + p.2 0 ^ 2 - 1

theorem fderiv_planeCircleEquation (p u : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    fderiv ℝ planeCircleEquation p u = fun _ => 2 * (p.1 0 * u.1 0 + p.2 0 * u.2 0) := by
  have ha : HasFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) => q.1 0)
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).hasFDerivAt
  have hb : HasFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) => q.2 0)
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).hasFDerivAt
  have h : HasFDerivAt planeCircleEquation _ p :=
    hasFDerivAt_pi.2 fun _ : Fin 1 => ((ha.pow 2).add (hb.pow 2)).sub_const 1
  rw [h.fderiv]
  funext i
  simp
  ring

theorem isLocalEquation_planeCircle {p : (Fin 1 → ℝ) × (Fin 1 → ℝ)} (hp : p ∈ planeCircle) :
    IsLocalEquation planeCircle p planeCircleEquation := by
  refine ⟨?_, fun w => ⟨planePoint (w 0 / 2 * p.1 0) (w 0 / 2 * p.2 0), ?_⟩, univ, isOpen_univ,
    trivial, ?_⟩
  · unfold planeCircleEquation
    fun_prop
  · funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [fderiv_planeCircleEquation]
    calc 2 * (p.1 0 * (w 0 / 2 * p.1 0) + p.2 0 * (w 0 / 2 * p.2 0))
        = w 0 * (p.1 0 ^ 2 + p.2 0 ^ 2) := by ring
      _ = w 0 := by rw [hp, mul_one]
  · ext q
    simp only [inter_univ, mem_preimage, mem_singleton_iff, planeCircle, mem_ofPred_eq]
    refine ⟨fun h => funext fun _ => ?_, fun h => ?_⟩
    · simp [planeCircleEquation, h]
    · have : planeCircleEquation q 0 = 0 := congrFun h 0
      unfold planeCircleEquation at this
      linarith

theorem isSubmanifold_planeCircle : IsSubmanifold 1 planeCircle := fun _ hp =>
  ⟨1, planeCircleEquation, by simp [Module.finrank_prod], isLocalEquation_planeCircle hp⟩

/-- The tangent vectors of the circle are the vectors orthogonal to the radius. -/
theorem mem_tangentSpace_planeCircle {p : (Fin 1 → ℝ) × (Fin 1 → ℝ)} (hp : p ∈ planeCircle)
    (u : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    u ∈ tangentSpace planeCircle p ↔ p.1 0 * u.1 0 + p.2 0 * u.2 0 = 0 := by
  rw [tangentSpace_eq_ker (isLocalEquation_planeCircle hp) hp]
  simp [fderiv_planeCircleEquation, funext_iff]

/-- The counterclockwise coordinate of a vector at a point of the plane. -/
def planeCoord (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] (Fin 1 → ℝ) where
  toFun u := fun _ => p.1 0 * u.2 0 - p.2 0 * u.1 0
  map_add' u v := by
    funext i
    simp
    ring
  map_smul' c u := by
    funext i
    simp
    ring

/-- The counterclockwise unit vectors of the circle are a continuous trivialisation. -/
theorem isFramingGraph_planeCircle :
    IsFramingGraph {g | ∃ (y : planeCircle) (u : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
      u ∈ tangentSpace planeCircle (y : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∧
        g = (toInf 1 1 y, toInf 1 1 u, planeCoord y u)} := by
  refine isFramingGraph_of_continuous isSubmanifold_planeCircle (fun y => planeCoord y)
    (fun y v => planePoint (-(y.1.2 0 * v 0)) (y.1.1 0 * v 0)) (fun y v => ?_) (fun y v => ?_)
    (fun y u hu => ?_) ?_ ?_
  · rw [mem_tangentSpace_planeCircle y.2]
    simp [planePoint]
    ring
  · funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    calc y.1.1 0 * (y.1.1 0 * v 0) - y.1.2 0 * -(y.1.2 0 * v 0)
        = (y.1.1 0 ^ 2 + y.1.2 0 ^ 2) * v 0 := by ring
      _ = v 0 := by rw [y.2, one_mul]
  · rw [mem_tangentSpace_planeCircle y.2] at hu
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      obtain rfl : i = 0 := Subsingleton.elim _ _
    · calc -(y.1.2 0 * (y.1.1 0 * u.2 0 - y.1.2 0 * u.1 0))
          = (y.1.1 0 ^ 2 + y.1.2 0 ^ 2) * u.1 0 -
              y.1.1 0 * (y.1.1 0 * u.1 0 + y.1.2 0 * u.2 0) := by ring
        _ = u.1 0 := by rw [y.2, hu, one_mul, mul_zero, sub_zero]
    · calc y.1.1 0 * (y.1.1 0 * u.2 0 - y.1.2 0 * u.1 0)
          = (y.1.1 0 ^ 2 + y.1.2 0 ^ 2) * u.2 0 -
              y.1.2 0 * (y.1.1 0 * u.1 0 + y.1.2 0 * u.2 0) := by ring
        _ = u.2 0 := by rw [y.2, hu, one_mul, mul_zero, sub_zero]
  · exact continuous_pi fun _ => by
      change Continuous fun p : planeCircle × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) =>
        p.1.1.1 0 * p.2.2 0 - p.1.1.2 0 * p.2.1 0
      fun_prop
  · unfold planePoint
    fun_prop

/-- The unit circle of `ℝ^1 × ℝ^1` framed by the counterclockwise unit tangent vector. -/
def FramedManifold.circle : FramedManifold 1 :=
  ⟨{g | ∃ (y : planeCircle) (u : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
    u ∈ tangentSpace planeCircle (y : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∧
      g = (toInf 1 1 y, toInf 1 1 u, planeCoord y u)}, isFramingGraph_planeCircle⟩

theorem support_circle : FramedManifold.circle.support = toInf 1 1 '' planeCircle := by
  ext z
  constructor
  · rintro ⟨u, v, y, w, -, h⟩
    exact ⟨y, y.2, (congrArg Prod.fst h).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, _, ⟨y, hy⟩, 0, Submodule.zero_mem _, rfl⟩

/-- At the point `(a, b)` of the framed circle the vector `(-b, a)` scaled by `t` is tangent and
has the coordinate `t`. -/
theorem mem_graph_circle {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (t : Fin 1 → ℝ) :
    (toInf 1 1 (planePoint a b), toInf 1 1 (planePoint (-(b * t 0)) (a * t 0)), t) ∈
      FramedManifold.circle.graph := by
  have hp : planePoint a b ∈ planeCircle := h
  refine ⟨⟨_, hp⟩, planePoint (-(b * t 0)) (a * t 0), ?_, Prod.ext rfl (Prod.ext rfl ?_)⟩
  · rw [mem_tangentSpace_planeCircle hp]
    simp [planePoint]
    ring
  · funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    calc t 0 = (a ^ 2 + b ^ 2) * t 0 := by rw [h, one_mul]
      _ = a * (a * t 0) - b * -(b * t 0) := by ring

/-- The framed circle is compact. -/
theorem isCompact_support_circle : IsCompact FramedManifold.circle.support := by
  rw [support_circle]
  refine IsCompact.image ?_ (continuous_toInf 1 1)
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : (Fin 1 → ℝ) × (Fin 1 → ℝ))) (r := 1)).subset ?_
  intro p hp
  have hp' : p.1 0 ^ 2 + p.2 0 ^ 2 = 1 := hp
  rw [mem_closedBall_zero_iff, norm_prod_le_iff, pi_norm_le_iff_of_nonneg zero_le_one,
    pi_norm_le_iff_of_nonneg zero_le_one]
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
    rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one] <;>
    nlinarith [mul_self_nonneg (p.1 0), mul_self_nonneg (p.2 0)]

/-- The arc of the angles between `-1` and `1`, in the framed circle. -/
def circleArc : C(Fin 1 × Cube 1, FramedManifold.circle.support) where
  toFun p := ⟨toInf 1 1 (planePoint (Real.cos (p.2.1 0)) (Real.sin (p.2.1 0))), by
    rw [support_circle]
    exact ⟨_, Real.cos_sq_add_sin_sq _, rfl⟩⟩
  continuous_toFun := by
    have hy : Continuous fun p : Fin 1 × Cube 1 => p.2.1 0 :=
      (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_toInf 1 1).comp ((continuous_pi fun _ => Real.continuous_cos.comp hy).prodMk
      (continuous_pi fun _ => Real.continuous_sin.comp hy))).subtype_mk _

/-- The arc is an open embedding: its inverse is the arcsine of the second coordinate on the
open part `0 < a`, `|b| < sin 1` of the circle. -/
theorem isOpenEmbedding_circleArc : IsOpenEmbedding circleArc := by
  let V : Set FramedManifold.circle.support :=
    {z | 0 < z.1.1 0 ∧ |z.1.2 0| < Real.sin 1}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const ((continuous_apply 0).comp
        (continuous_fst.comp continuous_subtype_val))).inter
      (isOpen_lt (continuous_abs.comp ((continuous_apply 0).comp
        (continuous_snd.comp continuous_subtype_val))) continuous_const)
  have hval : ∀ y : Cube 1, -(Real.pi / 2) < y.1 0 ∧ y.1 0 < Real.pi / 2 := fun y =>
    ⟨by linarith [(abs_lt.1 (y.2 0)).1, Real.two_le_pi],
      by linarith [(abs_lt.1 (y.2 0)).2, Real.two_le_pi]⟩
  have hcoord : ∀ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), (toInf 1 1 p).1 0 = p.1 0 := fun p => by
    simp [toInf, extendZero]
  have hmem : ∀ p, circleArc p ∈ V := fun p => by
    refine ⟨?_, ?_⟩
    · change 0 < (toInf 1 1 (planePoint (Real.cos (p.2.1 0)) (Real.sin (p.2.1 0)))).1 0
      rw [hcoord]
      exact Real.cos_pos_of_mem_Ioo ⟨(hval p.2).1, (hval p.2).2⟩
    · change |Real.sin (p.2.1 0)| < Real.sin 1
      have h1 := abs_lt.1 (p.2.2 0)
      have hpi := Real.two_le_pi
      rw [abs_lt, ← Real.sin_neg]
      exact ⟨Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (hval p.2).2.le h1.1,
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (hval p.2).1.le (by linarith) h1.2⟩
  let inv : V → Fin 1 × Cube 1 := fun z => (0, ⟨fun _ => Real.arcsin (z.1.1.2 0), fun i => by
    have hb := abs_lt.1 z.2.2
    have hpi := Real.two_le_pi
    have h1 : Real.arcsin (Real.sin 1) = 1 := Real.arcsin_sin (by linarith) (by linarith)
    have hs := Real.sin_le_one (1 : ℝ)
    show |Real.arcsin (z.1.1.2 0)| < 1
    rw [abs_lt]
    constructor
    · calc (-1 : ℝ) = Real.arcsin (-Real.sin 1) := by rw [Real.arcsin_neg, h1]
        _ < _ := (Real.arcsin_lt_arcsin (by linarith) hb.1 (by linarith [hb.2]))
    · calc Real.arcsin (z.1.1.2 0) < Real.arcsin (Real.sin 1) :=
            Real.arcsin_lt_arcsin (by linarith [hb.1]) hb.2 hs
        _ = 1 := h1⟩)
  let e : Fin 1 × Cube 1 ≃ₜ V :=
    { toFun := fun p => ⟨circleArc p, hmem p⟩
      invFun := inv
      left_inv := fun p => Prod.ext (Subsingleton.elim _ _) (Subtype.ext (funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact Real.arcsin_sin (hval p.2).1.le (hval p.2).2.le))
      right_inv := fun z => by
        have hz : z.1.1 ∈ toInf 1 1 '' planeCircle := support_circle ▸ z.1.2
        obtain ⟨q, hq, hqz⟩ := hz
        have ha : 0 < q.1 0 := by
          have := z.2.1
          rwa [← hqz, hcoord] at this
        have hb : z.1.1.2 0 = q.2 0 := by rw [← hqz]; rfl
        have hq' : q.1 0 ^ 2 + q.2 0 ^ 2 = 1 := hq
        refine Subtype.ext (Subtype.ext ?_)
        refine Eq.trans ?_ hqz
        refine congrArg (toInf 1 1) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
          obtain rfl : i = 0 := Subsingleton.elim _ _
        · change Real.cos (Real.arcsin (z.1.1.2 0)) = q.1 0
          rw [hb, Real.cos_arcsin, show 1 - q.2 0 ^ 2 = q.1 0 ^ 2 by linarith,
            Real.sqrt_sq ha.le]
        · change Real.sin (Real.arcsin (z.1.1.2 0)) = q.2 0
          rw [hb, Real.sin_arcsin] <;> nlinarith
      continuous_toFun := circleArc.continuous.subtype_mk _
      continuous_invFun := continuous_const.prodMk (Continuous.subtype_mk (continuous_pi fun _ =>
        Real.continuous_arcsin.comp (by fun_prop)) _) }
  exact hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- The chart of the arc. -/
def circleArcChart (x : Fin 1 → ℝ) : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  planePoint (Real.cos (x 0)) (Real.sin (x 0))

theorem contDiff_circleArcChart : ContDiff ℝ ∞ circleArcChart := by
  unfold circleArcChart planePoint
  fun_prop

theorem fderiv_circleArcChart (x v : Fin 1 → ℝ) :
    fderiv ℝ circleArcChart x v =
      planePoint (-(Real.sin (x 0) * v 0)) (Real.cos (x 0) * v 0) := by
  have h0 : HasFDerivAt (fun z : Fin 1 → ℝ => z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
  have hc : HasFDerivAt (fun z : Fin 1 → ℝ => fun _ : Fin 1 => Real.cos (z 0))
      (ContinuousLinearMap.pi fun _ : Fin 1 =>
        -Real.sin (x 0) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)) x :=
    hasFDerivAt_pi.2 fun _ => h0.cos
  have hs : HasFDerivAt (fun z : Fin 1 → ℝ => fun _ : Fin 1 => Real.sin (z 0))
      (ContinuousLinearMap.pi fun _ : Fin 1 =>
        Real.cos (x 0) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)) x :=
    hasFDerivAt_pi.2 fun _ => h0.sin
  have h : HasFDerivAt circleArcChart _ x := hc.prodMk hs
  rw [h.fderiv]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [planePoint]

/-- The differential of the arc carries a vector to a tangent vector of the circle with the same
coordinate. -/
theorem circleArc_chart (y : Cube 1) (v : Fin 1 → ℝ) :
    ((circleArc (0, y) : Inf 1), toInf 1 1 (fderiv ℝ circleArcChart y v), v) ∈
      FramedManifold.circle.graph := by
  rw [fderiv_circleArcChart]
  exact mem_graph_circle (Real.cos_sq_add_sin_sq _) v

end FactorizationHomology
