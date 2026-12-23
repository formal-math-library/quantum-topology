import Canon.CobordismGeneral.Generation.Proofs.Analysis.Line
import Canon.CobordismGeneral.Generation.Proofs.Analysis.RowZoom
import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.Lemmas.CobordismGeneral.Sites.AxisFunction
import Canon.Lemmas.CobordismGeneral.Sites.SaddleFunction

/-!
# Zooming across an axis

The coordinates across an axis are multiplied by a scale and a function with the axis as a fold is
divided, less its restriction to the axis, by the square of the scale.  The quotient extends over
scale zero by half the second derivative across the axis and is smooth along fibres in all
coordinates.  It is zero on the axis, negative off it on the coordinates before the axis, concave in
these coordinates and convex in those after the axis.

## Main definitions

* `CobordismGeneral.Generation.axisCross`, `axisScale`: the part across an axis and its scaling.
* `CobordismGeneral.Generation.axisZoom`: the quotient.

## Main results

* `CobordismGeneral.Generation.isSmoothAlongFibres_axisZoom`, `sq_mul_axisZoom`.
* `CobordismGeneral.Generation.fibreDeriv_axisZoom_of_ne`, `fibreDeriv_axisZoom_single`.
* `CobordismGeneral.Generation.eq_single_of_axisZoom_critical`, `axisZoom_neg`,
  `axisZoom_le_tangent`, `tangent_le_axisZoom`.
-/

open Canon.Bordism Set Filter MeasureTheory
open CobordismLow.DimensionTwo (zoom isSmoothAlongFibres_zoom sq_mul_zoom zoom_zero
  fibreDeriv_zoom_of_ne fibreDeriv_zoom_zero isSmoothAlongFibres_unitIntegral)
open scoped ContDiff Topology

noncomputable section

-- The second derivatives are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {N : ℕ}

/-- The part of a vector along the axis of index `p`. -/
def axisPart (p : Fin N) : Coord N →L[ℝ] Coord N :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p).smulRight (Pi.single p (1 : ℝ))

/-- The part of a vector across the axis of index `p`. -/
def axisCross (p : Fin N) : Coord N →L[ℝ] Coord N :=
  ContinuousLinearMap.id ℝ (Coord N) - axisPart p

/-- The coordinates with those across the axis multiplied by `c`. -/
def axisScale (p : Fin N) (c : ℝ) : Coord N →L[ℝ] Coord N :=
  axisPart p + c • axisCross p

variable (p : Fin N)

/-- The part along the axis. -/
theorem axisPart_apply (u : Coord N) : axisPart p u = Pi.single p (u p) := by
  ext i
  rcases eq_or_ne i p with rfl | h <;> simp [axisPart, *]

/-- The part across the axis, by coordinates. -/
theorem axisCross_apply (u : Coord N) (i : Fin N) :
    axisCross p u i = if i = p then 0 else u i := by
  simp only [axisCross, sub_apply, ContinuousLinearMap.id_apply, Pi.sub_apply,
    axisPart_apply]
  rcases eq_or_ne i p with rfl | h <;> simp [*]

/-- The part across the axis has no component along it. -/
@[simp]
theorem axisCross_self (u : Coord N) : axisCross p u p = 0 := by
  simp [axisCross_apply]

/-- A point of the axis has no part across it. -/
@[simp]
theorem axisCross_single (X : ℝ) : axisCross p (Pi.single p X) = 0 := by
  ext i
  rcases eq_or_ne i p with rfl | h <;> simp [axisCross_apply, *]

/-- A vector is the sum of its two parts. -/
theorem single_add_axisCross (u : Coord N) : Pi.single p (u p) + axisCross p u = u := by
  simp [axisCross, axisPart_apply]

/-- Only the coordinate along the axis is left out. -/
theorem axisCross_eq_self {u : Coord N} (hu : u p = 0) : axisCross p u = u := by
  conv_rhs => rw [← single_add_axisCross p u, hu, Pi.single_zero, zero_add]

/-- The scaled coordinates. -/
theorem axisScale_apply (c : ℝ) (u : Coord N) :
    axisScale p c u = Pi.single p (u p) + c • axisCross p u := by
  simp [axisScale, axisPart_apply]

/-- The scaled coordinates, one by one. -/
theorem axisScale_apply_apply (c : ℝ) (u : Coord N) (i : Fin N) :
    axisScale p c u i = if i = p then u i else c * u i := by
  rw [axisScale_apply, Pi.add_apply, Pi.smul_apply, axisCross_apply, smul_eq_mul]
  rcases eq_or_ne i p with rfl | h <;> simp [*]

/-- Scaling by one changes nothing. -/
@[simp]
theorem axisScale_one (u : Coord N) : axisScale p 1 u = u := by
  simp [axisScale_apply, single_add_axisCross]

/-- Scaling by zero gives the point of the axis. -/
@[simp]
theorem axisScale_zero (u : Coord N) : axisScale p 0 u = Pi.single p (u p) := by
  simp [axisScale_apply]

/-- The coordinate along the axis is kept. -/
@[simp]
theorem axisScale_self (c : ℝ) (u : Coord N) : axisScale p c u p = u p := by
  simp [axisScale_apply_apply]

/-- The part across the axis of scaled coordinates. -/
theorem axisCross_axisScale (c : ℝ) (u : Coord N) :
    axisCross p (axisScale p c u) = c • axisCross p u := by
  ext i
  rcases eq_or_ne i p with rfl | h <;> simp [axisCross_apply, axisScale_apply_apply, *]

/-- Scalings compose. -/
theorem axisScale_axisScale (c d : ℝ) (u : Coord N) :
    axisScale p c (axisScale p d u) = axisScale p (c * d) u := by
  rw [axisScale_apply p c, axisScale_self, axisCross_axisScale, smul_smul, ← axisScale_apply]

/-- A point of the axis is fixed. -/
@[simp]
theorem axisScale_single (c X : ℝ) :
    axisScale p c (Pi.single p X : Coord N) = Pi.single p X := by
  simp [axisScale_apply]

variable {P : Type} [TopologicalSpace P] (F : Coord N × P → ℝ)

/-- A function across the axis through a point of it. -/
def axisSlice (q : Coord N × ℝ × P) : ℝ :=
  F (Pi.single p q.2.1 + axisCross p q.1, q.2.2)

/-- The function less its restriction to the axis, rescaled across the axis. -/
def axisZoom (q : Coord N × P × ℝ) : ℝ :=
  zoom (axisSlice p F) (q.1, (q.1 p, q.2.1), q.2.2)

variable {F}

/-- The functions across the axis are smooth along fibres. -/
theorem isSmoothAlongFibres_axisSlice (hF : IsSmoothAlongFibres F univ) :
    IsSmoothAlongFibres (axisSlice p F) univ := by
  have hg : ContDiff ℝ ∞ fun z : Coord N × ℝ ↦ Pi.single p z.2 + axisCross p z.1 :=
    ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℝ) ∞ p).comp contDiff_snd).add
      ((axisCross p).contDiff.comp contDiff_fst)
  have h : IsSmoothAlongFibres
      (fun q : Coord N × ℝ × P ↦ Pi.single p q.2.1 + axisCross p q.1) univ :=
    IsSmoothAlongFibres.of_contDiff_param hg continuous_fst univ
  have hF' : IsSmoothAlongFibres (fun q : Coord N × ℝ × P ↦ F (q.1, q.2.2)) univ :=
    (hF.pullback (continuous_snd : Continuous fun z : ℝ × P ↦ z.2)).mono fun _ _ ↦ trivial
  exact hF'.comp h isOpen_univ isOpen_univ (mapsTo_univ _ _)

/-- The derivative across the axis. -/
theorem fibreDeriv_axisSlice (hF : IsSmoothAlongFibres F univ) (y : Coord N) (X : ℝ) (s : P) :
    fibreDeriv (axisSlice p F) (y, X, s) =
      (fibreDeriv F (Pi.single p X + axisCross p y, s)).comp (axisCross p) :=
  HasFDerivAt.fderiv (HasFDerivAt.comp (g := fun e ↦ F (e, s)) y
    (hF.hasFDerivAt (q := (Pi.single p X + axisCross p y, s)) (mem_univ _))
    ((axisCross p).hasFDerivAt.const_add (Pi.single p X)))

/-- The second derivative across the axis. -/
theorem fibreDeriv_fibreDeriv_axisSlice (hF : IsSmoothAlongFibres F univ) (y : Coord N) (X : ℝ)
    (s : P) (v w : Coord N) :
    fibreDeriv (fibreDeriv (axisSlice p F)) (y, X, s) v w =
      fibreDeriv (fibreDeriv F) (Pi.single p X + axisCross p y, s) (axisCross p v)
        (axisCross p w) := by
  have h := ((ContinuousLinearMap.compL ℝ (Coord N) (Coord N) ℝ).flip
    (axisCross p)).hasFDerivAt.comp y (HasFDerivAt.comp (g := fun e ↦ fibreDeriv F (e, s)) y
      ((hF.fibreDeriv isOpen_univ).hasFDerivAt (q := (Pi.single p X + axisCross p y, s))
        (mem_univ _))
      ((axisCross p).hasFDerivAt.const_add (Pi.single p X)))
  change fderiv ℝ (fun e ↦ fibreDeriv (axisSlice p F) (e, X, s)) y v w = _
  rw [funext fun e ↦ fibreDeriv_axisSlice p hF e X s]
  refine (DFunLike.congr_fun (DFunLike.congr_fun h.fderiv v) w).trans ?_
  rfl

/-- The rescaled function as an integral of second derivatives at scaled coordinates. -/
theorem axisZoom_eq_integral (hF : IsSmoothAlongFibres F univ) (u : Coord N) (s : P) (c : ℝ) :
    axisZoom p F (u, s, c) = ∫ t in (0 : ℝ)..1, (1 - t) *
      fibreDeriv (fibreDeriv F) (axisScale p (c * t) u, s) (axisCross p u) (axisCross p u) := by
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change (1 - t) * fibreDeriv (fibreDeriv (axisSlice p F)) ((c * t) • u, u p, s) u u = _
  rw [fibreDeriv_fibreDeriv_axisSlice p hF, map_smul, axisScale_apply]

/-- **The rescaled function is smooth along fibres** in all coordinates. -/
theorem isSmoothAlongFibres_axisZoom (hF : IsSmoothAlongFibres F univ) :
    IsSmoothAlongFibres (axisZoom p F) univ := by
  have hH : IsSmoothAlongFibres (fibreDeriv (fibreDeriv F)) univ :=
    (hF.fibreDeriv isOpen_univ).fibreDeriv isOpen_univ
  have hg : ContDiff ℝ ∞ fun z : Coord N × ℝ ↦ axisPart p z.1 + z.2 • axisCross p z.1 :=
    ((axisPart p).contDiff.comp contDiff_fst).add
      (contDiff_snd.smul ((axisCross p).contDiff.comp contDiff_fst))
  have hS : IsSmoothAlongFibres
      (fun q : Coord N × ((P × ℝ) × ℝ) ↦ axisScale p (q.2.1.2 * q.2.2) q.1) univ :=
    (IsSmoothAlongFibres.of_contDiff_param hg
      (by fun_prop : Continuous fun r : (P × ℝ) × ℝ ↦ r.1.2 * r.2) univ)
  have hH' : IsSmoothAlongFibres (fun q : Coord N × ((P × ℝ) × ℝ) ↦
      fibreDeriv (fibreDeriv F) (axisScale p (q.2.1.2 * q.2.2) q.1, q.2.1.1)) univ :=
    ((hH.pullback (continuous_fst.comp continuous_fst :
      Continuous fun r : (P × ℝ) × ℝ ↦ r.1.1)).mono fun _ _ ↦ trivial).comp hS isOpen_univ
        isOpen_univ (mapsTo_univ _ _)
  refine (isSmoothAlongFibres_unitIntegral (f := fun q : Coord N × ((P × ℝ) × ℝ) ↦
    (1 - q.2.2) * fibreDeriv (fibreDeriv F) (axisScale p (q.2.1.2 * q.2.2) q.1, q.2.1.1)
      (axisCross p q.1) (axisCross p q.1)) ?_).congr isOpen_univ
        fun q _ ↦ axisZoom_eq_integral p hF q.1 q.2.1 q.2.2
  exact IsSmoothAlongFibres.comp_contDiff
    (g := fun z : ℝ × (Coord N →L[ℝ] Coord N →L[ℝ] ℝ) × Coord N ↦ z.1 * z.2.1 z.2.2 z.2.2)
    (contDiff_fst.mul (((contDiff_fst.comp contDiff_snd).clm_apply
      (contDiff_snd.comp contDiff_snd)).clm_apply (contDiff_snd.comp contDiff_snd)))
    ((IsSmoothAlongFibres.of_contDiff_param (g := fun z : Coord N × ℝ ↦ 1 - z.2)
      (contDiff_const.sub contDiff_snd) continuous_snd univ).prodMk
        (hH'.prodMk (IsSmoothAlongFibres.of_contDiff (axisCross p).contDiff))) isOpen_univ

/-- Coordinates scaled beforehand scale the quotient by the square. -/
theorem axisZoom_axisScale (hF : IsSmoothAlongFibres F univ) (u : Coord N) (s : P) (c l : ℝ) :
    axisZoom p F (axisScale p l u, s, c) = l ^ 2 * axisZoom p F (u, s, c * l) := by
  rw [axisZoom_eq_integral p hF, axisZoom_eq_integral p hF, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [axisScale_axisScale, axisCross_axisScale, map_smul, smul_apply, smul_eq_mul,
    mul_right_comm c t l]
  ring

/-- The quotient is zero on the axis. -/
@[simp]
theorem axisZoom_single (hF : IsSmoothAlongFibres F univ) (X : ℝ) (s : P) (c : ℝ) :
    axisZoom p F (Pi.single p X, s, c) = 0 := by
  simp [axisZoom_eq_integral p hF]

section Fold

variable (hF : IsSmoothAlongFibres F univ) (hA : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p)
include hF hA

/-- A point of the axis is critical across it. -/
theorem fibreDeriv_axisSlice_zero (X : ℝ) (s : P) :
    fibreDeriv (axisSlice p F) (0, X, s) = 0 := by
  rw [fibreDeriv_axisSlice p hF, map_zero, add_zero]
  exact ContinuousLinearMap.ext fun v ↦ (hA s).axis X _ (axisCross_self p v)

/-- **Scaling back recovers the function**, less its restriction to the axis. -/
theorem sq_mul_axisZoom (u : Coord N) (s : P) (c : ℝ) :
    c ^ 2 * axisZoom p F (u, s, c) = F (axisScale p c u, s) - F (Pi.single p (u p), s) := by
  refine (sq_mul_zoom (isSmoothAlongFibres_axisSlice p hF)
    (fibreDeriv_axisSlice_zero p hF hA (u p) s) u c).trans ?_
  simp [axisSlice, axisScale_apply]

/-- At scale one the quotient is the function less its restriction to the axis. -/
theorem axisZoom_one (u : Coord N) (s : P) :
    axisZoom p F (u, s, 1) = F (u, s) - F (Pi.single p (u p), s) := by
  have h := sq_mul_axisZoom p hF hA u s 1
  simpa using h

/-- At a scale other than zero, the derivative of the quotient. -/
theorem fibreDeriv_axisZoom_of_ne (u : Coord N) (s : P) {c : ℝ} (hc : c ≠ 0) (v : Coord N) :
    fibreDeriv (axisZoom p F) (u, s, c) v = (c ^ 2)⁻¹ *
      (fibreDeriv F (axisScale p c u, s) (axisScale p c v) -
        fibreDeriv F (Pi.single p (u p), s) (Pi.single p (v p))) := by
  have e : (fun x ↦ axisZoom p F (x, s, c)) =
      fun x ↦ (c ^ 2)⁻¹ * (F (axisScale p c x, s) - F (axisPart p x, s)) := funext fun x ↦ by
    rw [axisPart_apply, ← sq_mul_axisZoom p hF hA, inv_mul_cancel_left₀ (pow_ne_zero 2 hc)]
  have h₁ : HasFDerivAt (fun x ↦ F (axisScale p c x, s))
      ((fibreDeriv F (axisScale p c u, s)).comp (axisScale p c)) u :=
    HasFDerivAt.comp (g := fun e ↦ F (e, s)) u
      (hF.hasFDerivAt (q := (axisScale p c u, s)) (mem_univ _)) (axisScale p c).hasFDerivAt
  have h₂ : HasFDerivAt (fun x ↦ F (axisPart p x, s))
      ((fibreDeriv F (axisPart p u, s)).comp (axisPart p)) u :=
    HasFDerivAt.comp (g := fun e ↦ F (e, s)) u
      (hF.hasFDerivAt (q := (axisPart p u, s)) (mem_univ _)) (axisPart p).hasFDerivAt
  change fderiv ℝ (fun x ↦ axisZoom p F (x, s, c)) u v = _
  rw [e]
  refine (DFunLike.congr_fun ((h₁.sub h₂).const_mul (c ^ 2)⁻¹).fderiv v).trans ?_
  simp [axisPart_apply]

omit hA in
/-- Across the axis the derivative of the quotient is that of the rescaled function there. -/
theorem fibreDeriv_axisZoom_cross (u : Coord N) (s : P) (c : ℝ) {v : Coord N} (hv : v p = 0) :
    fibreDeriv (axisZoom p F) (u, s, c) v =
      fibreDeriv (zoom (axisSlice p F)) (u, (u p, s), c) v := by
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := Sites.hasDerivAt_add_smul _ _ _
  have h₁ := (((isSmoothAlongFibres_axisZoom p hF).hasFDerivAt (q := (u, s, c))
    (mem_univ _))).comp_hasDerivAt_of_eq 0 hline (by simp)
  have h₂ := (((isSmoothAlongFibres_zoom (isSmoothAlongFibres_axisSlice p hF)).hasFDerivAt
    (q := (u, (u p, s), c)) (mem_univ _))).comp_hasDerivAt_of_eq 0 hline (by simp)
  refine h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun t ↦ ?_))
  simp [axisZoom, hv]

/-- The rescaled function across the axis is critical on it. -/
theorem fibreDeriv_zoom_axisSlice_single (X : ℝ) (s : P) (c : ℝ) :
    fibreDeriv (zoom (axisSlice p F)) (Pi.single p X, (X, s), c) = 0 := by
  have hS := isSmoothAlongFibres_axisSlice p hF
  ext v
  rcases eq_or_ne c 0 with rfl | hc
  · rw [fibreDeriv_zoom_zero hS, fibreDeriv_fibreDeriv_axisSlice p hF]
    simp
  · rw [fibreDeriv_zoom_of_ne hS (fibreDeriv_axisSlice_zero p hF hA X s) _ hc,
      fibreDeriv_axisSlice p hF, map_smul, axisCross_single, smul_zero, add_zero]
    have e : fibreDeriv F (Pi.single p X, s) (axisCross p v) = 0 :=
      (hA s).axis X _ (axisCross_self p v)
    simp [e]

/-- **On the axis the quotient is critical.** -/
theorem fibreDeriv_axisZoom_single (X : ℝ) (s : P) (c : ℝ) :
    fibreDeriv (axisZoom p F) (Pi.single p X, s, c) = 0 := by
  ext v
  conv_lhs => rw [← single_add_axisCross p v, map_add,
    fibreDeriv_axisZoom_cross p hF _ _ _ (axisCross_self p v)]
  have hline : HasDerivAt (fun t : ℝ ↦ (Pi.single p X : Coord N) + t • Pi.single p (v p))
      (Pi.single p (v p)) 0 := Sites.hasDerivAt_add_smul _ _ _
  have hd : HasFDerivAt (fun x ↦ axisZoom p F (x, s, c))
      (fibreDeriv (axisZoom p F) (Pi.single p X, s, c)) (Pi.single p X) :=
    (isSmoothAlongFibres_axisZoom p hF).hasFDerivAt (q := (Pi.single p X, s, c)) (mem_univ _)
  have h := hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hzero : ((fun x ↦ axisZoom p F (x, s, c)) ∘
      fun t : ℝ ↦ (Pi.single p X : Coord N) + t • Pi.single p (v p)) = fun _ ↦ 0 :=
    funext fun t ↦ by
    rw [Function.comp_apply, ← Pi.single_smul, ← Pi.single_add, axisZoom_single p hF]
  rw [hzero] at h
  have h₀ : fibreDeriv (axisZoom p F) (Pi.single p X, s, c) (Pi.single p (v p)) = 0 :=
    h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simp [h₀, fibreDeriv_zoom_axisSlice_single p hF hA]

/-- The second derivative of the rescaled function across the axis. -/
theorem fderiv_fderiv_zoom_axisSlice (X : ℝ) (s : P) (c : ℝ) (y v : Coord N) :
    fderiv ℝ (fderiv ℝ fun e ↦ zoom (axisSlice p F) (e, (X, s), c)) y v v =
      fibreDeriv (fibreDeriv F) (Pi.single p X + axisCross p (c • y), s) (axisCross p v)
        (axisCross p v) := by
  change fibreDeriv (fibreDeriv (zoom (axisSlice p F))) (y, (X, s), c) v v = _
  rw [fibreDeriv_fibreDeriv_zoom_of_mem isOpen_univ (fun _ _ _ _ ↦ trivial)
    (isSmoothAlongFibres_axisSlice p hF) (fibreDeriv_axisSlice_zero p hF hA X s) (mem_univ _),
    fibreDeriv_fibreDeriv_axisSlice p hF]

omit hA in
/-- The rescaled function across the axis is twice differentiable. -/
theorem contDiff_zoom_axisSlice (X : ℝ) (s : P) (c : ℝ) :
    ContDiff ℝ 2 fun e ↦ zoom (axisSlice p F) (e, (X, s), c) :=
  (contDiff_iff_contDiffAt.2 fun e ↦
    (isSmoothAlongFibres_zoom (isSmoothAlongFibres_axisSlice p hF)).1 (e, (X, s), c)
      trivial).of_le (by norm_cast)

/-- **The only critical points across the axis are on it.** -/
theorem eq_single_of_axisZoom_critical {u : Coord N} {s : P} {c : ℝ}
    (hu : ∀ v : Coord N, v p = 0 → fibreDeriv (axisZoom p F) (u, s, c) v = 0) :
    u = Pi.single p (u p) := by
  set a : Coord N := fun i ↦ if i < p then u i else 0
  set b : Coord N := fun i ↦ if p < i then u i else 0
  have hab : a + b = axisCross p u := by
    ext i
    rcases lt_trichotomy i p with h | rfl | h
    · simp [a, b, axisCross_apply, h, h.not_gt, h.ne]
    · simp [a, b]
    · simp [a, b, axisCross_apply, h, h.not_gt, h.ne']
  have ha : a p = 0 := by simp [a]
  have hb : b p = 0 := by simp [b]
  have hu' : Pi.single p (u p) + (a + b) = u := by rw [hab, single_add_axisCross]
  set f := fun e ↦ zoom (axisSlice p F) (e, (u p, s), c) with hf
  have hz : ∀ v, fderiv ℝ f (Pi.single p (u p)) v = 0 := fun v ↦
    DFunLike.congr_fun (fibreDeriv_zoom_axisSlice_single p hF hA (u p) s c) v
  obtain ⟨h₁, h₂⟩ := eq_zero_of_saddle (contDiff_zoom_axisSlice p hF (u p) s c)
    (c := Pi.single p (u p)) (u := a) (w := b)
    (fun h₀ y ↦ by
      rw [fderiv_fderiv_zoom_axisSlice p hF hA, axisCross_eq_self p ha]
      exact (hA s).neg _ a h₀ fun i hi ↦ by simp [a, hi.not_gt])
    (fun h₀ y ↦ by
      rw [fderiv_fderiv_zoom_axisSlice p hF hA, axisCross_eq_self p hb]
      exact (hA s).pos _ b h₀ fun i hi ↦ by simp [b, hi.not_gt])
    (hz a) (hz b)
    (by rw [hu']; exact (fibreDeriv_axisZoom_cross p hF u s c ha).symm.trans (hu a ha))
    (by rw [hu']; exact (fibreDeriv_axisZoom_cross p hF u s c hb).symm.trans (hu b hb))
  rw [h₁, h₂, add_zero, add_zero] at hu'
  exact hu'.symm

/-- **Negative off the axis before it.** -/
theorem axisZoom_neg {u : Coord N} {s : P} {c : ℝ} (hu : ∀ i, p < i → u i = 0)
    (hne : axisCross p u ≠ 0) : axisZoom p F (u, s, c) < 0 := by
  have hneg : ∀ i, p ≤ i → axisCross p u i = 0 := fun i hi ↦ by
    rcases hi.eq_or_lt with rfl | hi
    · simp
    · simp [axisCross_apply, hu i hi]
  have h := lt_add_of_fderiv2_neg convex_univ isOpen_univ
    (contDiff_zoom_axisSlice p hF (u p) s c).contDiffOn (x := Pi.single p (u p)) (y := u)
    trivial trivial fun t _ ↦ by
      rw [fderiv_fderiv_zoom_axisSlice p hF hA, map_sub, axisCross_single, sub_zero]
      exact (hA s).neg _ _ hne hneg
  have h₀ : axisZoom p F (Pi.single p (u p), s, c) = 0 := axisZoom_single p hF _ _ _
  rw [show fderiv ℝ (fun e ↦ zoom (axisSlice p F) (e, (u p, s), c)) (Pi.single p (u p)) = 0 from
    fibreDeriv_zoom_axisSlice_single p hF hA (u p) s c] at h
  simp [axisZoom] at h h₀ ⊢
  linarith

/-- **Positive off the axis after it.** -/
theorem axisZoom_pos {u : Coord N} {s : P} {c : ℝ} (hu : ∀ i, i < p → u i = 0)
    (hne : axisCross p u ≠ 0) : 0 < axisZoom p F (u, s, c) := by
  have hpos : ∀ i, i ≤ p → axisCross p u i = 0 := fun i hi ↦ by
    rcases hi.eq_or_lt with rfl | hi
    · simp
    · simp [axisCross_apply, hu i hi]
  set f := fun e ↦ zoom (axisSlice p F) (e, (u p, s), c) with hf
  have hf2 : ContDiff ℝ 2 f := contDiff_zoom_axisSlice p hF (u p) s c
  have h := lt_add_of_fderiv2_neg convex_univ isOpen_univ hf2.neg.contDiffOn
    (x := Pi.single p (u p)) (y := u) trivial trivial fun t _ ↦ by
      have e₁ : fderiv ℝ (fun x ↦ -f x) = fun x ↦ -fderiv ℝ f x :=
        funext fun x ↦ fderiv_fun_neg
      change fderiv ℝ (fderiv ℝ fun x ↦ -f x) _ _ _ < 0
      rw [e₁, fderiv_fun_neg]
      rw [neg_apply, neg_apply, neg_neg_iff_pos, hf, fderiv_fderiv_zoom_axisSlice p hF hA, map_sub,
        axisCross_single, sub_zero]
      exact (hA s).pos _ _ hne hpos
  have hz : fderiv ℝ (fun x ↦ -f x) (Pi.single p (u p)) (u - Pi.single p (u p)) = 0 := by
    rw [fderiv_fun_neg, show fderiv ℝ f (Pi.single p (u p)) = 0 from
      fibreDeriv_zoom_axisSlice_single p hF hA (u p) s c]
    simp
  change -f u < -f (Pi.single p (u p)) + _ at h
  rw [hz] at h
  have h₀ : f (Pi.single p (u p)) = 0 := by
    have := axisZoom_single p hF (u p) s c
    simpa [axisZoom] using this
  simp only [axisZoom]
  linarith

/-- Before the axis the quotient is not positive. -/
theorem axisZoom_nonpos {u : Coord N} {s : P} {c : ℝ} (hu : ∀ i, p < i → u i = 0) :
    axisZoom p F (u, s, c) ≤ 0 := by
  rcases eq_or_ne (axisCross p u) 0 with h | h
  · rw [← single_add_axisCross p u, h, add_zero, axisZoom_single p hF]
  · exact (axisZoom_neg p hF hA hu h).le

/-- **Concave before the axis**: below the tangent. -/
theorem axisZoom_le_tangent {x y : Coord N} (s : P) (l : ℝ)
    (h : ∀ i, p ≤ i → (y - x) i = 0) :
    axisZoom p F (y, s, l) ≤
      axisZoom p F (x, s, l) + fibreDeriv (axisZoom p F) (x, s, l) (y - x) := by
  have hxy : (y - x) p = 0 := h p le_rfl
  have hyp : y p = x p := by simpa [sub_eq_zero] using hxy
  have h₁ := le_add_of_fderiv2_le convex_univ isOpen_univ
    (contDiff_zoom_axisSlice p hF (x p) s l).contDiffOn (x := x) (y := y) trivial trivial (C := 0)
    fun t _ ↦ by
      rw [fderiv_fderiv_zoom_axisSlice p hF hA, axisCross_eq_self p hxy]
      rcases eq_or_ne (y - x) 0 with h₀ | h₀
      · simp [h₀]
      · exact ((hA s).neg _ _ h₀ h).le
  rw [fibreDeriv_axisZoom_cross p hF x s l hxy]
  simp only [zero_div, add_zero] at h₁
  simp only [axisZoom, hyp]
  exact h₁

/-- **Convex after the axis**: above the tangent. -/
theorem tangent_le_axisZoom {x y : Coord N} (s : P) (l : ℝ)
    (h : ∀ i, i ≤ p → (y - x) i = 0) :
    axisZoom p F (x, s, l) + fibreDeriv (axisZoom p F) (x, s, l) (y - x) ≤
      axisZoom p F (y, s, l) := by
  have hxy : (y - x) p = 0 := h p le_rfl
  have hyp : y p = x p := by simpa [sub_eq_zero] using hxy
  set f := fun e ↦ zoom (axisSlice p F) (e, (x p, s), l) with hf
  have e₁ : fderiv ℝ (fun e ↦ -f e) = fun e ↦ -fderiv ℝ f e := funext fun e ↦ fderiv_fun_neg
  have h₁ := le_add_of_fderiv2_le convex_univ isOpen_univ
    (contDiff_zoom_axisSlice p hF (x p) s l).neg.contDiffOn (x := x) (y := y) trivial trivial
    (C := 0) fun t _ ↦ by
      change fderiv ℝ (fderiv ℝ fun e ↦ -f e) _ _ _ ≤ 0
      rw [e₁, fderiv_fun_neg]
      simp only [neg_apply, neg_nonpos, hf, fderiv_fderiv_zoom_axisSlice p hF hA,
        axisCross_eq_self p hxy]
      rcases eq_or_ne (y - x) 0 with h₀ | h₀
      · simp [h₀]
      · exact ((hA s).pos _ _ h₀ h).le
  change -f y ≤ -f x + fderiv ℝ (fun e ↦ -f e) x (y - x) + 0 / 2 at h₁
  rw [e₁, neg_apply] at h₁
  rw [fibreDeriv_axisZoom_cross p hF x s l hxy]
  simp only [zero_div, add_zero] at h₁
  simp only [axisZoom, hyp]
  change f x + fderiv ℝ f x (y - x) ≤ f y
  linarith

end Fold

end CobordismGeneral.Generation
