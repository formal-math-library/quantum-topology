import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Integral
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fold coordinates

Let `G` be a family of functions of `(X, y)` smooth along the fibres on an open set whose lines of
constant `X` are intervals, with `σ G_yy > 0` for a sign `σ` and a zero of `G_y` on each line.
The zero `η` is smooth along the fibres, and so are the value `m = G (X, η)` and a coordinate
`Y = (y - η) √K`, increasing along the lines, with `G = m + σ Y²`.  The derivatives of `m` are
those of `G` along the curve of folds: the first is `G_X`, the second the determinant of the
Hessian over `G_yy`, the third the cubic of `G` on the kernel where the determinant is zero.

## Main definitions

* `CobordismLow.DimensionTwo.dirDeriv`: a derivative along the fibres in a direction.
* `CobordismLow.DimensionTwo.IsFoldFamily`: the hypotheses above.
* `CobordismLow.DimensionTwo.IsFoldFamily.foldPoint`, `foldValue`, `foldCoord`.

## Main results

* `CobordismLow.DimensionTwo.IsFoldFamily.eq_foldValue_add`: the normal form.
* `CobordismLow.DimensionTwo.IsFoldFamily.exists_foldChart`: the coordinates `(X, Y)`.
* `CobordismLow.DimensionTwo.exists_isFoldFamily`: fold families near a curved critical point.
* `CobordismLow.DimensionTwo.IsFoldFamily.isSmoothAlongFibres_foldCoord`, `dirDeriv_foldCoord`.
* `CobordismLow.DimensionTwo.IsFoldFamily.hasDerivAt_foldValue`, `hasDerivAt_foldSlope`,
  `hasDerivAt_deriv_foldValue`, `hasDerivAt_foldCurvature`: the jets of `m`.
-/

open Canon.Bordism Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

variable {P : Type} [TopologicalSpace P]

/-- The derivative along the fibres in a direction. -/
def dirDeriv (f : (ℝ × ℝ) × P → ℝ) (v : ℝ × ℝ) (q : (ℝ × ℝ) × P) : ℝ :=
  fibreDeriv f q v

/-- Derivatives along the fibres in a direction are smooth along the fibres. -/
theorem isSmoothAlongFibres_dirDeriv {f : (ℝ × ℝ) × P → ℝ} {U : Set ((ℝ × ℝ) × P)} (hU : IsOpen U)
    (hf : IsSmoothAlongFibres f U) (v : ℝ × ℝ) : IsSmoothAlongFibres (dirDeriv f v) U :=
  (hf.fibreDeriv hU).comp_left (ContinuousLinearMap.apply ℝ ℝ v)

omit [TopologicalSpace P] in
/-- The derivative along the fibres in a direction is linear in the direction. -/
theorem fibreDeriv_eq_dirDeriv (f : (ℝ × ℝ) × P → ℝ) (q : (ℝ × ℝ) × P) (a b : ℝ) :
    fibreDeriv f q (a, b) = a * dirDeriv f (1, 0) q + b * dirDeriv f (0, 1) q := by
  rw [show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by simp, map_add, map_smul, map_smul]
  rfl

/-- Mixed derivatives along the fibres commute. -/
theorem dirDeriv_comm {f : (ℝ × ℝ) × P → ℝ} {U : Set ((ℝ × ℝ) × P)} (hU : IsOpen U)
    (hf : IsSmoothAlongFibres f U) {q : (ℝ × ℝ) × P} (hq : q ∈ U) (v w : ℝ × ℝ) :
    dirDeriv (dirDeriv f v) w q = dirDeriv (dirDeriv f w) v q := by
  have e : ∀ v w, dirDeriv (dirDeriv f v) w q = fibreDeriv (fibreDeriv f) q w v := fun v w ↦ by
    have h := ((hf.fibreDeriv hU).hasFDerivAt hq).clm_apply (hasFDerivAt_const v q.1)
    show fderiv ℝ (fun z ↦ fibreDeriv f (z, q.2) v) q.1 w = _
    rw [h.fderiv]
    simp
  rw [e, e]
  exact ((ContDiffAt.isSymmSndFDerivAt (hf.1 q hq) (by simp; decide)).eq v w).symm

/-- With the position, a function whose derivative along a line is not zero has invertible
derivative along the fibre. -/
theorem exists_equiv_prod_fst {f : (ℝ × ℝ) × P → ℝ} {U : Set ((ℝ × ℝ) × P)}
    (hf : IsSmoothAlongFibres f U) {q : (ℝ × ℝ) × P} (hq : q ∈ U)
    (h : dirDeriv f (0, 1) q ≠ 0) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
      (A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) = fibreDeriv (fun q ↦ (q.1.1, f q)) q := by
  have hd : HasFDerivAt (fun e : ℝ × ℝ ↦ (e.1, f (e, q.2)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fibreDeriv f q)) q.1 :=
    hasFDerivAt_fst.prodMk (hf.hasFDerivAt hq)
  have hinj : Function.Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fibreDeriv f q)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨a, b⟩ := v
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 hv
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.fst_zero] at ha
    simp only [ContinuousLinearMap.prod_apply, fibreDeriv_eq_dirDeriv, ha, zero_mul, zero_add,
      Prod.snd_zero, mul_eq_zero, h, or_false] at hb
    simp [ha, hb]
  refine ⟨(LinearMap.linearEquivOfInjective
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fibreDeriv f q)).toLinearMap hinj
    rfl).toContinuousLinearEquiv, ?_⟩
  show _ = fderiv ℝ (fun e ↦ (e.1, f (e, q.2))) q.1
  rw [hd.fderiv]
  rfl

/-- A family of functions on intervals in the lines, with second derivative of one sign along
them and a critical point on each. -/
structure IsFoldFamily (G : (ℝ × ℝ) × P → ℝ) (U : Set ((ℝ × ℝ) × P)) (σ : ℝ) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- Its vertical lines are intervals. -/
  ordConnected : ∀ X p, OrdConnected {y : ℝ | ((X, y), p) ∈ U}
  /-- The function is smooth along the fibres. -/
  smooth : IsSmoothAlongFibres G U
  /-- The sign is one or minus one. -/
  sign : σ = 1 ∨ σ = -1
  /-- The second vertical derivative has that sign. -/
  curved : ∀ q ∈ U, 0 < σ * dirDeriv (dirDeriv G (0, 1)) (0, 1) q
  /-- Each vertical line has a zero of the vertical derivative. -/
  exists_zero : ∀ q ∈ U, ∃ y, ((q.1.1, y), q.2) ∈ U ∧ dirDeriv G (0, 1) ((q.1.1, y), q.2) = 0

namespace IsFoldFamily

variable {G : (ℝ × ℝ) × P → ℝ} {U : Set ((ℝ × ℝ) × P)} {σ : ℝ} (h : IsFoldFamily G U σ)

/-- The parameters of the lines: the position `X` and the parameter. -/
def lines (U : Set ((ℝ × ℝ) × P)) : Set (ℝ × P) :=
  (fun q : (ℝ × ℝ) × P ↦ (q.1.1, q.2)) '' U

open scoped Classical in
/-- The point of the fold on a line. -/
def foldPoint (G : (ℝ × ℝ) × P → ℝ) (U : Set ((ℝ × ℝ) × P)) (z : ℝ × P) : ℝ :=
  if e : ∃ y, ((z.1, y), z.2) ∈ U ∧ dirDeriv G (0, 1) ((z.1, y), z.2) = 0 then e.choose else 0

/-- The value at the fold. -/
def foldValue (G : (ℝ × ℝ) × P → ℝ) (U : Set ((ℝ × ℝ) × P)) (z : ℝ × P) : ℝ :=
  G ((z.1, foldPoint G U z), z.2)

/-- The mean of the second derivative from the fold to the point, with weights `1 - u`. -/
def foldWeight (G : (ℝ × ℝ) × P → ℝ) (U : Set ((ℝ × ℝ) × P)) (σ : ℝ) (q : (ℝ × ℝ) × P) : ℝ :=
  ∫ u in (0 : ℝ)..1, (1 - u) * (σ * dirDeriv (dirDeriv G (0, 1)) (0, 1)
    ((q.1.1, (1 - u) * foldPoint G U (q.1.1, q.2) + u * q.1.2), q.2))

/-- The fold coordinate. -/
def foldCoord (G : (ℝ × ℝ) × P → ℝ) (U : Set ((ℝ × ℝ) × P)) (σ : ℝ) (q : (ℝ × ℝ) × P) : ℝ :=
  (q.1.2 - foldPoint G U (q.1.1, q.2)) * Real.sqrt (foldWeight G U σ q)

/-- The slope of the value at the fold. -/
def foldSlope (G : (ℝ × ℝ) × P → ℝ) (U : Set ((ℝ × ℝ) × P)) (z : ℝ × P) : ℝ :=
  dirDeriv G (1, 0) ((z.1, foldPoint G U z), z.2)

/-- The vector of the curve of folds. -/
def foldVector (G : (ℝ × ℝ) × P → ℝ) (q : (ℝ × ℝ) × P) : ℝ × ℝ :=
  (1, -(dirDeriv (dirDeriv G (0, 1)) (1, 0) q / dirDeriv (dirDeriv G (0, 1)) (0, 1) q))

/-- The second derivative of the value at the fold, as a function of the point: the determinant
of the Hessian over the second derivative along the lines. -/
def foldCurvature (G : (ℝ × ℝ) × P → ℝ) (q : (ℝ × ℝ) × P) : ℝ :=
  (dirDeriv (dirDeriv G (1, 0)) (1, 0) q * dirDeriv (dirDeriv G (0, 1)) (0, 1) q -
      dirDeriv (dirDeriv G (0, 1)) (1, 0) q ^ 2) /
    dirDeriv (dirDeriv G (0, 1)) (0, 1) q

include h

/-- The sign squares to one. -/
theorem sign_mul_self : σ * σ = 1 := by
  rcases h.sign with e | e <;> norm_num [e]

/-- The second derivative along the lines does not vanish. -/
theorem dirDeriv_ne_zero {q : (ℝ × ℝ) × P} (hq : q ∈ U) :
    dirDeriv (dirDeriv G (0, 1)) (0, 1) q ≠ 0 := fun e ↦ by
  simpa [e] using h.curved q hq

omit h in
/-- The derivative of a function smooth along fibres along a line of constant `X`. -/
theorem hasDerivAt_line_snd {f : (ℝ × ℝ) × P → ℝ} (hf : IsSmoothAlongFibres f U) {X y : ℝ} {p : P}
    (hy : ((X, y), p) ∈ U) :
    HasDerivAt (fun y ↦ f ((X, y), p)) (dirDeriv f (0, 1) ((X, y), p)) y :=
  HasFDerivAt.comp_hasDerivAt (l := fun e ↦ f (e, p)) y (hf.hasFDerivAt hy)
    ((hasDerivAt_const y X).prodMk (hasDerivAt_id y))

/-- The derivative along the lines, signed, increases along each. -/
theorem strictMonoOn_dirDeriv (X : ℝ) (p : P) :
    StrictMonoOn (fun y ↦ σ * dirDeriv G (0, 1) ((X, y), p)) {y | ((X, y), p) ∈ U} := by
  have hD : ∀ y ∈ {y : ℝ | ((X, y), p) ∈ U}, HasDerivAt
      (fun y ↦ σ * dirDeriv G (0, 1) ((X, y), p))
      (σ * dirDeriv (dirDeriv G (0, 1)) (0, 1) ((X, y), p)) y := fun y hy ↦
    (hasDerivAt_line_snd (isSmoothAlongFibres_dirDeriv h.isOpen h.smooth _) hy).const_mul σ
  have hc : Convex ℝ {y : ℝ | ((X, y), p) ∈ U} := (h.ordConnected X p).convex
  refine strictMonoOn_of_deriv_pos hc (fun y hy ↦ (hD y hy).continuousAt.continuousWithinAt) ?_
  intro y hy
  rw [(hD y (interior_subset (s := {y : ℝ | ((X, y), p) ∈ U}) hy)).deriv]
  exact h.curved _ (interior_subset (s := {y : ℝ | ((X, y), p) ∈ U}) hy)

/-- The fold is in the domain and critical along its line. -/
theorem foldPoint_spec {z : ℝ × P} (hz : z ∈ lines U) :
    ((z.1, foldPoint G U z), z.2) ∈ U ∧
      dirDeriv G (0, 1) ((z.1, foldPoint G U z), z.2) = 0 := by
  obtain ⟨q, hq, rfl⟩ := hz
  have e := h.exists_zero q hq
  rw [foldPoint, dif_pos e]
  exact e.choose_spec

/-- The fold is the only critical point along its line. -/
theorem eq_foldPoint {X y : ℝ} {p : P} (hy : ((X, y), p) ∈ U)
    (h₀ : dirDeriv G (0, 1) ((X, y), p) = 0) : y = foldPoint G U (X, p) := by
  obtain ⟨hu, hu₀⟩ := h.foldPoint_spec (z := (X, p)) ⟨_, hy, rfl⟩
  exact (h.strictMonoOn_dirDeriv X p).injOn hy hu (by simp only [h₀, hu₀])

/-- The position and the derivative along the lines are coordinates. -/
theorem exists_chart [Nonempty ((ℝ × ℝ) × P)] :
    ∃ Φ : OpenPartialHomeomorph ((ℝ × ℝ) × P) ((ℝ × ℝ) × P), Φ.source = U ∧
      (∀ q, Φ q = ((q.1.1, dirDeriv G (0, 1) q), q.2)) ∧
      IsSmoothAlongFibres (fun y ↦ (Φ.symm y).1) Φ.target := by
  have hfst : IsSmoothAlongFibres (fun q : (ℝ × ℝ) × P ↦ q.1.1) U :=
    IsSmoothAlongFibres.of_contDiff (g := fun e : ℝ × ℝ ↦ e.1) contDiff_fst
  have hy := isSmoothAlongFibres_dirDeriv h.isOpen h.smooth (0, 1)
  refine (hfst.prodMk hy).exists_openPartialHomeomorph_of_injOn h.isOpen
    (fun q hq ↦ exists_equiv_prod_fst hy hq (h.dirDeriv_ne_zero hq)) ?_
  rintro ⟨⟨X, y⟩, p⟩ hq ⟨⟨X', y'⟩, p'⟩ hq' e
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨rfl, e⟩, rfl⟩ := e
  rw [(h.strictMonoOn_dirDeriv X p).injOn hq hq' (congrArg (σ * ·) e)]

/-- The lines form an open set, and the fold is smooth along the fibres there. -/
theorem isSmoothAlongFibres_foldPoint :
    IsOpen (lines U) ∧ IsSmoothAlongFibres (foldPoint G U) (lines U) := by
  rcases isEmpty_or_nonempty ((ℝ × ℝ) × P) with hne | hne
  · have : U = ∅ := eq_empty_of_isEmpty U
    simp only [lines, this, image_empty, isOpen_empty, true_and]
    exact ⟨fun q hq ↦ hq.elim, fun i ↦ continuousOn_empty _⟩
  obtain ⟨Φ, hs, hΦ, hinv⟩ := h.exists_chart
  have hset : lines U = (fun z : ℝ × P ↦ ((z.1, (0 : ℝ)), z.2)) ⁻¹' Φ.target := by
    ext z
    constructor
    · intro hz
      have h' := Φ.map_source (x := ((z.1, foldPoint G U z), z.2))
        (hs ▸ (h.foldPoint_spec hz).1)
      rwa [hΦ, (h.foldPoint_spec hz).2] at h'
    · intro hz
      obtain ⟨q, hq⟩ : ∃ q, q = Φ.symm ((z.1, (0 : ℝ)), z.2) := ⟨_, rfl⟩
      have hqs : q ∈ U := hs ▸ hq ▸ Φ.map_target hz
      have e := (hΦ q).symm.trans (hq ▸ Φ.right_inv hz)
      simp only [Prod.mk.injEq] at e
      exact ⟨q, hqs, Prod.ext e.1.1 e.2⟩
  have hO : IsOpen (lines U) := hset ▸ Φ.open_target.preimage (by fun_prop)
  refine ⟨hO, ?_⟩
  have hline : IsSmoothAlongFibres (fun z : ℝ × P ↦ ((z.1, 0) : ℝ × ℝ)) (lines U) :=
    IsSmoothAlongFibres.of_contDiff (g := fun X : ℝ ↦ ((X, 0) : ℝ × ℝ))
      (contDiff_id.prodMk contDiff_const)
  refine (IsSmoothAlongFibres.comp_left (hinv.comp hline hO Φ.open_target fun z hz ↦ ?_)
    (ContinuousLinearMap.snd ℝ ℝ ℝ)).congr hO fun z hz ↦ ?_
  · rw [hset] at hz
    exact hz
  · have hz' := h.foldPoint_spec hz
    have e := Φ.left_inv (x := ((z.1, foldPoint G U z), z.2)) (hs ▸ hz'.1)
    rw [hΦ, hz'.2] at e
    show foldPoint G U z = (Φ.symm ((z.1, 0), z.2)).1.2
    rw [e]

/-- The fold depends on the position with the slope of the curve of folds. -/
theorem hasDerivAt_foldPoint {X : ℝ} {p : P} (hz : (X, p) ∈ lines U) :
    HasDerivAt (fun X ↦ foldPoint G U (X, p))
      (foldVector G ((X, foldPoint G U (X, p)), p)).2 X := by
  obtain ⟨hO, hη⟩ := h.isSmoothAlongFibres_foldPoint
  have hd : HasDerivAt (fun X ↦ foldPoint G U (X, p))
      (fibreDeriv (foldPoint G U) (X, p) 1) X := (hη.hasFDerivAt hz).hasDerivAt
  have hu := (h.foldPoint_spec hz).1
  have h₁ : HasDerivAt (fun X ↦ dirDeriv G (0, 1) ((X, foldPoint G U (X, p)), p))
      (fibreDeriv (dirDeriv G (0, 1)) ((X, foldPoint G U (X, p)), p)
        (1, fibreDeriv (foldPoint G U) (X, p) 1)) X :=
    HasFDerivAt.comp_hasDerivAt (l := fun e ↦ dirDeriv G (0, 1) (e, p)) X
      ((isSmoothAlongFibres_dirDeriv h.isOpen h.smooth (0, 1)).hasFDerivAt hu)
      ((hasDerivAt_id X).prodMk hd)
  have h₂ : HasDerivAt (fun X ↦ dirDeriv G (0, 1) ((X, foldPoint G U (X, p)), p)) 0 X :=
    (hasDerivAt_const X (0 : ℝ)).congr_of_eventuallyEq (((hO.preimage
      (Continuous.prodMk_left p)).eventually_mem hz).mono fun X' hX' ↦
        (h.foldPoint_spec hX').2)
  have e := h₁.unique h₂
  rw [fibreDeriv_eq_dirDeriv, one_mul] at e
  refine hd.congr_deriv ?_
  have hne := h.dirDeriv_ne_zero hu
  rw [foldVector]
  field_simp
  linarith

/-- A function read along the curve of folds. -/
theorem hasDerivAt_along {f : (ℝ × ℝ) × P → ℝ} (hf : IsSmoothAlongFibres f U) {X : ℝ} {p : P}
    (hz : (X, p) ∈ lines U) :
    HasDerivAt (fun X ↦ f ((X, foldPoint G U (X, p)), p))
      (dirDeriv f (foldVector G ((X, foldPoint G U (X, p)), p))
        ((X, foldPoint G U (X, p)), p)) X :=
  HasFDerivAt.comp_hasDerivAt (l := fun e ↦ f (e, p)) X (hf.hasFDerivAt (h.foldPoint_spec hz).1)
    ((hasDerivAt_id X).prodMk (h.hasDerivAt_foldPoint hz))

/-- The value at the fold is smooth along the fibres. -/
theorem isSmoothAlongFibres_foldValue : IsSmoothAlongFibres (foldValue G U) (lines U) := by
  obtain ⟨hO, hη⟩ := h.isSmoothAlongFibres_foldPoint
  have hX : IsSmoothAlongFibres (fun z : ℝ × P ↦ z.1) (lines U) :=
    IsSmoothAlongFibres.of_contDiff (g := fun X : ℝ ↦ X) contDiff_id
  exact h.smooth.comp (hX.prodMk hη) hO h.isOpen fun z hz ↦ (h.foldPoint_spec hz).1

/-- The first derivative of the value at the fold. -/
theorem hasDerivAt_foldValue {X : ℝ} {p : P} (hz : (X, p) ∈ lines U) :
    HasDerivAt (fun X ↦ foldValue G U (X, p)) (foldSlope G U (X, p)) X := by
  refine (h.hasDerivAt_along h.smooth hz).congr_deriv ?_
  show fibreDeriv G _ (1, (foldVector G _).2) = _
  rw [fibreDeriv_eq_dirDeriv, (h.foldPoint_spec hz).2, mul_zero, add_zero, one_mul]
  rfl

/-- The second derivative of the value at the fold is the determinant of the Hessian over the
second derivative along the lines. -/
theorem hasDerivAt_foldSlope {X : ℝ} {p : P} (hz : (X, p) ∈ lines U) :
    HasDerivAt (fun X ↦ foldSlope G U (X, p))
      (foldCurvature G ((X, foldPoint G U (X, p)), p)) X := by
  have hu := (h.foldPoint_spec hz).1
  refine (h.hasDerivAt_along (isSmoothAlongFibres_dirDeriv h.isOpen h.smooth (1, 0))
    hz).congr_deriv ?_
  show fibreDeriv (dirDeriv G (1, 0)) _ (1, (foldVector G _).2) = _
  rw [fibreDeriv_eq_dirDeriv, dirDeriv_comm h.isOpen h.smooth hu (1, 0) (0, 1), foldVector,
    foldCurvature]
  have hne := h.dirDeriv_ne_zero hu
  field_simp
  ring

/-- Where the determinant of the Hessian vanishes, the third derivative of the value at the fold
is the cubic of the family on the kernel of the Hessian. -/
theorem hasDerivAt_foldCurvature {X : ℝ} {p : P} (hz : (X, p) ∈ lines U)
    (h₀ : foldCurvature G ((X, foldPoint G U (X, p)), p) = 0) :
    HasDerivAt (fun X ↦ foldCurvature G ((X, foldPoint G U (X, p)), p))
      (dirDeriv (dirDeriv (dirDeriv G (1, 0)) (1, 0))
          (foldVector G ((X, foldPoint G U (X, p)), p)) ((X, foldPoint G U (X, p)), p) +
        2 * (foldVector G ((X, foldPoint G U (X, p)), p)).2 *
          dirDeriv (dirDeriv (dirDeriv G (0, 1)) (1, 0))
            (foldVector G ((X, foldPoint G U (X, p)), p)) ((X, foldPoint G U (X, p)), p) +
        (foldVector G ((X, foldPoint G U (X, p)), p)).2 ^ 2 *
          dirDeriv (dirDeriv (dirDeriv G (0, 1)) (0, 1))
            (foldVector G ((X, foldPoint G U (X, p)), p)) ((X, foldPoint G U (X, p)), p)) X := by
  have hu := (h.foldPoint_spec hz).1
  have hne := h.dirDeriv_ne_zero hu
  have hs := fun v w ↦ h.hasDerivAt_along
    (isSmoothAlongFibres_dirDeriv h.isOpen (isSmoothAlongFibres_dirDeriv h.isOpen h.smooth v) w)
    hz
  refine (((hs (1, 0) (1, 0)).mul (hs (0, 1) (0, 1))).sub ((hs (0, 1) (1, 0)).pow 2)).div
    (hs (0, 1) (0, 1)) hne |>.congr_deriv ?_
  rw [foldCurvature, div_eq_zero_iff, or_iff_left hne] at h₀
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one]
  dsimp only at hne
  rw [show (foldVector G ((X, foldPoint G U (X, p)), p)).2 =
    -(dirDeriv (dirDeriv G (0, 1)) (1, 0) ((X, foldPoint G U (X, p)), p) /
      dirDeriv (dirDeriv G (0, 1)) (0, 1) ((X, foldPoint G U (X, p)), p)) from rfl]
  generalize dirDeriv (dirDeriv (dirDeriv G (1, 0)) (1, 0))
    (foldVector G ((X, foldPoint G U (X, p)), p)) ((X, foldPoint G U (X, p)), p) = A
  generalize dirDeriv (dirDeriv (dirDeriv G (0, 1)) (1, 0))
    (foldVector G ((X, foldPoint G U (X, p)), p)) ((X, foldPoint G U (X, p)), p) = B
  generalize dirDeriv (dirDeriv (dirDeriv G (0, 1)) (0, 1))
    (foldVector G ((X, foldPoint G U (X, p)), p)) ((X, foldPoint G U (X, p)), p) = C
  generalize dirDeriv (dirDeriv G (1, 0)) (1, 0) ((X, foldPoint G U (X, p)), p) = a at h₀ ⊢
  generalize dirDeriv (dirDeriv G (0, 1)) (1, 0) ((X, foldPoint G U (X, p)), p) = b at h₀ ⊢
  generalize dirDeriv (dirDeriv G (0, 1)) (0, 1) ((X, foldPoint G U (X, p)), p) = c at h₀ hne ⊢
  rw [show a = b ^ 2 / c from (eq_div_iff hne).2 (by linarith)]
  field_simp
  ring

/-- Points between the fold and a point of the domain are in the domain. -/
theorem mem_of_segment {q : (ℝ × ℝ) × P} (hq : q ∈ U) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ((q.1.1, (1 - u) * foldPoint G U (q.1.1, q.2) + u * q.1.2), q.2) ∈ U :=
  (h.ordConnected q.1.1 q.2).convex (h.foldPoint_spec (z := (q.1.1, q.2)) ⟨q, hq, rfl⟩).1 hq
    (sub_nonneg.2 hu.2) hu.1 (by ring)

/-- The weighted mean of the second derivative is positive. -/
theorem foldWeight_pos {q : (ℝ × ℝ) × P} (hq : q ∈ U) : 0 < foldWeight G U σ q := by
  have hc : ContinuousOn (fun u : ℝ ↦ σ * dirDeriv (dirDeriv G (0, 1)) (0, 1)
      ((q.1.1, (1 - u) * foldPoint G U (q.1.1, q.2) + u * q.1.2), q.2)) (Icc 0 1) :=
    continuousOn_const.mul (((isSmoothAlongFibres_dirDeriv h.isOpen
      (isSmoothAlongFibres_dirDeriv h.isOpen h.smooth (0, 1)) (0, 1)).continuousOn).comp
        (by fun_prop) fun u hu ↦ h.mem_of_segment hq hu)
  refine intervalIntegral.integral_pos one_pos ((continuous_const.sub
    continuous_id).continuousOn.mul hc) (fun u hu ↦ ?_) ⟨0, by simp, ?_⟩
  · exact mul_nonneg (sub_nonneg.2 hu.2) (h.curved _ (h.mem_of_segment hq
      (Ioc_subset_Icc_self hu))).le
  · simpa using h.curved _ (h.mem_of_segment hq (u := 0) (by simp))

/-- **The normal form of a fold.** -/
theorem eq_foldValue_add {q : (ℝ × ℝ) × P} (hq : q ∈ U) :
    G q = foldValue G U (q.1.1, q.2) + σ * foldCoord G U σ q ^ 2 := by
  obtain ⟨⟨X, y⟩, p⟩ := q
  set η := foldPoint G U (X, p) with hη
  obtain ⟨-, h₀⟩ := h.foldPoint_spec (z := (X, p)) ⟨_, hq, rfl⟩
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ((X, (1 - u) * η + u * y), p) ∈ U := fun u hu ↦
    h.mem_of_segment hq hu
  have hy := isSmoothAlongFibres_dirDeriv h.isOpen h.smooth (0, 1)
  have hline : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ (1 - u) * η + u * y) (y - η) u := fun u ↦ by
    refine ((((hasDerivAt_id u).const_sub 1).mul_const η).add
      ((hasDerivAt_id u).mul_const y)).congr_deriv ?_
    ring
  have hD : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun u : ℝ ↦ G ((X, (1 - u) * η + u * y), p) +
        (1 - u) * ((y - η) * dirDeriv G (0, 1) ((X, (1 - u) * η + u * y), p)))
      (σ * (y - η) ^ 2 * ((1 - u) * (σ * dirDeriv (dirDeriv G (0, 1)) (0, 1)
        ((X, (1 - u) * η + u * y), p)))) u := fun u hu ↦ by
    refine (((hasDerivAt_line_snd h.smooth (hmem u hu)).comp u (hline u)).add
      (((hasDerivAt_id u).const_sub 1).mul
        (((hasDerivAt_line_snd hy (hmem u hu)).comp u (hline u)).const_mul (y - η)))).congr_deriv
          ?_
    simp only [Function.comp_apply, id]
    linear_combination -(y - η) ^ 2 * (1 - u) *
      dirDeriv (dirDeriv G (0, 1)) (0, 1) ((X, (1 - u) * η + u * y), p) * h.sign_mul_self
  have hcont : ContinuousOn (fun u : ℝ ↦ σ * (y - η) ^ 2 * ((1 - u) *
      (σ * dirDeriv (dirDeriv G (0, 1)) (0, 1) ((X, (1 - u) * η + u * y), p)))) (Icc 0 1) :=
    continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.mul
      (continuousOn_const.mul ((isSmoothAlongFibres_dirDeriv h.isOpen hy (0, 1)).continuousOn.comp
        (by fun_prop) hmem)))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦
      G ((X, (1 - u) * η + u * y), p) +
        (1 - u) * ((y - η) * dirDeriv G (0, 1) ((X, (1 - u) * η + u * y), p)))
    (fun u hu ↦ hD u (uIcc_of_le (zero_le_one' ℝ) ▸ hu))
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul] at e
  dsimp only at h₀ ⊢
  simp only [sub_self, zero_mul, one_mul, zero_add, add_zero, sub_zero, show
    dirDeriv G (0, 1) ((X, η), p) = 0 from h₀, mul_zero] at e
  rw [foldCoord, mul_pow, Real.sq_sqrt (h.foldWeight_pos hq).le, foldValue, ← mul_assoc,
    foldWeight]
  dsimp only
  linarith

/-- The weighted mean of the second derivative is smooth along the fibres. -/
theorem isSmoothAlongFibres_foldWeight : IsSmoothAlongFibres (foldWeight G U σ) U := by
  obtain ⟨hO, hη⟩ := h.isSmoothAlongFibres_foldPoint
  set W : Set ((ℝ × ℝ) × (P × ℝ)) := {z | (z.1.1, z.2.1) ∈ lines U}
  have hW : IsOpen W := hO.preimage (by fun_prop)
  have hη' : IsSmoothAlongFibres
      (fun z : (ℝ × ℝ) × (P × ℝ) ↦ foldPoint G U (z.1.1, z.2.1)) W :=
    ((hη.comp_right hO (ContinuousLinearMap.fst ℝ ℝ ℝ)).pullback continuous_fst).mono fun _ hz ↦ hz
  have hu : IsSmoothAlongFibres (fun z : (ℝ × ℝ) × (P × ℝ) ↦ z.2.2) W :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun x : (ℝ × ℝ) × ℝ ↦ x.2) contDiff_snd
      (φ := fun r : P × ℝ ↦ r.2) continuous_snd W
  have hm : IsSmoothAlongFibres (fun z : (ℝ × ℝ) × (P × ℝ) ↦
      ((z.1.1, (1 - z.2.2) * foldPoint G U (z.1.1, z.2.1) + z.2.2 * z.1.2) : ℝ × ℝ)) W :=
    IsSmoothAlongFibres.comp_contDiff
      (g := fun x : ((ℝ × ℝ) × ℝ) × ℝ ↦ ((x.1.1.1, (1 - x.2) * x.1.2 + x.2 * x.1.1.2) : ℝ × ℝ))
      (by fun_prop) (((IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id).prodMk hη').prodMk hu)
      hW
  set V := W ∩ (fun z : (ℝ × ℝ) × (P × ℝ) ↦
    (((z.1.1, (1 - z.2.2) * foldPoint G U (z.1.1, z.2.1) + z.2.2 * z.1.2) : ℝ × ℝ), z.2.1)) ⁻¹' U
  have hV : IsOpen V := (hm.continuousOn.prodMk
    (continuous_fst.comp continuous_snd).continuousOn).isOpen_inter_preimage hW h.isOpen
  have hyy := isSmoothAlongFibres_dirDeriv h.isOpen
    (isSmoothAlongFibres_dirDeriv h.isOpen h.smooth (0, 1)) (0, 1)
  have hg : IsSmoothAlongFibres (fun z : (ℝ × ℝ) × (P × ℝ) ↦ dirDeriv (dirDeriv G (0, 1)) (0, 1)
      ((z.1.1, (1 - z.2.2) * foldPoint G U (z.1.1, z.2.1) + z.2.2 * z.1.2), z.2.1)) V :=
    (hyy.pullback (continuous_fst : Continuous (Prod.fst : P × ℝ → P))).comp
      (hm.mono inter_subset_left) hV (h.isOpen.preimage (by fun_prop)) fun z hz ↦ hz.2
  exact isSmoothAlongFibres_unitIntegral_of_mem hV
    (IsSmoothAlongFibres.comp_contDiff (g := fun x : ℝ × ℝ ↦ (1 - x.1) * (σ * x.2)) (by fun_prop)
      ((hu.mono inter_subset_left).prodMk hg) hV) h.isOpen
    fun q hq u hu ↦ ⟨⟨q, hq, rfl⟩, h.mem_of_segment hq hu⟩

/-- The fold coordinate is smooth along the fibres. -/
theorem isSmoothAlongFibres_foldCoord : IsSmoothAlongFibres (foldCoord G U σ) U := by
  obtain ⟨hO, hη⟩ := h.isSmoothAlongFibres_foldPoint
  have hy : IsSmoothAlongFibres (fun q : (ℝ × ℝ) × P ↦ q.1.2) U :=
    IsSmoothAlongFibres.of_contDiff (g := fun e : ℝ × ℝ ↦ e.2) contDiff_snd
  have hη' : IsSmoothAlongFibres (fun q : (ℝ × ℝ) × P ↦ foldPoint G U (q.1.1, q.2)) U :=
    (hη.comp_right hO (ContinuousLinearMap.fst ℝ ℝ ℝ)).mono fun q hq ↦ ⟨q, hq, rfl⟩
  have hs : IsSmoothAlongFibres (fun q : (ℝ × ℝ) × P ↦ Real.sqrt (foldWeight G U σ q)) U :=
    IsSmoothAlongFibres.comp (h := fun z : ℝ × P ↦ Real.sqrt z.1)
      (IsSmoothAlongFibres.of_contDiffOn_fst (g := Real.sqrt) (U := Ioi 0) isOpen_Ioi
        (fun x hx ↦ (Real.contDiffAt_sqrt (ne_of_gt hx) ).contDiffWithinAt)
        (W := Ioi 0 ×ˢ univ) fun z hz ↦ hz.1)
      h.isSmoothAlongFibres_foldWeight h.isOpen (isOpen_Ioi.prod isOpen_univ)
      fun q hq ↦ ⟨h.foldWeight_pos hq, trivial⟩
  exact IsSmoothAlongFibres.comp_contDiff (g := fun z : (ℝ × ℝ) × ℝ ↦ (z.1.1 - z.1.2) * z.2)
    (by fun_prop) ((hy.prodMk hη').prodMk hs) h.isOpen

/-- The fold coordinate increases along the lines. -/
theorem dirDeriv_foldCoord {q : (ℝ × ℝ) × P} (hq : q ∈ U) :
    0 < dirDeriv (foldCoord G U σ) (0, 1) q := by
  obtain ⟨⟨X, y⟩, p⟩ := q
  have hd := hasDerivAt_line_snd h.isSmoothAlongFibres_foldCoord hq
  have hw := Real.sqrt_pos.2 (h.foldWeight_pos hq)
  rcases eq_or_ne y (foldPoint G U (X, p)) with e | e
  · have hd₀ : HasDerivAt (fun y ↦ foldCoord G U σ ((X, y), p))
        (Real.sqrt (foldWeight G U σ ((X, y), p))) y := by
      have hK := (hasDerivAt_line_snd h.isSmoothAlongFibres_foldWeight hq).sqrt
        (h.foldWeight_pos hq).ne'
      refine (((hasDerivAt_id y).sub_const (foldPoint G U (X, p))).mul hK).congr_deriv ?_
      simp [e]
    rwa [hd.unique hd₀]
  · obtain ⟨hu, h₀⟩ := h.foldPoint_spec (z := (X, p)) ⟨_, hq, rfl⟩
    have hG := hasDerivAt_line_snd h.smooth hq
    have hG' : HasDerivAt (fun y ↦ G ((X, y), p)) (σ * (2 * foldCoord G U σ ((X, y), p) *
        dirDeriv (foldCoord G U σ) (0, 1) ((X, y), p))) y := by
      refine (((hd.pow 2).const_mul σ).const_add (foldValue G U (X, p))).congr_of_eventuallyEq
        ?_ |>.congr_deriv (by simp)
      exact ((h.isOpen.preimage (show Continuous fun y : ℝ ↦ ((X, y), p) by
        fun_prop)).eventually_mem hq).mono fun y' hy' ↦ h.eq_foldValue_add hy'
    have hkey : σ * dirDeriv G (0, 1) ((X, y), p) =
        2 * foldCoord G U σ ((X, y), p) * dirDeriv (foldCoord G U σ) (0, 1) ((X, y), p) := by
      rw [hG.unique hG', ← mul_assoc σ σ, h.sign_mul_self, one_mul]
    rcases lt_or_gt_of_ne e with e | e
    · have h₁ := h.strictMonoOn_dirDeriv X p hq hu e
      simp only [h₀, mul_zero, hkey] at h₁
      have h₂ : foldCoord G U σ ((X, y), p) < 0 := mul_neg_of_neg_of_pos (sub_neg.2 e) hw
      nlinarith
    · have h₁ := h.strictMonoOn_dirDeriv X p hu hq e
      simp only [h₀, mul_zero, hkey] at h₁
      have h₂ : 0 < foldCoord G U σ ((X, y), p) := mul_pos (sub_pos.2 e) hw
      nlinarith

/-- The position and the fold coordinate are coordinates, in which the family is the normal
form. -/
theorem exists_foldChart [Nonempty ((ℝ × ℝ) × P)] :
    ∃ Φ : OpenPartialHomeomorph ((ℝ × ℝ) × P) ((ℝ × ℝ) × P), Φ.source = U ∧
      (∀ q, Φ q = ((q.1.1, foldCoord G U σ q), q.2)) ∧
      IsSmoothAlongFibres (fun y ↦ (Φ.symm y).1) Φ.target ∧
      ∀ y ∈ Φ.target, G (Φ.symm y) = foldValue G U (y.1.1, y.2) + σ * y.1.2 ^ 2 := by
  have hfst : IsSmoothAlongFibres (fun q : (ℝ × ℝ) × P ↦ q.1.1) U :=
    IsSmoothAlongFibres.of_contDiff (g := fun e : ℝ × ℝ ↦ e.1) contDiff_fst
  have hY := h.isSmoothAlongFibres_foldCoord
  obtain ⟨Φ, hs, hΦ, hinv⟩ := (hfst.prodMk hY).exists_openPartialHomeomorph_of_injOn h.isOpen
    (fun q hq ↦ exists_equiv_prod_fst hY hq (h.dirDeriv_foldCoord hq).ne') (by
      rintro ⟨⟨X, y⟩, p⟩ hq ⟨⟨X', y'⟩, p'⟩ hq' e
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨rfl, e⟩, rfl⟩ := e
      rw [(strictMonoOn_of_deriv_pos (h.ordConnected X p).convex (fun z hz ↦
        (hasDerivAt_line_snd hY hz).continuousAt.continuousWithinAt) fun z hz ↦ ?_).injOn hq hq' e]
      have hz' := interior_subset (s := {y : ℝ | ((X, y), p) ∈ U}) hz
      rw [(hasDerivAt_line_snd hY hz').deriv]
      exact h.dirDeriv_foldCoord hz')
  refine ⟨Φ, hs, hΦ, hinv, fun y hy ↦ ?_⟩
  have hmem : Φ.symm y ∈ U := hs ▸ Φ.map_target hy
  have e := (hΦ (Φ.symm y)).symm.trans (Φ.right_inv hy)
  exact (h.eq_foldValue_add hmem).trans
    (congrArg (fun w : (ℝ × ℝ) × P ↦ foldValue G U (w.1.1, w.2) + σ * w.1.2 ^ 2) e)

/-- The second derivative of the value at the fold. -/
theorem hasDerivAt_deriv_foldValue {X : ℝ} {p : P} (hX : (X, p) ∈ lines U) :
    HasDerivAt (deriv fun X ↦ foldValue G U (X, p))
      (foldCurvature G ((X, foldPoint G U (X, p)), p)) X :=
  (h.hasDerivAt_foldSlope hX).congr_of_eventuallyEq (eventually_of_mem
    ((h.isSmoothAlongFibres_foldPoint.1.preimage (Continuous.prodMk_left p)).mem_nhds hX)
    fun _ hX' ↦ (h.hasDerivAt_foldValue hX').deriv)

/-- The fold chart read along a family of maps into its domain is smooth along the fibres. -/
theorem isSmoothAlongFibres_foldChart_comp {S : Set ((ℝ × ℝ) × P)} (hS : IsOpen S)
    {f : (ℝ × ℝ) × P → ℝ × ℝ} (hf : IsSmoothAlongFibres f S)
    (hmap : MapsTo (fun q ↦ (f q, q.2)) S U) :
    IsSmoothAlongFibres (fun q ↦ ((f q).1, foldCoord G U σ (f q, q.2))) S :=
  ((IsSmoothAlongFibres.of_contDiff (g := Prod.fst) contDiff_fst).prodMk
    h.isSmoothAlongFibres_foldCoord).comp hf hS h.isOpen hmap

end IsFoldFamily

/-- The inverses of two coordinate systems over the parameters compose smoothly along the
fibres. -/
theorem isSmoothAlongFibres_symm_comp {Θ Φ : OpenPartialHomeomorph ((ℝ × ℝ) × P) ((ℝ × ℝ) × P)}
    {V S : Set ((ℝ × ℝ) × P)} (hV : IsOpen V) (hΘ : IsSmoothAlongFibres (fun y ↦ (Θ.symm y).1) V)
    (hΦ : IsSmoothAlongFibres (fun y ↦ (Φ.symm y).1) Φ.target) (hΦ₂ : ∀ q, (Φ q).2 = q.2)
    (hS : IsOpen S) (hST : S ⊆ Φ.target) (hmap : MapsTo Φ.symm S V) :
    IsSmoothAlongFibres (fun y ↦ (Θ.symm (Φ.symm y)).1) S := by
  have hsnd : ∀ y ∈ S, (Φ.symm y).2 = y.2 := fun y hy ↦
    (hΦ₂ (Φ.symm y)).symm.trans (congrArg Prod.snd (Φ.right_inv (hST hy)))
  refine (hΘ.comp (f := fun y ↦ (Φ.symm y).1) (hΦ.mono hST) hS hV fun y hy ↦ ?_).congr hS
    fun y hy ↦ ?_
  · show ((Φ.symm y).1, y.2) ∈ V
    rw [← hsnd y hy]
    exact hmap hy
  · show (Θ.symm (Φ.symm y)).1 = (Θ.symm ((Φ.symm y).1, y.2)).1
    rw [← hsnd y hy]

/-- Near a point which is critical along its line and curved there, a family smooth along the
fibres is a fold family. -/
theorem exists_isFoldFamily {G : (ℝ × ℝ) × P → ℝ} {U₀ : Set ((ℝ × ℝ) × P)} (hU₀ : IsOpen U₀)
    (hG : IsSmoothAlongFibres G U₀) {q₀ : (ℝ × ℝ) × P} (hq₀ : q₀ ∈ U₀)
    (h₀ : dirDeriv G (0, 1) q₀ = 0) (h₂ : dirDeriv (dirDeriv G (0, 1)) (0, 1) q₀ ≠ 0) :
    ∃ (U : Set ((ℝ × ℝ) × P)) (σ : ℝ), q₀ ∈ U ∧ U ⊆ U₀ ∧ IsFoldFamily G U σ := by
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      0 < σ * dirDeriv (dirDeriv G (0, 1)) (0, 1) q₀ := by
    rcases lt_or_gt_of_ne h₂ with hs | hs
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  obtain ⟨⟨X₀, y₀⟩, p₀⟩ := q₀
  have hy := isSmoothAlongFibres_dirDeriv hU₀ hG (0, 1)
  have hyy := isSmoothAlongFibres_dirDeriv hU₀ hy (0, 1)
  have hU₁ : IsOpen (U₀ ∩ (fun q ↦ σ * dirDeriv (dirDeriv G (0, 1)) (0, 1) q) ⁻¹' Ioi 0) :=
    (continuousOn_const.mul hyy.continuousOn).isOpen_inter_preimage hU₀ isOpen_Ioi
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ᶠ z : ℝ × P in 𝓝 (X₀, p₀),
      ∀ y ∈ Icc (y₀ - δ) (y₀ + δ), ((z.1, y), z.2) ∈ U₀ ∧
        0 < σ * dirDeriv (dirDeriv G (0, 1)) (0, 1) ((z.1, y), z.2) := by
    have hc : Continuous fun w : (ℝ × P) × ℝ ↦ (((w.1.1, w.2) : ℝ × ℝ), w.1.2) := by fun_prop
    have hev := (hc.continuousAt (x := ((X₀, p₀), y₀))).eventually_mem (hU₁.mem_nhds ⟨hq₀, hpos⟩)
    rw [nhds_prod_eq] at hev
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hev
    obtain ⟨δ, hδ, hδb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hpb
    exact ⟨δ, hδ, hpa.mono fun z hz y hy ↦ hab hz (hδb (by rwa [Real.closedBall_eq_Icc]))⟩
  have hmono : ∀ z : ℝ × P, (∀ y ∈ Icc (y₀ - δ) (y₀ + δ), ((z.1, y), z.2) ∈ U₀ ∧
      0 < σ * dirDeriv (dirDeriv G (0, 1)) (0, 1) ((z.1, y), z.2)) →
      StrictMonoOn (fun y ↦ σ * dirDeriv G (0, 1) ((z.1, y), z.2))
        (Icc (y₀ - δ) (y₀ + δ)) := fun z hz ↦ by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy' ↦
      (continuousAt_const.mul
        (IsFoldFamily.hasDerivAt_line_snd hy (hz y hy').1).continuousAt).continuousWithinAt) ?_
    intro y hy'
    rw [((IsFoldFamily.hasDerivAt_line_snd hy (hz y (interior_subset hy')).1).const_mul σ).deriv]
    exact (hz y (interior_subset hy')).2
  have hsign : ∀ᶠ z : ℝ × P in 𝓝 (X₀, p₀),
      σ * dirDeriv G (0, 1) ((z.1, y₀ - δ), z.2) < 0 ∧
        0 < σ * dirDeriv G (0, 1) ((z.1, y₀ + δ), z.2) := by
    have hc : ∀ y ∈ Icc (y₀ - δ) (y₀ + δ), ContinuousAt
        (fun z : ℝ × P ↦ σ * dirDeriv G (0, 1) ((z.1, y), z.2)) (X₀, p₀) := fun y hy' ↦
      continuousAt_const.mul ((hy.continuousOn.continuousAt
        (hU₀.mem_nhds (hball.self_of_nhds y hy').1)).comp_of_eq (by fun_prop) rfl)
    have hm := hmono (X₀, p₀) hball.self_of_nhds
    have hl : y₀ - δ ∈ Icc (y₀ - δ) (y₀ + δ) := ⟨le_rfl, by linarith⟩
    have hr : y₀ + δ ∈ Icc (y₀ - δ) (y₀ + δ) := ⟨by linarith, le_rfl⟩
    have hmid : y₀ ∈ Icc (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
    refine ((hc _ hl).eventually_lt_const ?_).and ((hc _ hr).eventually_const_lt ?_)
    · simpa [h₀] using hm hl hmid (by linarith)
    · simpa [h₀] using hm hmid hr (by linarith)
  obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 (hball.and hsign)
  refine ⟨{q | (q.1.1, q.2) ∈ O ∧ q.1.2 ∈ Ioo (y₀ - δ) (y₀ + δ)}, σ,
    ⟨hzO, by constructor <;> linarith⟩,
    fun q hq ↦ ((hO _ hq.1).1 q.1.2 (Ioo_subset_Icc_self hq.2)).1, ?_⟩
  have hopen : IsOpen {q : (ℝ × ℝ) × P | (q.1.1, q.2) ∈ O ∧ q.1.2 ∈ Ioo (y₀ - δ) (y₀ + δ)} :=
    (hOo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
  refine ⟨hopen, fun X p ↦ ⟨fun a ha b hb c hc ↦ ⟨ha.1, lt_of_lt_of_le ha.2.1 hc.1,
      lt_of_le_of_lt hc.2 hb.2.2⟩⟩,
    hG.mono fun q hq ↦ ((hO _ hq.1).1 q.1.2 (Ioo_subset_Icc_self hq.2)).1, hσ,
    fun q hq ↦ ((hO _ hq.1).1 q.1.2 (Ioo_subset_Icc_self hq.2)).2, fun q hq ↦ ?_⟩
  obtain ⟨hb, hlo, hhi⟩ := hO _ hq.1
  have hcont : ContinuousOn (fun y ↦ σ * dirDeriv G (0, 1) ((q.1.1, y), q.2))
      (Icc (y₀ - δ) (y₀ + δ)) := fun y hy' ↦
    (continuousAt_const.mul
      (IsFoldFamily.hasDerivAt_line_snd hy (hb y hy').1).continuousAt).continuousWithinAt
  obtain ⟨y, hy', he⟩ := intermediate_value_Ioo (by linarith) hcont ⟨hlo, hhi⟩
  refine ⟨y, ⟨hq.1, hy'⟩, ?_⟩
  exact (mul_eq_zero.1 he).resolve_left (by rcases hσ with e | e <;> norm_num [e])

end CobordismLow.DimensionTwo
