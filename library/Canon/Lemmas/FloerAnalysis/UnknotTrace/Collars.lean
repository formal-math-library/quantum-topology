/-
The collars of the two ends of the trace of the zero-framed unknot.
-/
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Handle
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.SphereIsometry
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The collars of the trace

The collar of the 3-sphere runs radially, the radius growing from `1/2` towards `3/4`; that of
`S² × S¹` runs radially in the plane factor, the radius falling from `1` towards `3/4`.

## Main definitions

* `FloerAnalysis.UnknotTrace.inCollar`, `FloerAnalysis.UnknotTrace.outCollar`: the collars.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter
open Manifold (halfLineCoord halfLineMk)
open Knot.SphereTube (zCoord wCoord)

noncomputable section

namespace FloerAnalysis.UnknotTrace

/-- The manifold `S² × S¹`. -/
abbrev N3 : Type := BordismB.SphereCircle.Carrier

/-- The two factors of a point of `S² × S¹`. -/
def factors : N3 ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ S2 × Circle := BordismB.SphereCircle.prod

/-- The differential of the coordinate of the half-line is the coordinate. -/
theorem mfderiv_halfLineCoord (t : EuclideanHalfSpace 1) (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord t v = v 0 := by
  have h : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord t
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.hasMFDerivAt.comp t
      (ModelWithCorners.hasMFDerivAt (𝓡∂ 1))
  rw [h.mfderiv]
  rfl

/-- The radius of the collar of the 3-sphere. -/
def inRadius (t : ℝ) : ℝ := 3 / 4 - 1 / (4 * (1 + t))

/-- The radius of the collar of `S² × S¹`. -/
def outRadius (t : ℝ) : ℝ := 3 / 4 + 1 / (4 * (1 + t))

/-- The derivative of the radius of the collar of the 3-sphere. -/
theorem hasDerivAt_inRadius {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt inRadius (1 / (4 * (1 + t) ^ 2)) t := by
  unfold inRadius
  refine (((hasDerivAt_const t (1 : ℝ)).div (((hasDerivAt_id t).const_add 1).const_mul 4)
    (by simp only [id]; positivity)).const_sub (3 / 4)).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- The derivative of the radius of the collar of `S² × S¹`. -/
theorem hasDerivAt_outRadius {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt outRadius (-(1 / (4 * (1 + t) ^ 2))) t := by
  unfold outRadius
  refine (((hasDerivAt_const t (1 : ℝ)).div (((hasDerivAt_id t).const_add 1).const_mul 4)
    (by simp only [id]; positivity)).const_add (3 / 4)).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- The radius of the collar of the 3-sphere is in `[1/2, 3/4)`. -/
theorem inRadius_mem {t : ℝ} (ht : 0 ≤ t) : inRadius t ∈ Ico (1 / 2 : ℝ) (3 / 4) := by
  have h : 1 / (4 * (1 + t)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h' : 0 < 1 / (4 * (1 + t)) := by positivity
  constructor <;> unfold inRadius <;> linarith

/-- The radius of the collar of `S² × S¹` is in `(3/4, 1]`. -/
theorem outRadius_mem {t : ℝ} (ht : 0 ≤ t) : outRadius t ∈ Ioc (3 / 4 : ℝ) 1 := by
  have h : 1 / (4 * (1 + t)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h' : 0 < 1 / (4 * (1 + t)) := by positivity
  constructor <;> unfold outRadius <;> linarith

/-- The collar of the 3-sphere in `ℝ⁴`. -/
def inVec (p : EuclideanHalfSpace 1 × S3) : EuclideanSpace ℝ (Fin 4) :=
  inRadius (halfLineCoord p.1) • p.2.1

/-- The length of a point of the collar of the 3-sphere. -/
theorem norm_inVec (p : EuclideanHalfSpace 1 × S3) : ‖inVec p‖ = inRadius (halfLineCoord p.1) := by
  have h := (inRadius_mem (Manifold.halfLineCoord_nonneg p.1)).1
  rw [inVec, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]

/-- The collar of `S² × S¹` in `S² × ℂ`. -/
def outPoint (p : EuclideanHalfSpace 1 × N3) : Ambient :=
  ambientDiffeo ((factors p.2).1, outRadius (halfLineCoord p.1) • ((factors p.2).2 : ℂ))

/-- The plane coordinate of a point of the collar of `S² × S¹`. -/
@[simp] theorem fib_outPoint (p : EuclideanHalfSpace 1 × N3) :
    fib (outPoint p) = outRadius (halfLineCoord p.1) • ((factors p.2).2 : ℂ) := by
  simp [fib, outPoint]

/-- The length of the plane coordinate there. -/
theorem norm_fib_outPoint (p : EuclideanHalfSpace 1 × N3) :
    ‖fib (outPoint p)‖ = outRadius (halfLineCoord p.1) := by
  have h := (outRadius_mem (Manifold.halfLineCoord_nonneg p.1)).1
  rw [fib_outPoint, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith)]

/-- The collar of the 3-sphere lies in the domain. -/
theorem chart_inVec_mem (p : EuclideanHalfSpace 1 × S3) : chart pos (inVec p) ∈ domain := by
  obtain ⟨h1, h2⟩ := inRadius_mem (Manifold.halfLineCoord_nonneg p.1)
  have hsum := norm_sq_eq (inVec p)
  rw [norm_inVec] at hsum
  refine ⟨?_, ?_⟩
  · rw [outerFun_chart_pos, norm_inVec]
    exact mul_nonneg (by positivity) (by nlinarith)
  · rw [fib_chart]
    nlinarith [norm_nonneg (wCoord (inVec p)), sq_nonneg ‖zCoord (inVec p)‖]

/-- The collar of `S² × S¹` lies in the domain. -/
theorem outPoint_mem (p : EuclideanHalfSpace 1 × N3) : outPoint p ∈ domain := by
  obtain ⟨h1, h2⟩ := outRadius_mem (Manifold.halfLineCoord_nonneg p.1)
  refine ⟨?_, by rw [norm_fib_outPoint]; exact h2⟩
  have hh := abs_le.1 (abs_height_le (outPoint p))
  unfold outerFun
  rw [norm_fib_outPoint]
  nlinarith [mul_nonneg (show 0 ≤ 1 + height (outPoint p) by linarith)
    (show 0 ≤ outRadius (halfLineCoord p.1) ^ 2 - 1 / 4 by nlinarith)]

/-- The collar of the incoming end. -/
def inCollar (p : EuclideanHalfSpace 1 × S3) : Trace := toTrace (chart pos (inVec p))

/-- The collar of the outgoing end. -/
def outCollar (p : EuclideanHalfSpace 1 × N3) : Trace := toTrace (outPoint p)

theorem val_inCollar (p : EuclideanHalfSpace 1 × S3) :
    (inCollar p : Ambient) = chart pos (inVec p) :=
  val_toTrace (chart_inVec_mem p)

theorem val_outCollar (p : EuclideanHalfSpace 1 × N3) : (outCollar p : Ambient) = outPoint p :=
  val_toTrace (outPoint_mem p)

/-- The coordinate of the half-line is smooth on a product. -/
theorem contMDiff_halfLineCoord_fst {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] :
    ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : EuclideanHalfSpace 1 × X => halfLineCoord p.1 :=
  Manifold.contMDiff_halfLineCoord.comp contMDiff_fst

/-- The collar of the 3-sphere is smooth in `ℝ⁴`. -/
theorem contMDiff_inVec : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) ∞ inVec := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  intro p
  have h := Manifold.halfLineCoord_nonneg p.1
  have hr : ContDiffAt ℝ ∞ inRadius (halfLineCoord p.1) :=
    contDiffAt_const.sub (contDiffAt_const.div (contDiffAt_const.mul
      (contDiffAt_const.add contDiffAt_id)) (by positivity))
  exact (hr.contMDiffAt.comp p (contMDiff_halfLineCoord_fst p)).smul
    ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) p.2).comp p contMDiffAt_snd)

/-- The inclusion of the circle in the plane is smooth. -/
theorem contMDiff_circleVal : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
  haveI := finrank_real_complex_fact'
  contMDiff_coe_sphere (E := ℂ)

/-- The collar of `S² × S¹` is smooth in `S² × ℂ`. -/
theorem contMDiff_outPoint : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) ∞ outPoint := by
  intro p
  have h := Manifold.halfLineCoord_nonneg p.1
  have hr : ContDiffAt ℝ ∞ outRadius (halfLineCoord p.1) :=
    contDiffAt_const.add (contDiffAt_const.div (contDiffAt_const.mul
      (contDiffAt_const.add contDiffAt_id)) (by positivity))
  have hf : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) ((𝓡 2).prod (𝓡 1)) ∞
      fun p : EuclideanHalfSpace 1 × N3 => factors p.2 :=
    factors.contMDiff.comp contMDiff_snd
  exact (ambientDiffeo.contMDiff _).comp p
    (((contMDiff_fst.comp hf) p).prodMk ((hr.contMDiffAt.comp p (contMDiff_halfLineCoord_fst p)).smul
      ((contMDiff_circleVal.comp (contMDiff_snd.comp hf)) p)))

/-- The incoming collar is smooth. -/
theorem contMDiff_inCollar : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ inCollar := fun p =>
  contMDiffAt_toTrace chart_inVec_mem ((contMDiff_chart pos _).comp p (contMDiff_inVec p))

/-- The outgoing collar is smooth. -/
theorem contMDiff_outCollar : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ outCollar := fun p =>
  contMDiffAt_toTrace outPoint_mem (contMDiff_outPoint p)

/-- The differential of a map of `[0, ∞) × X` is injective when functions of it recover the
coordinate of the half-line and an immersion of `X`. -/
theorem injective_mfderiv_of_recover {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanHalfSpace 1 × X → Ambient} {ι : X → F} {ρ : Ambient → ℝ} {P : Ambient → F}
    {p : EuclideanHalfSpace 1 × X} (hg : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) g p)
    (hρ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) ρ (g p))
    (hP : MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) P (g p))
    (hρg : ∀ q, ρ (g q) = halfLineCoord q.1) (hPg : ∀ q, P (g q) = ι q.2)
    (hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) ι p.2)
    (hιd : Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, F) ι p.2)) :
    Function.Injective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) g p) := by
  have c1 := mfderiv_comp p hP hg
  rw [show P ∘ g = ι ∘ Prod.snd from funext hPg, mfderiv_comp p hι mdifferentiableAt_snd,
    mfderiv_snd] at c1
  have c2 := mfderiv_comp p hρ hg
  rw [show ρ ∘ g = halfLineCoord ∘ Prod.fst from funext hρg,
    mfderiv_comp p (Manifold.contMDiff_halfLineCoord.mdifferentiableAt (n := 1) one_ne_zero)
      mdifferentiableAt_fst, mfderiv_fst] at c2
  intro v v' hvv'
  have e1 := (congrArg (fun L => L v) c1).trans
    ((congrArg (mfderiv (𝓡 4) 𝓘(ℝ, F) P (g p)) hvv').trans (congrArg (fun L => L v') c1).symm)
  have e2 := (congrArg (fun L => L v) c2).trans
    ((congrArg (mfderiv (𝓡 4) 𝓘(ℝ) ρ (g p)) hvv').trans (congrArg (fun L => L v') c2).symm)
  refine Prod.ext ?_ (hιd e1)
  have e3 := ((mfderiv_halfLineCoord p.1 v.1).symm.trans e2).trans (mfderiv_halfLineCoord p.1 v'.1)
  ext i
  fin_cases i
  exact e3

/-- A map of `[0, ∞) × X` into the trace that takes `{0} × X` to the boundary is a local
diffeomorphism when it is an immersion into `S² × ℂ`. -/
theorem isLocalDiffeomorph_of_injective {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {f : EuclideanHalfSpace 1 × X → Trace} (hf : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ f)
    (hinj : ∀ p, Function.Injective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4)
      (fun q => (f q : Ambient)) p))
    (hbd : ∀ x, cut (f (halfLineMk 0, x)) = 0) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ f := by
  have hbij : ∀ p, Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) f p) := fun p => by
    let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) f p).toLinearMap
    have h := mfderiv_val_comp ((hf p).mdifferentiableAt (by simp))
    have hi : Function.Injective D := fun v w hvw => by
      apply hinj p
      exact ((congrArg (fun L => L v) h).trans (congrArg
        (mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : Trace → Ambient) (f p)) hvw)).trans
          (congrArg (fun L => L w) h).symm
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D) (by simp)).1 hi⟩
  rintro ⟨t, x⟩
  by_cases h : halfLineCoord t = 0
  · obtain rfl : t = halfLineMk 0 := Manifold.halfLine_ext (by simp [h])
    exact Manifold.isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary (m := 3) (W := Trace) hf x
      (hbij _) (Eventually.of_forall fun x' => (isBoundaryPoint_iff _).2 (hbd x'))
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
      (Eventually.of_forall fun q => hf q) (hbij _)
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    have hb' : (t, x) ∈ ((𝓡∂ 1).prod (𝓡 3)).boundary (EuclideanHalfSpace 1 × X) := hb
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hb'
    exact h ((Manifold.mem_boundary_euclideanHalfSpace_iff _).1 hb'.1)

/-- The cutting function vanishes on the bottom of the incoming collar. -/
theorem cut_inCollar_zero (x : S3) : cut (inCollar (halfLineMk 0, x)) = 0 := by
  rw [val_inCollar, cut, outerFun_chart_pos, norm_inVec]
  simp [inRadius]
  norm_num

/-- The cutting function vanishes on the bottom of the outgoing collar. -/
theorem cut_outCollar_zero (y : N3) : cut (outCollar (halfLineMk 0, y)) = 0 := by
  rw [val_outCollar, cut, norm_fib_outPoint]
  simp [outRadius]
  norm_num

/-- The incoming collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ inCollar := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine isLocalDiffeomorph_of_injective contMDiff_inCollar (fun p => ?_) cut_inCollar_zero
  rw [show (fun q => (inCollar q : Ambient)) = chart pos ∘ inVec from funext val_inCollar]
  have hne : 1 + (pos.1 : ℝ) * height (chart pos (inVec p)) ≠ 0 := by
    rw [one_add_mul_height]
    positivity
  have hr := inRadius_mem (Manifold.halfLineCoord_nonneg p.1)
  have hy : inVec p ≠ 0 := fun h => by
    have := norm_inVec p
    rw [h, norm_zero] at this
    linarith [hr.1]
  have hY : MDifferentiableAt (𝓡 4) (𝓡 4) (chartInv pos) (chart pos (inVec p)) :=
    (contMDiffAt_chartInv pos hne).mdifferentiableAt (by simp)
  have hn : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖)
      (chartInv pos (chart pos (inVec p))) := by
    rw [chartInv_chart]
    exact (contDiffAt_norm ℝ hy (n := 1)).differentiableAt one_ne_zero
  refine injective_mfderiv_of_recover (ι := fun x : S3 => x.1)
    (ρ := (fun y => 1 / (4 * (3 / 4 - ‖y‖)) - 1) ∘ chartInv pos)
    (P := (fun y => ‖y‖⁻¹ • y) ∘ chartInv pos) ?_ ?_ ?_ (fun q => ?_) (fun q => ?_) ?_ ?_
  · exact ((contMDiff_chart pos _).mdifferentiableAt (by simp)).comp p
      ((contMDiff_inVec p).mdifferentiableAt (by simp))
  · refine (DifferentiableAt.mdifferentiableAt ?_).comp _ hY
    simp only [one_div]
    refine ((((differentiableAt_const _).sub hn).const_mul 4).inv ?_).sub_const 1
    rw [Pi.sub_apply, chartInv_chart, norm_inVec]
    linarith [hr.2]
  · refine (DifferentiableAt.mdifferentiableAt ?_).comp _ hY
    refine (hn.inv ?_).smul differentiableAt_id
    rw [chartInv_chart]
    exact norm_ne_zero_iff.2 hy
  · have ht := Manifold.halfLineCoord_nonneg q.1
    have : (0 : ℝ) < 1 + halfLineCoord q.1 := by linarith
    simp only [Function.comp_apply, chartInv_chart, norm_inVec, inRadius]
    field_simp
    ring
  · have hq := inRadius_mem (Manifold.halfLineCoord_nonneg q.1)
    simp only [Function.comp_apply, chartInv_chart, norm_inVec]
    rw [inVec, smul_smul]
    rw [inv_mul_cancel₀ (by linarith [hq.1]), one_smul]
  · exact Manifold.mdifferentiableAt_coe_sphere (n := 3) p.2
  · exact Manifold.injective_mfderiv_coe_sphere (m := 3) p.2

/-- The embedding of `S² × S¹` in `ℝ³ × ℂ`. -/
def factorsVec (y : N3) : EuclideanSpace ℝ (Fin 3) × ℂ := ((factors y).1.1, ((factors y).2 : ℂ))

/-- The embedding of `S² × S¹` is smooth. -/
theorem mdifferentiableAt_factorsVec (y : N3) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℂ) factorsVec y := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  exact ((((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).comp contMDiff_fst).comp
    factors.contMDiff).prodMk_space
      ((contMDiff_circleVal.comp contMDiff_snd).comp factors.contMDiff) y).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)

/-- The embedding of `S² × S¹` is an immersion. -/
theorem injective_mfderiv_factorsVec (y : N3) :
    Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℂ) factorsVec y) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  have := finrank_real_complex_fact'
  let g : S2 × Circle → EuclideanSpace ℝ (Fin 3) × ℂ := fun w => (w.1.1, (w.2 : ℂ))
  have h1 : MDifferentiableAt ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun w : S2 × Circle => w.1.1) (factors y) :=
    (Manifold.mdifferentiableAt_coe_sphere (n := 2) _).comp _ mdifferentiableAt_fst
  have h2 : MDifferentiableAt ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℂ)
      (fun w : S2 × Circle => (w.2 : ℂ)) (factors y) :=
    (contMDiff_circleVal.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).comp _
      mdifferentiableAt_snd
  have hg : Function.Injective
      (mfderiv ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℂ) g (factors y)) := by
    have hd' : HasMFDerivAt ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℂ) g (factors y)
        (((mfderiv ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun w : S2 × Circle => w.1.1) (factors y)) :
            (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod
          ((mfderiv ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun w : S2 × Circle => (w.2 : ℂ)) (factors y)) :
            (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℂ)) :=
      ⟨h1.hasMFDerivAt.1.prodMk h2.hasMFDerivAt.1, h1.hasMFDerivAt.2.prodMk h2.hasMFDerivAt.2⟩
    have hd := hd'.mfderiv
    intro v w hvw
    rw [hd] at hvw
    have k1 := mfderiv_comp (factors y) (Manifold.mdifferentiableAt_coe_sphere (n := 2) (factors y).1)
      (mdifferentiableAt_fst (I := 𝓡 2) (I' := 𝓡 1))
    have k2 := mfderiv_comp (factors y)
      (contMDiff_circleVal.mdifferentiableAt (x := (factors y).2) (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      (mdifferentiableAt_snd (I := 𝓡 2) (I' := 𝓡 1))
    rw [mfderiv_fst] at k1
    rw [mfderiv_snd] at k2
    have e1 := ((congrArg (fun L => L v) k1).symm.trans (Prod.ext_iff.1 hvw).1).trans
      (congrArg (fun L => L w) k1)
    have e2 := ((congrArg (fun L => L v) k2).symm.trans (Prod.ext_iff.1 hvw).2).trans
      (congrArg (fun L => L w) k2)
    exact Prod.ext (Manifold.injective_mfderiv_coe_sphere (m := 2) _ e1)
      (injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) _ e2)
  have h := mfderiv_comp y
    (h1.prodMk_space h2 : MDifferentiableAt ((𝓡 2).prod (𝓡 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℂ) g (factors y))
    (factors.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  rw [show g ∘ factors = factorsVec from rfl] at h
  rw [h]
  exact hg.comp ((factors.isLocalDiffeomorph y).bijective_mfderiv (by simp)).1

/-- The outgoing collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_outCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ outCollar := by
  refine isLocalDiffeomorph_of_injective contMDiff_outCollar (fun p => ?_) cut_outCollar_zero
  rw [show (fun q => (outCollar q : Ambient)) = outPoint from funext val_outCollar]
  have hr := outRadius_mem (Manifold.halfLineCoord_nonneg p.1)
  have hn : ‖fib (outPoint p)‖ ≠ 0 := by rw [norm_fib_outPoint]; linarith [hr.1]
  have hb : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) fib (outPoint p) :=
    (contMDiff_fib _).mdifferentiableAt (by simp)
  have hnorm : DifferentiableAt ℝ (fun b : ℂ => ‖b‖) (fib (outPoint p)) :=
    (contDiffAt_norm ℝ (norm_ne_zero_iff.1 hn) (n := 1)).differentiableAt one_ne_zero
  have hsph : MDifferentiableAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun q : Ambient => (ambientDiffeo.symm q).1.1) (outPoint p) := by
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
    exact (Manifold.mdifferentiableAt_coe_sphere (n := 2) _).comp _
      (mdifferentiableAt_fst.comp _
        (ambientDiffeo.symm.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)))
  refine injective_mfderiv_of_recover (ι := factorsVec)
    (ρ := (fun b : ℂ => 1 / (4 * (‖b‖ - 3 / 4)) - 1) ∘ fib)
    (P := fun q => ((ambientDiffeo.symm q).1.1, ‖fib q‖⁻¹ • fib q))
    ((contMDiff_outPoint p).mdifferentiableAt (by simp)) ?_ ?_ (fun q => ?_) (fun q => ?_)
    (mdifferentiableAt_factorsVec _) (injective_mfderiv_factorsVec _)
  · refine (DifferentiableAt.mdifferentiableAt ?_).comp _ hb
    simp only [one_div]
    refine (((hnorm.sub_const _).const_mul 4).inv ?_).sub_const 1
    rw [norm_fib_outPoint]
    linarith [hr.1]
  · exact hsph.prodMk_space (((hnorm.inv hn).smul differentiableAt_id).mdifferentiableAt.comp _ hb)
  · have ht := Manifold.halfLineCoord_nonneg q.1
    have : (0 : ℝ) < 1 + halfLineCoord q.1 := by linarith
    simp only [Function.comp_apply, norm_fib_outPoint, outRadius]
    field_simp
    ring
  · have hq := outRadius_mem (Manifold.halfLineCoord_nonneg q.1)
    rw [norm_fib_outPoint, fib_outPoint, smul_smul, inv_mul_cancel₀ (by linarith [hq.1]), one_smul,
      outPoint, Diffeomorph.symm_apply_apply]
    rfl

/-- The incoming collar is injective. -/
theorem injective_inCollar : Function.Injective inCollar := fun p q h => by
  have h' : inVec p = inVec q := injective_chart pos (by rw [← val_inCollar, h, val_inCollar])
  have hn := congrArg (‖·‖) h'
  simp only [norm_inVec] at hn
  have hp := Manifold.halfLineCoord_nonneg p.1
  have hq := Manifold.halfLineCoord_nonneg q.1
  have hr := inRadius_mem hp
  refine Prod.ext (Manifold.halfLine_ext ?_) (Subtype.ext ?_)
  · unfold inRadius at hn
    have := div_eq_div_iff (by positivity : (4 : ℝ) * (1 + halfLineCoord p.1) ≠ 0)
      (by positivity : (4 : ℝ) * (1 + halfLineCoord q.1) ≠ 0) |>.1 (sub_right_injective hn)
    linarith
  · rw [inVec, inVec, hn] at h'
    exact smul_right_injective _ (by linarith [hr.1]) h'

/-- The outgoing collar is injective. -/
theorem injective_outCollar : Function.Injective outCollar := fun p q h => by
  have h' : outPoint p = outPoint q := by rw [← val_outCollar, h, val_outCollar]
  have hn := congrArg (fun w => ‖fib w‖) h'
  simp only [norm_fib_outPoint] at hn
  have hp := Manifold.halfLineCoord_nonneg p.1
  have hq := Manifold.halfLineCoord_nonneg q.1
  have hr := outRadius_mem hp
  refine Prod.ext (Manifold.halfLine_ext ?_) (factors.injective ?_)
  · unfold outRadius at hn
    have := div_eq_div_iff (by positivity : (4 : ℝ) * (1 + halfLineCoord p.1) ≠ 0)
      (by positivity : (4 : ℝ) * (1 + halfLineCoord q.1) ≠ 0) |>.1 (add_left_cancel hn)
    linarith
  · have h2 := ambientDiffeo.injective h'
    rw [hn] at h2
    exact Prod.ext (Prod.ext_iff.1 h2).1 (Circle.coe_injective
      (smul_right_injective _ (by linarith [hr.1, hn]) (Prod.ext_iff.1 h2).2))

/-- The two collars do not meet. -/
theorem disjoint_range_collars : Disjoint (range inCollar) (range outCollar) := by
  rw [Set.disjoint_left]
  rintro w ⟨p, rfl⟩ ⟨q, h⟩
  have h1 : outPoint q = chart pos (inVec p) := by rw [← val_outCollar, h, val_inCollar]
  have h2 := congrArg (fun w => ‖fib w‖) h1
  simp only [norm_fib_outPoint, fib_chart] at h2
  have hsum := norm_sq_eq (inVec p)
  rw [norm_inVec] at hsum
  have hr := inRadius_mem (Manifold.halfLineCoord_nonneg p.1)
  have hr' := outRadius_mem (Manifold.halfLineCoord_nonneg q.1)
  nlinarith [norm_nonneg (wCoord (inVec p)), sq_nonneg ‖zCoord (inVec p)‖, hr.1, hr.2, hr'.1]

/-- The boundary is the bottom of the two collars. -/
theorem boundary_eq_collars : (𝓡∂ 4).boundary Trace =
    inCollar '' {p | p.1.1 0 = 0} ∪ outCollar '' {p | p.1.1 0 = 0} := by
  ext w
  refine ⟨fun hw => ?_, ?_⟩
  · have hc := (isBoundaryPoint_iff w).1 hw
    rcases mul_eq_zero.1 hc with hg | hb
    · left
      have hne : 1 + (pos.1 : ℝ) * height w.1 ≠ 0 := fun h0 => by
        simp only [pos, one_mul] at h0
        unfold outerFun at hg
        rw [h0, zero_mul] at hg
        linarith
      have hcy := chart_chartInv pos hne
      rw [← hcy, outerFun_chart_pos] at hg
      have hS : ‖chartInv pos w.1‖ ^ 2 = 1 / 4 := by
        rcases mul_eq_zero.1 hg with h | h
        · exact absurd h (by positivity)
        · linarith
      have hn : ‖chartInv pos w.1‖ = 1 / 2 := by nlinarith [norm_nonneg (chartInv pos w.1)]
      refine ⟨(halfLineMk 0, ⟨(2 : ℝ) • chartInv pos w.1, ?_⟩), by simp [halfLineMk], ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, hn]
        norm_num
      · apply Subtype.ext
        rw [val_inCollar, inVec]
        simp only [Manifold.halfLineCoord_mk_of_nonneg le_rfl, smul_smul]
        rw [show inRadius 0 * 2 = 1 by norm_num [inRadius], one_smul, hcy]
    · right
      have hb1 : ‖fib w.1‖ = 1 := by nlinarith [norm_nonneg (fib w.1)]
      refine ⟨(halfLineMk 0, factors.symm ((ambientDiffeo.symm w.1).1,
        ⟨fib w.1, mem_sphere_zero_iff_norm.2 hb1⟩)), by simp [halfLineMk], Subtype.ext ?_⟩
      rw [val_outCollar, outPoint]
      simp only [Diffeomorph.apply_symm_apply, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      rw [show outRadius 0 = 1 by norm_num [outRadius], one_smul]
      exact ambientDiffeo.apply_symm_apply _
  · rintro (⟨⟨t, x⟩, ht, rfl⟩ | ⟨⟨t, x⟩, ht, rfl⟩)
    all_goals
      obtain rfl : t = halfLineMk 0 := Manifold.halfLine_ext (by
        rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]; exact ht)
    · exact (isBoundaryPoint_iff _).2 (cut_inCollar_zero x)
    · exact (isBoundaryPoint_iff _).2 (cut_outCollar_zero x)

end FloerAnalysis.UnknotTrace
