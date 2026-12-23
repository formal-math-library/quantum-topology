/-
Constant sections of the resolved conifold over the reversed sphere, and regular values for them.
-/
import Canon.Geometry.Conifold.ResolvedConifold
import Canon.Lemmas.ContactCurves.SkeinScheme.Models.SphereSurface
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Sections of the resolved conifold

The resolved conifold is a product of the sphere and `ℂ²`: if `c₀`, `c₁` are the two columns and
`J (x, y) = (-conj y, conj x)`, then `c₀ + J c₁` is a coordinate along the fibres, as `J` carries
a line to its orthogonal line.  So each vector of `ℂ²` gives a section.  The sphere of a section
over the zero section with reversed orientation is smooth, injective and immersed.  A map of a
four-manifold with boundary to `ℂ²` has, over a compact set, regular values in every open set.

## Main definitions

* `ContactCurves.SkeinScheme.SphereSection.fibre`: the coordinate along the fibres.
* `ContactCurves.SkeinScheme.SphereSection.columns`: the section of a vector.
* `ContactCurves.SkeinScheme.SphereSection.point`: the reversed parametrisation of the sphere.
-/

noncomputable section

open Set Filter Topology Module MeasureTheory
open scoped Manifold ContDiff ComplexConjugate

namespace ContactCurves.SkeinScheme.SphereSection

open ConifoldTransition SphereSurface
attribute [local instance] SphereSurface.charts SphereSurface.surface

/-! ### The trivialisation -/

/-- The coordinate `c₀ + J c₁` along the fibres. -/
def fibre : ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) →L[ℝ] ℂ × ℂ :=
  let entry : Fin 2 → Fin 2 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℂ := fun i j =>
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → Fin 2 → ℂ)))
  (entry 0 0 - (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (entry 1 1)).prod
    (entry 1 0 + (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (entry 0 1))

theorem fibre_apply (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    fibre x = (x.2 0 0 - conj (x.2 1 1), x.2 1 0 + conj (x.2 0 1)) := by
  simp [fibre]

/-- The projection of `w` on the line of `n`. -/
def inLine (n : Fin 3 → ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  ((2 : ℂ)⁻¹ * ((1 + (n 2 : ℂ)) * w.1 + ((n 0 : ℂ) - (n 1 : ℂ) * Complex.I) * w.2),
    (2 : ℂ)⁻¹ * (((n 0 : ℂ) + (n 1 : ℂ) * Complex.I) * w.1 + (1 - (n 2 : ℂ)) * w.2))

/-- The point over `n` with coordinate `w`. -/
def columns (n : Fin 3 → ℝ) (w : ℂ × ℂ) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  (n, ![![(inLine n w).1, conj (w.2 - (inLine n w).2)],
    ![(inLine n w).2, -conj (w.1 - (inLine n w).1)]])

theorem fibre_columns (n : Fin 3 → ℝ) (w : ℂ × ℂ) : fibre (columns n w) = w := by
  simp [fibre_apply, columns]

theorem columns_zero (n : Fin 3 → ℝ) : columns n 0 = (n, 0) := by
  refine Prod.ext rfl ?_
  funext i j
  fin_cases i <;> fin_cases j <;> simp [columns, inLine]

theorem columns_mem {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (w : ℂ × ℂ) :
    columns n w ∈ resolvedConifold := by
  refine ⟨hn, ?_⟩
  have h : (n 0 : ℂ) * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at hn
    exact_mod_cast hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [columns, inLine, lineProjection, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring_nf
  · linear_combination (w.1 / 4) * h
  · linear_combination (conj w.2 / 4) * h
  · linear_combination (w.2 / 4) * h
  · linear_combination (-conj w.1 / 4) * h

theorem columns_fibre {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hx : x ∈ resolvedConifold) :
    columns x.1 (fibre x) = x := by
  obtain ⟨-, hP⟩ := hx
  have h := fun i j => congrFun (congrFun hP i) j
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp [lineProjection, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  have c00 := congrArg conj h00
  have c01 := congrArg conj h01
  have c10 := congrArg conj h10
  have c11 := congrArg conj h11
  simp [map_ofNat] at c00 c01 c10 c11
  refine Prod.ext rfl ?_
  funext i j
  fin_cases i <;> fin_cases j <;> simp [columns, inLine, fibre_apply, map_ofNat]
  · linear_combination h00 + c11
  · linear_combination h01 - c10
  · linear_combination h10 - c01
  · linear_combination h11 + c00

theorem contDiff_columns (w : ℂ × ℂ) : ContDiff ℝ ∞ fun n => columns n w := by
  have hn : ∀ k, ContDiff ℝ ∞ fun n : Fin 3 → ℝ => (n k : ℂ) := fun k =>
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ k)
  have h1 : ContDiff ℝ ∞ fun n : Fin 3 → ℝ => (inLine n w).1 :=
    contDiff_const.mul (((contDiff_const.add (hn 2)).mul contDiff_const).add
      (((hn 0).sub ((hn 1).mul contDiff_const)).mul contDiff_const))
  have h2 : ContDiff ℝ ∞ fun n : Fin 3 → ℝ => (inLine n w).2 :=
    contDiff_const.mul ((((hn 0).add ((hn 1).mul contDiff_const)).mul contDiff_const).add
      ((contDiff_const.sub (hn 2)).mul contDiff_const))
  refine contDiff_id.prodMk (contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_)
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · exact h1
  · exact Complex.conjCLE.contDiff.comp (contDiff_const.sub h2)
  · exact h2
  · exact (Complex.conjCLE.contDiff.comp (contDiff_const.sub h1)).neg

theorem continuous_columns : Continuous fun p : (Fin 3 → ℝ) × (ℂ × ℂ) => columns p.1 p.2 := by
  have hn : ∀ k, Continuous fun p : (Fin 3 → ℝ) × (ℂ × ℂ) => (p.1 k : ℂ) := fun k =>
    Complex.continuous_ofReal.comp ((continuous_apply k).comp continuous_fst)
  have hw₁ : Continuous fun p : (Fin 3 → ℝ) × (ℂ × ℂ) => p.2.1 := continuous_fst.comp continuous_snd
  have hw₂ : Continuous fun p : (Fin 3 → ℝ) × (ℂ × ℂ) => p.2.2 := continuous_snd.comp continuous_snd
  have h1 : Continuous fun p : (Fin 3 → ℝ) × (ℂ × ℂ) => (inLine p.1 p.2).1 :=
    continuous_const.mul (((continuous_const.add (hn 2)).mul hw₁).add
      (((hn 0).sub ((hn 1).mul continuous_const)).mul hw₂))
  have h2 : Continuous fun p : (Fin 3 → ℝ) × (ℂ × ℂ) => (inLine p.1 p.2).2 :=
    continuous_const.mul ((((hn 0).add ((hn 1).mul continuous_const)).mul hw₁).add
      ((continuous_const.sub (hn 2)).mul hw₂))
  refine continuous_fst.prodMk (continuous_pi fun i => continuous_pi fun j => ?_)
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · exact h1
  · exact Complex.continuous_conj.comp (hw₂.sub h2)
  · exact h2
  · exact (Complex.continuous_conj.comp (hw₁.sub h1)).neg

/-! ### The reversed sphere -/

/-- The reversed stereographic point of the coordinate `z`, and for `true` of `1 / z`. -/
def pointIn (b : Bool) (z : ℂ) : Fin 3 → ℝ :=
  (1 + (z.re ^ 2 + z.im ^ 2))⁻¹ •
    bif b then ![2 * z.re, -2 * z.im, 1 - (z.re ^ 2 + z.im ^ 2)]
    else ![2 * z.re, 2 * z.im, z.re ^ 2 + z.im ^ 2 - 1]

/-- The coordinate of a point of the sphere. -/
def coordOut (b : Bool) (n : Fin 3 → ℝ) : ℂ :=
  bif b then ⟨n 0 / (1 + n 2), -n 1 / (1 + n 2)⟩ else ⟨n 0 / (1 - n 2), n 1 / (1 - n 2)⟩

/-- The reversed parametrisation of the sphere. -/
def point (x : OnePoint ℂ) : Fin 3 → ℝ :=
  x.elim ![0, 0, 1] (pointIn false)

theorem coordOut_pointIn (b : Bool) (z : ℂ) : coordOut b (pointIn b z) = z := by
  have h : (1 + (z.re ^ 2 + z.im ^ 2)) ≠ 0 := by positivity
  cases b <;> apply Complex.ext <;> simp [coordOut, pointIn] <;> field_simp <;> ring

theorem dotProduct_pointIn (b : Bool) (z : ℂ) : pointIn b z ⬝ᵥ pointIn b z = 1 := by
  have h : (1 + (z.re ^ 2 + z.im ^ 2)) ≠ 0 := by positivity
  cases b <;> simp [pointIn, dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring

theorem point_param (b : Bool) (z : ℂ) : point (param b z) = pointIn b z := by
  cases b
  · rfl
  by_cases hz : z = 0
  · subst hz
    simp [param, point, pointIn]
  · show point (Canon.Models.RiemannSphereOnePoint.sphereInv _) = _
    rw [Canon.Models.RiemannSphereOnePoint.sphereInv_coe_of_ne hz]
    show pointIn false z⁻¹ = _
    have h0 : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
      rw [show z.re ^ 2 + z.im ^ 2 = Complex.normSq z by rw [Complex.normSq_apply]; ring]
      exact (Complex.normSq_pos.2 hz).ne'
    have h : (1 + (z.re ^ 2 + z.im ^ 2)) ≠ 0 := by positivity
    have hs : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by rw [Complex.normSq_apply]; ring
    funext k
    fin_cases k <;> simp [pointIn, Complex.inv_re, Complex.inv_im, hs] <;> field_simp <;> ring

theorem dotProduct_point (x : OnePoint ℂ) : point x ⬝ᵥ point x = 1 := by
  cases x using OnePoint.rec with
  | infty => simp [point, dotProduct, Fin.sum_univ_three]
  | coe z => exact dotProduct_pointIn false z

theorem injective_point : Function.Injective point := by
  have hne : ∀ z : ℂ, point z 2 ≠ 1 := fun z h => by
    have hp : (1 + (z.re ^ 2 + z.im ^ 2)) ≠ 0 := by positivity
    simp [point, pointIn] at h
    field_simp at h
    linarith
  intro x y h
  cases x using OnePoint.rec with
  | infty => cases y using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd (congrFun h.symm 2) (by simpa [point] using hne w)
  | coe z => cases y using OnePoint.rec with
    | infty => exact absurd (congrFun h 2) (by simpa [point] using hne z)
    | coe w =>
      have h' := congrArg (coordOut false) (show pointIn false z = pointIn false w from h)
      rw [coordOut_pointIn, coordOut_pointIn] at h'
      rw [h']

theorem contDiff_pointIn (b : Bool) : ContDiff ℝ ∞ (pointIn b) := by
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have hq := (hre.pow 2).add (him.pow 2)
  refine ContDiff.smul ((contDiff_const.add hq).inv fun z => by positivity) ?_
  refine contDiff_pi.2 fun k => ?_
  cases b <;> fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    cond_true, cond_false, Matrix.cons_val]
  · exact contDiff_const.mul hre
  · exact contDiff_const.mul him
  · exact hq.sub contDiff_const
  · exact contDiff_const.mul hre
  · exact contDiff_const.mul him
  · exact contDiff_const.sub hq

/-- The parametrisation has injective differential. -/
theorem injective_fderiv_pointIn (b : Bool) (z : ℂ) :
    Function.Injective (fderiv ℝ (pointIn b) z) := by
  have hne : (bif b then 1 + pointIn b z 2 else 1 - pointIn b z 2) ≠ 0 := by
    have hp : (1 + (z.re ^ 2 + z.im ^ 2)) ≠ 0 := by positivity
    cases b <;> simp [pointIn] <;> field_simp <;> intro h <;> linarith
  have hd : ∀ k, DifferentiableAt ℝ (fun n : Fin 3 → ℝ => n k) (pointIn b z) := fun k =>
    differentiableAt_apply k _
  have hl : DifferentiableAt ℝ (coordOut b) (pointIn b z) := by
    cases b
    · replace hne : 1 - pointIn false z 2 ≠ 0 := hne
      have e : coordOut false = fun n =>
          Complex.equivRealProdCLM.symm (n 0 / (1 - n 2), n 1 / (1 - n 2)) :=
        funext fun n => Complex.ext (by simp [coordOut]) (by simp [coordOut])
      rw [e]
      have h0 : DifferentiableAt ℝ (fun n : Fin 3 → ℝ => n 0 / (1 - n 2)) (pointIn false z) := by
        simp only [div_eq_mul_inv]
        exact (hd 0).fun_mul (((hd 2).const_sub 1).fun_inv hne)
      have h1 : DifferentiableAt ℝ (fun n : Fin 3 → ℝ => n 1 / (1 - n 2)) (pointIn false z) := by
        simp only [div_eq_mul_inv]
        exact (hd 1).fun_mul (((hd 2).const_sub 1).fun_inv hne)
      exact Complex.equivRealProdCLM.symm.differentiableAt.comp _ (h0.prodMk h1)
    · replace hne : 1 + pointIn true z 2 ≠ 0 := hne
      have e : coordOut true = fun n =>
          Complex.equivRealProdCLM.symm (n 0 / (1 + n 2), -n 1 / (1 + n 2)) :=
        funext fun n => Complex.ext (by simp [coordOut]) (by simp [coordOut])
      rw [e]
      have h0 : DifferentiableAt ℝ (fun n : Fin 3 → ℝ => n 0 / (1 + n 2)) (pointIn true z) := by
        simp only [div_eq_mul_inv]
        exact (hd 0).fun_mul (((hd 2).const_add 1).fun_inv hne)
      have h1 : DifferentiableAt ℝ (fun n : Fin 3 → ℝ => -n 1 / (1 + n 2)) (pointIn true z) := by
        simp only [div_eq_mul_inv]
        exact (hd 1).fun_neg.fun_mul (((hd 2).const_add 1).fun_inv hne)
      exact Complex.equivRealProdCLM.symm.differentiableAt.comp _ (h0.prodMk h1)
  have h := fderiv_comp z hl ((contDiff_pointIn b).differentiable (by simp) z)
  rw [show coordOut b ∘ pointIn b = id from funext (coordOut_pointIn b), fderiv_id] at h
  intro v v' hv
  have := congrArg (fderiv ℝ (coordOut b) (pointIn b z)) hv
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← h] at this
  exact this

/-- Near each point the parametrisation is read in the chart. -/
theorem point_eventuallyEq (x : OnePoint ℂ) :
    point =ᶠ[𝓝 x] fun y =>
      pointIn (index x) (SkeinsOnBranes.Disc.planeEquiv (extChartAt (𝓡∂ 2) x y) - lift) := by
  filter_upwards [(chart (index x)).open_source.mem_nhds (mem_source_index x)] with y hy
  have e : SkeinsOnBranes.Disc.planeEquiv (extChartAt (𝓡∂ 2) x y) =
      coord (index x) y + lift := by
    rw [← toComplex_chart hy, SkeinsOnBranes.Disc.planeEquiv_apply,
      Canon.Models.CayleyDisc.planeCoord_apply]
    rfl
  rw [e, add_sub_cancel_right, ← point_param, param_coord (SphereSurface.mem_chart_source.1 hy).1]

theorem contMDiff_point : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ point := fun x => by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
      pointIn (index x) (SkeinsOnBranes.Disc.planeEquiv v - lift) :=
    (contDiff_pointIn _).comp (SkeinsOnBranes.Disc.planeEquiv.contDiff.sub contDiff_const)
  exact (h.contMDiff.contMDiffAt.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq
    (point_eventuallyEq x)

theorem injective_mfderiv_point (x : OnePoint ℂ) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) point x) := by
  set P := SkeinsOnBranes.Disc.planeEquiv
  set g : EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ := fun v => pointIn (index x) (P v - lift)
  set v₀ := extChartAt (𝓡∂ 2) x x
  have hg : HasFDerivAt g ((fderiv ℝ (pointIn (index x)) (P v₀ - lift)).comp
      (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) v₀ :=
    ((contDiff_pointIn _).differentiable (by simp) _).hasFDerivAt.comp v₀
      (P.hasFDerivAt.sub_const lift)
  have hc : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) x :=
    contMDiffAt_extChartAt.mdifferentiableAt (n := ∞) (by simp)
  rw [(point_eventuallyEq x).mfderiv_eq]
  intro v v' hv
  have key : ∀ w, mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) (g ∘ extChartAt (𝓡∂ 2) x) x w =
      fderiv ℝ (pointIn (index x)) (P v₀ - lift)
        (P (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) x w)) :=
    fun w => by
      rw [mfderiv_comp x hg.differentiableAt.mdifferentiableAt hc, mfderiv_eq_fderiv, hg.fderiv]
      rfl
  have h1 : fderiv ℝ (pointIn (index x)) (P v₀ - lift)
        (P (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) x v)) =
      fderiv ℝ (pointIn (index x)) (P v₀ - lift)
        (P (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) x v')) :=
    ((key v).symm.trans hv).trans (key v')
  exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).injective
    (P.injective (injective_fderiv_pointIn _ _ h1))

/-- The sphere of the section `w`. -/
def sphereMap (w : ℂ × ℂ) (x : OnePoint ℂ) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  columns (point x) w

theorem contMDiff_sphereMap (w : ℂ × ℂ) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ (sphereMap w) :=
  (contDiff_columns w).contMDiff.comp contMDiff_point

theorem injective_mfderiv_sphereMap (w : ℂ × ℂ) (x : OnePoint ℂ) : Function.Injective
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (sphereMap w) x) := by
  have h := mfderiv_comp x (g := (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → Fin 2 → ℂ)))
    (ContinuousLinearMap.differentiableAt _).mdifferentiableAt
    ((contMDiff_sphereMap w).mdifferentiable (by simp) x)
  intro v v' hv
  refine injective_mfderiv_point x ?_
  have hv' := congrArg (fun z => mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    𝓘(ℝ, Fin 3 → ℝ) (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → Fin 2 → ℂ))
    (sphereMap w x) z) hv
  exact ((DFunLike.congr_fun h v).trans hv').trans (DFunLike.congr_fun h v').symm

theorem injective_sphereMap (w : ℂ × ℂ) : Function.Injective (sphereMap w) := fun _ _ h =>
  injective_point (congrArg Prod.fst h)

theorem fibre_sphereMap (w : ℂ × ℂ) (x : OnePoint ℂ) : fibre (sphereMap w x) = w :=
  fibre_columns _ _

/-! ### Regular values -/

/-- Over a compact set a map of a four-manifold with boundary to `ℂ²` has regular values in
every nonempty open set. -/
theorem exists_regular_value {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {G : W → ℂ × ℂ}
    (hG : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ G) {K : Set W} (hK : IsCompact K) {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ v ∈ U, ∀ c ∈ K, G c = v →
      Function.Surjective (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) G c) := by
  let L : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun c => (extChartAt (𝓡∂ 4) c).source)
    fun c _ => extChartAt_source_mem_nhds c
  let f : W → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun c =>
    L ∘ G ∘ (extChartAt (𝓡∂ 4) c).symm
  let S : W → Set (EuclideanSpace ℝ (Fin 4)) := fun c => (extChartAt (𝓡∂ 4) c).target
  let crit : W → Set (EuclideanSpace ℝ (Fin 4)) := fun c =>
    {z ∈ S c | (fderivWithin ℝ (f c) (S c) z).det = 0}
  have hf : ∀ c, ContDiffOn ℝ ∞ (f c) (S c) := fun c =>
    L.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1
      (hG.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)))
  have hnull : volume (⋃ c ∈ t, f c '' crit c) = 0 :=
    (measure_biUnion_null_iff t.countable_toSet).2 fun c _ =>
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (fun z hz => (((hf c).differentiableOn (by simp)) z hz.1).hasFDerivWithinAt.mono
          fun _ h => h.1) fun z hz => hz.2
  obtain ⟨y, hyU, hy⟩ : ∃ y ∈ L '' U, y ∉ ⋃ c ∈ t, f c '' crit c := by
    by_contra h
    push Not at h
    exact ((L.toHomeomorph.isOpenMap U hU).measure_pos volume (hne.image L)).ne'
      (measure_mono_null h hnull)
  obtain ⟨v, hvU, rfl⟩ := hyU
  refine ⟨v, hvU, fun c hc hGc => ?_⟩
  obtain ⟨c₀, hc₀, hcs⟩ := mem_iUnion₂.1 (ht hc)
  set φ := extChartAt (𝓡∂ 4) c₀
  set z := φ c
  have hz : z ∈ S c₀ := φ.map_source hcs
  have hinv : φ.symm z = c := φ.left_inv hcs
  have hdet : (fderivWithin ℝ (f c₀) (S c₀) z).det ≠ 0 := fun h0 =>
    hy (mem_biUnion hc₀ ⟨z, ⟨hz, h0⟩, by
      show L (G (φ.symm z)) = L v
      rw [hinv, hGc]⟩)
  have hsur : Function.Surjective (fderivWithin ℝ (f c₀) (S c₀) z) := fun y =>
    ⟨_, (((fderivWithin ℝ (f c₀) (S c₀) z).toLinearMap.equivOfDetNeZero hdet)).apply_symm_apply y⟩
  have huS : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (S c₀) z :=
    (uniqueDiffOn_extChartAt_target c₀ z hz).uniqueMDiffWithinAt
  have hdG : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) G (φ.symm z) :=
    hG.mdifferentiableAt (by simp)
  have hdφ : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) φ.symm (S c₀) z :=
    ((contMDiffOn_extChartAt_symm (n := ∞) c₀) z hz).mdifferentiableWithinAt (by simp)
  have hcomp : fderivWithin ℝ (G ∘ φ.symm) (S c₀) z =
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) G (φ.symm z)).comp
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) φ.symm (S c₀) z) := by
    rw [← mfderivWithin_eq_fderivWithin]
    exact mfderiv_comp_mfderivWithin z hdG hdφ huS
  have hL : fderivWithin ℝ (f c₀) (S c₀) z =
      (L : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp (fderivWithin ℝ (G ∘ φ.symm) (S c₀) z) :=
    L.comp_fderivWithin (uniqueDiffOn_extChartAt_target c₀ z hz)
  intro w
  obtain ⟨p, hp⟩ := hsur (L w)
  rw [hL, hcomp] at hp
  rw [← hinv]
  exact ⟨_, L.injective hp⟩

end ContactCurves.SkeinScheme.SphereSection
