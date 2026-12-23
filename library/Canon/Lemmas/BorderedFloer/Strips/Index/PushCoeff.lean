/-
The term of order zero of the operator pushed down to one strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.PushStructure

/-!
# The coefficient of the pushed operator

In a chart the operator takes a reading to the reading of the operator of the strip and a term of
order zero.  Averaged by the cut-off functions these terms prescribe values on the fibres; if near
the branch points the operators are complex linear Cauchy-Riemann operators killing the frame of
the line, the prescribed values are those of one smooth coefficient on the strip, which far up
and down is `i` times the speeds.

## Main definitions and results

* `BorderedFloer.Strips.Index.BranchedSystem.IsExact`: the condition near the branch points.
* `BorderedFloer.Strips.Index.PushFrame.target`: the prescribed values.
* `BorderedFloer.Strips.Index.PushFrame.exists_coefficient`: the coefficient.
-/

open scoped Manifold ContDiff Topology Matrix ComplexConjugate
open Set Filter Function FloerAnalysis FloerAnalysis.TR HeegaardFloer StripCover RowProjection
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

/-- The coordinate of a vector as a linear map. -/
def coordMap (a : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) : (Fin 1 → ℂ) →L[ℝ] ℂ :=
  ((Complex.reCLM - ((a (fun _ => 1) 0).re / (a (fun _ => 1) 0).im) • Complex.imCLM).smulRight
      (1 : ℂ) + ((a (fun _ => 1) 0).im⁻¹ • Complex.imCLM).smulRight Complex.I).comp
    (ContinuousLinearMap.proj 0)

/-- Its value. -/
theorem coordMap_apply (a : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (v : Fin 1 → ℂ) :
    coordMap a v = lineCoord a v := by
  simp [coordMap, lineCoord, Complex.real_smul]
  ring

/-- The standard coordinate. -/
theorem lineCoord_I (v : Fin 1 → ℂ) :
    lineCoord (Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) v = v 0 := by
  simp [lineCoord, Complex.re_add_im]

/-- The derivative `∂_s + i ∂_t` of a function on the strip. -/
def dbar (f : ℝ × ℝ → ℂ) (y : ℝ × ℝ) : ℂ :=
  fderivWithin ℝ f strip y (1, 0) + Complex.I * fderivWithin ℝ f strip y (0, 1)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ}

namespace BranchedCharts

variable (C : BranchedCharts X ι g)

/-- The coordinates of a chart have unique derivatives. -/
theorem uniqueDiffOn_dom (k : ι) : UniqueDiffOn ℝ (C.dom k) := by
  obtain ⟨U, hU, hUd⟩ := C.exists_open_dom k
  rw [hUd, inter_comm]
  exact uniqueDiffOn_strip.inter hU

/-- The coordinates of a chart about a branch point are open. -/
theorem isOpen_dom {k : ι} (hk : k ∈ C.branched) : IsOpen (C.dom k) := by
  have h : (C.chart k).target = (C.chart k).region := by
    rw [(C.chart k).target_eq, inter_eq_left]
    exact (C.region_branched k hk).2.1.trans openStrip_subset_closedStrip
  rw [dom, h]
  exact (C.chart k).open_region.preimage equivRealProdCLM.symm.continuous

end BranchedCharts

variable {S S' : Linear.GluingSystem ι 1}

namespace BranchedSystem

variable (D : BranchedSystem X g S S')

/-- Near the branch points the operators are complex linear and kill the frame of the line. -/
def IsExact : Prop :=
  ∀ k ∈ D.branched, ∀ᶠ x in 𝓝 (equivRealProdCLM (D.center k)), ∀ c : ℂ,
    fderiv ℝ (fun z => lineFrame (D.lead k z)) x (1, 0) c +
      D.lead k x (fderiv ℝ (fun z => lineFrame (D.lead k z)) x (0, 1) c) +
      D.zeroth k x (lineFrame (D.lead k x) c) = 0

/-- Changes of coordinates are smooth. -/
theorem smooth_coords (k i : ι) :
    ContDiffOn ℝ ∞ (fun x => D.toBranchedCharts.coords i (D.toBranchedCharts.point k x))
      {x | x ∈ D.toBranchedCharts.dom k ∧
        D.toBranchedCharts.point k x ∈ (D.chart i).source} := by
  set T := (S'.glue k i).map
  have hT : ContDiffOn ℝ ∞ (holoMap T) (equivRealProdCLM.symm ⁻¹' T.source) :=
    equivRealProdCLM.contDiff.comp_contDiffOn
      ((((S'.glue k i).differentiableOn.contDiffOn T.open_source).restrict_scalars ℝ).comp
        equivRealProdCLM.symm.contDiff.contDiffOn fun _ h => h)
  exact (hT.mono fun x hx => (D.glue_map k i x hx.1 hx.2 _ (by simp)).1).congr
    fun x hx => ((D.glue_map k i x hx.1 hx.2 _ (by simp)).2).symm

end BranchedSystem

variable [DecidableEq ι] {D : BranchedSystem X g S S'}

namespace PushFrame

variable (F : PushFrame D)

/-- The term of order zero of the operator of a chart on readings. -/
def defect (k : ι) (x : ℝ × ℝ) : (Fin g → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  fderivWithin ℝ (F.reading k) (D.toBranchedCharts.dom k) x (1, 0) +
    (D.lead k x).comp (fderivWithin ℝ (F.reading k) (D.toBranchedCharts.dom k) x (0, 1)) +
    (D.zeroth k x).comp (F.reading k x)

/-- Its coordinate, as the value of a form on the strip. -/
def chartTerm (k : ι) (x : ℝ × ℝ) : (Fin g → ℂ) →L[ℝ] ℂ :=
  (conj (deriv (D.toBranchedCharts.read k) (equivRealProdCLM.symm x)))⁻¹ •
    (coordMap (D.shape k x)).comp (F.defect k x)

open Classical in
/-- **The prescribed values:** the terms of the charts averaged by the cut-off functions. -/
def target (k : ι) (x : ℝ × ℝ) : (Fin g → ℂ) →L[ℝ] ℂ :=
  ∑ i, if D.toBranchedCharts.point k x ∈ (D.chart i).source then
    ((D.psi i (D.toBranchedCharts.point k x) : ℂ) *
      D.factor k i (D.toBranchedCharts.point k x)) •
        F.chartTerm i (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x))
    else 0

/-- The prescribed values change by the factors. -/
theorem target_eq_factor_mul {k j : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (hj : D.toBranchedCharts.point k x ∈ (D.chart j).source) (c : Fin g → ℂ) :
    F.target k x c = D.factor k j (D.toBranchedCharts.point k x) *
      F.target j (D.toBranchedCharts.coords j (D.toBranchedCharts.point k x)) c := by
  rw [target, target, D.toBranchedCharts.point_coords hj]
  simp only [sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← D.factor_mul (D.toBranchedCharts.point_mem_source hx) hj hi]
    ring
  · simp

/-- The defects are smooth. -/
theorem smooth_defect (k : ι) : ContDiffOn ℝ ∞ (F.defect k) (D.toBranchedCharts.dom k) := by
  have hR := F.smooth_reading k
  have hd := hR.fderivWithin (D.toBranchedCharts.uniqueDiffOn_dom k) (m := ∞) le_rfl
  exact ((hd.clm_apply contDiffOn_const).add
    ((D.smooth_coeff k).1.clm_comp (hd.clm_apply contDiffOn_const))).add
      ((D.smooth_coeff k).2.clm_comp hR)

/-- The terms of the charts are smooth off the branch points. -/
theorem smooth_chartTerm (k : ι) :
    ContDiffOn ℝ ∞ (F.chartTerm k) (D.toBranchedCharts.regularDom k) := by
  have hd : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      conj (deriv (D.toBranchedCharts.read k) (equivRealProdCLM.symm x)) :=
    Complex.conjCLE.contDiff.comp ((((differentiableOn_univ.1
      ((D.toBranchedCharts.differentiable_read k).differentiableOn.deriv isOpen_univ)).contDiff
        ).restrict_scalars ℝ).comp equivRealProdCLM.symm.contDiff)
  refine contDiffOn_clm_apply.2 fun c => ?_
  simp only [chartTerm, smul_apply, ContinuousLinearMap.comp_apply, coordMap_apply, smul_eq_mul]
  exact (hd.contDiffOn.inv fun x hx => (map_ne_zero _).2
    (D.toBranchedCharts.deriv_read_ne_zero hx.2)).mul
    (contDiffOn_lineCoord ((D.smooth_shape k).mono fun x hx => hx.1)
      (((F.smooth_defect k).mono fun x hx => hx.1).clm_apply contDiffOn_const)
      fun x hx => D.shape_pos hx.1)

/-- The prescribed values are smooth off the branch points. -/
theorem smooth_target (k : ι) :
    ContDiffOn ℝ ∞ (F.target k) (D.toBranchedCharts.regularDom k) := by
  classical
  set C := D.toBranchedCharts
  refine ContDiffOn.sum fun i _ x hx => ?_
  have hc : ContinuousWithinAt (C.point k) (C.regularDom k) x :=
    (C.continuousOn_point k x hx.1).mono fun z hz => hz.1
  by_cases hi : C.point k x ∈ (D.chart i).source
  · set O : Set (ℝ × ℝ) := {z | z ∈ C.regularDom k ∧ C.point k z ∈ (D.chart i).source}
    have hO : O ∈ 𝓝[C.regularDom k] x := inter_mem self_mem_nhdsWithin
      (hc.preimage_mem_nhdsWithin ((D.chart i).open_source.mem_nhds hi))
    have hreg : MapsTo (fun z => C.coords i (C.point k z)) O (C.regularDom i) := fun z hz => by
      refine ⟨C.coords_mem_dom hz.2, fun hib h => ?_⟩
      simp only [BranchedCharts.coords, ContinuousLinearEquiv.symm_apply_apply] at h
      have hq : (D.chart i).invFun (D.center i) = C.point k z := by
        rw [← h, (D.chart i).left_inv' hz.2]
      by_cases hki : k = i
      · subst hki
        refine hz.1.2 hib ?_
        rwa [BranchedCharts.point, (D.chart k).right_inv' hz.1.1] at h
      · exact C.center_notMem hib hki (hq ▸ C.point_mem_source hz.1.1)
    have h1 : ContDiffOn ℝ ∞ (fun z => ((D.psi i (C.point k z) : ℂ) *
        D.factor k i (C.point k z)) • F.chartTerm i (C.coords i (C.point k z))) O :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((D.smooth_cut i k).1.mono fun z hz => hz.1.1)).mul
          ((D.smooth_factor k i).mono fun z hz => ⟨hz.1.1, hz.2⟩)).smul
        ((F.smooth_chartTerm i).comp ((D.smooth_coords k i).mono fun z hz => ⟨hz.1.1, hz.2⟩) hreg)
    exact ((h1.congr fun z hz => if_pos hz.2) x ⟨hx, hi⟩).mono_of_mem_nhdsWithin hO
  · have hnt : C.point k x ∉ tsupport (D.psi i) := fun h =>
      hi ((D.support_subset i).1 ⟨h, C.point_notMem hx.1⟩)
    refine (contDiffWithinAt_const (c := 0)).congr_of_eventuallyEq ?_ (if_neg hi)
    filter_upwards [hc.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hnt)] with z hz
    split_ifs
    · rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_mul]
      exact zero_smul ℂ (F.chartTerm i _)
    · rfl

/-- Where one chart has cut-off function one and the others are not seen, its term is the
prescribed value. -/
theorem target_eq_chartTerm {k : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (h1 : D.psi k (D.toBranchedCharts.point k x) = 1)
    (h0 : ∀ i ≠ k, D.toBranchedCharts.point k x ∈ (D.chart i).source →
      D.psi i (D.toBranchedCharts.point k x) = 0) :
    F.target k x = F.chartTerm k x := by
  rw [target, Finset.sum_eq_single k (fun i _ hi => ?_) (by simp),
    if_pos (D.toBranchedCharts.point_mem_source hx), h1,
    D.factor_self (D.toBranchedCharts.point_mem_source hx), D.toBranchedCharts.coords_point hx]
  · simp
  · split_ifs with h
    · rw [h0 i hi h, Complex.ofReal_zero, zero_mul]
      exact zero_smul ℂ (F.chartTerm i _)
    · rfl

/-- The values prescribed by the rows of a smooth coefficient at a section. -/
def frameTerm (n : D.Column) (y : ℝ × ℝ) : (Fin g → ℂ) →L[ℝ] ℂ :=
  ∑ j, dbar (fun z => F.frame z n j) y •
    (ContinuousLinearMap.proj j : (Fin g → ℂ) →L[ℝ] ℂ)

/-- **The prescribed values about a branch point** are polynomials in the coordinate. -/
theorem target_core {W : Set (ℝ × ℝ)} (M : D.toBranchedCharts.Sheets W) {k : M.centres}
    {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (hq : D.toBranchedCharts.point k x ∈ M.nbhd (.inr k))
    (hne : equivRealProdCLM.symm x ≠ D.center k)
    (hcut : |(holoMap (D.toBranchedCharts.read k) x).2| < D.toBranchedCharts.cut)
    (hex : ∀ c : ℂ, fderiv ℝ (fun z => lineFrame (D.lead k z)) x (1, 0) c +
      D.lead k x (fderiv ℝ (fun z => lineFrame (D.lead k z)) x (0, 1) c) +
      D.zeroth k x (lineFrame (D.lead k x) c) = 0) (c : Fin g → ℂ) :
    F.target k x c = ∑ l : Fin (D.toBranchedCharts.mult k),
      F.frameTerm ⟨k, l⟩ (holoMap (D.toBranchedCharts.read k) x) c *
        (equivRealProdCLM.symm x - D.center k) ^ (l : ℕ) := by
  have hk : (k : ι) ∈ D.branched := M.centres_subset k.2
  have hO := D.toBranchedCharts.isOpen_dom hk
  obtain ⟨h1, -, honly⟩ := M.core k _ hq
  rw [F.target_eq_chartTerm hx h1 fun i hi h => absurd h (honly i hi)]
  set T := holoMap (D.toBranchedCharts.read k)
  have hTd : ∀ z,
      HasFDerivAt T (planeMul (deriv (D.toBranchedCharts.read k) (equivRealProdCLM.symm z))) z :=
    fun z => hasFDerivAt_holoMap ((D.toBranchedCharts.differentiable_read k) _).hasDerivAt
  have hy : T x ∈ interior strip := by
    have hz : D.toBranchedCharts.read k (equivRealProdCLM.symm x) ∈ openStrip := by
      have hi : D.toBranchedCharts.point k x ∉ (𝓡∂ 2).boundary X := by
        rw [(D.chart k).mem_boundary_iff _ (D.toBranchedCharts.point_mem_source hx)]
        exact not_not_intro
          ((D.region_branched k hk).2.1
            ((D.chart k).mem_region (D.toBranchedCharts.point_mem_source hx)).1)
      rw [← D.toBranchedCharts.proj_point hx]
      exact D.toBranchedCharts.isStripMap.re_mem_Ioo hi
    show _ ∈ interior (Icc (0 : ℝ) 1 ×ˢ univ)
    rw [interior_prod_eq, interior_Icc, interior_univ]
    exact ⟨by simpa [T, holoMap, openStrip] using hz, trivial⟩
  -- the value near the point
  let p : Fin (D.toBranchedCharts.mult k) → ℝ × ℝ → ℂ := fun l z =>
    (equivRealProdCLM.symm z - D.center k) ^ (l : ℕ)
  let v : ℝ × ℝ → ℂ := fun z => ∑ l : Fin (D.toBranchedCharts.mult k), ∑ j,
    F.frame (T z) ⟨k, l⟩ j * p l z * c j
  have hnear : ∀ᶠ z in 𝓝 x, F.reading k z c = lineFrame (D.lead k z) (v z) := by
    filter_upwards [hO.mem_nhds hx, ((D.toBranchedCharts.continuousOn_point k).continuousAt
      (hO.mem_nhds hx)).preimage_mem_nhds ((M.nbhd_open _).mem_nhds hq),
      ((continuous_abs.comp continuous_snd).comp
        (D.toBranchedCharts.contDiff_holoMap_read k).continuous).continuousAt.eventually_lt
        continuousAt_const hcut] with z hz hzq hzc
    rw [reading_apply, D.shape_eq_lead (D.toBranchedCharts.blend_eq_zero hzc.le), value_apply,
      D.sum_row_core M hzq hz]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, p, T]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hfr : ∀ n j, HasFDerivAt (fun z => F.frame z n j)
      (fderivWithin ℝ (fun z => F.frame z n j) strip (T x)) (T x) := fun n j =>
    (((F.smooth n j).differentiableOn (by simp) _ (interior_subset hy)).hasFDerivWithinAt
      ).hasFDerivAt (mem_interior_iff_mem_nhds.1 hy)
  let P' : Fin (D.toBranchedCharts.mult k) → ℝ × ℝ →L[ℝ] ℂ := fun l =>
    ((ContinuousLinearMap.toSpanSingleton ℂ
      (((l : ℕ) : ℂ) * (equivRealProdCLM.symm x - D.center k) ^ ((l : ℕ) - 1))).restrictScalars
        ℝ).comp equivRealProdCLM.symm.toContinuousLinearMap
  have hp : ∀ l, HasFDerivAt (p l) (P' l) x := fun l => by
    have h : HasDerivAt (fun w : ℂ => (w - D.center k) ^ (l : ℕ))
        (((l : ℕ) : ℂ) * (equivRealProdCLM.symm x - D.center k) ^ ((l : ℕ) - 1))
        (equivRealProdCLM.symm x) := by
      simpa using ((hasDerivAt_id _).sub_const (D.center k)).fun_pow (l : ℕ)
    exact (h.hasFDerivAt.restrictScalars ℝ).comp x equivRealProdCLM.symm.hasFDerivAt
  obtain ⟨L, hv, hL⟩ : ∃ L, HasFDerivAt v L x ∧ L (1, 0) + Complex.I * L (0, 1) =
      conj (deriv (D.toBranchedCharts.read k) (equivRealProdCLM.symm x)) *
        ∑ l : Fin (D.toBranchedCharts.mult k), F.frameTerm ⟨k, l⟩ (T x) c * p l x := by
    refine ⟨_, HasFDerivAt.fun_sum fun l _ => HasFDerivAt.fun_sum fun j _ =>
      ((((hfr ⟨k, l⟩ j).comp x (hTd x)).mul (hp l)).mul_const (c j)), ?_⟩
    simp only [sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib, frameTerm, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    set U := fderivWithin ℝ (fun z => F.frame z ⟨k, l⟩ j) strip (T x) with hU
    have hsplit : ∀ a b : ℝ, U (a, b) = (a : ℂ) * U (1, 0) + (b : ℂ) * U (0, 1) := fun a b => by
      rw [show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by simp, map_add, map_smul, map_smul]
      simp [Complex.real_smul]
    simp only [dbar, ← hU, add_apply, ContinuousLinearMap.comp_apply, planeMul_apply, P',
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
      Complex.equivRealProdCLM_symm_apply, Function.comp_apply]
    set d := deriv (D.toBranchedCharts.read k) _
    rw [hsplit (1 * d.re - 0 * d.im), hsplit (0 * d.re - 1 * d.im)]
    apply Complex.ext <;> simp <;> ring
  have hΛ : DifferentiableAt ℝ (fun z => lineFrame (D.lead k z)) x := by
    refine (ContDiffOn.differentiableOn (n := ∞) ?_ (by simp) x hx).differentiableAt
      (hO.mem_nhds hx)
    refine contDiffOn_clm_apply.2 fun a => ?_
    simp only [lineFrame_apply]
    exact contDiffOn_const.add ((D.smooth_coeff k).1.clm_apply contDiffOn_const |>.const_smul _)
  have hR : DifferentiableAt ℝ (F.reading k) x :=
    (((F.smooth_reading k).differentiableOn (by simp)) x hx).differentiableAt (hO.mem_nhds hx)
  have hder : ∀ e, fderivWithin ℝ (F.reading k) (D.toBranchedCharts.dom k) x e c =
      lineFrame (D.lead k x) (L e) + fderiv ℝ (fun z => lineFrame (D.lead k z)) x e (v x) := by
    intro e
    have h := ((hΛ.hasFDerivAt.clm_apply hv).congr_of_eventuallyEq hnear).fderiv
    rw [(hR.hasFDerivAt.clm_apply (hasFDerivAt_const c x)).fderiv] at h
    have h' := congrArg (fun A : ℝ × ℝ →L[ℝ] (Fin 1 → ℂ) => A e) h
    rw [fderivWithin_of_isOpen hO hx]
    simpa using h'
  have hdef : F.defect k x c = lineFrame (D.lead k x) (L (1, 0) + Complex.I * L (0, 1)) := by
    simp only [defect, add_apply, ContinuousLinearMap.comp_apply, hder, map_add,
      hnear.self_of_nhds, apply_lineFrame (D.lead_sq k x hx)]
    linear_combination (norm := abel) hex (v x)
  have hd : deriv (D.toBranchedCharts.read k) (equivRealProdCLM.symm x) ≠ 0 :=
    D.toBranchedCharts.deriv_read_ne_zero fun _ => hne
  rw [chartTerm, smul_apply, ContinuousLinearMap.comp_apply, coordMap_apply, hdef,
    D.shape_eq_lead (D.toBranchedCharts.blend_eq_zero hcut.le),
    lineCoord_lineFrame (D.positive k x hx), hL,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).2 hd), one_mul]

/-- The term of a chart in which the frame is a fixed one turned by the speeds. -/
theorem chartTerm_end {E : Fin g → ι} {φ : Fin g → ℝ} {B : Matrix D.Column (Fin g) ℂ} {j : Fin g}
    {y : ℝ × ℝ} (hy : y ∈ D.toBranchedCharts.dom (E j)) (hE : E j ∉ D.branched)
    (hblend : D.toBranchedCharts.blend y = 1)
    (hzero : D.zeroth (E j) y = CR.diagTerm (fun _ _ => D.angle) (0, 0))
    (hval : ∀ᶠ z in 𝓝[D.toBranchedCharts.dom (E j)] y, D.toBranchedCharts.blend z = 1 ∧
      ∀ c, F.value (E j) z c = (F.frame z *ᵥ c) ⟨E j, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩)
    (hframe : ∀ᶠ z in 𝓝[D.toBranchedCharts.dom (E j)] y, ∀ n l, F.frame z n l =
      Complex.exp (((z.1 * (φ l - D.angle) : ℝ) : ℂ) * Complex.I) * B n l) (c : Fin g → ℂ) :
    F.chartTerm (E j) y c = (F.endFrame E y *ᵥ CR.diagTerm (fun l _ => φ l) (0, 0) c) j := by
  have hT : D.toBranchedCharts.read (E j) = id := if_neg hE
  have hshape : ∀ z, D.toBranchedCharts.blend z = 1 →
      D.shape (E j) z = Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := fun z hz => by
    simp [BranchedSystem.shape, holoMap, hT, hz,
      zero_smul ℝ (D.lead (E j) z)]
  set n : D.Column := ⟨E j, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩
  let G : ℝ × ℝ → Fin 1 → ℂ := fun z _ => ∑ l,
    Complex.exp (((z.1 * (φ l - D.angle) : ℝ) : ℂ) * Complex.I) * (B n l * c l)
  let G' : ℝ × ℝ →L[ℝ] ℂ := ∑ l, (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
    (Complex.exp (((y.1 * (φ l - D.angle) : ℝ) : ℂ) * Complex.I) *
      (((φ l - D.angle : ℝ) : ℂ) * Complex.I) * (B n l * c l))
  have hG : HasFDerivAt G (ContinuousLinearMap.pi fun _ => G') y := by
    refine hasFDerivAt_pi.2 fun _ => HasFDerivAt.fun_sum fun l _ => ?_
    have h : HasDerivAt (fun s : ℝ =>
        Complex.exp (((s * (φ l - D.angle) : ℝ) : ℂ) * Complex.I) * (B n l * c l))
        (Complex.exp (((y.1 * (φ l - D.angle) : ℝ) : ℂ) * Complex.I) *
          (((φ l - D.angle : ℝ) : ℂ) * Complex.I) * (B n l * c l)) y.1 :=
      ((((hasDerivAt_id y.1).mul_const (φ l - D.angle)).ofReal_comp.mul_const
        Complex.I).cexp.mul_const _).congr_deriv (by simp)
    exact (h.hasFDerivAt.comp y (hasFDerivAt_fst (𝕜 := ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun e => by simp)
  have hnear : (fun z => F.reading (E j) z c) =ᶠ[𝓝[D.toBranchedCharts.dom (E j)] y] G := by
    filter_upwards [hval, hframe] with z hz hzf
    funext i
    obtain rfl := Subsingleton.elim i 0
    rw [reading_apply, hshape z hz.1, hz.2, ← lineCoord_I (lineFrame _ _),
      lineCoord_lineFrame (by simp)]
    simp only [G, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ => by rw [hzf, mul_assoc]
  have hR := ((F.smooth_reading (E j)).differentiableOn (by simp) y hy)
  have hu := D.toBranchedCharts.uniqueDiffOn_dom (E j) y hy
  have hder : ∀ e, fderivWithin ℝ (F.reading (E j)) (D.toBranchedCharts.dom (E j)) y e c =
      fun _ => G' e := fun e => by
    have h1 := (hR.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const c y _)).fderivWithin hu
    have h2 := (hG.hasFDerivWithinAt.congr_of_eventuallyEq hnear
      (hnear.eq_of_nhdsWithin hy)).fderivWithin hu
    have h := congrArg (fun A : ℝ × ℝ →L[ℝ] (Fin 1 → ℂ) => A e) (h1.symm.trans h2)
    simpa [funext_iff] using h
  rw [chartTerm, hT, deriv_id, map_one, inv_one, one_smul, ContinuousLinearMap.comp_apply,
    coordMap_apply, hshape y hblend, lineCoord_I]
  simp only [defect, add_apply, ContinuousLinearMap.comp_apply, hder, hzero,
    hnear.eq_of_nhdsWithin hy, Pi.add_apply, CR.diagTerm_apply, G']
  have hzero' : (fun _ : Fin 1 => ∑ l : Fin g, ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (Complex.exp (((y.1 * (φ l - D.angle) : ℝ) : ℂ) * Complex.I) *
        (((φ l - D.angle : ℝ) : ℂ) * Complex.I) * (B n l * c l))) ((0 : ℝ), (1 : ℝ))) = 0 :=
    funext fun _ => Finset.sum_eq_zero fun l _ => by simp
  simp only [sum_apply] at hzero' ⊢
  rw [hzero', map_zero, Pi.zero_apply, add_zero]
  simp only [G, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', one_smul,
    endFrame, Matrix.of_apply, hframe.self_of_nhdsWithin hy]
  push_cast
  ring

variable [CompactSpace X]

omit [CompactSpace X] in
/-- **The prescribed values far up.** -/
theorem target_endTop {j : Fin g} {y : ℝ × ℝ} (hy : y ∈ strip) (ht : F.far < y.2)
    (c : Fin g → ℂ) : F.target (D.endTop j) y c =
      F.value (D.endTop j) y (CR.diagTerm (fun l _ => F.speedTop l) (0, 0) c) := by
  obtain ⟨hH, hT, hc⟩ := F.le_far
  obtain ⟨hd, hpsi, hother⟩ := D.end_top j (equivRealProdCLM.symm y)
    (BranchedCharts.symm_mem_closedStrip hy)
    (by simpa [Complex.equivRealProdCLM_symm_apply] using hH.trans ht.le)
  rw [F.target_eq_chartTerm (k := D.endTop j) hd hpsi fun i hi _ =>
    image_eq_zero_of_notMem_tsupport fun h => hother i hi (.inl h)]
  have hev : ∀ᶠ z in 𝓝[D.toBranchedCharts.dom (D.endTop j)] y, z ∈ strip ∧ F.far < z.2 :=
    eventually_nhdsWithin_of_forall (D.toBranchedCharts.dom_subset _) |>.and
      (eventually_nhdsWithin_of_eventually_nhds
        (continuousAt_const.eventually_lt continuous_snd.continuousAt ht))
  rw [F.chartTerm_end (E := D.endTop) (φ := F.speedTop) (B := F.top) hd (D.end_unbranched j).1
    (D.toBranchedCharts.blend_eq_one ((hc.trans ht.le).trans (le_abs_self _)))
    (D.coeff_top j y hy (hH.trans ht.le)).2
    (hev.mono fun z hz => ⟨D.toBranchedCharts.blend_eq_one
      ((hc.trans hz.2.le).trans (le_abs_self _)),
      F.value_endTop hz.1 (hH.trans hz.2.le)⟩)
    (hev.mono fun z hz => F.frame_top z hz.1 (hT.trans hz.2.le)),
    F.value_endTop hy (hH.trans ht.le)]
  rfl

omit [CompactSpace X] in
/-- **The prescribed values far down.** -/
theorem target_endBot {j : Fin g} {y : ℝ × ℝ} (hy : y ∈ strip) (ht : y.2 < -F.far)
    (c : Fin g → ℂ) : F.target (D.endBot j) y c =
      F.value (D.endBot j) y (CR.diagTerm (fun l _ => F.speedBot l) (0, 0) c) := by
  obtain ⟨hH, hT, hc⟩ := F.le_far
  obtain ⟨hd, hpsi, hother⟩ := D.end_bot j (equivRealProdCLM.symm y)
    (BranchedCharts.symm_mem_closedStrip hy)
    (by simpa [Complex.equivRealProdCLM_symm_apply] using ht.le.trans (neg_le_neg hH))
  rw [F.target_eq_chartTerm (k := D.endBot j) hd hpsi fun i hi _ =>
    image_eq_zero_of_notMem_tsupport fun h => hother i hi (.inl h)]
  have hev : ∀ᶠ z in 𝓝[D.toBranchedCharts.dom (D.endBot j)] y, z ∈ strip ∧ z.2 < -F.far :=
    eventually_nhdsWithin_of_forall (D.toBranchedCharts.dom_subset _) |>.and
      (eventually_nhdsWithin_of_eventually_nhds
        (continuous_snd.continuousAt.eventually_lt continuousAt_const ht))
  have hab : ∀ z : ℝ × ℝ, z.2 < -F.far → D.toBranchedCharts.cut + 1 ≤ |z.2| := fun z hz => by
    linarith [neg_le_abs z.2]
  rw [F.chartTerm_end (E := D.endBot) (φ := F.speedBot) (B := F.bot) hd (D.end_unbranched j).2
    (D.toBranchedCharts.blend_eq_one (hab y ht))
    (D.coeff_bot j y hy (ht.le.trans (neg_le_neg hH))).2
    (hev.mono fun z hz => ⟨D.toBranchedCharts.blend_eq_one (hab z hz.2),
      F.value_endBot hz.1 (hz.2.le.trans (neg_le_neg hH))⟩)
    (hev.mono fun z hz => F.frame_bot z hz.1 (hz.2.le.trans (neg_le_neg hT))),
    F.value_endBot hy (ht.le.trans (neg_le_neg hH))]
  rfl

/-- **The coefficient** with the prescribed values, `i` times the speeds far up and down. -/
theorem exists_coefficient (hex : D.IsExact) :
    ∃ A : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ), ContDiffOn ℝ ∞ A strip ∧
      (∀ k, ∀ x ∈ D.toBranchedCharts.dom k,
        holoMap (D.toBranchedCharts.read k) x ∉ D.toBranchedCharts.sing → ∀ c,
          F.value k x (A (holoMap (D.toBranchedCharts.read k) x) c) = F.target k x c) ∧
      (∀ y ∈ strip, F.far < y.2 → A y = CR.diagTerm (fun l _ => F.speedTop l) (0, 0)) ∧
      ∀ y ∈ strip, y.2 < -F.far → A y = CR.diagTerm (fun l _ => F.speedBot l) (0, 0) := by
  classical
  set C := D.toBranchedCharts
  let P : ℝ × ℝ → ((Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) → Prop := fun y A =>
    ∀ k, ∀ x ∈ C.dom k, holoMap (C.read k) x = y → ∀ c, F.value k x (A c) = F.target k x c
  have huniq : ∀ y ∈ strip, y ∉ C.sing → ∀ A A', P y A → P y A' → A = A' :=
    fun y hy hys A A' hA hA' => ContinuousLinearMap.ext fun c => sub_eq_zero.1
      (F.eq_zero_of_value hy hys fun k x hx he => by
        rw [map_sub, hA k x hx he, hA' k x hx he, sub_self])
  suffices hloc : ∀ y₀ ∈ strip, ∃ W, IsOpen W ∧ y₀ ∈ W ∧
      ∃ f : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ), ContDiffOn ℝ ∞ f (W ∩ strip) ∧
        ∀ y ∈ W ∩ (strip ∩ (↑C.sing : Set (ℝ × ℝ))ᶜ), P y (f y) by
    obtain ⟨A, hAs, hA⟩ := DenseGlue.exists_contDiffOn (n := ∞) (S := strip)
      (D := (↑C.sing : Set (ℝ × ℝ))ᶜ) C.strip_subset_closure_regular P
      (fun y hy => huniq y hy.1 hy.2) hloc
    have hfin : ∀ (φ : Fin g → ℝ) (E : Fin g → ι), ∀ y ∈ strip, y ∉ C.sing →
        (∀ q ∈ C.fibre (equivRealProdCLM.symm y), ∃ j, q ∈ (D.chart (E j)).source) →
        (∀ j c, E j ∉ D.branched ∧
          F.target (E j) y c = F.value (E j) y (CR.diagTerm (fun l _ => φ l) (0, 0) c)) →
        A y = CR.diagTerm (fun l _ => φ l) (0, 0) := by
      intro φ E y hy hys hcov hE
      refine huniq y hy hys _ _ (hA y ⟨hy, hys⟩) fun k x hx he c => ?_
      obtain ⟨j, hj⟩ := hcov _ (he ▸ C.point_mem_fibre hx)
      have hc : C.coords (E j) (C.point k x) = y := by
        have h := C.holoMap_read_coords hx hj
        rw [he, holoMap, BranchedCharts.read, if_neg (hE j c).1, id,
          ContinuousLinearEquiv.apply_symm_apply] at h
        exact h
      rw [F.value_eq_factor_mul hx hj, F.target_eq_factor_mul hx hj, hc, (hE j c).2]
    have hsing : ∀ y : ℝ × ℝ, D.height ≤ |y.2| → y ∉ C.sing := fun y hy h => by
      obtain ⟨k, hk, he⟩ := Finset.mem_image.1 h
      rw [← he] at hy
      exact (D.value_lt k hk).not_ge (by simpa using hy)
    obtain ⟨hH, -, -⟩ := F.le_far
    refine ⟨A, hAs, fun k x hx hs c => hA _ ⟨C.holoMap_read_mem hx, hs⟩ k x hx rfl c,
      fun y hy ht => ?_, fun y hy ht => ?_⟩
    · refine hfin F.speedTop D.endTop y hy (hsing y ((hH.trans ht.le).trans (le_abs_self _)))
        (fun q hq => (D.end_covers q hq.1).1 ?_)
        fun j c => ⟨(D.end_unbranched j).1, F.target_endTop hy ht c⟩
      rw [hq.2]
      simpa [Complex.equivRealProdCLM_symm_apply] using hH.trans ht.le
    · refine hfin F.speedBot D.endBot y hy
        (hsing y (by linarith [neg_le_abs y.2]))
        (fun q hq => (D.end_covers q hq.1).2 ?_)
        fun j c => ⟨(D.end_unbranched j).2, F.target_endBot hy ht c⟩
      rw [hq.2]
      simpa [Complex.equivRealProdCLM_symm_apply] using ht.le.trans (neg_le_neg hH)
  intro y₀ hy₀
  obtain ⟨W, hyW, M, hM⟩ := C.exists_sheetsAt hy₀
  -- near the point the roots about its branch points are where the operators are exact
  let G : Set (ℝ × ℝ) := {y | ∀ k : M.centres, |y.2| < C.cut ∧ ∀ z, C.read k z =
    equivRealProdCLM.symm y → ∀ c : ℂ,
      fderiv ℝ (fun z => lineFrame (D.lead k z)) (equivRealProdCLM z) (1, 0) c +
        D.lead k (equivRealProdCLM z)
          (fderiv ℝ (fun z => lineFrame (D.lead k z)) (equivRealProdCLM z) (0, 1) c) +
        D.zeroth k (equivRealProdCLM z) (lineFrame (D.lead k (equivRealProdCLM z)) c) = 0}
  have hG : G ∈ 𝓝 y₀ := by
    refine Filter.eventually_all.2 fun k => ?_
    have hk := M.centres_subset k.2
    have hv := hM k k.2
    refine Filter.Eventually.and ((continuous_snd.abs.continuousAt).eventually_lt
      continuousAt_const ?_) ?_
    · have h := (D.value_lt k hk).trans
        ((le_max_left C.height 0).trans_lt C.lt_cut)
      rw [hv] at h
      simpa [Complex.equivRealProdCLM_symm_apply] using h
    · have h := C.eventually_roots hk
        ((equivRealProdCLM.continuous.tendsto _).eventually (hex k hk))
      rw [hv] at h
      exact (equivRealProdCLM.symm.continuous.tendsto y₀).eventually h
  obtain ⟨V, hVG, hV, hyV⟩ := mem_nhds_iff.1 hG
  let u : ℝ × ℝ → Fin M.count ⊕ (Σ k : M.centres, Fin (C.mult k)) → (Fin g → ℂ) →L[ℝ] ℂ :=
    fun y => Sum.elim (fun j => F.target (M.sheetChart j) (M.sheet j y))
      fun kl => F.frameTerm ⟨kl.1, kl.2⟩ y
  let f : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) := fun y =>
    ((Matrix.toLin' (colSolve (F.frame y) * rowSolve (D.sheetMatrix M y))
      ).toContinuousLinearMap.restrictScalars ℝ).comp (ContinuousLinearMap.pi (u y))
  have hf : ∀ y c, f y c = F.solve M y fun a => u y a c := fun y c => by
    rw [solve, Matrix.mulVec_mulVec]
    rfl
  refine ⟨W ∩ V, M.isOpen.inter hV, ⟨hyW, hyV⟩, f, ?_, fun y hy k x hx he c => ?_⟩
  · refine contDiffOn_clm_apply.2 fun c => ?_
    simp only [hf]
    refine F.smooth_solve M (f := fun y => y) contDiffOn_id (fun y hy => ⟨hy.1.1, hy.2⟩)
      fun a => ?_
    rcases a with j | kl
    · exact (((F.smooth_target _).clm_apply contDiffOn_const).comp (M.smooth j)
        fun y hy => ⟨(M.sheet_mem j y hy).1, (M.sheet_mem j y hy).2.2.2⟩).mono
          fun y hy => ⟨hy.1.1, hy.2⟩
    · simp only [u, Sum.elim_inr, frameTerm, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, dbar]
      refine ContDiffOn.sum fun j _ => ContDiffOn.mul ?_ contDiffOn_const
      have hd := (F.smooth ⟨kl.1, kl.2⟩ j).fderivWithin uniqueDiffOn_strip (m := ∞) le_rfl
      exact ((hd.clm_apply contDiffOn_const).add
        (contDiffOn_const.mul (hd.clm_apply contDiffOn_const))).mono fun y hy => hy.2
  rw [hf]
  rcases F.value_solve M ⟨hy.1.1, hy.2.1⟩ hx he fun a => u y a c with
    ⟨j, hj, hval⟩ | ⟨k', hk', hq, hval⟩
  · obtain ⟨hd, -, -, -⟩ := M.sheet_mem j y ⟨hy.1.1, hy.2.1⟩
    have hsrc : C.point k x ∈ (D.chart (M.sheetChart j)).source :=
      hj ▸ C.point_mem_source hd
    rw [hval, F.target_eq_factor_mul hx hsrc, hj, C.coords_point hd]
    rfl
  · subst hk'
    obtain ⟨hcut, hexact⟩ := hVG hy.1.2 k'
    rw [hval, F.target_core M hx hq (fun h => hy.2.2 ?_) (he.symm ▸ hcut) ?_, he]
    · rfl
    · have h := hexact (equivRealProdCLM.symm x)
        (by rw [← he, holoMap, ContinuousLinearEquiv.symm_apply_apply])
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
    · refine Finset.mem_image.2 ⟨k', M.centres_subset k'.2, ?_⟩
      rw [← he, holoMap, h, BranchedCharts.read, if_pos (M.centres_subset k'.2), powerMap,
        sub_self, zero_pow (by have := (C.nondegenerate k' (M.centres_subset k'.2)).1; omega),
        mul_zero, add_zero]

end PushFrame

end BorderedFloer.Strips.Index
