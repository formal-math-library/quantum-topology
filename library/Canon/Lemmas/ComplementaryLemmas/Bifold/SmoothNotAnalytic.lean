/-
Bifolds and their metrics are smooth, and need not be analytic.
-/
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bifolds are smooth, not analytic

The charts of a bifold, the changes between them and its metrics are smooth, and nothing more is
asked.  Space without singular points has an atlas which contains the identity and a shear by a
smooth function that is not analytic, and a smooth metric that is not analytic.  So has space with
a singular line, for the metrics.

## Main results

* `ComplementaryLemmas.Bifold.exists_atlas_shear`: an atlas with a chart that is not analytic.
* `ComplementaryLemmas.Bifold.exists_metric_not_analytic`: a metric that is not analytic.
-/

noncomputable section

namespace ComplementaryLemmas.Bifold

open InstantonWeb InstantonWeb.FlatModel
open scoped Manifold ContDiff Matrix Topology
open Set Filter

/-- The shear of space that moves the plane at the height `x₀` by `c` times a function of `x₀`
which is smooth but not analytic. -/
def shear (c : ℝ) (x : Coord 3) : Coord 3 :=
  pt (x 0) (x 1 + c * expNegInvGlue (x 0)) (x 2)

theorem shear_shear (c d : ℝ) (x : Coord 3) : shear c (shear d x) = shear (c + d) x :=
  coord_ext fun k => by fin_cases k <;> simp [shear]; ring

theorem shear_zero (x : Coord 3) : shear 0 x = x :=
  coord_ext fun k => by fin_cases k <;> simp [shear]

theorem contDiff_shear (c : ℝ) : ContDiff ℝ ∞ (shear c) := by
  have h : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : Coord 3 => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  exacts [h 0, (h 1).add (contDiff_const.mul (expNegInvGlue.contDiff.comp (h 0))), h 2]

/-- A shear is a homeomorphism of space. -/
def shearHomeomorph (c : ℝ) : Coord 3 ≃ₜ Coord 3 where
  toFun := shear c
  invFun := shear (-c)
  left_inv x := by rw [shear_shear, neg_add_cancel, shear_zero]
  right_inv x := by rw [shear_shear, add_neg_cancel, shear_zero]
  continuous_toFun := (contDiff_shear c).continuous
  continuous_invFun := (contDiff_shear (-c)).continuous

theorem bijective_fderiv_shear (c : ℝ) (x : Coord 3) :
    Function.Bijective (fderiv ℝ (shear c) x) := by
  have hd : ∀ c x, DifferentiableAt ℝ (shear c) x := fun c x =>
    (contDiff_shear c).differentiable (by simp) x
  have key : ∀ c x, (fderiv ℝ (shear (-c)) (shear c x)).comp (fderiv ℝ (shear c) x) =
      ContinuousLinearMap.id ℝ (Coord 3) := fun c x => by
    rw [← fderiv_comp x (hd _ _) (hd _ _), ← fderiv_id (𝕜 := ℝ) (x := x)]
    congr 1
    exact funext fun y => by
      rw [Function.comp_apply, shear_shear, neg_add_cancel, shear_zero]; rfl
  have inj : Function.Injective (fderiv ℝ (shear c) x) :=
    Function.LeftInverse.injective fun v => DFunLike.congr_fun (key c x) v
  exact ⟨inj, (fderiv ℝ (shear c) x).toLinearMap.injective_iff_surjective.1 inj⟩

/-- Space without singular points, with all the shears for charts. -/
def shearAtlas : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) ∅ where
  Index := ℝ
  axes _ := ∅
  card_axes _ := by simp
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart := shear
  continuousOn_chart c := (contDiff_shear c).continuous.continuousOn
  isOpen_image c U hU _ := (shearHomeomorph c).isOpenMap U hU
  chart_eq_iff c x _ y _ := by
    refine ⟨fun h => ⟨1, one_mem_signGroup _, ?_⟩, ?_⟩
    · simpa using ((shearHomeomorph c).injective h).symm
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨0, p, mem_univ _, shear_zero p⟩
  contMDiffAt_chart c _ _ _ := contMDiffAt_iff_contDiffAt.2 (contDiff_shear c).contDiffAt
  bijective_mfderiv c x _ _ := by
    rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_shear c x
  exists_lift c d x _ y _ h := by
    refine ⟨univ, shear (c - d), isOpen_univ, mem_univ _, subset_rfl, ?_, fun _ _ => mem_univ _,
      (contDiff_shear _).contDiffOn, fun r _ => ?_⟩
    · refine (shearHomeomorph d).injective ?_
      change shear d (shear (c - d) x) = shear d y
      rw [shear_shear, add_sub_cancel, h]
    · rw [shear_shear, add_sub_cancel]

/-- The charts of a bifold are smooth, not more: the identity and a shear by a function that is not
analytic are charts of one atlas of space. -/
theorem exists_atlas_shear :
    ∃ (A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) ∅) (i j : A.Index),
      A.domain i = univ ∧ A.domain j = univ ∧ A.chart i = id ∧
        A.chart j = fun x => pt (x 0) (x 1 + expNegInvGlue (x 0)) (x 2) :=
  ⟨shearAtlas, (0 : ℝ), (1 : ℝ), rfl, rfl, funext shear_zero, funext fun x => by
    change shear 1 x = _
    rw [shear, one_mul]⟩

/-- The metrics of a bifold are smooth, not more: the flat metric of space times a positive smooth
function that is not analytic is one. -/
theorem exists_metric_not_analytic :
    ∃ g : BifoldMetric (smoothAtlas 3),
      (∀ x, g.gram () x = (1 + expNegInvGlue (x 0)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
        ¬ AnalyticAt ℝ (fun x => g.gram () x 0 0) 0 := by
  have hp : ∀ t, 0 < 1 + expNegInvGlue t := fun t => by linarith [expNegInvGlue.nonneg t]
  refine ⟨{ gram := fun _ x => (1 + expNegInvGlue (x 0)) • 1
            contDiffOn_gram := fun _ μ ν => ?_
            posDef_gram := fun _ x _ => Matrix.PosDef.one.smul (hp _)
            gram_lift := fun i j U ψ hl r hr => ?_ }, fun _ => rfl, fun h => ?_⟩
  · have h0 : ContDiff ℝ ∞ fun x : Coord 3 => x 0 :=
      contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := 0)
    exact ((contDiff_const.add (expNegInvGlue.contDiff.comp h0)).mul contDiff_const).contDiffOn
  · obtain ⟨e, he⟩ := smoothAtlas_lift hl hr
    have : jacobian ψ r = 1 := by
      rw [← jacobian_id r]; ext a b; simp [jacobian, e.fderiv_eq]
    simp [this, he]
  · refine expNegInvGlue.not_analyticAt_zero ?_
    have hl : AnalyticAt ℝ (fun t : ℝ => t • pt 1 0 0) 0 := analyticAt_id.smul analyticAt_const
    have hg : AnalyticAt ℝ (fun x : Coord 3 => expNegInvGlue (x 0)) 0 :=
      (h.sub (analyticAt_const (v := (1 : ℝ)))).congr (Eventually.of_forall fun x => by simp)
    exact (hg.comp_of_eq hl (zero_smul ℝ _)).congr (Eventually.of_forall fun t => by simp)

end ComplementaryLemmas.Bifold

end
