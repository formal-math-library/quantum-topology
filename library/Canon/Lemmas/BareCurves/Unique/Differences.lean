/-
Differences of maps with complex tangent planes, in coordinates.
-/
import Canon.Lemmas.BareCurves.Unique.Planes
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Differences of maps with complex tangent planes

Two maps of a half plane that tend to `u` with their first derivatives, and whose tangent planes are
complex for the same structures, have a difference that solves the linearised equation up to tangent
vectors of `u` and small terms. The difference may be taken in other coordinates of the space.

## Main results

* `BareCurves.isLittleO_coordinates`: differences in other coordinates, with their derivatives.
* `BareCurves.isLittleO_of_charts`: the equation for the difference.
-/

open Asymptotics Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {T P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter T} {H : Set P} {y₀ : P}
  {v w : T → P → E} {x₀ : E} {U : P →L[ℝ] E} {G : E → F} {A : P → F →L[ℝ] E} {u : P → E}

/-- **Differences of values.** -/
theorem isLittleO_sub_of_tendsto {𝓕 : Filter T} {v w : T → E} (hG : ContDiffAt ℝ ∞ G x₀)
    (hv : Tendsto v 𝓕 (𝓝 x₀)) (hw : Tendsto w 𝓕 (𝓝 x₀)) :
    (fun q => G (w q) - G (v q) - fderiv ℝ G x₀ (w q - v q)) =o[𝓕] fun q => w q - v q :=
  (((hG.of_le (m := 1) (by norm_cast)).hasStrictFDerivAt (by norm_num)).isLittleO).comp_tendsto
    (hw.prodMk_nhds hv)

/-- **Differences of values** of a family of functions. -/
theorem isLittleO_sub_family {𝓕 : Filter T} {e : T → P} {e₀ : P} {v w : T → E} {S : P × E → F}
    (hS : ContDiffAt ℝ ∞ S (e₀, x₀)) (he : Tendsto e 𝓕 (𝓝 e₀)) (hv : Tendsto v 𝓕 (𝓝 x₀))
    (hw : Tendsto w 𝓕 (𝓝 x₀)) :
    (fun q => S (e q, w q) - S (e q, v q) - fderiv ℝ (fun z => S (e₀, z)) x₀ (w q - v q)) =o[𝓕]
      fun q => w q - v q := by
  have h1 := (hS.of_le (m := 1) (by norm_cast)).hasStrictFDerivAt (by norm_num)
  have h2 : fderiv ℝ (fun z => S (e₀, z)) x₀ = (fderiv ℝ S (e₀, x₀)).comp (.inr ℝ P E) :=
    (h1.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right e₀ x₀)).fderiv
  refine ((h1.isLittleO.comp_tendsto ((he.prodMk_nhds hw).prodMk_nhds
    (he.prodMk_nhds hv))).congr_left fun q => ?_).trans_isBigO
      (.of_bound 1 (.of_forall fun q => ?_))
  · simp only [Function.comp_apply, Prod.mk_sub_mk, sub_self, h2, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
  · simp [Prod.norm_def]

/-- **Coordinates of differences.** -/
theorem isLittleO_apply_sub {𝓕 : Filter T} {A : T → F →L[ℝ] E} {A₀ : F →L[ℝ] E} {v w : T → E}
    (hA : Tendsto A 𝓕 (𝓝 A₀)) (hG : ContDiffAt ℝ ∞ G x₀) (hAG : ∀ e, A₀ (fderiv ℝ G x₀ e) = e)
    (hv : Tendsto v 𝓕 (𝓝 x₀)) (hw : Tendsto w 𝓕 (𝓝 x₀)) :
    (fun q => A q (G (w q) - G (v q)) - (w q - v q)) =o[𝓕] fun q => w q - v q := by
  have h1 := isLittleO_of_tendsto_left isBoundedBilinearMap_apply hA
    (isLittleO_sub_of_tendsto hG hv hw).norm_right
  have h2 : Tendsto (fun q => (A q).comp (fderiv ℝ G x₀) - .id ℝ E) 𝓕 (𝓝 0) := by
    have h3 := ((isBoundedBilinearMap_comp.continuous.tendsto (A₀, fderiv ℝ G x₀)).comp
      (hA.prodMk_nhds tendsto_const_nhds)).sub (tendsto_const_nhds (x := .id ℝ E))
    rwa [show A₀.comp (fderiv ℝ G x₀) = .id ℝ E from ContinuousLinearMap.ext hAG, sub_self] at h3
  refine (h1.add (isLittleO_of_tendsto_zero_left isBoundedBilinearMap_apply h2
    (isBigO_refl (fun q => w q - v q) 𝓕).norm_right)).of_norm_right.congr_left fun q => ?_
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub]
  abel

/-- Coordinates of differences, with their derivatives. -/
theorem isLittleO_coordinates (hH : UniqueDiffOn ℝ H) (hy₀ : y₀ ∈ H)
    (hv : TendstoDeriv l H y₀ v x₀ U) (hw : TendstoDeriv l H y₀ w x₀ U)
    (hG : ContDiffAt ℝ ∞ G x₀) (hA : ∀ᶠ y in 𝓝[H] y₀, ContDiffWithinAt ℝ ∞ A H y)
    (hu : ContDiffWithinAt ℝ ∞ u H y₀) (hu₀ : u y₀ = x₀) (hU : fderivWithin ℝ u H y₀ = U)
    (hAG : ∀ᶠ y in 𝓝[H] y₀, ∀ e, A y (fderiv ℝ G (u y) e) = e) :
    (fun q : T × P => A q.2 (G (w q.1 q.2) - G (v q.1 q.2)) - (w q.1 q.2 - v q.1 q.2))
      =o[l ×ˢ 𝓝[H] y₀] (fun q => w q.1 q.2 - v q.1 q.2) ∧
    (fun q : T × P => fderivWithin ℝ (fun y => A y (G (w q.1 y) - G (v q.1 y))) H q.2 -
      (fderivWithin ℝ (w q.1) H q.2 - fderivWithin ℝ (v q.1) H q.2))
        =o[l ×ˢ 𝓝[H] y₀] fun q => ‖w q.1 q.2 - v q.1 q.2‖ +
          ‖fderivWithin ℝ (w q.1) H q.2 - fderivWithin ℝ (v q.1) H q.2‖ := by
  set δ : T × P → E := fun q => w q.1 q.2 - v q.1 q.2
  set Δ : T × P → P →L[ℝ] E := fun q => fderivWithin ℝ (w q.1) H q.2 - fderivWithin ℝ (v q.1) H q.2
  set G₁ := fderiv ℝ G x₀
  set G₂ := fderiv ℝ (fderiv ℝ G) x₀
  set A₁ := fderivWithin ℝ A H y₀
  have hG' : ContDiffAt ℝ ∞ (fderiv ℝ G) x₀ := hG.fderiv_right (by simp)
  have hA' := tendstoDeriv_const (l := l) hH hy₀ hA
  have h1 : (fun q : T × P => G (w q.1 q.2) - G (v q.1 q.2) - G₁ (δ q)) =o[l ×ˢ 𝓝[H] y₀]
    fun q => ‖δ q‖ := (isLittleO_sub_of_tendsto hG hv.tendsto hw.tendsto).norm_right
  have h2 : (fun q : T × P => fderiv ℝ G (w q.1 q.2) - fderiv ℝ G (v q.1 q.2) - G₂ (δ q))
    =o[l ×ˢ 𝓝[H] y₀] fun q => ‖δ q‖ :=
      (isLittleO_sub_of_tendsto hG' hv.tendsto hw.tendsto).norm_right
  have hA₀ : (A y₀).comp G₁ = .id ℝ E := ContinuousLinearMap.ext fun e => by
    have h3 := hAG.self_of_nhdsWithin hy₀ e
    rwa [hu₀] at h3
  have hA₁ (e : E) (h : P) : A₁ h (G₁ e) + A y₀ (G₂ e (U h)) = 0 := by
    have h3 := (hA.self_of_nhdsWithin hy₀).differentiableWithinAt (by simp) |>.hasFDerivWithinAt
    have h4 := (hu.differentiableWithinAt (by simp)).hasFDerivWithinAt
    rw [hU] at h4
    have h5 : HasFDerivAt (fderiv ℝ G) G₂ (u y₀) := by
      rw [hu₀]
      exact (hG'.differentiableAt (by simp)).hasFDerivAt
    have h6 := h3.clm_apply ((h5.comp_hasFDerivWithinAt y₀ h4).clm_apply
      (hasFDerivWithinAt_const e y₀ H))
    have h7 := (hH y₀ hy₀).eq h6 ((hasFDerivWithinAt_const e y₀ H).congr_of_eventuallyEq
      (hAG.mono fun y hy => hy e) (hAG.self_of_nhdsWithin hy₀ e))
    have h8 := congrArg (fun L : P →L[ℝ] E => L h) h7
    have h9 := (hG.isSymmSndFDerivAt (by simpa using by norm_cast)).eq (U h) e
    simp only [Function.comp_apply, hu₀, ContinuousLinearMap.comp_zero, zero_add, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, zero_apply] at h8
    rw [add_comm, ← h9]
    exact h8
  refine ⟨isLittleO_apply_sub hA'.tendsto hG (ContinuousLinearMap.ext_iff.1 hA₀) hv.tendsto
    hw.tendsto, ?_⟩
  set g : T × P → ℝ := fun q => ‖δ q‖ + ‖Δ q‖
  have hδ : δ =O[l ×ˢ 𝓝[H] y₀] g := .of_bound 1 (.of_forall fun q => by
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_right (norm_nonneg _))
  have hΔ : Δ =O[l ×ˢ 𝓝[H] y₀] g := .of_bound 1 (.of_forall fun q => by
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (norm_nonneg _))
  have hG₁ : (fun q => G₁ (δ q)) =O[l ×ˢ 𝓝[H] y₀] g := (G₁.isBigO_comp δ _).trans hδ
  have hG₂ : (fun q => G₂ (δ q)) =O[l ×ˢ 𝓝[H] y₀] g := (G₂.isBigO_comp δ _).trans hδ
  replace h1 := h1.trans_isBigO hδ.norm_left
  replace h2 := h2.trans_isBigO hδ.norm_left
  have hd := (hG.of_le (m := 1) (by norm_cast)).eventually (by simp)
  -- the derivative
  have h3 : ∀ᶠ q : T × P in l ×ˢ 𝓝[H] y₀,
      fderivWithin ℝ (fun y => A y (G (w q.1 y) - G (v q.1 y))) H q.2 =
        (A q.2).comp ((fderiv ℝ G (w q.1 q.2)).comp (fderivWithin ℝ (w q.1) H q.2) -
          (fderiv ℝ G (v q.1 q.2)).comp (fderivWithin ℝ (v q.1) H q.2)) +
            (fderivWithin ℝ A H q.2).flip (G (w q.1 q.2) - G (v q.1 q.2)) := by
    filter_upwards [hA.prod_inr _, hv.contDiffWithinAt, hw.contDiffWithinAt,
      hv.tendsto.eventually hd, hw.tendsto.eventually hd,
      tendsto_snd.eventually self_mem_nhdsWithin] with q h3 h4 h5 h6 h7 h8
    exact ((h3.differentiableWithinAt (by simp)).hasFDerivWithinAt.clm_apply
      (((h7.differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt q.2
        (h5.differentiableWithinAt (by simp)).hasFDerivWithinAt).sub
          ((h6.differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt q.2
            (h4.differentiableWithinAt (by simp)).hasFDerivWithinAt))).fderivWithin (hH _ h8)
  have hAq := hA'.tendsto
  have hvq := hv.tendsto_fderivWithin
  have hflip : Tendsto (fun q : T × P => (fderivWithin ℝ A H q.2).flip) (l ×ˢ 𝓝[H] y₀)
      (𝓝 A₁.flip) := ((ContinuousLinearMap.flipₗᵢ ℝ P F E).continuous.tendsto A₁).comp
    hA'.tendsto_fderivWithin
  have t1 : Tendsto (fun q : T × P => (A q.2).comp (fderiv ℝ G (w q.1 q.2)) - .id ℝ E)
      (l ×ˢ 𝓝[H] y₀) (𝓝 0) := by
    have h5 := ((isBoundedBilinearMap_comp.continuous.tendsto (A y₀, G₁)).comp
      (hAq.prodMk_nhds (hG'.continuousAt.tendsto.comp hw.tendsto))).sub
        (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ E))
    rwa [hA₀, sub_self] at h5
  have t2 := isLittleO_of_tendsto_left isBoundedBilinearMap_comp hAq
    (isLittleO_of_tendsto_right isBoundedBilinearMap_comp h2 hvq)
  have t3 := isLittleO_of_tendsto_left isBoundedBilinearMap_comp hAq
    (isLittleO_of_tendsto_zero_right isBoundedBilinearMap_comp hG₂
      (by simpa using hvq.sub (tendsto_const_nhds (x := U))))
  have t4 := isLittleO_of_tendsto_zero_left isBoundedBilinearMap_comp
    (by simpa using hAq.sub (tendsto_const_nhds (x := A y₀)))
    (isBigO_of_tendsto_right isBoundedBilinearMap_comp hG₂ (tendsto_const_nhds (x := U)))
  have t5 := isLittleO_of_tendsto_left (V := F →L[ℝ] P →L[ℝ] E) isBoundedBilinearMap_apply
    hflip h1
  have t6 := isLittleO_of_tendsto_zero_left (V := F →L[ℝ] P →L[ℝ] E) isBoundedBilinearMap_apply
    (by simpa using hflip.sub (tendsto_const_nhds (x := A₁.flip))) hG₁
  refine ((((((isLittleO_of_tendsto_zero_left isBoundedBilinearMap_comp t1 hΔ).add t2).add t3).add
    t4).add t5).add t6).congr' ?_ .rfl
  filter_upwards [h3] with q hq
  rw [hq]
  ext h
  have h4 : A y₀ (G₂ (δ q) (U h)) = -A₁ h (G₁ (δ q)) := eq_neg_of_add_eq_zero_right (hA₁ (δ q) h)
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, map_sub, h4, Δ]
  abel

/-- **Complex planes along maps** that tend to `u`, for families of structures: the coordinates of
their differences solve the linearised equation up to vectors of `U` and small terms. -/
theorem isLittleO_of_charts [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {e : T → Z} {e₀ : Z} {K : Z × E → E →L[ℝ] E}
    {t : P →L[ℝ] P} {N : P → E →L[ℝ] E} {N₀ : E →L[ℝ] E} (hH : UniqueDiffOn ℝ H) (hy₀ : y₀ ∈ H)
    (hv : TendstoDeriv l H y₀ v x₀ U) (hw : TendstoDeriv l H y₀ w x₀ U)
    (hG : ContDiffAt ℝ ∞ G x₀) (hA : ∀ᶠ y in 𝓝[H] y₀, ContDiffWithinAt ℝ ∞ A H y)
    (hu : ∀ᶠ y in 𝓝[H] y₀, ContDiffWithinAt ℝ ∞ u H y) (hu₀ : u y₀ = x₀)
    (hU : fderivWithin ℝ u H y₀ = U) (hAG : ∀ᶠ y in 𝓝[H] y₀, ∀ e, A y (fderiv ℝ G (u y) e) = e)
    (hK : ContDiffAt ℝ ∞ K (e₀, x₀)) (he : Tendsto e l (𝓝 e₀)) (hUi : Function.Injective U)
    (ht : ∀ x, t (t x) = -x) (hUt : ∀ x, K (e₀, x₀) (U x) = U (t x))
    (hvK : ∀ᶠ q in l ×ˢ 𝓝[H] y₀, ∀ x, ∃ x', K (e q.1, v q.1 q.2) (fderivWithin ℝ (v q.1) H q.2 x) =
      fderivWithin ℝ (v q.1) H q.2 x')
    (hwK : ∀ᶠ q in l ×ˢ 𝓝[H] y₀, ∀ x, ∃ x', K (e q.1, w q.1 q.2) (fderivWithin ℝ (w q.1) H q.2 x) =
      fderivWithin ℝ (w q.1) H q.2 x')
    (hN : Tendsto N (𝓝[H] y₀) (𝓝 N₀)) (hN₀ : ∀ x, N₀ (U x) = 0) :
    let ν (s : T) (y : P) : E := A y (G (w s y) - G (v s y))
    (fun q : T × P => (N q.2).comp (fderivWithin ℝ (ν q.1) H q.2 +
      (K (e₀, u q.2)).comp ((fderivWithin ℝ (ν q.1) H q.2).comp t) +
        (fderiv ℝ (fun z => K (e₀, z)) (u q.2) (ν q.1 q.2)).comp ((fderivWithin ℝ u H q.2).comp t)))
          =o[l ×ˢ 𝓝[H] y₀] fun q => ‖ν q.1 q.2‖ + ‖fderivWithin ℝ (ν q.1) H q.2‖ := by
  intro ν
  obtain ⟨h1, h2⟩ := isLittleO_coordinates hH hy₀ hv hw hG hA (hu.self_of_nhdsWithin hy₀) hu₀ hU hAG
  have he' : Tendsto (fun q : T × P => e q.1) (l ×ˢ 𝓝[H] y₀) (𝓝 e₀) := he.comp tendsto_fst
  have hN' : Tendsto (fun q : T × P => N q.2) (l ×ˢ 𝓝[H] y₀) (𝓝 N₀) := hN.comp tendsto_snd
  have hu' := tendstoDeriv_const (l := l) hH hy₀ hu
  rw [hu₀, hU] at hu'
  have hK₀ : ContDiffAt ℝ ∞ (fun z => K (e₀, z)) x₀ :=
    hK.comp x₀ (contDiffAt_const.prodMk contDiffAt_id)
  have h3 := isLittleO_of_planes hUi ht hUt hv.tendsto_fderivWithin hw.tendsto_fderivWithin
    (hK.continuousAt.tendsto.comp (he'.prodMk_nhds hv.tendsto))
    (hK.continuousAt.tendsto.comp (he'.prodMk_nhds hw.tendsto))
    (isLittleO_sub_family hK he' hv.tendsto hw.tendsto) hvK hwK hN' hN₀
  exact isLittleO_of_isLittleO_sub h1 h2 hN' (hK₀.continuousAt.tendsto.comp hu'.tendsto)
    ((hK₀.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp hu'.tendsto)
    hu'.tendsto_fderivWithin h3

end BareCurves
