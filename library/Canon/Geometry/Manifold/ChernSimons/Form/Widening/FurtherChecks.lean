import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Geometry.Manifold.ChernSimons.Form.Widening.Agreement

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace ChernSimonsFormFurtherChecks

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type*} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ F HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold J ∞ X]

/-- In `Canon.Geometry.Manifold.ChernSimons.Form`, the chart expression
`y ↦ Θ_{φ⁻¹ y} ∘ d(φ⁻¹)_y` of a 1-form `Θ` that is smooth on the tangent bundle is smooth on the
target of the chart `φ` at `x`.
Catalogue: qt-def-chern-simons-form. -/
theorem contDiffWithinAt_formInChart
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)
    (hΘ : ContMDiff J.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle J X ↦ @id E (Θ v.1 v.2))
    (x : X) {y : F} (hy : y ∈ (extChartAt J x).target) :
    ContDiffWithinAt ℝ ∞ (LieGroup.formInChart I J Θ x) (extChartAt J x).target y := by
  set T := (extChartAt J x).target with hTdef
  set σ := (extChartAt J x).symm
  let L : F → F →L[ℝ] E := fun z ↦
    (Θ (σ z) : F →L[ℝ] E) ∘L (mfderivWithin 𝓘(ℝ, F) J σ T z : F →L[ℝ] F)
  let f : F → F → E := fun z w ↦ L z w
  have hmf (z : F) (hz : z ∈ T) :
      mfderivWithin 𝓘(ℝ, F) J σ T z = mfderivWithin 𝓘(ℝ, F) J σ (range J) z := by
    have hU : J.symm ⁻¹' (chartAt HX x).target ∈ nhds z :=
      ((chartAt HX x).open_target.preimage J.continuous_symm).mem_nhds
        (by rw [hTdef, extChartAt_target] at hz; exact hz.1)
    rw [hTdef, extChartAt_target, inter_comm]
    exact mfderivWithin_inter hU
  have hT : UniqueMDiffOn 𝓘(ℝ, F) T :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_extChartAt_target x)
  have hσ : ContMDiffOn 𝓘(ℝ, F) J ∞ σ T := contMDiffOn_extChartAt_symm x
  have htan := hσ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hT
  have hcomp := hΘ.comp_contMDiffOn htan
  have e : (prodChartedSpace F F F F : ChartedSpace (ModelProd F F) (F × F)) =
      chartedSpaceSelf (ModelProd F F) := chartedSpaceSelf_prod
  have hk := contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, F)) (n := ∞)
  have hh := hcomp.comp hk.contMDiffOn
    (s := (show Set (ModelProd F F) from T ×ˢ (univ : Set F))) (fun q hq ↦ hq.1)
  rw [← e] at hh
  have hh' : ContMDiffOn 𝓘(ℝ, F × F) 𝓘(ℝ, E) ∞ (Function.uncurry f) (T ×ˢ univ) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hh
  have hf : ContDiffWithinAt ℝ ∞ (Function.uncurry f) (insert y T ×ˢ univ) (y, (0 : F)) := by
    rw [insert_eq_of_mem hy]
    exact contMDiffOn_iff_contDiffOn.1 hh' _ ⟨hy, mem_univ _⟩
  have hd := hf.fderivWithin'' (g := fun _ ↦ (0 : F)) (t := univ) contDiffWithinAt_const
    (Filter.Eventually.of_forall fun _ ↦ uniqueDiffWithinAt_univ) (m := ∞) (by simp)
    Filter.univ_mem
  have hL : (fun z ↦ fderivWithin ℝ (f z) univ (0 : F)) = L := by
    funext z
    rw [fderivWithin_univ]
    exact (L z).fderiv
  rw [hL] at hd
  have hc := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := E) (ι := Fin 1)
    (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp_contDiffWithinAt hd
  have heq (z : F) (hz : z ∈ T) : LieGroup.formInChart I J Θ x z =
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := E) (ι := Fin 1)
        (0 : Fin 1)).toContinuousLinearEquiv ∘ L) z := by
    show ContinuousAlternatingMap.ofSubsingleton ℝ F E 0
      ((Θ (σ z) : F →L[ℝ] E) ∘L (mfderivWithin 𝓘(ℝ, F) J σ (range J) z : F →L[ℝ] F)) =
      ContinuousAlternatingMap.ofSubsingleton ℝ F E 0
        ((Θ (σ z) : F →L[ℝ] E) ∘L (mfderivWithin 𝓘(ℝ, F) J σ T z : F →L[ℝ] F))
    rw [hmf z hz]
  exact hc.congr heq (heq y hy)

end Chart

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {p : ℕ} {ι : Type*} [Fintype ι]

/-- Helper for `Canon.Geometry.Manifold.ChernSimons.Form`: for a continuous `p`-linear form `pol`
and a continuous family `β s` of continuous bilinear maps, the family of `2p`-linear maps
`v ↦ pol (β s (v_{e(i,0)}, v_{e(i,1)}))_i`, indexed through an equivalence `e : Fin p × Fin 2 ≃ ι`,
is continuous in the operator norm (the shape of `LieGroup.chernWeilProduct`).
Catalogue: qt-def-chern-simons-form. -/
theorem continuous_pairProduct (pol : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ)
    (e : Fin p × Fin 2 ≃ ι) (β : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) E)
    (hβ : Continuous β) (Q : ℝ → ContinuousMultilinearMap ℝ (fun _ : ι ↦ V) ℝ)
    (hQ : ∀ s v, Q s v = pol fun i ↦ β s fun j ↦ v (e (i, j))) :
    Continuous Q := by
  classical
  let inner (b : Fin p → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) E) :
      MultilinearMap ℝ (fun _ : ι ↦ V) ℝ :=
    (pol.1.compMultilinearMap (β := fun _ ↦ Fin 2) fun i ↦ (b i).1).domDomCongr
      ((Equiv.sigmaEquivProd (Fin p) (Fin 2)).trans e)
  have hinner (b : Fin p → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) E) (v : ι → V) :
      inner b v = pol fun i ↦ b i fun j ↦ v (e (i, j)) := rfl
  have hbound (b : Fin p → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) E) (v : ι → V) :
      ‖inner b v‖ ≤ (‖pol‖ * ∏ i, ‖b i‖) * ∏ k, ‖v k‖ := by
    rw [hinner]
    refine (pol.le_opNorm _).trans ?_
    have h1 : ∏ i, ‖b i fun j ↦ v (e (i, j))‖ ≤ ∏ i, (‖b i‖ * ∏ j, ‖v (e (i, j))‖) :=
      Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (b i).le_opNorm _
    have h2 : ∏ i, (‖b i‖ * ∏ j, ‖v (e (i, j))‖) = (∏ i, ‖b i‖) * ∏ k, ‖v k‖ := by
      rw [Finset.prod_mul_distrib, ← Fintype.prod_prod_type' (fun i j ↦ ‖v (e (i, j))‖),
        Fintype.prod_equiv e (fun q ↦ ‖v (e q)‖) (fun k ↦ ‖v k‖) fun _ ↦ rfl]
    rw [mul_assoc, ← h2]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  let Ψ : MultilinearMap ℝ (fun _ : Fin p ↦ ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) E)
      (ContinuousMultilinearMap ℝ (fun _ : ι ↦ V) ℝ) :=
    { toFun := fun b ↦ (inner b).mkContinuous _ (hbound b)
      map_update_add' := fun b i b₁ b₂ ↦ by
        ext v
        change (pol fun j ↦ Function.update b i (b₁ + b₂) j fun l ↦ v (e (j, l))) =
          (pol fun j ↦ Function.update b i b₁ j fun l ↦ v (e (j, l))) +
            pol fun j ↦ Function.update b i b₂ j fun l ↦ v (e (j, l))
        convert pol.map_update_add (fun j ↦ b j fun l ↦ v (e (j, l))) i
          (b₁ fun l ↦ v (e (i, l))) (b₂ fun l ↦ v (e (i, l))) <;>
          exact Function.apply_update (fun (j : Fin p)
            (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) E) ↦ f fun l ↦ v (e (j, l)))
            b i _ _
      map_update_smul' := fun b i c b₀ ↦ by
        ext v
        change (pol fun j ↦ Function.update b i (c • b₀) j fun l ↦ v (e (j, l))) =
          c • pol fun j ↦ Function.update b i b₀ j fun l ↦ v (e (j, l))
        convert pol.map_update_smul (fun j ↦ b j fun l ↦ v (e (j, l))) i c
          (b₀ fun l ↦ v (e (i, l))) <;>
          exact Function.apply_update (fun (j : Fin p)
            (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) E) ↦ f fun l ↦ v (e (j, l)))
            b i _ _ }
  let ΨC := Ψ.mkContinuous ‖pol‖ fun b ↦ MultilinearMap.mkContinuous_norm_le _
    (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (hbound b)
  have hQΨ : Q = fun s ↦ ΨC fun _ ↦ β s := by
    funext s
    ext v
    rw [hQ]
    rfl
  rw [hQΨ]
  exact ΨC.cont.comp (continuous_pi fun _ ↦ hβ)

end Product

section Integrand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type*}
  [TopologicalSpace HX] {J : ModelWithCorners ℝ F HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] [IsManifold J ∞ X]

/-- In `Canon.Geometry.Manifold.ChernSimons.Form`, for a 1-form `B` on `ℝ × X` that is smooth on
the tangent bundle and continuous in `s` at `(s, x)`, the integrand
`s ↦ ω(B)_{(s,x)}(∂ₛ, (0, ·))` of `LieGroup.chernSimonsForm` is continuous in the operator norm.
Catalogue: qt-def-chern-simons-form. -/
theorem continuous_chernWeilIntegrand [FiniteDimensional ℝ E] {k : ℕ}
    (pol : LieGroup.invariantForms I G (k + 1))
    (B : ∀ y : ℝ × X, TangentSpace (𝓘(ℝ, ℝ).prod J) y →L[ℝ] GroupLieAlgebra I G)
    (hB : ContMDiff (𝓘(ℝ, ℝ).prod J).tangent 𝓘(ℝ, E) ∞
      fun v : TangentBundle (𝓘(ℝ, ℝ).prod J) (ℝ × X) ↦ @id E (B v.1 v.2))
    (x : X) (hBx : Continuous fun s : ℝ ↦ @id ((ℝ × F) →L[ℝ] E) (B (s, x))) :
    Continuous fun s : ℝ ↦ (((LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod J) pol B
      (s, x)).curryLeft ((1, 0) : ℝ × F)).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ ℝ F) : F [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ) := by
  classical
  have hch (s : ℝ) : extChartAt (𝓘(ℝ, ℝ).prod J) (s, x) =
      extChartAt (𝓘(ℝ, ℝ).prod J) ((0 : ℝ), x) := by
    rw [extChartAt_prod, extChartAt_prod, extChartAt_model_space_eq_id,
      extChartAt_model_space_eq_id]
  have hΦ (s : ℝ) : LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J) B (s, x) =
      LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J) B ((0 : ℝ), x) := by
    funext y
    unfold LieGroup.formInChart
    rw [hch s]
  have hpt (s : ℝ) : extChartAt (𝓘(ℝ, ℝ).prod J) (s, x) (s, x) = (s, extChartAt J x x) := by
    rw [extChartAt_prod, PartialEquiv.prod_coe, extChartAt_model_space_eq_id]
    rfl
  set T := (extChartAt (𝓘(ℝ, ℝ).prod J) ((0 : ℝ), x)).target with hT
  set Φ := LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J) B ((0 : ℝ), x) with hΦdef
  have hmem (s : ℝ) : ((s, extChartAt J x x) : ℝ × F) ∈ T := by
    rw [← hpt s, hT, ← hch s]
    exact mem_extChartAt_target _
  have hCD : ContDiffOn ℝ ∞ Φ T := fun z hz ↦ contDiffWithinAt_formInChart I B hB _ hz
  have hfd (s : ℝ) : fderivWithin ℝ Φ (range (𝓘(ℝ, ℝ).prod J)) (s, extChartAt J x x) =
      fderivWithin ℝ Φ T (s, extChartAt J x x) := by
    have h1 := hmem s
    rw [hT, extChartAt_target] at h1
    have hU : (𝓘(ℝ, ℝ).prod J).symm ⁻¹' (chartAt (ModelProd ℝ HX) ((0 : ℝ), x)).target ∈
        nhds ((s, extChartAt J x x) : ℝ × F) :=
      ((chartAt (ModelProd ℝ HX) ((0 : ℝ), x)).open_target.preimage
        (𝓘(ℝ, ℝ).prod J).continuous_symm).mem_nhds h1.1
    rw [hT, extChartAt_target, inter_comm, fderivWithin_inter hU]
  have hext (s : ℝ) : extDerivWithin (LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J) B (s, x))
      (range (𝓘(ℝ, ℝ).prod J)) (extChartAt (𝓘(ℝ, ℝ).prod J) (s, x) (s, x)) =
      ContinuousAlternatingMap.alternatizeUncurryFin
        (fderivWithin ℝ Φ T (s, extChartAt J x x)) := by
    rw [hΦ s, hpt s]
    unfold extDerivWithin
    rw [hfd s]
  have hDc : Continuous fun s : ℝ ↦ fderivWithin ℝ Φ T (s, extChartAt J x x) :=
    (hCD.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target _) (by simp)).comp_continuous
      (continuous_id.prodMk continuous_const) hmem
  let D : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ × F) E := fun s ↦
    (ContinuousAlternatingMap.alternatizeUncurryFin
      (fderivWithin ℝ Φ T (s, extChartAt J x x))).toContinuousMultilinearMap
  have hD : Continuous D :=
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := ℝ × F) (F := E)
      (ι := Fin 2)).continuous.comp
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℝ × F) E).continuous.comp hDc)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  let Lg : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G :=
    LinearMap.mk₂ ℝ (fun a b : GroupLieAlgebra I G ↦ ⁅a, b⁆) add_lie smul_lie lie_add lie_smul
  obtain ⟨Lb, hLbdef⟩ : ∃ L : E →ₗ[ℝ] E →ₗ[ℝ] E, ∀ a b : E,
      L a b = @Bracket.bracket (GroupLieAlgebra I G) (GroupLieAlgebra I G) _ a b :=
    ⟨Lg, fun _ _ ↦ rfl⟩
  have hLb : Continuous fun q : E × E ↦ Lb q.1 q.2 :=
    (LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      Lb)).continuous₂
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let brk : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) E :=
    { toFun := fun w ↦ Lb (w 0) (w 1)
      map_update_add' := fun w i a b ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Function.update_self,
            Function.update_of_ne h10, map_add, LinearMap.add_apply]
        · simp only [Fin.mk_one, Fin.isValue, Function.update_self,
            Function.update_of_ne h01, map_add]
      map_update_smul' := fun w i c a ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Function.update_self,
            Function.update_of_ne h10, map_smul, LinearMap.smul_apply]
        · simp only [Fin.mk_one, Fin.isValue, Function.update_self,
            Function.update_of_ne h01, map_smul]
      cont := Continuous.comp (g := fun q : E × E ↦ Lb q.1 q.2)
        (f := fun w : Fin 2 → E ↦ (w 0, w 1)) hLb
        ((continuous_apply 0).prodMk (continuous_apply 1)) }
  let b : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ × F) E := fun s ↦
    brk.compContinuousLinearMap fun _ ↦ @id ((ℝ × F) →L[ℝ] E) (B (s, x))
  have hb : Continuous b :=
    ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin 2 ↦ ℝ × F) (fun _ : Fin 2 ↦ E) E).cont.comp
        (continuous_pi fun _ ↦ hBx)).clm_apply continuous_const
  obtain ⟨P1, hP1⟩ : ∃ P1 : MultilinearMap ℝ (fun _ : Fin (k + 1) ↦ E) ℝ,
      ∀ m, P1 m = pol.1 m := ⟨pol.1, fun _ ↦ rfl⟩
  let polC : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) ↦ E) ℝ :=
    { toMultilinearMap := P1
      cont := by
        let bs := Module.finBasis ℝ E
        have h (m : Fin (k + 1) → E) : P1 m =
            ∑ r : Fin (k + 1) → Fin (Module.finrank ℝ E),
              (∏ i, bs.coord (r i) (m i)) * P1 fun i ↦ bs (r i) := by
          conv_lhs => rw [show m = fun i ↦ ∑ j, bs.coord j (m i) • bs j from
            funext fun i ↦ (bs.sum_repr (m i)).symm]
          rw [MultilinearMap.map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [MultilinearMap.map_smul_univ, smul_eq_mul]
        show Continuous (P1 : (Fin (k + 1) → E) → ℝ)
        rw [show (P1 : (Fin (k + 1) → E) → ℝ) = _ from funext h]
        exact continuous_finsetSum _ fun r _ ↦ (continuous_finsetProd _ fun i _ ↦
          (LinearMap.continuous_of_finiteDimensional _).comp (continuous_apply i)).mul
            continuous_const }
  let Q : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin (2 * (k + 1)) ↦ ℝ × F) ℝ := fun s ↦
    LieGroup.chernWeilProduct I (𝓘(ℝ, ℝ).prod J) pol B (s, x)
  have hQ : Continuous Q := by
    refine continuous_pairProduct polC (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ 2)))
      (fun s ↦ D s + b s) (hD.add hb) Q fun s v ↦ ?_
    rw [show ∀ m, polC m = pol.1 m from hP1]
    change pol.1 _ = pol.1 _
    congr 1
    funext i
    change (extDerivWithin (LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J) B (s, x))
      (range (𝓘(ℝ, ℝ).prod J)) (extChartAt (𝓘(ℝ, ℝ).prod J) (s, x) (s, x))) _ + _ = _
    rw [hext s]
    show _ = D s _ + Lb _ _
    rw [hLbdef]
    rfl
  let CW : ℝ → (ℝ × F) [⋀^Fin (2 * (k + 1))]→L[ℝ] ℝ := fun s ↦
    LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod J) pol B (s, x)
  have hCW : Continuous CW := by
    refine (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := ℝ × F)
      (F := ℝ) (ι := Fin (2 * (k + 1)))).isometry.isEmbedding.continuous_iff.2 ?_
    have e : (fun s : ℝ ↦ (CW s).toContinuousMultilinearMap) = fun s ↦ (2 ^ (k + 1) : ℝ)⁻¹ •
          ∑ σ : Equiv.Perm (Fin (2 * (k + 1))), Equiv.Perm.sign σ • (Q s).domDomCongr σ := by
      funext s
      ext v
      simp only [smul_apply, sum_apply, ContinuousMultilinearMap.domDomCongr_apply]
      change ((2 ^ (k + 1) : ℝ)⁻¹ • MultilinearMap.alternatization (Q s).1) v = _
      rw [AlternatingMap.smul_apply, MultilinearMap.alternatization_apply]
      simp only [MultilinearMap.domDomCongr_apply]
      rfl
    rw [Function.comp_def]
    change Continuous fun s : ℝ ↦ (CW s).toContinuousMultilinearMap
    rw [e]
    exact (continuous_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin (2 * (k + 1)))))
      fun σ _ ↦ (((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (ℝ × F) ℝ σ).continuous.comp
        hQ).const_smul (Equiv.Perm.sign σ))).const_smul ((2 ^ (k + 1) : ℝ)⁻¹)
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.inr ℝ ℝ F)).continuous.comp
      (((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := ℝ × F) (F := ℝ)
        (n := 2 * k + 1)).continuous.comp hCW).clm_apply continuous_const)

end Integrand

section Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] [IsManifold IM ∞ M]
  (P : PrincipalBundle.{u} G M) [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-- In `Canon.Geometry.Manifold.ChernSimons.Form`, for a connection `Θ` on `P` the segment form
`(s, q) ↦ (1-s)Θ_Δ + sπ^*Θ` on `ℝ × (P × G)`, from the canonical trivial connection to the
pullback of `Θ`, is smooth on the tangent bundle of `ℝ × (P × G)`.
Catalogue: qt-def-chern-simons-form. -/
theorem contMDiff_universalConnectionSegment {hP : P.IsSmooth IM I I'}
    (Θ : P.connections I I' hP) :
    ContMDiff (𝓘(ℝ, ℝ).prod (I'.prod I)).tangent 𝓘(ℝ, E) ∞
      fun v : TangentBundle (𝓘(ℝ, ℝ).prod (I'.prod I)) (ℝ × (P.E × G)) ↦
        @id E (LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨P.diagonalConnection I I', trivial⟩
          ⟨PrincipalBundle.pullbackConnection Θ.1, trivial⟩ v.1 v.2) := by
  have h0 := (ChernSimonsFormAgreement.isConnection_diagonalConnection (I := I) (I' := I')
    (P := P)).contMDiff
  have h1 := (ChernSimonsFormAgreement.isConnection_pullbackConnection Θ).contMDiff
  have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod (I'.prod I)).tangent (I'.prod I).tangent ∞
      (tangentMap (𝓘(ℝ, ℝ).prod (I'.prod I)) (I'.prod I) (Prod.snd : ℝ × (P.E × G) → P.E × G)) :=
    (contMDiff_snd (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp)
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (I'.prod I)).tangent 𝓘(ℝ, ℝ) ∞
      fun v : TangentBundle (𝓘(ℝ, ℝ).prod (I'.prod I)) (ℝ × (P.E × G)) ↦ v.1.1 :=
    contMDiff_fst.comp (contMDiff_proj (TangentSpace (𝓘(ℝ, ℝ).prod (I'.prod I))))
  have hm (q : ℝ × (P.E × G)) (w : TangentSpace (𝓘(ℝ, ℝ).prod (I'.prod I)) q) :
      mfderiv (𝓘(ℝ, ℝ).prod (I'.prod I)) (I'.prod I) Prod.snd q w = (w : ℝ × (E' × E)).2 := by
    rw [mfderiv_snd]; rfl
  have key : (fun v : TangentBundle (𝓘(ℝ, ℝ).prod (I'.prod I)) (ℝ × (P.E × G)) ↦
      @id E (LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨P.diagonalConnection I I', trivial⟩
        ⟨PrincipalBundle.pullbackConnection Θ.1, trivial⟩ v.1 v.2)) =
      fun v ↦ (1 - v.1.1) • (fun w : TangentBundle (I'.prod I) (P.E × G) ↦
          @id E (P.diagonalConnection I I' w.1 w.2))
          (tangentMap (𝓘(ℝ, ℝ).prod (I'.prod I)) (I'.prod I) Prod.snd v) +
        v.1.1 • (fun w : TangentBundle (I'.prod I) (P.E × G) ↦
          @id E (PrincipalBundle.pullbackConnection Θ.1 w.1 w.2))
          (tangentMap (𝓘(ℝ, ℝ).prod (I'.prod I)) (I'.prod I) Prod.snd v) := by
    funext v
    show @id E ((AffineMap.lineMap (P.diagonalConnection I I')
        (PrincipalBundle.pullbackConnection Θ.1) v.1.1 :
          ∀ q : P.E × G, TangentSpace (I'.prod I) q →L[ℝ] GroupLieAlgebra I G) v.1.2
        (v.2 : ℝ × (E' × E)).2) =
      (1 - v.1.1) • @id E (P.diagonalConnection I I' v.1.2
          (mfderiv (𝓘(ℝ, ℝ).prod (I'.prod I)) (I'.prod I) Prod.snd v.1 v.2)) +
        v.1.1 • @id E (PrincipalBundle.pullbackConnection Θ.1 v.1.2
          (mfderiv (𝓘(ℝ, ℝ).prod (I'.prod I)) (I'.prod I) Prod.snd v.1 v.2))
    rw [hm, AffineMap.lineMap_apply_module]
    rfl
  rw [key]
  exact ((contMDiff_const.sub hs).smul (h0.comp hsnd)).add (hs.smul (h1.comp hsnd))

/-- In `Canon.Geometry.Manifold.ChernSimons.Form`, for every connection `Θ` on `P` and every
`s ∈ [0, 1]`, the chart expression of the segment form from the canonical trivial connection
`Θ_Δ` to `π^*Θ` on `ℝ × (P × G)` is differentiable at `(s, (p, 1))`, within the range of the
model: the hypothesis `hd` of the `p = 1` case of `PrincipalBundle.chernSimonsForm` holds for
every connection.
Catalogue: qt-def-chern-simons-form. -/
theorem differentiableWithinAt_formInChart_segment {hP : P.IsSmooth IM I I'}
    (Θ : P.connections I I' hP) (p : P.E) :
    ∀ s ∈ uIcc (0 : ℝ) 1, DifferentiableWithinAt ℝ
      (LieGroup.formInChart I (𝓘(ℝ, ℝ).prod (I'.prod I))
        (LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨P.diagonalConnection I I', trivial⟩
          ⟨PrincipalBundle.pullbackConnection Θ.1, trivial⟩) (s, (p, (1 : G))))
      (range (𝓘(ℝ, ℝ).prod (I'.prod I)))
      (extChartAt (𝓘(ℝ, ℝ).prod (I'.prod I)) (s, (p, (1 : G))) (s, (p, (1 : G)))) := by
  intro s _
  have hc := contDiffWithinAt_formInChart I _ (contMDiff_universalConnectionSegment I I' P Θ)
    (s, (p, (1 : G))) (mem_extChartAt_target _)
  exact (hc.differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
    (extChartAt_target_mem_nhdsWithin _)

/-- In `Canon.Geometry.Manifold.ChernSimons.Form`, for a connection `Θ` on `P` and a point `q` of
`P × G`, the segment form `(1-s)Θ_Δ + sπ^*Θ` at `(s, q)`, a linear map on `ℝ × T_q(P × G)`, is
continuous in `s` for the operator norm.
Catalogue: qt-def-chern-simons-form. -/
theorem continuous_universalConnectionSegment_apply {hP : P.IsSmooth IM I I'}
    (Θ : P.connections I I' hP) (q : P.E × G) :
    Continuous fun s : ℝ ↦ @id ((ℝ × (E' × E)) →L[ℝ] E)
      (LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨P.diagonalConnection I I', trivial⟩
        ⟨PrincipalBundle.pullbackConnection Θ.1, trivial⟩ (s, q)) := by
  have h (s : ℝ) : @id ((ℝ × (E' × E)) →L[ℝ] E)
      (LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨P.diagonalConnection I I', trivial⟩
        ⟨PrincipalBundle.pullbackConnection Θ.1, trivial⟩ (s, q)) =
      (1 - s) • ((P.diagonalConnection I I' q : (E' × E) →L[ℝ] E) ∘L
          ContinuousLinearMap.snd ℝ ℝ (E' × E)) +
        s • ((PrincipalBundle.pullbackConnection Θ.1 q : (E' × E) →L[ℝ] E) ∘L
          ContinuousLinearMap.snd ℝ ℝ (E' × E)) := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    show (AffineMap.lineMap (P.diagonalConnection I I') (PrincipalBundle.pullbackConnection Θ.1)
        s : ∀ q : P.E × G, TangentSpace (I'.prod I) q →L[ℝ] GroupLieAlgebra I G) q u.2 =
      (1 - s) • P.diagonalConnection I I' q u.2 + s • PrincipalBundle.pullbackConnection Θ.1 q u.2
    rw [AffineMap.lineMap_apply_module]
    rfl
  rw [funext h]
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

/-- In `Canon.Geometry.Manifold.ChernSimons.Form`, for every connection `Θ` on `P`, every point
`p` of `P` and every invariant polynomial of degree `k + 1`, the integrand
`s ↦ ω(Θ_P)_{(s,(p,1))}(∂ₛ, (0, ·))` of `PrincipalBundle.chernSimonsForm` along the segment from
the canonical trivial connection `Θ_Δ` to `π^*Θ` is interval integrable on `[0, 1]`: the
hypothesis `hi` of the pointwise formula for `LieGroup.chernSimonsForm` holds for every
connection.
Catalogue: qt-def-chern-simons-form. -/
theorem intervalIntegrable_chernWeil_segment [FiniteDimensional ℝ E]
    {hP : P.IsSmooth IM I I'} {k : ℕ} (pol : LieGroup.invariantForms I G (k + 1))
    (Θ : P.connections I I' hP) (p : P.E) :
    IntervalIntegrable (fun s : ℝ ↦ (((LieGroup.invariantForms.chernWeilForm I
      (𝓘(ℝ, ℝ).prod (I'.prod I)) pol
      (LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨P.diagonalConnection I I', trivial⟩
        ⟨PrincipalBundle.pullbackConnection Θ.1, trivial⟩) (s, (p, (1 : G)))).curryLeft
          ((1, 0) : ℝ × (E' × E))).compContinuousLinearMap
            (ContinuousLinearMap.inr ℝ ℝ (E' × E)) : (E' × E) [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ))
      MeasureTheory.volume 0 1 :=
  (continuous_chernWeilIntegrand I pol _ (contMDiff_universalConnectionSegment I I' P Θ)
    (p, (1 : G)) (continuous_universalConnectionSegment_apply I I' P Θ (p, 1))).intervalIntegrable
      0 1

end Bundle

end ChernSimonsFormFurtherChecks
