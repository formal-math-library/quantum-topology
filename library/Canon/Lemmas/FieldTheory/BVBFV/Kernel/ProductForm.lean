/-
Products of smooth forms on the factors of a power of a manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.Blocks
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi
import Canon.Manifold.DeRham
import Canon.Manifold.SmoothFormTopology
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# Products of smooth forms on a power of a manifold

The product `π₁*β₁ ∧ ⋯ ∧ πₘ*βₘ` of smooth forms on the factors of the power `X ^ m` of a manifold
is a smooth form, and it depends continuously on each factor in the smooth topology.

## Main definitions

* `BVBFV.Kernel.productForm β`: the product.

## Main results

* `BVBFV.Kernel.formInChartB_productForm`: the product read in a product of charts.
* `BVBFV.Kernel.isSmoothForm_productForm`: the product of smooth forms is smooth.
* `BVBFV.Kernel.tendsto_productForm`: it tends to zero smoothly when one factor does.
-/

open scoped ContDiff Topology Manifold
open Filter Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.Kernel

section Multilinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {F : ι → Type*} [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The slot `p` of a multilinear map as a linear map that depends smoothly on the other slots. -/
theorem exists_slot (W : ContinuousMultilinearMap ℝ F G) (p : ι) :
    ∃ L : (∀ k, F k) → F p →L[ℝ] G, ContDiff ℝ ∞ L ∧ ∀ x y, L x y = W (Function.update x p y) := by
  refine ⟨fun x => (fderiv ℝ W x).comp (ContinuousLinearMap.single ℝ F p), ?_, fun x y => ?_⟩
  · exact ((W.contDiff (n := ∞)).fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  · rw [ContinuousLinearMap.comp_apply, (W.hasFDerivAt x).fderiv, W.linearDeriv_apply,
      Finset.sum_eq_single p]
    · rw [ContinuousLinearMap.single_apply, Pi.single_eq_same]
    · intro i _ hi
      rw [ContinuousLinearMap.single_apply, Pi.single_eq_of_ne hi]
      exact W.map_update_zero x i
    · simp

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℝ E] in
/-- Products of open sets are open. -/
theorem isOpen_setOf_forall_mem [Finite ι] {T : ι → Set E} (hT : ∀ k, IsOpen (T k)) :
    IsOpen {u : ι → E | ∀ k, u k ∈ T k} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun k => (hT k).preimage (continuous_apply k)

omit [DecidableEq ι] in
/-- Derivatives of a function of one of the points. -/
theorem norm_iteratedFDerivWithin_comp_apply_le {T : ι → Set E} (hT : ∀ k, IsOpen (T k)) (p : ι)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {g : E → H} (hg : ContDiffOn ℝ ∞ g (T p))
    (i : ℕ) {u : ι → E} (hu : ∀ k, u k ∈ T k) :
    ‖iteratedFDerivWithin ℝ i (fun u : ι → E => g (u p)) {u | ∀ k, u k ∈ T k} u‖ ≤
      ‖iteratedFDerivWithin ℝ i g (T p) (u p)‖ := by
  let P : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj p
  have hP : IsOpen (P ⁻¹' T p) := (hT p).preimage P.continuous
  have h1 : iteratedFDerivWithin ℝ i (g ∘ P) {u | ∀ k, u k ∈ T k} u =
      iteratedFDerivWithin ℝ i (g ∘ P) (P ⁻¹' T p) u :=
    iteratedFDerivWithin_congr_set (by
      filter_upwards [(isOpen_setOf_forall_mem hT).mem_nhds hu] with v hv
      exact propext ⟨fun h => h p, fun _ => hv⟩) i
  have hn : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact norm_le_pi_norm v p
  rw [show (fun u : ι → E => g (u p)) = g ∘ P from rfl, h1,
    P.iteratedFDerivWithin_comp_right hg (hT p).uniqueDiffOn hP.uniqueDiffOn (hu p)
      (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => hn)

/-- A product of functions of one point each tends to zero with all derivatives when one factor
does. -/
theorem tendstoUniformlyOn_multilinear {T : ι → Set E} (hT : ∀ k, IsOpen (T k))
    (W : ContinuousMultilinearMap ℝ F G) {f : ∀ k, E → F k} (hf : ∀ k, ContDiffOn ℝ ∞ (f k) (T k))
    (p : ι) {g : ℕ → E → F p} (hg : ∀ j, ContDiffOn ℝ ∞ (g j) (T p))
    (h0 : ∀ (i : ℕ) (K : Set E), IsCompact K → K ⊆ T p →
      TendstoUniformlyOn (fun j => iteratedFDerivWithin ℝ i (g j) (T p)) 0 atTop K)
    (i : ℕ) {K : Set (ι → E)} (hK : IsCompact K) (hKT : K ⊆ {u | ∀ k, u k ∈ T k}) :
    TendstoUniformlyOn (fun j => iteratedFDerivWithin ℝ i
      (fun u : ι → E => W (Function.update (fun k => f k (u k)) p (g j (u p))))
        {u | ∀ k, u k ∈ T k}) 0 atTop K := by
  obtain ⟨L, hL, hLW⟩ := exists_slot W p
  have hU := isOpen_setOf_forall_mem hT
  have hΦ : ContDiffOn ℝ ∞ (fun u : ι → E => L fun k => f k (u k)) {u | ∀ k, u k ∈ T k} :=
    hL.comp_contDiffOn (contDiffOn_pi.2 fun k =>
      (hf k).comp (contDiff_apply ℝ E k).contDiffOn fun u hu => hu k)
  have hg' (j : ℕ) : ContDiffOn ℝ ∞ (fun u : ι → E => g j (u p)) {u | ∀ k, u k ∈ T k} :=
    (hg j).comp (contDiff_apply ℝ E p).contDiffOn fun u hu => hu p
  have hb (l : ℕ) := hK.exists_bound_of_continuousOn
    ((hΦ.continuousOn_iteratedFDerivWithin (m := l) (mod_cast le_top) hU.uniqueDiffOn).mono hKT)
  choose C hC using hb
  set S : ℝ := ∑ l ∈ Finset.range (i + 1), i.choose l * |C l| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => by positivity
  simp only [Metric.tendstoUniformlyOn_iff, Pi.zero_apply, dist_zero_left] at h0 ⊢
  intro ε hε
  have hδ : 0 < ε / (S + 1) := by positivity
  have hev : ∀ᶠ j in atTop, ∀ l ∈ Finset.range (i + 1), ∀ z ∈ (fun u : ι → E => u p) '' K,
      ‖iteratedFDerivWithin ℝ l (g j) (T p) z‖ < ε / (S + 1) :=
    (Filter.eventually_all_finset _).2 fun l _ => h0 l _ (hK.image (continuous_apply p))
      (by rintro _ ⟨u, hu, rfl⟩; exact hKT hu p) _ hδ
  filter_upwards [hev] with j hj u hu
  simp only [← hLW]
  refine (norm_iteratedFDerivWithin_clm_apply hΦ (hg' j) hU.uniqueDiffOn (hKT hu)
    (mod_cast le_top)).trans_lt ?_
  calc _ ≤ ∑ l ∈ Finset.range (i + 1), i.choose l * |C l| * (ε / (S + 1)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        refine mul_le_mul (mul_le_mul_of_nonneg_left ((hC l u hu).trans (le_abs_self _))
          (Nat.cast_nonneg _)) ?_ (norm_nonneg _) (by positivity)
        refine (norm_iteratedFDerivWithin_comp_apply_le hT p (hg j) _ (hKT hu)).trans ?_
        exact (hj _ (Finset.mem_range.2 (by omega)) _ ⟨u, hu, rfl⟩).le
    _ = S * (ε / (S + 1)) := by rw [← Finset.sum_mul]
    _ < (S + 1) * (ε / (S + 1)) := by gcongr; linarith
    _ = ε := by field_simp

end Multilinear

variable {n m : ℕ} {d : Fin m → ℕ}

/-- Linear changes of the factors. -/
theorem blockWedge_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : Fin m → ℕ}
    (α : ∀ k, E [⋀^Fin (d k)]→L[ℝ] ℝ) (A : (Fin m → F) →L[ℝ] (Fin m → E)) (B : Fin m → F →L[ℝ] E)
    (h : ∀ v k, A v k = B k (v k)) :
    (blockWedge α).compContinuousLinearMap A =
      blockWedge fun k => (α k).compContinuousLinearMap (B k) := by
  ext w
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, blockWedge, blockWedge,
    wedgeForm_apply, wedgeForm_apply, ← wedgeValue_map_comp, List.map_ofFn]
  congr 2
  funext k
  refine congrArg (Sigma.mk (d k)) (ContinuousAlternatingMap.ext fun z => ?_)
  exact congrArg (α k) (funext fun i => h (z i) k)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

/-- The image of a product of charts. -/
theorem extChartAt_pi_target (c : Fin m → X) :
    (extChartAt (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) c).target =
      {u | ∀ k, u k ∈ (extChartAt (𝓡 n) (c k)).target} := by
  ext u
  exact ⟨fun h k => ⟨h.1 k (mem_univ k), h.2 k (mem_univ k)⟩,
    fun h => ⟨fun k _ => (h k).1, fun k _ => (h k).2⟩⟩

variable [IsManifold (𝓡 n) ∞ X]

/-- Changes of charts of a power act factor by factor. -/
theorem tangentCoordChange_pi (c y : Fin m → X)
    (hy : ∀ k, y k ∈ (extChartAt (𝓡 n) (c k)).source) (v : Fin m → EuclideanSpace ℝ (Fin n))
    (k : Fin m) :
    tangentCoordChange (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) c y y v k =
      tangentCoordChange (𝓡 n) (c k) (y k) (y k) (v k) := by
  have hr : range (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) = univ :=
    eq_univ_of_forall fun u => ⟨u, rfl⟩
  have hd (k : Fin m) : DifferentiableAt ℝ (extChartAt (𝓡 n) (y k) ∘ (extChartAt (𝓡 n) (c k)).symm)
      (extChartAt (𝓡 n) (c k) (y k)) := by
    have h := contDiffWithinAt_ext_coord_change (I := 𝓡 n) (n := ∞) (y k) (c k)
      (y := extChartAt (𝓡 n) (c k) (y k)) ?_
    · rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
      exact h.differentiableAt (by simp)
    · rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      refine ⟨(extChartAt (𝓡 n) (c k)).map_source (hy k), ?_⟩
      rw [mem_preimage, (extChartAt (𝓡 n) (c k)).left_inv (hy k)]
      exact mem_extChartAt_source _
  rw [tangentCoordChange_def, tangentCoordChange_def, hr, ModelWithCorners.range_eq_univ,
    fderivWithin_univ, fderivWithin_univ]
  have h := hasFDerivAt_pi.2 fun k => ((hd k).hasFDerivAt).comp
    (extChartAt (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) c y)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => EuclideanSpace ℝ (Fin n))
      k).hasFDerivAt
  exact congrFun (congrArg (fun L => L v) h.fderiv) k

/-- The product `π₁*β₁ ∧ ⋯ ∧ πₘ*βₘ` of forms on `X` as a form on `X ^ m`. -/
def productForm (β : ∀ k, (x : X) → TangentSpace (𝓡 n) x [⋀^Fin (d k)]→L[ℝ] ℝ) (y : Fin m → X) :
    TangentSpace (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) y [⋀^Fin (∑ k, d k)]→L[ℝ] ℝ :=
  blockWedge fun k => (show EuclideanSpace ℝ (Fin n) [⋀^Fin (d k)]→L[ℝ] ℝ from β k (y k))

/-- The product read in the product of charts. -/
theorem formInChartB_productForm {d : Fin m → ℕ}
    (β : ∀ k, (x : X) → TangentSpace (𝓡 n) x [⋀^Fin (d k)]→L[ℝ] ℝ) (c : Fin m → X)
    {u : Fin m → EuclideanSpace ℝ (Fin n)} (hu : ∀ k, u k ∈ (extChartAt (𝓡 n) (c k)).target) :
    formInChartB (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) c (productForm β) u =
      blockWedge fun k => formInChartB (𝓡 n) (c k) (β k) (u k) :=
  blockWedge_comp _ _ _ fun v k => tangentCoordChange_pi c _
    (fun k => (extChartAt (𝓡 n) (c k)).map_target (hu k)) v k

/-- The product of smooth forms is smooth. -/
theorem isSmoothForm_productForm {d : Fin m → ℕ}
    {β : ∀ k, (x : X) → TangentSpace (𝓡 n) x [⋀^Fin (d k)]→L[ℝ] ℝ}
    (hβ : ∀ k, IsSmoothForm (𝓡 n) (β k)) :
    IsSmoothForm (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (productForm β) := by
  let W := blockWedgeMultilinear (EuclideanSpace ℝ (Fin n)) d
  have hW α : W α = blockWedge α := rfl
  intro c
  rw [extChartAt_pi_target]
  refine ((W.contDiff (n := ∞)).comp_contDiffOn (contDiffOn_pi.2 fun k => ((hβ k) (c k)).comp
    (contDiff_apply ℝ _ k).contDiffOn
      fun u (hu : ∀ k, u k ∈ (extChartAt (𝓡 n) (c k)).target) => hu k)).congr fun u hu => ?_
  rw [formInChartB_productForm β c hu, ← hW]
  rfl

/-- Forms tend to zero in the smooth topology exactly when in every chart they do so with all their
derivatives, uniformly on compact sets. -/
theorem tendsto_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] [IsManifold J ∞ Y] {q : ℕ}
    {F : ℕ → (x : Y) → TangentSpace J x [⋀^Fin q]→L[ℝ] ℝ} :
    Tendsto F atTop (@nhds _ (smoothFormTopology J Y ℝ q) 0) ↔
      ∀ (c : Y) (i : ℕ) (K : Set E), IsCompact K → K ⊆ (extChartAt J c).target →
        TendstoUniformlyOn
          (fun j => iteratedFDerivWithin ℝ i (formInChartB J c (F j)) (extChartAt J c).target)
          0 atTop K := by
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff]
  refine forall₂_congr fun c i => ?_
  have h0 : iteratedFDerivWithin ℝ i
      (formInChartB J c (0 : (x : Y) → TangentSpace J x [⋀^Fin q]→L[ℝ] ℝ))
        (extChartAt J c).target = 0 := iteratedFDerivWithin_fun_zero
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn, h0]
  exact ⟨fun h K hK hKs => h K ⟨hK, hKs⟩, fun h K hK => h K hK.1 hK.2⟩

/-- The product tends to zero smoothly when one factor does. -/
theorem tendsto_productForm {d : Fin m → ℕ} (β : ∀ k, smoothForms (𝓡 n) X (d k)) (p : Fin m)
    (a : ℕ → smoothForms (𝓡 n) X (d p))
    (ha : Tendsto (fun j => (a j).1) atTop (@nhds _ (smoothFormTopology (𝓡 n) X ℝ (d p)) 0)) :
    Tendsto (fun j => productForm fun k => (Function.update β p (a j) k).1) atTop
      (@nhds _ (smoothFormTopology (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (Fin m → X) ℝ
        (∑ k, d k)) 0) := by
  let W := blockWedgeMultilinear (EuclideanSpace ℝ (Fin n)) d
  have hW α : W α = blockWedge α := rfl
  rw [tendsto_zero_iff] at ha ⊢
  intro c i K hK hKT
  rw [extChartAt_pi_target] at hKT ⊢
  refine (tendstoUniformlyOn_multilinear (fun k => isOpen_extChartAt_target (c k)) W
    (f := fun k => formInChartB (𝓡 n) (c k) (β k).1) (fun k => (β k).2 (c k)) p
    (g := fun j => formInChartB (𝓡 n) (c p) (a j).1) (fun j => (a j).2 (c p)) (ha (c p)) i hK
    hKT).congr (.of_forall fun j u hu => ?_)
  refine iteratedFDerivWithin_congr (fun v hv => ?_) (hKT hu) i
  rw [formInChartB_productForm _ c hv, hW]
  congr 1
  funext k
  obtain rfl | hk := eq_or_ne k p
  · rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hk, Function.update_of_ne hk]

end BVBFV.Kernel
