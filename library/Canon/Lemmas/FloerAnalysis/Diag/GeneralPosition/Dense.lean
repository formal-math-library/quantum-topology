/-
Configurations of points in general position are dense and connected.
-/
import Canon.Lemmas.FloerAnalysis.Diag.GeneralPosition.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CanonicalDegree
import Mathlib.Analysis.Convex.PathConnected

/-!
# Moving points into general position

On a connected compact Riemann surface any finitely many points can be moved a little so that
given tuples of as many of them as the genus are in general position, and in boxes of coordinates
the positions with this property form a path connected set: along a complex line the determinants
of the forms have isolated zeros, which a broken segment avoids.

## Main results

* `FloerAnalysis.Diag.exists_isInGeneralPosition`: points of given open sets in general position.
* `FloerAnalysis.Diag.exists_mem_goodPositions`: good positions are dense.
* `FloerAnalysis.Diag.isPathConnected_goodPositions`: good positions in a box are connected.
-/

open Set Function Filter Topology Module RiemannSurface StableMappingClass.Moduli

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ}

omit [CompactSpace S] in
/-- A non-zero form is non-zero somewhere in every open set of a connected surface. -/
theorem exists_coefficient_ne_zero [ConnectedSpace S] {θ : atlas ℂ S → ℂ → ℂ}
    (hθ : θ ∈ holomorphicOneForms S) (hne : θ ≠ 0) {U : Set S} (hU : IsOpen U)
    (hUne : U.Nonempty) : ∃ x ∈ U, θ (chartMem x) (chartAt ℂ x x) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := hUne
  refine hne (eq_zero_of_formOrder_eq_top hθ (x₀ := x) (meromorphicOrderAt_eq_top_iff.2 ?_))
  refine mem_nhdsWithin_of_mem_nhds ?_
  have hct := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
  rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hct
  filter_upwards [hct.eventually (hU.mem_nhds hx),
    (chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with w hw hwt
  have hy := coefficient_eq_mul_deriv hθ (chartMem ((chartAt ℂ x).symm w)) (chartMem x)
    (mem_chart_source ℂ _) ((chartAt ℂ x).map_target hwt)
  rw [h _ hw, zero_mul] at hy
  simpa [(chartAt ℂ x).right_inv hwt] using hy

omit [CompactSpace S] in
/-- No more points than the genus can be chosen in given open sets so that forms take any given
values at them. -/
theorem exists_formValues_surjective [ConnectedSpace S] :
    ∀ k ≤ finrank ℂ (holomorphicOneForms S), ∀ U : Fin k → Set S,
      (∀ i, IsOpen (U i) ∧ (U i).Nonempty) →
      ∃ a : Fin k → S, (∀ i, a i ∈ U i) ∧ Surjective (formValues a) := by
  intro k
  induction k with
  | zero => exact fun _ _ _ => ⟨Fin.elim0, fun i => i.elim0, fun v => ⟨0, funext fun i => i.elim0⟩⟩
  | succ k ih =>
    intro hk U hU
    obtain ⟨a, ha, hsurj⟩ := ih (by omega) (U ∘ Fin.castSucc) fun i => hU _
    have hker : LinearMap.ker (formValues a) ≠ ⊥ := fun h0 => by
      have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 h0)
      simp only [Module.finrank_pi, Fintype.card_fin] at this
      omega
    obtain ⟨θ, hθker, hθ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    obtain ⟨x, hx, hθx⟩ := exists_coefficient_ne_zero θ.2
      (fun h => hθ0 (Subtype.ext h)) (hU (Fin.last k)).1 (hU (Fin.last k)).2
    set b : Fin (k + 1) → S := Fin.snoc a x
    have hcs : ∀ η, ∀ i : Fin k, formValues b η i.castSucc = formValues a η i := fun η i =>
      congrArg (fun y => (η : atlas ℂ S → ℂ → ℂ) (chartMem y) (chartAt ℂ y y))
        (Fin.snoc_castSucc (α := fun _ => S) x a i)
    have hla : ∀ η, formValues b η (Fin.last k) =
        (η : atlas ℂ S → ℂ → ℂ) (chartMem x) (chartAt ℂ x x) := fun η =>
      congrArg (fun y => (η : atlas ℂ S → ℂ → ℂ) (chartMem y) (chartAt ℂ y y))
        (Fin.snoc_last (α := fun _ => S) x a)
    refine ⟨b, fun i => ?_, fun v => ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa [b] using hx
      | cast i => simpa [b] using ha i
    · obtain ⟨η, hη⟩ := hsurj (v ∘ Fin.castSucc)
      refine ⟨η + ((v (Fin.last k) - formValues b η (Fin.last k)) /
        formValues b θ (Fin.last k)) • θ, funext fun i => ?_⟩
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      induction i using Fin.lastCases with
      | last => rw [div_mul_cancel₀ _ (by rwa [hla]), add_sub_cancel]
      | cast i =>
        rw [hcs, hcs, congrFun (LinearMap.mem_ker.1 hθker) i, congrFun hη i]
        simp

/-- As many points as the genus can be chosen in given open sets in general position. -/
theorem exists_isInGeneralPosition [ConnectedSpace S]
    (hd : finrank ℂ (holomorphicOneForms S) = d) {U : Fin d → Set S}
    (hU : ∀ i, IsOpen (U i) ∧ (U i).Nonempty) :
    ∃ a : Fin d → S, (∀ i, a i ∈ U i) ∧ IsInGeneralPosition a := by
  obtain ⟨a, ha, hsurj⟩ := exists_formValues_surjective d hd.ge U hU
  exact ⟨a, ha, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hd])).2 hsurj⟩

omit [CompactSpace S] in
/-- General position is the non-vanishing of a determinant in any charts at the points. -/
theorem isInGeneralPosition_iff_det {a : Fin d → S}
    (b : Basis (Fin d) ℂ (holomorphicOneForms S)) (e : Fin d → atlas ℂ S)
    (ha : ∀ k, a k ∈ (e k).1.source) :
    IsInGeneralPosition a ↔
      (Matrix.of fun i k => (b i : atlas ℂ S → ℂ → ℂ) (e k) ((e k).1 (a k))).det ≠ 0 := by
  set c : Fin d → ℂ := fun k =>
    deriv ((e k).1 ∘ (chartAt ℂ (a k)).symm) (chartAt ℂ (a k) (a k))
  have hc : ∀ k, c k ≠ 0 := fun k =>
    (SymmetricProductSpace.differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (a k))
      (IsManifold.subset_maximalAtlas (e k).2) (mem_chart_source ℂ _) (ha k)).2
  have hval : ∀ i k, formValues a (b i) k =
      (b i : atlas ℂ S → ℂ → ℂ) (e k) ((e k).1 (a k)) * c k := fun i k =>
    coefficient_eq_mul_deriv (b i).2 (e k) (chartMem (a k)) (ha k) (mem_chart_source ℂ _)
  set M := Matrix.of fun i k => (b i : atlas ℂ S → ℂ → ℂ) (e k) ((e k).1 (a k))
  have hM : (Matrix.of fun i => formValues a (b i)) = M * Matrix.diagonal c := by
    ext i k
    simp [Matrix.mul_diagonal, M, hval]
  have hdet : (Matrix.of fun i => formValues a (b i)).det ≠ 0 ↔ M.det ≠ 0 := by
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, mul_ne_zero_iff,
      and_iff_left (Finset.prod_ne_zero_iff.2 fun k _ => hc k)]
  rw [← hdet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  refine ⟨fun h => b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 h), fun h => ?_⟩
  show Injective (formValues a)
  rw [show formValues a = b.constr ℂ fun i => formValues a (b i) from
    b.ext fun i => (b.constr_basis ℂ (fun i => formValues a (b i)) i).symm]
  exact LinearMap.injective_of_linearIndependent b.span_eq (by simpa [Function.comp_def] using h)

variable {ι : Type*}

/-- The positions, read in the charts `e i`, in the sets `B i`, at which the tuples of `C` are in
general position. -/
def goodPositions (e : ι → atlas ℂ S) (B : ι → Set ℂ) (C : Set (Fin d → ι)) : Set (ι → ℂ) :=
  {w | (∀ i, w i ∈ B i) ∧
    ∀ c ∈ C, IsInGeneralPosition fun k => (e (c k)).1.symm (w (c k))}

variable {e : ι → atlas ℂ S} {B : ι → Set ℂ} {C : Set (Fin d → ι)}

/-- The determinant of the tuple `c` at the positions `w`. -/
def positionDet (b : Basis (Fin d) ℂ (holomorphicOneForms S)) (e : ι → atlas ℂ S)
    (c : Fin d → ι) (w : ι → ℂ) : ℂ :=
  (Matrix.of fun i k => (b i : atlas ℂ S → ℂ → ℂ) (e (c k)) (w (c k))).det

omit [CompactSpace S] in
/-- The good positions are those at which no determinant vanishes. -/
theorem mem_goodPositions_iff (b : Basis (Fin d) ℂ (holomorphicOneForms S))
    (hsub : ∀ i, B i ⊆ (e i).1.target) {w : ι → ℂ} :
    w ∈ goodPositions e B C ↔ (∀ i, w i ∈ B i) ∧ ∀ c ∈ C, positionDet b e c w ≠ 0 := by
  refine and_congr_right fun hw => forall₂_congr fun c _ => ?_
  rw [isInGeneralPosition_iff_det b (fun k => e (c k))
    fun k => (e (c k)).1.map_target (hsub _ (hw _))]
  simp only [positionDet, (e (c _)).1.right_inv (hsub _ (hw _))]

omit [RiemannSurface S] [CompactSpace S] in
/-- The determinant of a tuple is holomorphic along every line. -/
theorem differentiableOn_positionDet_line (b : Basis (Fin d) ℂ (holomorphicOneForms S))
    (hsub : ∀ i, B i ⊆ (e i).1.target) (c : Fin d → ι) (p v : ι → ℂ) :
    DifferentiableOn ℂ (fun τ : ℂ => positionDet b e c fun i => p i + τ * v i)
      {τ | ∀ i, p i + τ * v i ∈ B i} := by
  intro τ hτ
  refine DifferentiableAt.differentiableWithinAt ?_
  simp only [positionDet, Matrix.det_apply, Matrix.of_apply]
  refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_smul ?_ _
  refine DifferentiableAt.fun_finsetProd fun k _ => ?_
  exact (((b (σ k)).2 (e (c k)) (e (c k))).1.differentiableAt
    ((e (c k)).1.open_target.mem_nhds (hsub _ (hτ (c k))))).comp τ
      ((differentiableAt_const _).add (differentiableAt_id.mul_const _))

omit [CompactSpace S] in
/-- The box of positions is open. -/
theorem isOpen_setOf_forall_mem_box [Finite ι] (hB : ∀ i, IsOpen (B i)) :
    IsOpen {w : ι → ℂ | ∀ i, w i ∈ B i} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => (hB i).preimage (continuous_apply i)

omit [RiemannSurface S] [CompactSpace S] in
/-- The determinant of a tuple is continuous on the box. -/
theorem continuousOn_positionDet (b : Basis (Fin d) ℂ (holomorphicOneForms S))
    (hsub : ∀ i, B i ⊆ (e i).1.target) (c : Fin d → ι) :
    ContinuousOn (positionDet b e c) {w : ι → ℂ | ∀ i, w i ∈ B i} := by
  unfold positionDet
  simp only [Matrix.det_apply, Matrix.of_apply]
  refine continuousOn_finsetSum _ fun σ _ => ContinuousOn.const_smul ?_ _
  refine continuousOn_finsetProd _ fun k _ => ?_
  exact ((b (σ k)).2 (e (c k)) (e (c k))).1.continuousOn.comp
    (continuous_apply (c k)).continuousOn fun w hw => hsub _ (hw (c k))

omit [CompactSpace S] in
/-- The good positions are open. -/
theorem isOpen_goodPositions [Finite ι] (b : Basis (Fin d) ℂ (holomorphicOneForms S))
    (hB : ∀ i, IsOpen (B i)) (hsub : ∀ i, B i ⊆ (e i).1.target) :
    IsOpen (goodPositions e B C) := by
  refine isOpen_iff_mem_nhds.2 fun w hw => ?_
  rw [mem_goodPositions_iff b hsub] at hw
  filter_upwards [(isOpen_setOf_forall_mem_box hB).mem_nhds hw.1,
    C.toFinite.eventually_all.2 fun c hc =>
      ((continuousOn_positionDet b hsub c).continuousAt
        ((isOpen_setOf_forall_mem_box hB).mem_nhds hw.1)).eventually_ne (hw.2 c hc)] with v hv hv'
  exact (mem_goodPositions_iff b hsub).2 ⟨hv, hv'⟩

/-- **Good positions are dense.** -/
theorem exists_mem_goodPositions [ConnectedSpace S] [Finite ι]
    (hd : finrank ℂ (holomorphicOneForms S) = d) (hsub : ∀ i, B i ⊆ (e i).1.target)
    (hC : ∀ c ∈ C, Injective c) {W : Set (ι → ℂ)} (hW : IsOpen W) (hne : W.Nonempty)
    (hWB : ∀ w ∈ W, ∀ i, w i ∈ B i) : (W ∩ goodPositions e B C).Nonempty := by
  classical
  set b := Module.finBasisOfFinrankEq ℂ (holomorphicOneForms S) hd
  have hCfin : C.Finite := C.toFinite
  suffices ∀ F : Finset (Fin d → ι), ↑F ⊆ C →
      ∃ W' ⊆ W, IsOpen W' ∧ W'.Nonempty ∧ ∀ c ∈ F, ∀ w ∈ W', positionDet b e c w ≠ 0 by
    obtain ⟨W', hW'W, -, ⟨w, hw⟩, hdet⟩ := this hCfin.toFinset hCfin.coe_toFinset.le
    exact ⟨w, hW'W hw, (mem_goodPositions_iff b hsub).2
      ⟨hWB w (hW'W hw), fun c hc => hdet c (hCfin.mem_toFinset.2 hc) w hw⟩⟩
  intro F
  induction F using Finset.induction with
  | empty => exact fun _ => ⟨W, subset_rfl, hW, hne, fun c hc => by simp at hc⟩
  | @insert c F hcF ih =>
    intro hF
    rw [Finset.coe_insert, insert_subset_iff] at hF
    obtain ⟨W', hW'W, hW', ⟨w, hw⟩, hdet⟩ := ih hF.2
    have := Fintype.ofFinite ι
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW' w hw
    have hcont : ContinuousOn (positionDet b e c) (Metric.ball w r) :=
      (continuousOn_positionDet b hsub c).mono fun v hv => hWB v (hW'W (hball hv))
    set U : Fin d → Set S := fun k => (e (c k)).1.symm '' Metric.ball (w (c k)) r
    have hin : ∀ k, Metric.ball (w (c k)) r ⊆ (e (c k)).1.target := fun k z hz => by
      refine hsub _ ?_
      have := hWB (update w (c k) z) (hW'W (hball ?_)) (c k)
      · simpa using this
      · rw [ball_pi _ hr]
        intro i _
        rcases eq_or_ne i (c k) with rfl | hik
        · simpa using hz
        · simp [hik, hr]
    obtain ⟨a, ha, hgood⟩ := exists_isInGeneralPosition hd (U := U) fun k =>
      ⟨(e (c k)).1.symm.isOpen_image_of_subset_source Metric.isOpen_ball (hin k),
        (Metric.nonempty_ball.2 hr).image _⟩
    choose z hz hza using ha
    set w' : ι → ℂ := extend c z w
    have hw'c : ∀ k, w' (c k) = z k := fun k => (hC c hF.1).extend_apply _ _ k
    have hw' : w' ∈ Metric.ball w r := by
      rw [ball_pi _ hr]
      intro i _
      by_cases hi : ∃ k, c k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [hw'c]
        exact hz k
      · simp [w', extend_apply' _ _ _ hi, hr]
    refine ⟨Metric.ball w r ∩ positionDet b e c ⁻¹' {0}ᶜ,
      fun v hv => hW'W (hball hv.1),
      hcont.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton, ⟨w', hw', ?_⟩,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨fun v hv => hv.2,
        fun c' hc' v hv => hdet c' hc' v (hball hv.1)⟩⟩
    have := (isInGeneralPosition_iff_det b (fun k => e (c k)) (a := a) fun k =>
      (hza k) ▸ (e (c k)).1.map_target (hin k (hz k))).1 hgood
    simpa [positionDet, hw'c, ← hza, fun k => (e (c k)).1.right_inv (hin k (hz k))] using this

/-- **Good positions in a box are path connected.** -/
theorem isPathConnected_goodPositions [ConnectedSpace S] [Finite ι]
    (hd : finrank ℂ (holomorphicOneForms S) = d) (hB : ∀ i, IsOpen (B i) ∧ Convex ℝ (B i))
    (hne : ∀ i, (B i).Nonempty) (hsub : ∀ i, B i ⊆ (e i).1.target)
    (hC : ∀ c ∈ C, Injective c) : IsPathConnected (goodPositions e B C) := by
  classical
  set b := Module.finBasisOfFinrankEq ℂ (holomorphicOneForms S) hd
  have hbox := isOpen_setOf_forall_mem_box (B := B) fun i => (hB i).1
  refine isPathConnected_iff.2 ⟨?_, fun p hp q hq => ?_⟩
  · obtain ⟨w, -, hw⟩ := exists_mem_goodPositions hd hsub hC hbox
      ⟨fun i => (hne i).some, fun i => (hne i).some_mem⟩ fun w hw => hw
    exact ⟨w, hw⟩
  rw [mem_goodPositions_iff b hsub] at hp hq
  set v : ι → ℂ := q - p
  set L : ℂ → ι → ℂ := fun τ i => p i + τ * v i
  set Ω : Set ℂ := {τ | ∀ i, L τ i ∈ B i}
  have hΩo : IsOpen Ω := hbox.preimage (by fun_prop : Continuous L)
  have hΩc : Convex ℝ Ω := fun x hx y hy s t hs ht hst i => by
    have h := (hB i).2 (hx i) (hy i) hs ht hst
    convert h using 1
    have hst' : (s : ℂ) + t = 1 := by exact_mod_cast hst
    simp only [L, Complex.real_smul]
    linear_combination (-(p i)) * hst'
  have h0 : (0 : ℂ) ∈ Ω := fun i => by simpa [L] using hp.1 i
  have h1 : (1 : ℂ) ∈ Ω := fun i => by simpa [L, v] using hq.1 i
  set g : ℂ → ℂ := fun τ => ∏ c ∈ C.toFinite.toFinset, positionDet b e c (L τ)
  have hgood : ∀ τ ∈ Ω, g τ ≠ 0 → L τ ∈ goodPositions e B C := fun τ hτ hg =>
    (mem_goodPositions_iff b hsub).2 ⟨hτ, fun c hc =>
      (Finset.prod_ne_zero_iff.1 hg) c (C.toFinite.mem_toFinset.2 hc)⟩
  have hgd : DifferentiableOn ℂ g Ω := DifferentiableOn.fun_finsetProd fun c _ =>
    differentiableOn_positionDet_line b hsub c p v
  have hg0 : g 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun c hc => by
    simpa [L] using hp.2 c (C.toFinite.mem_toFinset.1 hc)
  have hg1 : g 1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun c hc => by
    simpa [L, v] using hq.2 c (C.toFinite.mem_toFinset.1 hc)
  -- a small triangle over the segment, in which the zeros are finite
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ Ω := by
    have h := hΩc h0 h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    simpa [Complex.real_smul] using h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩo _ hhalf
  set top : ℂ := ((1 / 2 : ℝ) : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I
  have htop : top ∈ Ω := hball (by simp [top, abs_of_pos hr]; exact hr)
  set K : Set ℂ := convexHull ℝ {0, 1, top}
  have hKΩ : K ⊆ Ω := convexHull_min (by simp [insert_subset_iff, h0, h1, htop]) hΩc
  have hKc : IsCompact K := (toFinite _).isCompact_convexHull (𝕜 := ℝ)
  have hfin : (K ∩ g ⁻¹' {0}).Finite := by
    have hcl : IsCompact (K ∩ g ⁻¹' {0}) := hKc.of_isClosed_subset
      (((hgd.continuousOn).mono hKΩ).preimage_isClosed_of_isClosed hKc.isClosed
        isClosed_singleton) inter_subset_left
    refine hcl.finite (isDiscrete_iff_discreteTopology.2
      (discreteTopology_subtype_iff.2 fun z hz => inf_principal_eq_bot.2 ?_))
    rcases (hgd.analyticAt (hΩo.mem_nhds (hKΩ hz.1))).eventually_eq_zero_or_eventually_ne_zero
      with h | h
    · exact absurd ((hgd.analyticOnNhd hΩo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hΩc.isPreconnected (hKΩ hz.1) h h0) hg0
    · exact h.mono fun w hw hmem => hw hmem.2
  obtain ⟨h, ⟨hh0, hhr⟩, hh⟩ := ((Ioc_infinite (half_pos hr)).sdiff
    ((hfin.image fun z => z.im / (2 * z.re)).union
      (hfin.image fun z => z.im / (2 * (1 - z.re))))).nonempty
  set P : ℂ := ((1 / 2 : ℝ) : ℂ) + (h : ℂ) * Complex.I
  have hPK : P ∈ K := by
    have hmid : ((1 / 2 : ℝ) : ℂ) ∈ K := by
      have h := convex_convexHull ℝ ({0, 1, top} : Set ℂ) (subset_convexHull ℝ _ (by simp : (0 : ℂ) ∈ _))
        (subset_convexHull ℝ _ (by simp : (1 : ℂ) ∈ ({0, 1, top} : Set ℂ)))
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      simpa [Complex.real_smul] using h
    have h := convex_convexHull ℝ ({0, 1, top} : Set ℂ) hmid
      (subset_convexHull ℝ _ (by simp : top ∈ ({0, 1, top} : Set ℂ)))
      (sub_nonneg.2 ((div_le_one (half_pos hr)).2 hhr)) (div_nonneg hh0.le (half_pos hr).le)
      (sub_add_cancel 1 (h / (r / 2)))
    convert h using 1
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    simp only [P, top, Complex.real_smul]
    push_cast
    field_simp
    ring
  have hseg : ∀ z ∈ segment ℝ 0 P ∪ segment ℝ P 1, g z ≠ 0 := fun z hz hgz => by
    have h0K : (0 : ℂ) ∈ K := subset_convexHull ℝ _ (by simp)
    have h1K : (1 : ℂ) ∈ K := subset_convexHull ℝ _ (by simp)
    have hmem : z ∈ K ∩ g ⁻¹' {0} :=
      ⟨hz.elim (fun h => (convex_convexHull ℝ _).segment_subset h0K hPK h)
        fun h => (convex_convexHull ℝ _).segment_subset hPK h1K h, hgz⟩
    rcases hz with ⟨s, t, hs, ht, hst, rfl⟩ | ⟨s, t, hs, ht, hst, rfl⟩
    · refine hh (.inl ⟨_, hmem, ?_⟩)
      rcases eq_or_lt_of_le ht with rfl | ht'
      · rw [add_zero] at hst
        simp [hst, hg0] at hgz
      · simp [P, Complex.real_smul]
        field_simp
    · refine hh (.inr ⟨_, hmem, ?_⟩)
      rcases eq_or_lt_of_le hs with rfl | hs'
      · rw [zero_add] at hst
        simp [hst, hg1] at hgz
      · obtain rfl : t = 1 - s := eq_sub_iff_add_eq'.2 hst
        have := hs'.ne'
        simp [P, Complex.real_smul]
        field_simp
        ring_nf
        rw [mul_inv_cancel₀ this]
  have hjoin : ∀ x y : ℂ, segment ℝ x y ⊆ segment ℝ 0 P ∪ segment ℝ P 1 →
      segment ℝ x y ⊆ K → JoinedIn (goodPositions e B C) (L x) (L y) := fun x y hu hK => by
    refine (((convex_segment x y).isPathConnected ⟨x, left_mem_segment ℝ x y⟩).joinedIn x
      (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)).map (by fun_prop : Continuous L) |>.mono
        (image_subset_iff.2 fun z hz => hgood z (hKΩ (hK hz)) (hseg z (hu hz)))
  have h0K : (0 : ℂ) ∈ K := subset_convexHull ℝ _ (by simp)
  have h1K : (1 : ℂ) ∈ K := subset_convexHull ℝ _ (by simp)
  have hres := (hjoin 0 P subset_union_left ((convex_convexHull ℝ _).segment_subset h0K hPK)).trans
    (hjoin P 1 subset_union_right ((convex_convexHull ℝ _).segment_subset hPK h1K))
  simpa [L, v] using hres

end FloerAnalysis.Diag

end
