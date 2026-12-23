/-
Analytic parametrisations of the representations with minimal infinitesimal centraliser.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.AnalyticVelocity
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FamilyVelocity
import Canon.Lemmas.Goldman.Ergodicity.CohomologyDim
import Canon.Lemmas.Goldman.Symplectic.HomChart

/-!
# Analytic parametrisations of representations

Near a representation with minimal infinitesimal centraliser the representations of a surface
group form a family, over a ball, that is analytic in a faithful representation of the group,
covers a neighbourhood and has each cocycle as exactly one velocity.  The relation is an analytic
equation on the tuples `x₀ i * exp (ξ i)`; its solutions near `0` are those of a part of full rank,
because the smooth parametrisation already fills them.

## Main results

* `Goldman.CompactErgodicity.finrank_ker_relatorDifferential_eq`: the cocycles have one dimension.
* `Goldman.CompactErgodicity.exists_analyticFamily`: the parametrisation.
-/

open Filter Function Set Metric Module LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {ρ : G →* A}
  (hρ : Continuous ρ) (hinj : Injective ρ)

include hρ hinj in
/-- The exponential has velocity the identity at `0`, and has near `1` a right inverse that is
smooth along smooth families. -/
theorem exists_exponential_inverse {ex : E → G}
    (hex : ∀ v, ρ (ex v) = NormedSpace.exp (repDeriv ρ v))
    (hexs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ex) (hex0 : ex 0 = 1) :
    rightLogDeriv 𝓘(ℝ, E) ex 0 = ContinuousLinearMap.id ℝ E ∧
      ∃ lg : G → E, lg 1 = 0 ∧ (∀ᶠ k in 𝓝 (1 : G), ex (lg k) = k) ∧
        ∀ {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (y : P → G) (p : P),
          ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ y p → y p = 1 → ContDiffAt ℝ ∞ (fun q => lg (y q)) p := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have he : HasFDerivAt (fun v => ρ (ex v)) (repDeriv (E := E) ρ) 0 := by
    simp only [hex]
    have h : HasFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A) (repDeriv (E := E) ρ 0) := by
      rw [map_zero]
      exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).hasFDerivAt
    exact (h.comp 0 (repDeriv (E := E) ρ).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have hr : rightLogDeriv 𝓘(ℝ, E) ex 0 = ContinuousLinearMap.id ℝ E := by
    refine ContinuousLinearMap.ext fun v => repDeriv_injective hρ hinj ?_
    have h := DFunLike.congr_fun ((hasFDerivAt_rep_comp_right hρ (hexs 0)).unique he) v
    simpa [rightLogDeriv, hex0] using h
  refine ⟨hr, ?_⟩
  let κ : E → E := fun v => chart 𝓘(ℝ, E) G (ex v)
  have hκ : ContDiffAt ℝ ∞ κ 0 := contDiffAt_chart_comp_of_eq_one 𝓘(ℝ, E) (hexs 0) hex0
  have hκd : HasFDerivAt κ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 := by
    refine (hκ.differentiableAt (by simp)).hasFDerivAt.congr_fderiv ?_
    rw [rightLogDeriv, hex0, chartAd_one, ContinuousLinearMap.id_comp,
      logDeriv_of_eq_one 𝓘(ℝ, E) hex0] at hr
    exact hr
  have hκ0 : κ 0 = origin 𝓘(ℝ, E) G := by simp [κ, hex0]
  set l := hκ.localInverse hκd (by simp) with hl
  have hright : ∀ᶠ z in 𝓝 (κ 0), κ (l z) = z :=
    (hκ.hasStrictFDerivAt' hκd (by simp)).eventually_right_inverse
  have hlsm : ContDiffAt ℝ ∞ l (κ 0) := hκ.to_localInverse hκd (by simp)
  have hl0 : l (κ 0) = 0 := hκ.localInverse_apply_image hκd (by simp)
  have hsrc : ∀ᶠ k in 𝓝 (1 : G), k ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source :=
    extChartAt_source_mem_nhds 1
  have hc : ContinuousAt (chart 𝓘(ℝ, E) G) 1 := continuousAt_extChartAt 1
  have hc1 : chart 𝓘(ℝ, E) G 1 = κ 0 := hκ0.symm
  refine ⟨fun k => l (chart 𝓘(ℝ, E) G k), ?_, ?_, fun y p hy hyp => ?_⟩
  · show l (chart 𝓘(ℝ, E) G 1) = 0
    rw [hc1, hl0]
  · have hlg : ContinuousAt (fun k => ex (l (chart 𝓘(ℝ, E) G k))) (1 : G) :=
      hexs.continuous.continuousAt.comp (ContinuousAt.comp (g := l)
        (show ContinuousAt l (chart 𝓘(ℝ, E) G 1) by rw [hc1]; exact hlsm.continuousAt) hc)
    have h1 : ex (l (chart 𝓘(ℝ, E) G 1)) = 1 := by
      show ex (l (origin 𝓘(ℝ, E) G)) = 1
      rw [← hκ0, hl0, hex0]
    filter_upwards [hsrc, hlg.preimage_mem_nhds (by rw [h1]; exact hsrc),
      hc.eventually (show ∀ᶠ z in 𝓝 (chart 𝓘(ℝ, E) G 1), κ (l z) = z by rw [hc1]; exact hright)]
      with k hk hk' hkr
    exact (extChartAt 𝓘(ℝ, E) (1 : G)).injOn hk' hk hkr
  · refine ContDiffAt.comp (g := l) p ?_ (contDiffAt_chart_comp_of_eq_one 𝓘(ℝ, E) hy hyp)
    rw [hyp, hc1]
    exact hlsm

variable [ConnectedSpace G] {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hnd : ∀ a, (∀ b, Bc a b = 0) → a = 0)

omit [T2Space G] [CompactSpace G] in
include hB hsym hnd in
/-- **The cocycles at representations with minimal infinitesimal centraliser have one
dimension.** -/
theorem finrank_ker_relatorDifferential_eq {φ φ' : π →* G}
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)
    (hφ' : φ' ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) :
    finrank ℝ (LinearMap.ker (relatorDifferential (adjointSurfaceRep φ e (E := E))
        (surfaceA g) (surfaceB g))) =
      finrank ℝ (LinearMap.ker (relatorDifferential (adjointSurfaceRep φ' e (E := E))
        (surfaceA g) (surfaceB g))) := by
  have hrange : ∀ ψ : π →* G, ψ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π →
      LinearMap.range (relatorDifferential (adjointSurfaceRep ψ e (E := E))
        (surfaceA g) (surfaceB g)) =
        Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G) := fun ψ hψ => by
    rw [range_relatorDifferential (B := Bc.toBilinForm) (fun w a b => hB _ a b)
      ⟨hnd, fun b hb => hnd b fun a => by rw [hsym]; exact hb a⟩
      fun a b hab => by rw [← hab]; exact hsym b a]
    congr 1
    rw [minimalInfinitesimalCentralizer_eq_center] at hψ
    ext z
    rw [← SetLike.mem_coe, ← SetLike.mem_coe]
    refine ⟨fun hz => (hψ z).1 fun γ => ?_, fun hz =>
      mem_fixedSpace.2 fun i => ⟨(hψ z).2 hz _, (hψ z).2 hz _⟩⟩
    have h := apply_eq_of_mem_closure hz (w := e γ) (closure_surface_eq_top ▸ Subgroup.mem_top _)
    simpa [adjointSurfaceRep] using h
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (relatorDifferential (adjointSurfaceRep φ e (E := E)) (surfaceA g) (surfaceB g))
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (relatorDifferential (adjointSurfaceRep φ' e (E := E)) (surfaceA g) (surfaceB g))
  rw [hrange φ hφ] at h1
  rw [hrange φ' hφ'] at h2
  omega

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G] in
/-- Tuples that solve the linearised relation after translation from the left are as many as the
cocycles. -/
theorem finrank_translated_ker_relatorDifferential {φ : π →* G} (x : Fin g ⊕ Fin g → G)
    {K : Submodule ℝ (Fin g ⊕ Fin g → E)}
    (hK : ∀ v, v ∈ K ↔ relatorDifferential (adjointSurfaceRep φ e (E := E)) (surfaceA g)
      (surfaceB g) (fun i => chartAd 𝓘(ℝ, E) (x (.inl i)) (v (.inl i)),
        fun i => chartAd 𝓘(ℝ, E) (x (.inr i)) (v (.inr i))) = 0) :
    finrank ℝ K = finrank ℝ (LinearMap.ker (relatorDifferential
      (adjointSurfaceRep φ e (E := E)) (surfaceA g) (surfaceB g))) := by
  have hAd : ∀ (k : G) (a : E), chartAd 𝓘(ℝ, E) k⁻¹ (chartAd 𝓘(ℝ, E) k a) = a := fun k a => by
    simpa using chartAd_apply_inv 𝓘(ℝ, E) k⁻¹ a
  let T : K →ₗ[ℝ] LinearMap.ker (relatorDifferential (adjointSurfaceRep φ e (E := E))
      (surfaceA g) (surfaceB g)) :=
    LinearMap.codRestrict _ ((LinearMap.pi fun i => (chartAd 𝓘(ℝ, E) (x (.inl i))).toLinearMap ∘ₗ
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin g ⊕ Fin g => E) (Sum.inl i)).prod
          (LinearMap.pi fun i => (chartAd 𝓘(ℝ, E) (x (.inr i))).toLinearMap ∘ₗ
            LinearMap.proj (R := ℝ) (φ := fun _ : Fin g ⊕ Fin g => E) (Sum.inr i)) ∘ₗ K.subtype)
      fun v => (hK _).1 v.2
  refine (LinearEquiv.ofBijective T ⟨fun a b h => Subtype.ext (funext fun i => ?_), fun p => ?_⟩
    ).finrank_eq
  · rcases i with i | i
    exacts [LeftInverse.injective (hAd _)
        (congrFun (congrArg (fun q => (Subtype.val q).1) h) i),
      LeftInverse.injective (hAd _) (congrFun (congrArg (fun q => (Subtype.val q).2) h) i)]
  · refine ⟨⟨fun i => chartAd 𝓘(ℝ, E) (x i)⁻¹ (Sum.elim p.1.1 p.1.2 i), (hK _).2 ?_⟩, ?_⟩
    · simp only [chartAd_apply_inv, Sum.elim_inl, Sum.elim_inr]
      exact p.2
    · exact Subtype.ext (Prod.ext (funext fun i => chartAd_apply_inv _ _ _)
        (funext fun i => chartAd_apply_inv _ _ _))

include hρ hinj e hB hsym hnd in
/-- **Analytic parametrisations.**  Near a representation with minimal infinitesimal centraliser
there is a family over a ball of such representations, analytic in `ρ`, that covers a
neighbourhood and in which every cocycle is exactly one velocity. -/
theorem exists_analyticFamily {φ : π →* G}
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) :
    ∃ (n : ℕ) (N : Set (EuclideanSpace ℝ (Fin n))) (τ : EuclideanSpace ℝ (Fin n) → (π →* G)),
      IsOpen N ∧ Convex ℝ N ∧ 0 ∈ N ∧ τ 0 = φ ∧
      (∀ z ∈ N, τ z ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) ∧
      (∀ γ, ∀ z ∈ N, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞
        (fun q => τ q γ) z) ∧
      (∀ γ, AnalyticOnNhd ℝ (fun z => ρ (τ z γ)) N) ∧
      @nhds _ (homTopology π G) φ ≤ map τ (𝓝 0) ∧
      ∀ z ∈ N, ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ z a) (u b)) →
        ∃! w, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) z w = u γ := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨ex, hex, hexs, hex0, -⟩ := exists_smooth_exponential (E := E) hρ hinj
  obtain ⟨hexd, lg, hlg1, hlgr, hlgs⟩ := exists_exponential_inverse hρ hinj hex hexs hex0
  set x₀ := genValues e φ with hx₀
  let val : (Fin g ⊕ Fin g → E) → Fin g ⊕ Fin g → G := fun ξ i => x₀ i * ex (ξ i)
  have hval0 : val 0 = x₀ := funext fun i => by simp [val, hex0]
  have hval_an : ∀ w ξ, AnalyticAt ℝ (fun η => ρ (FreeGroup.lift (val η) w)) ξ := fun w ξ =>
    analyticAt_rep_freeLift (fun i => by
      simp only [val, map_mul, hex]
      exact analyticAt_const.mul ((NormedSpace.exp_analytic _).comp
        (((repDeriv (E := E) ρ).analyticAt _).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g ⊕ Fin g => E) i).analyticAt
            ξ)))) w
  have hval_sm : ∀ w ξ, ContMDiffAt 𝓘(ℝ, Fin g ⊕ Fin g → E) 𝓘(ℝ, E) ∞
      (fun η => FreeGroup.lift (val η) w) ξ := fun w ξ =>
    contMDiffAt_freeLift (fun i => contMDiffAt_const.mul
      ((hexs _).comp ξ (contDiff_apply ℝ E i).contDiffAt.contMDiffAt)) w
  let U : (Fin g ⊕ Fin g → E) → FreeGroup (Fin g ⊕ Fin g) → E := fun v w =>
    rightLogDeriv 𝓘(ℝ, E) (fun η => FreeGroup.lift (val η) w) 0 v
  have hUgen : ∀ v i, U v (FreeGroup.of i) = chartAd 𝓘(ℝ, E) (x₀ i) (v i) := fun v i => by
    have h1 : ContMDiffAt 𝓘(ℝ, Fin g ⊕ Fin g → E) 𝓘(ℝ, E) ∞
        (fun η : Fin g ⊕ Fin g → E => ex (η i)) 0 :=
      (hexs _).comp 0 (contDiff_apply ℝ E i).contDiffAt.contMDiffAt
    simp only [U, FreeGroup.lift_apply_of, val]
    rw [rightLogDeriv_mul 𝓘(ℝ, E) contMDiffAt_const h1, rightLogDeriv_const,
      rightLogDeriv_comp 𝓘(ℝ, E) (y := ex) (f := fun η : Fin g ⊕ Fin g → E => η i) (hexs _)
        (differentiableAt_apply i 0),
      show fderiv ℝ (fun η : Fin g ⊕ Fin g → E => η i) 0 = ContinuousLinearMap.proj i from
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g ⊕ Fin g => E) i).fderiv]
    simp [hexd]
  have hAdinj : ∀ k : G, Injective (chartAd 𝓘(ℝ, E) k) := fun k a b h => by
    have h' := congrArg (chartAd 𝓘(ℝ, E) k⁻¹) h
    have hc : ∀ a, chartAd 𝓘(ℝ, E) k⁻¹ (chartAd 𝓘(ℝ, E) k a) = a := fun a => by
      simpa using chartAd_apply_inv 𝓘(ℝ, E) k⁻¹ a
    rwa [hc, hc] at h'
  -- the relation and its differential
  set r := freeRelator g
  have hr0 : FreeGroup.lift (val 0) r = 1 := by rw [hval0]; exact lift_genValues_freeRelator e φ
  let R : (Fin g ⊕ Fin g → E) → A := fun ξ => ρ (FreeGroup.lift (val ξ) r)
  set D₀ := fderiv ℝ R 0
  have hD₀ : ∀ v, D₀ v = repDeriv ρ (U v r) := fun v => by
    show fderiv ℝ (fun η => ρ (FreeGroup.lift (val η) r)) 0 v = _
    rw [(hasFDerivAt_rep_comp_right hρ (hval_sm r 0)).fderiv]
    simp [U, rightLogDeriv, hr0]
  have hUr : ∀ v, U v r = relatorDifferential (adjointSurfaceRep φ e (E := E)) (surfaceA g)
      (surfaceB g) (fun i => chartAd 𝓘(ℝ, E) (x₀ (.inl i)) (v (.inl i)),
        fun i => chartAd 𝓘(ℝ, E) (x₀ (.inr i)) (v (.inr i))) := fun v => by
    refine (rightLogDeriv_lift_freeRelator e (y := val) (fun s => ?_) hval0 v).trans
      (congrArg _ (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
    · simpa using hval_sm (FreeGroup.of s) 0
    · simpa [U] using hUgen v (.inl i)
    · simpa [U] using hUgen v (.inr i)
  -- the tangent space at the base point consists of cocycle values
  let K := LinearMap.ker D₀.toLinearMap
  have hK : ∀ v, v ∈ K ↔ relatorDifferential (adjointSurfaceRep φ e (E := E)) (surfaceA g)
      (surfaceB g) (fun i => chartAd 𝓘(ℝ, E) (x₀ (.inl i)) (v (.inl i)),
        fun i => chartAd 𝓘(ℝ, E) (x₀ (.inr i)) (v (.inr i))) = 0 := fun v => by
    rw [← hUr, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hD₀]
    exact map_eq_zero_iff _ (repDeriv_injective hρ hinj)
  let L : EuclideanSpace ℝ (Fin (finrank ℝ K)) ≃L[ℝ] K :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  -- the part of full rank of the relation
  obtain ⟨Cr, hCr⟩ := (LinearMap.range D₀.toLinearMap).exists_isCompl
  obtain ⟨Ck, hCk⟩ := K.exists_isCompl
  let Pr : A →L[ℝ] LinearMap.range D₀.toLinearMap := LinearMap.toContinuousLinearMap
    ((LinearMap.range D₀.toLinearMap).projectionOnto Cr hCr)
  let Pk : (Fin g ⊕ Fin g → E) →L[ℝ] K :=
    LinearMap.toContinuousLinearMap (K.projectionOnto Ck hCk)
  let Ψ : (Fin g ⊕ Fin g → E) → LinearMap.range D₀.toLinearMap × K := fun ξ =>
    (Pr (R ξ - 1), Pk ξ)
  have hΨan : AnalyticAt ℝ Ψ 0 :=
    ((Pr.analyticAt _).comp ((hval_an r 0).sub analyticAt_const)).prod (Pk.analyticAt 0)
  let dΨ := (Pr.comp D₀).prod Pk
  have hΨd : HasFDerivAt Ψ dΨ 0 :=
    (Pr.hasFDerivAt.comp 0 ((hval_an r 0).differentiableAt.hasFDerivAt.sub_const 1)).prodMk
      Pk.hasFDerivAt
  have hdinj : Injective dΨ.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 (show (Pr (D₀ v), Pk v) = 0 from hv)
    have hvK : v ∈ K := by
      have h := Submodule.projectionOnto_apply_left hCr ⟨D₀ v, LinearMap.mem_range_self _ v⟩
      exact Subtype.ext_iff.1 (h.symm.trans h1)
    exact Subtype.ext_iff.1 ((Submodule.projectionOnto_apply_left hCk ⟨v, hvK⟩).symm.trans h2)
  let Φ := (LinearMap.linearEquivOfInjective dΨ.toLinearMap hdinj (by
    rw [finrank_prod, LinearMap.finrank_range_add_finrank_ker])).toContinuousLinearEquiv
  have hΨd' : HasFDerivAt Ψ (Φ : (Fin g ⊕ Fin g → E) →L[ℝ] _) 0 :=
    hΨd.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  have hΨω : ContDiffAt ℝ ω Ψ 0 := hΨan.contDiffAt
  set Gi := hΨω.localInverse hΨd' (by simp) with hGi
  have hleft : ∀ᶠ ξ in 𝓝 (0 : Fin g ⊕ Fin g → E), Gi (Ψ ξ) = ξ :=
    (hΨω.hasStrictFDerivAt' hΨd' (by simp)).eventually_left_inverse
  have hΨ0 : Ψ 0 = 0 := by
    show (Pr (R 0 - 1), Pk 0) = 0
    simp [R, hr0]
  have hGian : AnalyticAt ℝ Gi 0 := hΨ0 ▸ (hΨω.to_localInverse hΨd' (by simp)).analyticAt
  let ξ' : EuclideanSpace ℝ (Fin (finrank ℝ K)) → Fin g ⊕ Fin g → E := fun z => Gi (0, L z)
  have hξ'0 : ξ' 0 = 0 := by
    show Gi (0, L 0) = 0
    rw [map_zero, Prod.mk_zero_zero, ← hΨ0]
    exact hleft.self_of_nhds
  have hξ'an : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin (finrank ℝ K))), AnalyticAt ℝ ξ' z := by
    refine AnalyticAt.eventually_analyticAt ?_
    exact AnalyticAt.comp (g := Gi) (by rw [map_zero]; exact hGian)
      (analyticAt_const.prod (L.toContinuousLinearMap.analyticAt 0))
  -- the smooth parametrisation lies in the analytic one and fills it
  obtain ⟨m, V, ρ₀, x, hρ₀, hρ₀x, hρ₀W, hρ₀sm, hρ₀sp⟩ :=
    exists_localParametrization e Bc hB hsym hnd φ hφ
  let ξ₀ : EuclideanSpace ℝ (Fin m) → Fin g ⊕ Fin g → E := fun y i =>
    lg ((x₀ i)⁻¹ * genValues e (ρ₀ y) i)
  have hy1 : ∀ i, (x₀ i)⁻¹ * genValues e (ρ₀ x) i = 1 := fun i => by
    rw [hρ₀x, hx₀, inv_mul_cancel]
  have hysm : ∀ i, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞
      (fun y => (x₀ i)⁻¹ * genValues e (ρ₀ y) i) (x : EuclideanSpace ℝ (Fin m)) := fun i =>
    contMDiffAt_const.mul (hρ₀sm _ x x.2)
  have hξ₀sm : ContDiffAt ℝ ∞ ξ₀ x := contDiffAt_pi.2 fun i => hlgs _ _ (hysm i) (hy1 i)
  have hξ₀x : ξ₀ x = 0 := funext fun i => by show lg _ = 0; rw [hy1]; exact hlg1
  have hgood : ∀ᶠ y in 𝓝 (x : EuclideanSpace ℝ (Fin m)),
      val (ξ₀ y) = genValues e (ρ₀ y) ∧ y ∈ V ∧ Gi (Ψ (ξ₀ y)) = ξ₀ y := by
    refine Eventually.and ?_ ((V.isOpen.eventually_mem x.2).and
      (hξ₀sm.continuousAt.eventually (by rw [hξ₀x]; exact hleft)))
    have : ∀ i, ∀ᶠ y in 𝓝 (x : EuclideanSpace ℝ (Fin m)),
        ex (ξ₀ y i) = (x₀ i)⁻¹ * genValues e (ρ₀ y) i := fun i =>
      (hysm i).continuousAt.eventually (show ∀ᶠ k in 𝓝 ((x₀ i)⁻¹ * genValues e (ρ₀ x) i),
        ex (lg k) = k by rw [hy1]; exact hlgr)
    filter_upwards [eventually_all.2 this] with y hy
    funext i
    show x₀ i * ex (ξ₀ y i) = _
    rw [hy, mul_inv_cancel_left]
  let s : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (finrank ℝ K)) := fun y =>
    L.symm (Pk (ξ₀ y))
  have hs : ContDiffAt ℝ ∞ s x :=
    L.symm.contDiff.contDiffAt.comp _ (Pk.contDiff.contDiffAt.comp _ hξ₀sm)
  have hs0 : s x = 0 := by show L.symm (Pk (ξ₀ x)) = 0; rw [hξ₀x, map_zero, map_zero]
  have hsurj : LinearMap.range (fderiv ℝ s x).toLinearMap = ⊤ := by
    refine LinearMap.range_eq_top.2 fun k => ?_
    obtain ⟨u, hu, huv⟩ := exists_surfaceCocycle (ρ := adjointSurfaceRep φ e (E := E)) _
      ((hK _).1 (L k).2)
    obtain ⟨v, hv⟩ := hρ₀sp (fun γ => u (e γ)) fun a b => by simp [hu, adjointSurfaceRep]
    refine ⟨v, ?_⟩
    have hd : ∀ i, fderiv ℝ ξ₀ x v i = (L k : Fin g ⊕ Fin g → E) i := by
      intro i
      have heq : (fun y => ρ₀ y (e.symm (PresentedGroup.of i))) =ᶠ[𝓝 (x : EuclideanSpace ℝ (Fin m))]
          fun y => FreeGroup.lift (val (ξ₀ y)) (FreeGroup.of i) :=
        hgood.mono fun y hy => by
          show _ = FreeGroup.lift (val (ξ₀ y)) (FreeGroup.of i)
          rw [FreeGroup.lift_apply_of, hy.1]
          rfl
      have h := hv (e.symm (PresentedGroup.of i))
      rw [rightLogDeriv_congr 𝓘(ℝ, E) heq, rightLogDeriv_comp 𝓘(ℝ, E)
        (y := fun η => FreeGroup.lift (val η) (FreeGroup.of i)) (hval_sm _ _)
        (hξ₀sm.differentiableAt (by simp)), hξ₀x, ContinuousLinearMap.comp_apply,
        e.apply_symm_apply] at h
      refine (hAdinj (x₀ i)) ?_
      refine (hUgen _ i).symm.trans (h.trans ?_)
      rcases i with i | i
      exacts [(huv i).1, (huv i).2]
    show fderiv ℝ (fun y => L.symm (Pk (ξ₀ y))) x v = k
    have hsd : HasFDerivAt (fun y => L.symm (Pk (ξ₀ y)))
        (L.symm.toContinuousLinearMap.comp (Pk.comp (fderiv ℝ ξ₀ x))) x :=
      L.symm.toContinuousLinearMap.hasFDerivAt.comp (x : EuclideanSpace ℝ (Fin m))
        (Pk.hasFDerivAt.comp (x : EuclideanSpace ℝ (Fin m))
          (hξ₀sm.differentiableAt (by simp)).hasFDerivAt)
    rw [hsd.fderiv]
    show L.symm (Pk (fderiv ℝ ξ₀ x v)) = k
    rw [show fderiv ℝ ξ₀ x v = (L k : Fin g ⊕ Fin g → E) from funext hd]
    exact L.symm_apply_eq.2 (Submodule.projectionOnto_apply_left hCk (L k))
  have hfac : ∀ᶠ y in 𝓝 (x : EuclideanSpace ℝ (Fin m)),
      y ∈ V ∧ val (ξ' (s y)) = genValues e (ρ₀ y) := by
    filter_upwards [hgood] with y hy
    refine ⟨hy.2.1, ?_⟩
    have hR : R (ξ₀ y) = 1 := by
      show ρ (FreeGroup.lift (val (ξ₀ y)) r) = 1
      rw [hy.1, lift_genValues_freeRelator, map_one]
    show val (Gi (0, L (s y))) = _
    rw [← hy.1, show ((0, L (s y)) : LinearMap.range D₀.toLinearMap × K) = Ψ (ξ₀ y) by
      show _ = (Pr (R (ξ₀ y) - 1), Pk (ξ₀ y))
      simp [s, hR], hy.2.2]
  have hfill : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin (finrank ℝ K))),
      ∃ y : V, val (ξ' z) = genValues e (ρ₀ y) := by
    rw [← hs0, ← (hs.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj hsurj, eventually_map]
    exact hfac.mono fun y hy => ⟨⟨y, hy.1⟩, hy.2⟩
  let τ : EuclideanSpace ℝ (Fin (finrank ℝ K)) → (π →* G) := fun z =>
    if h : FreeGroup.lift (val (ξ' z)) r = 1 then homOfValues e (val (ξ' z)) h else φ
  have hτ : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin (finrank ℝ K))),
      τ z ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π ∧
        ∀ w, τ z (e.symm (PresentedGroup.mk _ w)) = FreeGroup.lift (val (ξ' z)) w := by
    filter_upwards [hfill] with z ⟨y, hy⟩
    have h : FreeGroup.lift (val (ξ' z)) r = 1 := by rw [hy, lift_genValues_freeRelator]
    have heq : τ z = ρ₀ y := genValues_injective e (by
      simp only [τ, dif_pos h, genValues_homOfValues]
      exact hy)
    refine ⟨heq ▸ hρ₀W y, fun w => ?_⟩
    rw [heq, apply_symm_mk, hy]
  have hτsm : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin (finrank ℝ K))), AnalyticAt ℝ ξ' z ∧
      ∀ᶠ q in 𝓝 z, ∀ w, τ q (e.symm (PresentedGroup.mk _ w)) = FreeGroup.lift (val (ξ' q)) w :=
    hξ'an.and ((hτ.mono fun z h => h.2).eventually_nhds)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hτ.and hτsm)
  -- velocities are the composites of the derivative of the coordinates with those of the tuples
  have hsm : ∀ γ, ∀ z ∈ ball 0 δ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ K)))
      𝓘(ℝ, E) ∞ (fun q => τ q γ) z := fun γ z hz => by
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e γ)
    refine ((hval_sm w _).comp z (hball z hz).2.1.contDiffAt.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(hball z hz).2.2] with q hq
    show τ q γ = _
    rw [← e.symm_apply_apply γ, ← hw, hq w]
    rfl
  let W : EuclideanSpace ℝ (Fin (finrank ℝ K)) →
      EuclideanSpace ℝ (Fin (finrank ℝ K)) →L[ℝ] (Fin g ⊕ Fin g → E) := fun z =>
    ContinuousLinearMap.pi fun i =>
      rightLogDeriv 𝓘(ℝ, E) (fun q => τ q (e.symm (PresentedGroup.of i))) z
  have hτan : ∀ γ, AnalyticOnNhd ℝ (fun z => ρ (τ z γ)) (ball 0 δ) := fun γ z hz => by
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e γ)
    refine ((hval_an w _).comp (hball z hz).2.1).congr ?_
    filter_upwards [(hball z hz).2.2] with q hq
    show ρ (FreeGroup.lift (val (ξ' q)) w) = ρ (τ q γ)
    rw [← hq w, hw, e.symm_apply_apply]
  have hWc : ContinuousAt W 0 := by
    refine continuousAt_clm_apply.2 fun k => continuousAt_pi.2 fun i => ?_
    exact ((analyticOnNhd_rightLogDeriv_of_rep hρ hinj isOpen_ball (fun q hq => hsm _ q hq)
      (hτan (e.symm (PresentedGroup.of i))) 0 (mem_ball_self hδ)).continuousAt).clm_apply
        continuousAt_const
  have hW0 : ∀ k i, W 0 k i = chartAd 𝓘(ℝ, E) (x₀ i) (fderiv ℝ ξ' 0 k i) := fun k i => by
    show rightLogDeriv 𝓘(ℝ, E) (fun q => τ q (e.symm (PresentedGroup.of i))) 0 k = _
    have heq : (fun q => τ q (e.symm (PresentedGroup.of i))) =ᶠ[𝓝 0]
        fun q => FreeGroup.lift (val (ξ' q)) (FreeGroup.of i) :=
      (hball 0 (mem_ball_self hδ)).2.2.mono fun q hq => hq (FreeGroup.of i)
    rw [rightLogDeriv_congr 𝓘(ℝ, E) heq,
      rightLogDeriv_comp 𝓘(ℝ, E) (y := fun η => FreeGroup.lift (val η) (FreeGroup.of i))
        (hval_sm _ _) (hball 0 (mem_ball_self hδ)).2.1.differentiableAt,
      ContinuousLinearMap.comp_apply, hξ'0]
    exact hUgen _ i
  have hξ'd : ∀ k, fderiv ℝ ξ' 0 k = (L k : Fin g ⊕ Fin g → E) := fun k => by
    have hGd : HasFDerivAt Gi (Φ.symm : _ →L[ℝ] _) 0 :=
      hΨ0 ▸ ((hΨω.hasStrictFDerivAt' hΨd' (by simp)).to_localInverse).hasFDerivAt
    have h := HasFDerivAt.comp (g := Gi) (f := fun z => ((0 : LinearMap.range D₀.toLinearMap), L z))
      (0 : EuclideanSpace ℝ (Fin (finrank ℝ K))) (by rw [map_zero]; exact hGd)
      ((hasFDerivAt_const (0 : LinearMap.range D₀.toLinearMap) _).prodMk L.hasFDerivAt)
    rw [show ξ' = Gi ∘ fun z => ((0 : LinearMap.range D₀.toLinearMap), L z) from rfl, h.fderiv]
    show Φ.symm (0, L k) = _
    refine Φ.symm_apply_eq.2 (Prod.ext ?_ ?_)
    · show 0 = Pr (D₀ (L k : Fin g ⊕ Fin g → E))
      rw [show D₀ (L k : Fin g ⊕ Fin g → E) = 0 from (L k).2, map_zero]
    · exact (Submodule.projectionOnto_apply_left hCk (L k)).symm
  have hW0inj : Injective (W 0) := fun k k' h => L.injective (Subtype.ext (funext fun i =>
    hAdinj (x₀ i) (by rw [← hξ'd, ← hξ'd, ← hW0, ← hW0, h])))
  have hnhds : @nhds _ (homTopology π G) φ ≤ map τ (𝓝 0) := by
    let _ := homTopology π G
    have hopen := (⟨hρ₀.isEmbedding, hρ₀.isOpen_range⟩ :
      Topology.IsOpenEmbedding fun y : V => ρ₀ y).map_nhds_eq x
    rw [hρ₀x] at hopen
    rw [← hopen, ← hs0]
    intro S hS
    refine Filter.mem_map.2 ?_
    have hsx : ∀ᶠ y in 𝓝 (x : EuclideanSpace ℝ (Fin m)), τ (s y) = ρ₀ y := by
      filter_upwards [hfac, hs.continuousAt.eventually (show ∀ᶠ z in 𝓝 (s x),
        ∀ w, τ z (e.symm (PresentedGroup.mk _ w)) = FreeGroup.lift (val (ξ' z)) w by
          rw [hs0]; exact hτ.mono fun z h => h.2)] with y hy hyτ
      refine genValues_injective e (funext fun i => ?_)
      exact ((hyτ (FreeGroup.of i)).trans (FreeGroup.lift_apply_of ..)).trans (congrFun hy.2 i)
    filter_upwards [continuous_subtype_val.continuousAt.eventually hsx,
      (hs.continuousAt.comp (continuous_subtype_val.continuousAt (x := x))).preimage_mem_nhds
        (Filter.mem_map.1 hS)] with y h1 h2
    show ρ₀ y ∈ S
    exact h1 ▸ h2
  obtain ⟨δ', hδ', hball'⟩ := Metric.eventually_nhds_iff_ball.1
    (hWc.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem hW0inj))
  refine ⟨finrank ℝ K, ball 0 (min δ δ'), τ, isOpen_ball, convex_ball _ _,
    mem_ball_self (lt_min hδ hδ'), ?_,
    fun z hz => (hball z (ball_subset_ball (min_le_left _ _) hz)).1.1,
    fun γ z hz => hsm γ z (ball_subset_ball (min_le_left _ _) hz),
    fun γ => (hτan γ).mono (ball_subset_ball (min_le_left _ _)), hnhds, fun z hz u hu => ?_⟩
  · refine genValues_injective e (funext fun i => ?_)
    exact ((hball 0 (mem_ball_self hδ)).1.2 (FreeGroup.of i)).trans
      (by rw [hξ'0, hval0]; simp [hx₀])
  obtain ⟨hmin, -⟩ := (hball z (ball_subset_ball (min_le_left _ _) hz)).1
  refine existsUnique_velocity_of_injective e
    (fun γ => hsm γ z (ball_subset_ball (min_le_left _ _) hz)) (fun v hv =>
      hball' z (ball_subset_ball (min_le_right _ _) hz)
        ((funext hv : W z v = 0).trans (map_zero _).symm)) ?_ hu
  rw [finrank_euclideanSpace_fin, finrank_ker_relatorDifferential_eq e Bc hB hsym hnd hmin hφ]
  exact finrank_translated_ker_relatorDifferential e x₀ hK

end Goldman.CompactErgodicity
