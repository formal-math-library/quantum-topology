/-
Invariant almost complex structures read in charts and in coordinates near a curve.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Tube
import Canon.Lemmas.EmbeddedContact.Stable
import Canon.Lemmas.Manifold.Divergence.ChartField
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Invariant structures in coordinates

The almost complex structure of a stable Hamiltonian structure is smooth, and so is its pull-back to
coordinates near a curve.

## Main results

* `EmbeddedContact.IsStableStructure.contMDiff_complex`: the complex structure takes smooth fields
  to smooth fields.
* `EmbeddedContact.IsStableStructure.contDiffOn_chartStructure`: the almost complex structure is
  smooth in charts.
* `EmbeddedContact.Ends.exists_pulledStructure`: the pull-back to coordinates near a closed curve.
-/

open Filter Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The product of the identity of the line with the change of coordinates at the point `x` from the
chart at `x₁` to the chart at `x₂`. -/
def lineChange (x₁ x₂ x : M) : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 3) x₁ x₂ x)

theorem lineChange_comp {x₁ x₂ x : M}
    (h₁ : x ∈ (extChartAt (𝓡 3) x₁).source) (h₂ : x ∈ (extChartAt (𝓡 3) x₂).source) :
    (lineChange x₂ x₁ x).comp (lineChange x₁ x₂ x) = .id ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) := by
  refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
  exact (tangentCoordChange_comp ⟨⟨h₁, h₂⟩, h₁⟩).trans (tangentCoordChange_self h₁)

/-- The structure `X` read in the chart at `x₀`. -/
def chartStructure (X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3))
    (x₀ : M) (z : EuclideanSpace ℝ (Fin 3)) :
    ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  let x := (extChartAt (𝓡 3) x₀).symm z
  (lineChange x x₀ x).comp ((X x).comp (lineChange x₀ x x))

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} {R : (x : M) → TangentSpace (𝓡 3) x}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

omit [IsManifold (𝓡 3) ∞ M] in
theorem invariantStructure_apply (x : M) (a : ℝ) (v : TangentSpace (𝓡 3) x) :
    invariantStructure α R J x (a, v) = (-α x (fun _ => v), a • R x + J x v) := by
  refine Prod.ext (congrArg Neg.neg (congrArg (α x) (funext fun i => ?_))) rfl
  rw [Subsingleton.elim i 0]
  exact Function.update_self ..

omit [IsManifold (𝓡 3) ∞ M] in
theorem invariantStructure_height (x : M) (a : ℝ) :
    invariantStructure α R J x (a, 0) = (0, a • R x) := by
  refine (invariantStructure_apply x a 0).trans (Prod.ext ?_ ?_)
  · exact (congrArg Neg.neg (map_zero ((ContinuousAlternatingMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 3) x) ℝ (0 : Fin 1)).symm (α x)))).trans neg_zero
  · exact (congrArg (a • R x + ·) (map_zero (J x))).trans (add_zero _)

/-- The square of an invariant almost complex structure is minus one. -/
theorem IsStableStructure.invariantStructure_apply_apply (h : IsStableStructure α η R J) (x : M)
    (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    invariantStructure α R J x (invariantStructure α R J x v) = -v := by
  let A : TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) ℝ (0 : Fin 1)).symm (α x)
  have hA (u : TangentSpace (𝓡 3) x) : α x (fun _ => u) = A u := rfl
  obtain ⟨a, w⟩ := v
  let w' : TangentSpace (𝓡 3) x := w
  have h1 : A (R x) = 1 := h.form_field x
  have h2 : A (J x w') = 0 := h.form_complex x w'
  have h3 : J x (J x w') = A w' • R x - w' := by
    have h3 := h.complex_complex x (w' - A w' • R x) (by rw [hA, map_sub, map_smul, h1]; simp)
    rw [map_sub, map_smul, h.complex_field, smul_zero, sub_zero] at h3
    rw [h3, neg_sub]
  have h4 : invariantStructure α R J x (a, w) = (-A w', a • R x + J x w') :=
    invariantStructure_apply x a w'
  rw [h4]
  refine (invariantStructure_apply x (-A w') (a • R x + J x w')).trans (Prod.ext ?_ ?_)
  · change -A (a • R x + J x w') = -a
    rw [map_add, map_smul, h1, h2]
    simp
  · change -A w' • R x + J x (a • R x + J x w') = -w'
    rw [map_add, map_smul, h.complex_field, h3, smul_zero, zero_add, neg_smul, sub_eq_add_neg,
      neg_add_cancel_left]

namespace IsStableStructure

variable (h : IsStableStructure α η R J)
include h

/-- The complex structure takes smooth fields to smooth fields. -/
theorem contMDiff_complex {ψ : (x : M) → TangentSpace (𝓡 3) x}
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, J x (ψ x)⟩ : TangentBundle (𝓡 3) M) := by
  intro x₀
  let φ := extChartAt (𝓡 3) x₀
  have h1 := (h.isSmoothEndomorphism x₀).clm_apply (contDiffOn_chartVectorField hψ x₀)
  have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ _ x₀ :=
    ((h1.contDiffAt ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds
      (mem_extChartAt_target x₀))).contMDiffAt).comp x₀ contMDiffAt_extChartAt
  refine (Bundle.contMDiffAt_section _).2 (h2.congr_of_eventuallyEq ?_)
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x₀] with x hx
  have h3 := tangentCoordChange_apply_eq_chartVectorField ψ x₀ (φ.map_source hx)
  rw [φ.left_inv hx] at h3
  have h4 : x ∈ (extChartAt (𝓡 3) x).source := mem_extChartAt_source x
  have h5 : tangentCoordChange (𝓡 3) x₀ x x (chartVectorField ψ x₀ (φ x)) = ψ x := by
    rw [← h3]
    exact (tangentCoordChange_comp ⟨⟨h4, hx⟩, h4⟩).trans (tangentCoordChange_self h4)
  have h6 (y : M) (hy : y = x) : tangentCoordChange (𝓡 3) x x₀ x (J x (ψ x)) =
      tangentCoordChange (𝓡 3) y x₀ y
        (J y (tangentCoordChange (𝓡 3) x₀ y y (chartVectorField ψ x₀ (φ x)))) := by
    rw [hy, h5]
  exact h6 _ (φ.left_inv hx)

/-- **The almost complex structure** is smooth in charts. -/
theorem contDiffOn_chartStructure (x₀ : M) :
    ContDiffOn ℝ ∞ (chartStructure (invariantStructure α R J) x₀) (extChartAt (𝓡 3) x₀).target := by
  let fst' := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  let snd' := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  have hs : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin 3) => snd')
    (extChartAt (𝓡 3) x₀).target := contDiffOn_const
  have hα := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
    (F := ℝ) (0 : Fin 1)).symm.contDiff.comp_contDiffOn (h.isSmoothForm x₀)
  have hR := (ContinuousLinearMap.smulRightL ℝ (ℝ × EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) fst').contDiff.comp_contDiffOn
      (contDiffOn_chartVectorField h.contMDiff x₀)
  refine ((ContinuousLinearMap.prodₗᵢ ℝ (𝕜 := ℝ) (E := ℝ × EuclideanSpace ℝ (Fin 3)) (F := ℝ)
    (G := EuclideanSpace ℝ (Fin 3))).contDiff
    |>.comp_contDiffOn ((hα.clm_comp hs).neg.prodMk
      (hR.add ((h.isSmoothEndomorphism x₀).clm_comp hs)))).congr fun z hz => ?_
  let x := (extChartAt (𝓡 3) x₀).symm z
  refine ContinuousLinearMap.ext fun v => Prod.ext (congrArg Neg.neg ?_) ?_
  · refine congrArg (α x) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact Function.update_self ..
  · exact (map_add (tangentCoordChange (𝓡 3) x x₀ x) (v.1 • R x) _).trans
      (congrArg₂ _ ((map_smul _ _ _).trans
        (congrArg (v.1 • ·) (tangentCoordChange_apply_eq_chartVectorField R x₀ hz))) rfl)

end IsStableStructure

namespace Ends

variable {X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)} {T : ℝ}
  {Ψ : ℝ × ℂ → M} {p₀ : ℝ × ℂ}

/-- **Pull-backs** of smooth structures are smooth. -/
theorem contDiffAt_pulledStructure
    (hX : ∀ x₀, ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target)
    (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) (hp : (tubeDeriv T Ψ p₀).IsInvertible) :
    (∀ᶠ p in 𝓝 p₀, (tubeDeriv T Ψ p).IsInvertible) ∧ ContDiffAt ℝ ∞ (fun p =>
      (tubeDeriv T Ψ p).inverse.comp ((X (Ψ p)).comp (tubeDeriv T Ψ p))) p₀ := by
  let φ := extChartAt (𝓡 3) (Ψ p₀)
  have hs : ∀ᶠ p in 𝓝 p₀, Ψ p ∈ φ.source :=
    hΨ.continuous.continuousAt.eventually_mem (extChartAt_source_mem_nhds (Ψ p₀))
  have hφ {p : ℝ × ℂ} (hp : Ψ p ∈ φ.source) : ContDiffAt ℝ ∞ (φ ∘ Ψ) p :=
    contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source (𝓡 3)])).comp p (hΨ p))
  let D (p : ℝ × ℂ) : ℝ × ℝ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    (T • ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (φ ∘ Ψ) p)
  have hD : ContDiffAt ℝ ∞ D p₀ :=
    (ContinuousLinearMap.prodMapL ℝ ℝ ℝ (ℝ × ℂ)
      (EuclideanSpace ℝ (Fin 3))).contDiff.contDiffAt.comp p₀
      (contDiffAt_const.prodMk ((hφ (mem_extChartAt_source (Ψ p₀))).fderiv_right le_rfl))
  have hDD : ∀ᶠ p in 𝓝 p₀, D p = (lineChange (Ψ p) (Ψ p₀) (Ψ p)).comp (tubeDeriv T Ψ p) := by
    filter_upwards [hs] with p hp
    refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
    have hp' : Ψ p ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) (Ψ p₀)).source := by
      rwa [← extChartAt_source (𝓡 3)]
    have h1 : fderiv ℝ (φ ∘ Ψ) p = (mfderiv (𝓡 3) (𝓡 3) φ (Ψ p)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp p (mdifferentiableAt_extChartAt hp')
        ((hΨ p).mdifferentiableAt (by simp))
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hp',
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hp'] at h1
    exact DFunLike.congr_fun h1 v.2
  have hL {p : ℝ × ℂ} (hp : Ψ p ∈ φ.source) : (lineChange (Ψ p) (Ψ p₀) (Ψ p)).IsInvertible :=
    .of_inverse (lineChange_comp hp (mem_extChartAt_source _))
      (lineChange_comp (mem_extChartAt_source _) hp)
  have hD₀ : (D p₀).IsInvertible := by
    rw [hDD.self_of_nhds]
    exact (hL (mem_extChartAt_source _)).comp hp
  have hI : ∀ᶠ p in 𝓝 p₀, (D p).IsInvertible := by
    obtain ⟨e, he⟩ := hD₀
    exact hD.continuousAt.eventually_mem (he ▸ ContinuousLinearEquiv.nhds e)
  have hT : ∀ᶠ p in 𝓝 p₀, (tubeDeriv T Ψ p).IsInvertible := by
    filter_upwards [hs, hDD, hI] with p hp h h'
    have h1 : (lineChange (Ψ p) (Ψ p₀) (Ψ p)).inverse ∘L D p = tubeDeriv T Ψ p := by
      rw [h, ← ContinuousLinearMap.comp_assoc, (hL hp).inverse_comp_self]
      exact ContinuousLinearMap.id_comp _
    exact h1 ▸ (hL hp).inverse.comp h'
  refine ⟨hT, ?_⟩
  have hc : ContDiffAt ℝ ∞ (chartStructure X (Ψ p₀) ∘ φ ∘ Ψ) p₀ :=
    ((hX (Ψ p₀)).contDiffAt ((isOpen_extChartAt_target_of_boundaryless _).mem_nhds
      (mem_extChartAt_target _))).comp p₀ (hφ (mem_extChartAt_source (Ψ p₀)))
  refine ((hD₀.contDiffAt_map_inverse.comp p₀ hD).clm_comp (hc.clm_comp hD))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hs, hDD, hI, hT] with p hp h h' hT
  have h3 : chartStructure X (Ψ p₀) (φ (Ψ p)) = (lineChange (Ψ p) (Ψ p₀) (Ψ p)).comp
      ((X (Ψ p)).comp (lineChange (Ψ p₀) (Ψ p) (Ψ p))) := by
    dsimp only [chartStructure]
    rw [φ.left_inv hp]
  have h4 := lineChange_comp (mem_extChartAt_source (Ψ p)) hp
  refine ContinuousLinearMap.ext fun v => h'.injective ?_
  change _ = D p ((D p).inverse (chartStructure X (Ψ p₀) (φ (Ψ p)) (D p v)))
  rw [h'.self_apply_inverse, h3, h]
  change lineChange (Ψ p) (Ψ p₀) (Ψ p) (tubeDeriv T Ψ p ((tubeDeriv T Ψ p).inverse _)) =
    lineChange (Ψ p) (Ψ p₀) (Ψ p) (X (Ψ p) _)
  rw [hT.self_apply_inverse]
  exact congrArg (fun u => lineChange (Ψ p) (Ψ p₀) (Ψ p) (X (Ψ p) u))
    (DFunLike.congr_fun h4 (tubeDeriv T Ψ p v)).symm

omit [IsManifold (𝓡 3) ∞ M] in
theorem tubeDeriv_add_one (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ)
    (hp : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) (θ : ℝ) (w : ℂ) :
    tubeDeriv T Ψ (θ + 1, w) = tubeDeriv T Ψ (θ, w) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => (q.1 + 1, q.2)) (ContinuousLinearMap.id ℝ (ℝ × ℂ))
      (θ, w) := (((hasFDerivAt_fst (𝕜 := ℝ)).add_const (1 : ℝ)).prodMk hasFDerivAt_snd).congr_fderiv
        (ContinuousLinearMap.fst_prod_snd ..)
  have h2 := ((hΨ.mdifferentiable (by simp) (θ + 1, w)).hasMFDerivAt.comp (θ, w)
    h1.hasMFDerivAt).mfderiv
  refine congrArg (ContinuousLinearMap.prodMap _) (h2.symm.trans (congrArg (fun f : ℝ × ℂ → M =>
    (show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (θ, w)))
      (funext fun q => hp q.1 q.2)))

omit [IsManifold (𝓡 3) ∞ M] in
theorem isInvertible_tubeDeriv (h : Function.Injective (tubeDeriv T Ψ p₀)) :
    (tubeDeriv T Ψ p₀).IsInvertible := by
  have h1 := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (tubeDeriv T Ψ p₀ : ℝ × ℝ × ℂ →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)))
      (by simp)
  exact ⟨(LinearEquiv.ofBijective _ ⟨h, h1.1 h⟩).toContinuousLinearEquiv, rfl⟩

/-- **The structure in coordinates**, extended to the whole product of the line with the plane. -/
theorem exists_pulledStructure
    (hX : ∀ x₀, ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target)
    (hX' : ∀ x v, X x (X x v) = -v) (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ)
    (hp : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w))
    (hi : ∀ θ, Function.Injective (tubeDeriv T Ψ (θ, 0))) :
    ∃ K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ, ContDiff ℝ ∞ K ∧
      (∀ θ w, K (θ + 1, w) = K (θ, w)) ∧ (∀ p v, K p (K p v) = -v) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ : ℝ,
        (tubeDeriv T Ψ (θ, w)).comp (K (θ, w)) = (X (Ψ (θ, w))).comp (tubeDeriv T Ψ (θ, w)) := by
  let K' (p : ℝ × ℂ) := (tubeDeriv T Ψ p).inverse.comp ((X (Ψ p)).comp (tubeDeriv T Ψ p))
  have hper (θ : ℝ) (w : ℂ) : K' (θ + 1, w) = K' (θ, w) := by
    dsimp only [K']
    rw [tubeDeriv_add_one hΨ hp, hp]
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ ∈ Icc (0 : ℝ) 1, (tubeDeriv T Ψ (θ, w)).IsInvertible :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ =>
      (continuous_swap.tendsto ((0 : ℂ), θ)).eventually
        (contDiffAt_pulledStructure hX hΨ (isInvertible_tubeDeriv (hi θ))).1
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ, (tubeDeriv T Ψ (θ, w)).IsInvertible := by
    filter_upwards [h1] with w hw θ
    have h : Function.Periodic (fun θ => tubeDeriv T Ψ (θ, w)) 1 := fun θ =>
      tubeDeriv_add_one hΨ hp θ w
    obtain ⟨θ', hθ', h⟩ := h.exists_mem_Ico₀ one_pos θ
    exact h ▸ hw θ' (Ico_subset_Icc_self hθ')
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  let ρ : ContDiffBump (0 : ℂ) := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
  have hρ (w : ℂ) : ρ w • w ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff]
    rcases lt_or_ge ‖w‖ δ with h | h
    · rw [norm_smul, Real.norm_of_nonneg ρ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg w) ρ.le_one).trans_lt h
    · rw [ρ.zero_of_le_dist (by rw [dist_zero_right]; change δ / 2 ≤ _; linarith), zero_smul,
        norm_zero]
      exact hδ
  refine ⟨fun p => K' (p.1, ρ p.2 • p.2), ?_, fun θ w => hper θ _, fun p v => ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun p => ?_
    have h4 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, ρ p.2 • p.2) :=
      contDiff_fst.prodMk ((ρ.contDiff.comp contDiff_snd).smul contDiff_snd)
    exact ((contDiffAt_pulledStructure hX hΨ (h3 _ (hρ p.2) p.1)).2).comp p h4.contDiffAt
  · have h4 := h3 _ (hρ p.2) p.1
    change (tubeDeriv T Ψ _).inverse (X _ (tubeDeriv T Ψ _ ((tubeDeriv T Ψ _).inverse
      (X _ (tubeDeriv T Ψ _ v))))) = -v
    rw [h4.self_apply_inverse, hX', map_neg, h4.inverse_apply_self]
  · filter_upwards [h2, ρ.eventuallyEq_one] with w hw h1 θ
    rw [h1, Pi.one_apply, one_smul]
    exact ContinuousLinearMap.ext fun v => (hw θ).self_apply_inverse _

end Ends

end EmbeddedContact
