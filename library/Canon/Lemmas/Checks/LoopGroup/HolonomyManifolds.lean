/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.LoopGroup
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicAction
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PlaneForm
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.SubmersionSection
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The holonomy manifold is unique up to one isomorphism

The holonomy manifold of a Hamiltonian loop group space is given by the properties of the
projection.  These properties determine it: a second manifold has them for a projection and a map
to the group if and only if an equivariant diffeomorphism from the first one carries the projection
and the map to the group to those of the second.  This diffeomorphism is unique.

If the moment map is not proper there may be no such manifold: for the group with one element an
infinite-dimensional symplectic Hilbert space is a Hamiltonian loop group space, and it has none.

## Main results

* `Checks.exists_diffeomorph_of_fibres_eq`: two submersions onto finite-dimensional manifolds with
  the same fibres differ by a diffeomorphism.
* `Checks.isHolonomyManifold_iff_exists_diffeomorph`: the manifolds that qualify are those
  isomorphic to one of them.
* `Checks.exists_isHamiltonianLoopSpace_forall_not_isHolonomyManifold`: there may be none.
-/

open Function
open scoped Manifold ContDiff Topology InnerProductSpace

universe v w

noncomputable section

namespace Checks

section Submersion

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {K₁ : Type*} [TopologicalSpace K₁] {J₁ : ModelWithCorners ℝ F₁ K₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace K₁ M₁] [IsManifold J₁ ∞ M₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {K₂ : Type*} [TopologicalSpace K₂] {J₂ : ModelWithCorners ℝ F₂ K₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace K₂ M₂] [IsManifold J₂ ∞ M₂]

omit [FiniteDimensional ℝ F₂] [IsManifold J₂ ∞ M₂] in
/-- A map from the target of a surjective submersion is smooth if its composite with the submersion
is smooth. -/
theorem contMDiff_of_comp_submersion {q : N → M₁} (hs : Surjective q) (hq : ContMDiff J J₁ ∞ q)
    (hd : ∀ x, Surjective (mfderiv J J₁ q x)) {f : M₁ → M₂} (hf : ContMDiff J J₂ ∞ (f ∘ q)) :
    ContMDiff J₁ J₂ ∞ f := by
  intro p
  obtain ⟨x, rfl⟩ := hs p
  obtain ⟨g, hg, hgs, hqg⟩ := Manifold.exists_contMDiffAt_section_of_finiteDimensional hq (hd x)
  refine ((hf (g (q x))).comp (q x) hgs.self_of_nhds).congr_of_eventuallyEq ?_
  filter_upwards [hqg] with y hy
  simp [hy]

/-- Two surjective submersions onto finite-dimensional manifolds with the same fibres differ by a
diffeomorphism. -/
theorem exists_diffeomorph_of_fibres_eq {q₁ : N → M₁} {q₂ : N → M₂} (hs₁ : Surjective q₁)
    (hq₁ : ContMDiff J J₁ ∞ q₁) (hd₁ : ∀ x, Surjective (mfderiv J J₁ q₁ x)) (hs₂ : Surjective q₂)
    (hq₂ : ContMDiff J J₂ ∞ q₂) (hd₂ : ∀ x, Surjective (mfderiv J J₂ q₂ x))
    (h : ∀ x y, q₁ x = q₁ y ↔ q₂ x = q₂ y) :
    ∃ f : M₁ ≃ₘ⟮J₁, J₂⟯ M₂, ∀ x, f (q₁ x) = q₂ x := by
  have h₁ : ∀ x, q₂ (surjInv hs₁ (q₁ x)) = q₂ x := fun x => (h _ _).1 (surjInv_eq hs₁ _)
  have h₂ : ∀ x, q₁ (surjInv hs₂ (q₂ x)) = q₁ x := fun x => (h _ _).2 (surjInv_eq hs₂ _)
  refine ⟨{ toFun := fun p => q₂ (surjInv hs₁ p)
            invFun := fun p => q₁ (surjInv hs₂ p)
            left_inv := fun p => ?_
            right_inv := fun p => ?_
            contMDiff_toFun := contMDiff_of_comp_submersion hs₁ hq₁ hd₁ (hq₂.congr h₁)
            contMDiff_invFun := contMDiff_of_comp_submersion hs₂ hq₂ hd₂ (hq₁.congr h₂) }, h₁⟩
  · exact (h₂ _).trans (surjInv_eq hs₁ p)
  · exact (h₁ _).trans (surjInv_eq hs₂ p)

/-- An injective submersion starts from a finite-dimensional manifold. -/
theorem finiteDimensional_of_injective_submersion {q : N → M₁} (hi : Injective q)
    (hq : ContMDiff J J₁ ∞ q) {x : N} (hd : Surjective (mfderiv J J₁ q x)) :
    FiniteDimensional ℝ F := by
  obtain ⟨g, hg, hgs, hqg⟩ := Manifold.exists_contMDiffAt_section_of_finiteDimensional hq hd
  have h : g ∘ q =ᶠ[𝓝 x] id :=
    (hq.continuous.continuousAt.eventually hqg).mono fun y hy => hi hy
  have h1 := h.mfderiv_eq (I := J) (I' := J)
  rw [mfderiv_comp x (hgs.self_of_nhds.mdifferentiableAt (by simp))
    (hq.mdifferentiableAt (by simp)), mfderiv_id] at h1
  exact FiniteDimensional.of_injective (show F →ₗ[ℝ] F₁ from (mfderiv J J₁ q x).toLinearMap)
    (LeftInverse.injective (g := mfderiv J₁ J g (q x)) fun v => congrArg (fun A => A v) h1)

end Submersion

open LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type w} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {N : Type v} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [MulAction (SobolevLoop E G s) N]
  {F₁ K₁ : Type w} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace K₁] {J₁ : ModelWithCorners ℝ F₁ K₁}
  {M₁ : Type v} [TopologicalSpace M₁] [ChartedSpace K₁ M₁] [IsManifold J₁ ∞ M₁] [MulAction G M₁]
  {F₂ K₂ : Type w} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  [TopologicalSpace K₂] {J₂ : ModelWithCorners ℝ F₂ K₂}
  {M₂ : Type v} [TopologicalSpace M₂] [ChartedSpace K₂ M₂] [IsManifold J₂ ∞ M₂] [MulAction G M₂]
  {m : OrthogonalStructure 𝓘(ℝ, E) G} {σ : (x : N) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ}
  {Ψ : N → LoopConnection E s} {Φ₁ : M₁ → G} {q₁ : N → M₁} {Φ₂ : M₂ → G} {q₂ : N → M₂}

/-- **The holonomy manifold is unique up to isomorphism**: if one manifold has the properties, then
another one has them exactly when it is the image of the first under an equivariant diffeomorphism
that carries the projection and the map to the group along. -/
theorem isHolonomyManifold_iff_exists_diffeomorph
    (h₁ : IsHolonomyManifold J J₁ m σ Ψ Φ₁ q₁) :
    IsHolonomyManifold J J₂ m σ Ψ Φ₂ q₂ ↔
      ∃! f : M₁ ≃ₘ⟮J₁, J₂⟯ M₂, (∀ (g : G) p, f (g • p) = g • f p) ∧ (∀ p, Φ₂ (f p) = Φ₁ p) ∧
        ∀ x, f (q₁ x) = q₂ x := by
  obtain ⟨c, -, hc⟩ := SobolevLoop.exists_constLoop (E := E) (G := G) (s := s)
  constructor
  · intro h₂
    obtain ⟨f, hf⟩ := exists_diffeomorph_of_fibres_eq h₁.surjective h₁.contMDiff
      h₁.surjective_mfderiv h₂.surjective h₂.contMDiff h₂.surjective_mfderiv
      fun x y => (h₁.eq_iff x y).trans (h₂.eq_iff x y).symm
    refine ⟨f, ⟨fun g p => ?_, fun p => ?_, hf⟩, fun f' hf' => ?_⟩
    · obtain ⟨x, rfl⟩ := h₁.surjective p
      rw [hf, ← hc g 0, ← h₁.map_smul, hf, h₂.map_smul]
    · obtain ⟨x, rfl⟩ := h₁.surjective p
      rw [hf, h₁.momentMap_eq, h₂.momentMap_eq]
    · ext p
      obtain ⟨x, rfl⟩ := h₁.surjective p
      rw [hf, hf'.2.2]
  · rintro ⟨f, ⟨hfG, hfΦ, hfq⟩, -⟩
    have hq : q₂ = f ∘ q₁ := funext fun x => (hfq x).symm
    refine ⟨h₁.isHamiltonian, ?_, ?_, fun x => ?_, fun x y => ?_, fun γ x => ?_, fun x => ?_⟩
    · exact hq ▸ f.surjective.comp h₁.surjective
    · exact hq ▸ f.contMDiff.comp h₁.contMDiff
    · rw [hq, mfderiv_comp x (f.mdifferentiable (by simp) _)
        (h₁.contMDiff.mdifferentiableAt (by simp))]
      exact (f.mfderivToContinuousLinearEquiv (by simp) (q₁ x)).surjective.comp
        (h₁.surjective_mfderiv x)
    · rw [← hfq, ← hfq, ← h₁.eq_iff]
      exact f.injective.eq_iff
    · rw [← hfq, ← hfq, h₁.map_smul, hfG]
    · rw [← hfq, hfΦ, h₁.momentMap_eq]

section Hilbert

attribute [local instance] LoopGauge.unitCharts LoopGauge.lieGroup_unit

variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The constant symplectic form of the square of a Hilbert space. -/
def hilbertForm : (H × H) →L[ℝ] (H × H) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.fst ℝ H H) (ContinuousLinearMap.snd ℝ H H) -
    (innerSL ℝ).bilinearComp (ContinuousLinearMap.snd ℝ H H) (ContinuousLinearMap.fst ℝ H H)

/-- The values of the symplectic form. -/
theorem hilbertForm_apply (u v : H × H) :
    hilbertForm H u v = ⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ := by
  simp [hilbertForm]

/-- For the group with one element a symplectic Hilbert space is a Hamiltonian loop group space. -/
theorem isHamiltonianLoopSpace_hilbert [CompleteSpace H]
    [MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) (H × H)]
    (htriv : ∀ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) (x : H × H), γ • x = x) :
    IsHamiltonianLoopSpace 𝓘(ℝ, H × H) (N := H × H) (s := s) LoopGauge.unitForm
      (fun _ => ContinuousLinearMap.toTwoForm (hilbertForm H)) (fun _ => 0) := by
  have hsub := LoopGauge.subsingleton_vec (V := EuclideanSpace ℝ (Fin 0)) s
  have ha : ∀ u v, hilbertForm H v u = -hilbertForm H u v := fun u v => by
    rw [hilbertForm_apply, hilbertForm_apply, real_inner_comm u.2 v.1, real_inner_comm u.1 v.2]
    ring
  exact
  { completeSpace := inferInstance
    boundarylessManifold := inferInstance
    contMDiffSMul := ⟨contMDiff_snd.congr fun p => htriv p.1 p.2⟩
    isSmoothForm := (Manifold.isSmoothForm_self_iff _).2 contDiff_const
    contMDiff_momentMap := contMDiff_const
    momentMap_smul := fun _ _ =>
      (LoopGauge.subsingleton_vec (V := EuclideanSpace ℝ (Fin 0)) (s - 1)).elim _ _
    pullback_smul := fun γ => by
      rw [show (fun x : H × H => γ • x) = id from funext (htriv γ)]
      exact Manifold.pullback_id _
    extDeriv_eq_zero := by
      refine (Manifold.extDeriv_self _).trans (funext fun x => ?_)
      rw [_root_.extDeriv, fderiv_fun_const]
      exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (H × H) ℝ)
    apply_generatingVectorField := fun ξ x v => by
      rw [show ξ = 0 from hsub.elim _ _]
      have h0 : generatingVectorField 𝓘(ℝ, LoopAlgebra (EuclideanSpace ℝ (Fin 0)) s) 𝓘(ℝ, H × H)
          (0 : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra (EuclideanSpace ℝ (Fin 0)) s)
            (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s)) x = 0 := map_zero _
      rw [h0, map_zero]
      simp only [loopPairing, map_zero]
      refine (ContinuousLinearMap.toTwoForm_apply ha 0 v).trans (Eq.trans ?_
        (map_zero SobolevCircle.Vec.mean).symm)
      rw [map_zero]
      rfl
    eq_zero_of_forall := fun x v hv => by
      have h : ∀ w : H × H, ⟪v.1, w.2⟫_ℝ - ⟪v.2, w.1⟫_ℝ = 0 := fun w =>
        ((hilbertForm_apply H v w).symm.trans
          (ContinuousLinearMap.toTwoForm_apply ha v w).symm).trans (hv w)
      have h1 : v.1 = 0 := inner_self_eq_zero (𝕜 := ℝ).1 (by simpa using h (0, v.1))
      have h2 : v.2 = 0 := inner_self_eq_zero (𝕜 := ℝ).1 (by simpa using h (v.2, 0))
      exact Prod.ext h1 h2 }

/-- **There may be no holonomy manifold** if the moment map is not proper: an infinite-dimensional
symplectic Hilbert space with the moment map zero has none for the group with one element. -/
theorem exists_isHamiltonianLoopSpace_forall_not_isHolonomyManifold :
    ∃ (N : Type) (_ : NormedAddCommGroup N) (_ : NormedSpace ℝ N)
      (_ : MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) N)
      (σ : (x : N) → TangentSpace 𝓘(ℝ, N) x [⋀^Fin 2]→L[ℝ] ℝ),
      IsHamiltonianLoopSpace 𝓘(ℝ, N) (s := s) LoopGauge.unitForm σ (fun _ => 0) ∧
        ∀ (F' K' M : Type) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
          [TopologicalSpace K'] (J' : ModelWithCorners ℝ F' K') [TopologicalSpace M]
          [ChartedSpace K' M] [IsManifold J' ∞ M] [MulAction Unit M] (Φ : M → Unit) (q : N → M),
          ¬ IsHolonomyManifold 𝓘(ℝ, N) J' (s := s) LoopGauge.unitForm σ (fun _ => 0) Φ q := by
  let H := lp (fun _ : ℕ => ℝ) 2
  let : MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) (H × H) :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  refine ⟨H × H, inferInstance, inferInstance, inferInstance, _,
    isHamiltonianLoopSpace_hilbert _ fun _ _ => rfl, fun F' K' M _ _ _ _ J' _ _ _ _ Φ q h => ?_⟩
  have hi : Injective q := fun x y hxy => by
    obtain ⟨γ, -, hγ⟩ := (h.eq_iff x y).1 hxy
    exact hγ
  have hfin := finiteDimensional_of_injective_submersion hi h.contMDiff (h.surjective_mfderiv 0)
  have hH : FiniteDimensional ℝ H :=
    FiniteDimensional.of_injective (LinearMap.inl ℝ H H) LinearMap.inl_injective
  have ho : Orthonormal ℝ fun n : ℕ => (lp.single 2 n (1 : ℝ) : H) := by
    refine orthonormal_iff_ite.2 fun i j => ?_
    rw [lp.inner_single_left]
    simp [lp.single_apply, Pi.single_apply]
  have : Finite ℕ := ho.linearIndependent.finite
  exact not_finite ℕ

end Hilbert

end Checks
