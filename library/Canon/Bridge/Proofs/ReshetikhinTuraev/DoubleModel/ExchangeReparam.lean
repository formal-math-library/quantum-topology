/-
Exchanges along tubes, read after a diffeomorphism or with reflected tubes.
-/
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes

/-!
# Reparametrised exchanges

An exchange preceded by an orientation-preserving diffeomorphism is an exchange, and so is one
whose old and new tubes have both factors reflected.

## Main results

* `Canon.IsSurgeryExchange.precomp_diffeomorph`, `Canon.IsSurgeryExchange.turn`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

/-- A point of the cover of the solid torus with both factors reflected. -/
def turnTube (p : ℝ × ℂ) : ℝ × ℂ := (-p.1, conj p.2)

/-- Turning a tube is the product of the two reflections. -/
theorem turnTube_eq : turnTube = ⇑(discReflection.trans coreReflection) := rfl

/-- The turn of the cover preserves its orientation. -/
theorem preservesOrientationAt_turnTube (p : ℝ × ℂ) :
    PreservesOrientationAt SolidTorus.coverManifoldOrientation SolidTorus.coverManifoldOrientation
      turnTube p := by
  have h := preservesOrientationAt_neg_neg_iff.2
    (preservesOrientationAt_neg_cover det_coreReflection_neg (discReflection p))
  rw [neg_neg] at h
  exact h.comp (f := discReflection) (preservesOrientationAt_neg_cover det_discReflection_neg p)
    (coreReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
    (discReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {N : Type*}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n : ℕ}
  {o : ManifoldOrientation (𝓡 3) M} {oM : ManifoldOrientation (𝓡 3) M'}
  {o' : ManifoldOrientation (𝓡 3) N}
  {τ : Fin n → ℝ × ℂ → M} {σ : Fin n → ℝ × ℂ → N} {ψ : M → N}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Tubes with both factors reflected are tubes. -/
theorem IsTubeSystem.turn (h : IsTubeSystem τ) : IsTubeSystem fun i => τ i ∘ turnTube := by
  have h1 : IsTubeSystem fun i => τ i ∘ coreReflection :=
    h.comp_reflection (fun _ => coreReflection) fun _ => .inr (.inl rfl)
  exact h1.comp_reflection (fun _ => discReflection) fun _ => .inr (.inr rfl)

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Tubes with both factors reflected have the same cores. -/
theorem tubeCores_turn : tubeCores (fun i => τ i ∘ turnTube) = tubeCores τ := by
  refine iUnion_congr fun i => ?_
  simp only [comp_apply, turnTube, map_zero]
  exact neg_surjective.range_comp fun t => τ i (t, 0)

namespace IsSurgeryExchange

/-- The old and the new tubes reflected in both factors. -/
theorem turn (h : IsSurgeryExchange o o' τ σ ψ) :
    IsSurgeryExchange o o' (fun i => τ i ∘ turnTube) (fun i => σ i ∘ turnTube) ψ where
  source_tubes := h.source_tubes.turn
  target_tubes := h.target_tubes.turn
  isLocalDiffeomorphAt := by rw [tubeCores_turn]; exact h.isLocalDiffeomorphAt
  injOn := by rw [tubeCores_turn]; exact h.injOn
  image_compl := by rw [tubeCores_turn, tubeCores_turn]; exact h.image_compl
  preservesOrientation := by rw [tubeCores_turn]; exact h.preservesOrientation
  exchange i t u r hr := by
    have e : ∀ s : ℝ, conj ((r : ℂ) * unitPoint s) = r * unitPoint (-s) := fun s => by
      rw [map_mul, Complex.conj_ofReal, unitPoint, unitPoint, ← Circle.coe_inv_eq_conj,
        ← Circle.exp_neg, mul_neg]
    simp only [comp_apply, turnTube, e]
    exact h.exchange i (-t) (-u) r hr

/-- An exchange preceded by an orientation-preserving diffeomorphism. -/
theorem precomp_diffeomorph (h : IsSurgeryExchange o o' τ σ ψ)
    (Φ : M' ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (hΦ : IsOrientationPreserving oM o Φ) :
    IsSurgeryExchange oM o' (fun i => Φ.symm ∘ τ i) σ (ψ ∘ Φ) := by
  have hc : ∀ x, x ∈ tubeCores (fun i => Φ.symm ∘ τ i) ↔ Φ x ∈ tubeCores τ := fun x => by
    simp only [tubeCores, mem_iUnion, mem_range, comp_apply]
    exact exists_congr fun i => exists_congr fun t =>
      ⟨fun e => by rw [← e, Φ.apply_symm_apply], fun e => by rw [e, Φ.symm_apply_apply]⟩
  refine ⟨h.source_tubes.comp (U := univ) (fun _ _ => mem_univ _)
      (fun x _ => Φ.symm.isLocalDiffeomorph x) Φ.symm.injective.injOn, h.target_tubes,
    fun x hx => (Φ.isLocalDiffeomorph x).comp _ _ (h.isLocalDiffeomorphAt _ fun hm =>
      hx ((hc x).2 hm)),
    fun x hx y hy e => Φ.injective (h.injOn (fun hm => hx ((hc x).2 hm))
      (fun hm => hy ((hc y).2 hm)) e), ?_, fun x hx => ?_, fun i t u r hr => ?_⟩
  · rw [image_comp, ← h.image_compl]
    congr 1
    ext y
    refine ⟨?_, fun hy => ⟨Φ.symm y, fun hm => hy ?_, Φ.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact fun hm => hx ((hc x).2 hm)
    · rwa [hc, Φ.apply_symm_apply] at hm
  · have hx' : Φ x ∉ tubeCores τ := fun hm => hx ((hc x).2 hm)
    exact PreservesOrientationAt.comp (g := ψ) (f := ⇑Φ) (h.preservesOrientationAt hx') (hΦ x)
      ((h.isLocalDiffeomorphAt _ hx').mdifferentiableAt (by simp))
      (Φ.mdifferentiable (by simp) x)
  · simp only [comp_apply, Φ.apply_symm_apply]
    exact h.exchange i t u r hr

end IsSurgeryExchange

end Canon

end
