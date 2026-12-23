/-
The opposite of a fusion product.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Braiding
import Canon.Lemmas.FurtherNotions.LoopGroup.OppositeSpace

/-!
# The opposite of a fusion product

The opposite `M⁻` of a quasi-Hamiltonian space has the two-form `-σ` and the moment map `Φ⁻¹`; it
is quasi-Hamiltonian again (`FurtherNotions.LoopGroup.isQuasiHamiltonian_opposite`).  The fusion product
of two opposite spaces is the opposite of the fusion product in the other order.

## Main result

* `FurtherNotions.FusionOpposite.pairFusionForm_opposite`: the two-form of `M₁⁻ ⊛ M₂⁻` is that of
  `(M₂ ⊛ M₁)⁻`.
-/

open LieGroup
open scoped Manifold ContDiff

universe u w₁ w₂ v₁ v₂

noncomputable section

namespace FurtherNotions.FusionOpposite

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] {m : OrthogonalStructure I G}
  {F₁ K₁ : Type w₁} {M₁ : Type v₁} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [TopologicalSpace K₁] {J₁ : ModelWithCorners ℝ F₁ K₁} [TopologicalSpace M₁]
  [ChartedSpace K₁ M₁] [IsManifold J₁ ∞ M₁]
  {F₂ K₂ : Type w₂} {M₂ : Type v₂} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [TopologicalSpace K₂] {J₂ : ModelWithCorners ℝ F₂ K₂} [TopologicalSpace M₂]
  [ChartedSpace K₂ M₂] [IsManifold J₂ ∞ M₂]
  {σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ} {Φ₁ : M₁ → G}
  {σ₂ : (x : M₂) → TangentSpace J₂ x [⋀^Fin 2]→L[ℝ] ℝ} {Φ₂ : M₂ → G}

/-- **The opposite of a fusion product**: with the forms `-σᵢ` and the moment maps `Φᵢ⁻¹` the
two-form of `M₁ ⊛ M₂` is minus the two-form of `M₂ ⊛ M₁`, by the exchange of the two factors. -/
theorem pairFusionForm_opposite (h₁ : ContMDiff J₁ I ∞ Φ₁) (h₂ : ContMDiff J₂ I ∞ Φ₂)
    (p : M₁ × M₂) (u w : F₁ × F₂) :
    m.pairFusionForm J₁ J₂ (-σ₁) (fun x => (Φ₁ x)⁻¹) (-σ₂) (fun x => (Φ₂ x)⁻¹) p ![u, w] =
      -m.pairFusionForm J₂ J₁ σ₂ Φ₂ σ₁ Φ₁ p.swap ![u.swap, w.swap] := by
  have r : ∀ (B : LinearMap.BilinForm ℝ E) (A₁ A₂ A₂' : E ≃ₗ[ℝ] E) (a₁ a₂ b₁ b₂ : E) (s₁ s₂ : ℝ),
      (∀ x y, B x y = B y x) → (∀ x, A₂' (A₂ x) = x) →
      -s₁ + -s₂ + 2⁻¹ * (B (-A₁ a₁) (A₂' (-A₂ b₂)) - B (-A₁ b₁) (A₂' (-A₂ a₂))) =
        -(s₂ + s₁ + 2⁻¹ * (B a₂ (A₁ b₁) - B b₂ (A₁ a₁))) := by
    intro B A₁ A₂ A₂' a₁ a₂ b₁ b₂ s₁ s₂ hB hA
    simp only [map_neg, hA, LinearMap.neg_apply, neg_neg, hB (A₁ a₁), hB (A₁ b₁)]
    ring
  have i₁ : ∀ t : F₁, momentDeriv I J₁ (fun x => (Φ₁ x)⁻¹) p.1 t =
      -adjointEquiv I (Φ₁ p.1) (momentDeriv I J₁ Φ₁ p.1 t) :=
    momentDeriv_inv ((h₁ p.1).mdifferentiableAt (by simp))
  have i₂ : ∀ t : F₂, momentDeriv I J₂ (fun x => (Φ₂ x)⁻¹) p.2 t =
      -adjointEquiv I (Φ₂ p.2) (momentDeriv I J₂ Φ₂ p.2 t) :=
    momentDeriv_inv ((h₂ p.2).mdifferentiableAt (by simp))
  refine (ContinuousAlternatingMap.toBilin_apply _ _ _).symm.trans
    ((pairFusionForm_toBilin h₁.inv h₂.inv p u w).trans (Eq.trans ?_ (congrArg Neg.neg
      ((pairFusionForm_toBilin h₂ h₁ p.swap u.swap w.swap).symm.trans
        (ContinuousAlternatingMap.toBilin_apply _ _ _)))))
  erw [i₁, i₁, i₂, i₂]
  exact r m.bilin (adjointEquiv I (Φ₁ p.1)) (adjointEquiv I (Φ₂ p.2))
    (adjointEquiv I (Φ₂ p.2)⁻¹) _ _ _ _ _ _ m.bilin_comm fun x => adjointRep_inv_apply _ _

end FurtherNotions.FusionOpposite

end
