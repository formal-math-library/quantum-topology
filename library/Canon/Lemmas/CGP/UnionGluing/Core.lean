/-
Gluings of disjoint unions of decorated cobordisms.
-/
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.CGP.BordismGluingCongr
import Canon.Lemmas.CGP.CylinderPullLagrangian

/-!
# A gluing followed by a diffeomorphism

* `BordismB.IsGluing.congr_target`: a gluing composed with a diffeomorphism of bordisms is a gluing.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 Set Manifold

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W : BordismB M N} {C : BordismB N P}
  {X X' : BordismB M P} {j₁ : W.carrier → X.carrier} {j₂ : C.carrier → X.carrier}

/-- A gluing composed with a diffeomorphism of bordisms is a gluing. -/
theorem IsGluing.congr_target (h : IsGluing W C X j₁ j₂)
    {θ : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.carrier}
    (hθ : CGP.IsBordismEquiv X X' θ) : IsGluing W C X' (θ ∘ j₁) (θ ∘ j₂) := by
  obtain ⟨hθo, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := hθ
  refine IsGluing.mk (θ.continuous.comp h.continuous_left) (θ.continuous.comp h.continuous_right)
    (θ.injective.comp h.injective_left) (θ.injective.comp h.injective_right) ?_
    (fun w₁ w₂ => ?_) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
    (fun y => ?_) ?_ ?_
  · rw [range_comp, range_comp, ← image_union, h.range_union, image_univ]
    exact Function.Surjective.range_eq θ.surjective
  · exact θ.injective.eq_iff.trans (h.eq_iff w₁ w₂)
  · exact IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt_left w hw)
      (θ.isLocalDiffeomorph _)
  · exact (hθo _).comp (h.preservesAt_left w hw) (θ.mdifferentiable (by simp) _)
      ((h.isLocalDiffeomorphAt_left w hw).mdifferentiableAt (by simp))
  · exact IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt_right w hw)
      (θ.isLocalDiffeomorph _)
  · exact (hθo _).comp (h.preservesAt_right w hw) (θ.mdifferentiable (by simp) _)
      ((h.isLocalDiffeomorphAt_right w hw).mdifferentiableAt (by simp))
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt_bicollar y)
        (θ.isLocalDiffeomorph _)) (Filter.Eventually.of_forall fun p => ?_)
    simp only [bicollar, Function.comp_apply]
    split_ifs <;> rfl
  · obtain ⟨ε₁, hε₁, hin₁⟩ := h.exists_inCollar
    refine ⟨min ε₁ ε, lt_min hε₁ hε, fun p hp => ?_⟩
    rw [Function.comp_apply, hin₁ p (hp.trans_le (min_le_left _ _)),
      hin p (hp.trans_le (min_le_right _ _))]
  · obtain ⟨ε₁, hε₁, hout₁⟩ := h.exists_outCollar
    refine ⟨min ε₁ δ, lt_min hε₁ hδ, fun p hp => ?_⟩
    rw [Function.comp_apply, hout₁ p (hp.trans_le (min_le_left _ _)),
      hout p (hp.trans_le (min_le_right _ _))]

end BordismB
