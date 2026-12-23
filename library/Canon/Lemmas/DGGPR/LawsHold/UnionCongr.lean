/-
Disjoint unions of diffeomorphic decorated cobordisms coloured by a category.
-/
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Sum

/-!
# Disjoint unions of diffeomorphic decorated cobordisms are diffeomorphic

The disjoint union of the identifications of the pieces carries the one union onto the other.

## Main results

* `DGGPR.isBordismEquiv_sumCongr`.
* `DGGPR.DecoratedCobordism.IsDisjointUnion.isDiffeomorphic_congr`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory Set Manifold

noncomputable section

universe v u

namespace DGGPR

/-- The disjoint union of two identifications of bordisms is an identification of bordisms. -/
theorem isBordismEquiv_sumCongr {m : ℕ} {M N M' N' : ClosedOrientedManifold m}
    {W V : BordismB M N} {W' V' : BordismB M' N'}
    {θ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V.carrier}
    {θ' : W'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V'.carrier}
    (h : CGP.IsBordismEquiv W V θ) (h' : CGP.IsBordismEquiv W' V' θ') :
    CGP.IsBordismEquiv (W.sum W') (V.sum V') (Diffeomorph.sumCongr θ θ') := by
  obtain ⟨hp, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  obtain ⟨hp', ⟨ε', hε', hin'⟩, ⟨δ', hδ', hout'⟩⟩ := h'
  refine ⟨Manifold.Orientation.Preserves.sumMap hp hp', ⟨min ε ε', lt_min hε hε', ?_⟩,
    ⟨min δ δ', lt_min hδ hδ', ?_⟩⟩
  · rintro ⟨t, x | x⟩ ht
    · exact congrArg Sum.inl (hin (t, x) (lt_of_lt_of_le ht (min_le_left _ _)))
    · exact congrArg Sum.inr (hin' (t, x) (lt_of_lt_of_le ht (min_le_right _ _)))
  · rintro ⟨t, x | x⟩ ht
    · exact congrArg Sum.inl (hout (t, x) (lt_of_lt_of_le ht (min_le_left _ _)))
    · exact congrArg Sum.inr (hout' (t, x) (lt_of_lt_of_le ht (min_le_right _ _)))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T S' T' : DecoratedSurface C}

namespace DecoratedCobordism

/-- **Disjoint unions of diffeomorphic decorated cobordisms are diffeomorphic.** -/
theorem IsDisjointUnion.isDiffeomorphic_congr {M M₁ : DecoratedCobordism S T}
    {M' M₁' : DecoratedCobordism S' T'} {U U₁ : DecoratedCobordism (S.sum S') (T.sum T')}
    (h : M.IsDisjointUnion M' U) (hM : M.IsDiffeomorphic M₁) (hM' : M'.IsDiffeomorphic M₁')
    (h₁ : M₁.IsDisjointUnion M₁' U₁) : U.IsDiffeomorphic U₁ := by
  obtain ⟨ψ, hψ, hf₁, hf₂, hw⟩ := h
  obtain ⟨χ, hχ, hg₁, hg₂, hw₁⟩ := h₁
  obtain ⟨φ, hφ, hs, hu⟩ := hM
  obtain ⟨φ', hφ', hs', hu'⟩ := hM'
  set θ := ψ.symm.trans ((Diffeomorph.sumCongr φ φ').trans χ) with hθdef
  have hθ : CGP.IsBordismEquiv U.toBordismB U₁.toBordismB θ :=
    hψ.symm.trans ((isBordismEquiv_sumCongr hφ hφ').trans hχ)
  have hθl : (θ ∘ (ψ ∘ Sum.inl) : M.toBordismB.carrier → _) = (χ ∘ Sum.inl) ∘ φ :=
    funext fun x => congrArg (χ ∘ Diffeomorph.sumCongr φ φ') (ψ.symm_apply_apply _)
  have hθr : (θ ∘ (ψ ∘ Sum.inr) : M'.toBordismB.carrier → _) = (χ ∘ Sum.inr) ∘ φ' :=
    funext fun x => congrArg (χ ∘ Diffeomorph.sumCongr φ φ') (ψ.symm_apply_apply _)
  have e₁ : (M.graph.figure.map (ψ ∘ Sum.inl)).map θ =
      M₁.graph.figure.map (χ ∘ Sum.inl) := by
    rw [← hs, BordismFigure.map_map_of_mem (ψ ∘ Sum.inl) θ _
        (fun z _ => (Manifold.mdifferentiableAt_comp_inl ψ _).2 (ψ.mdifferentiable (by simp) _))
        (fun z _ => θ.mdifferentiable (by simp) _), hθl,
      BordismFigure.map_map_of_mem φ (χ ∘ Sum.inl) _
        (fun z _ => φ.mdifferentiable (by simp) _)
        (fun z _ => (Manifold.mdifferentiableAt_comp_inl χ _).2 (χ.mdifferentiable (by simp) _))]
  have e₂ : (M'.graph.figure.map (ψ ∘ Sum.inr)).map θ =
      M₁'.graph.figure.map (χ ∘ Sum.inr) := by
    rw [← hs', BordismFigure.map_map_of_mem (ψ ∘ Sum.inr) θ _
        (fun z _ => (Manifold.mdifferentiableAt_comp_inr ψ _).2 (ψ.mdifferentiable (by simp) _))
        (fun z _ => θ.mdifferentiable (by simp) _), hθr,
      BordismFigure.map_map_of_mem φ' (χ ∘ Sum.inr) _
        (fun z _ => φ'.mdifferentiable (by simp) _)
        (fun z _ => (Manifold.mdifferentiableAt_comp_inr χ _).2 (χ.mdifferentiable (by simp) _))]
  refine ⟨θ, hθ, Prod.ext ?_ ?_, by rw [hw, hw₁, hu, hu']⟩
  · rw [hg₁, ← e₁, ← e₂]
    exact (congrArg (image _) hf₁).trans (image_union _ _ _)
  · rw [hg₂, ← e₁, ← e₂]
    exact (congrArg (image _) hf₂).trans (image_union _ _ _)

end DecoratedCobordism

end DGGPR

end
