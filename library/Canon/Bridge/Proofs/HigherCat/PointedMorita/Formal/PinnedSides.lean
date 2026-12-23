import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Triangles with the middle vertex pinned

If a space of triangles is the homotopy fibre product of two spaces of edges over the objects,
its homotopy fibre over a middle vertex is the product of the two homotopy fibres of the spaces
of edges over that vertex.

## Main results

* `HigherCat.isWeakEquivalence_lift_hoPullback_map_middle`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable {W X₁ X₂ M : SSet.{u}} [SSet.KanComplex W] [SSet.KanComplex X₁] [SSet.KanComplex X₂]
  [SSet.KanComplex M]
  {d₁ : W ⟶ X₁} {d₂ : W ⟶ X₂} {e₁ : X₁ ⟶ M} {e₂ : X₂ ⟶ M}

/-- Over a point of the middle objects, the triangles are the pairs of edges. -/
theorem isWeakEquivalence_lift_hoPullback_map_middle {w : d₁ ≫ e₁ = d₂ ≫ e₂}
    (hw : IsWeakEquivalence (hoPullback.lift w)) (b : Δ[0] ⟶ M) :
    IsWeakEquivalence (lift
      (hoPullback.map (f := d₁ ≫ e₁) (g := b) (f' := e₁) (g' := b) d₁ (𝟙 Δ[0]) (𝟙 M)
        (by simp) (by simp))
      (hoPullback.map (f := d₁ ≫ e₁) (g := b) (f' := e₂) (g' := b) d₂ (𝟙 Δ[0]) (𝟙 M)
        (by simp [w]) (by simp))) := by
  let s₁ := hoPullback.snd e₁ (𝟙 M)
  let s₂ := hoPullback.snd e₂ (𝟙 M)
  let l₁ : X₁ ⟶ hoPullback e₁ (𝟙 M) := hoPullback.lift (a := 𝟙 X₁) (b := e₁) (by simp)
  let l₂ : X₂ ⟶ hoPullback e₂ (𝟙 M) := hoPullback.lift (a := 𝟙 X₂) (b := e₂) (by simp)
  let σ : W ⟶ pullback (s₁ ⊗ₘ s₂) (lift (𝟙 M) (𝟙 M)) :=
    pullback.lift (lift (d₁ ≫ l₁) (d₂ ≫ l₂)) (d₁ ≫ e₁) (by
      ext : 1 <;> simp [s₁, s₂, l₁, l₂, w])
  refine isWeakEquivalence_lift_hoPullback_map_of_isWeakEquivalence (β₁ := 𝟙 M) (β₂ := 𝟙 M)
    (by simp) (by simp [w]) σ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) ?_
    (by simp) (by simp)
  -- the base change along the diagonal is the strict fibre product of the two fibrations
  have : SSet.KanComplex (hoPullback e₁ (𝟙 M)) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback e₂ (𝟙 M)) := kanComplex_hoPullback _ _
  have := fibration_hoPullback_snd e₂ (𝟙 M)
  have h₁ := congrArg (· ≫ fst M M) (pullback.condition (f := s₁ ⊗ₘ s₂) (g := lift (𝟙 M) (𝟙 M)))
  have h₂ := congrArg (· ≫ snd M M) (pullback.condition (f := s₁ ⊗ₘ s₂) (g := lift (𝟙 M) (𝟙 M)))
  simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst, lift_snd,
    Category.comp_id] at h₁ h₂
  have sq : IsPullback (pullback.fst (s₁ ⊗ₘ s₂) (lift (𝟙 M) (𝟙 M)) ≫ fst _ _)
      (pullback.fst (s₁ ⊗ₘ s₂) (lift (𝟙 M) (𝟙 M)) ≫ snd _ _) s₁ s₂ := by
    refine ⟨⟨by rw [Category.assoc, Category.assoc, h₁, h₂]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun c => pullback.lift (lift c.fst c.snd) (c.fst ≫ s₁) ?_) ?_ ?_ ?_⟩⟩
    · ext : 1 <;> simp [c.condition]
    · exact fun c => by rw [pullback.lift_fst_assoc, lift_fst]
    · exact fun c => by rw [pullback.lift_fst_assoc, lift_snd]
    · intro c m k₁ k₂
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        ext : 1
        · rw [lift_fst, ← k₁, Category.assoc]
        · rw [lift_snd, ← k₂, Category.assoc]
      · rw [pullback.lift_snd, ← k₁, Category.assoc, Category.assoc, h₁]
  refine (isWeakEquivalence_hoPullback_lift_of_isPullback sq.flip).of_comp_right ?_
  have e : σ ≫ hoPullback.lift sq.flip.w.symm = hoPullback.lift w ≫
      hoPullback.map l₁ l₂ (𝟙 M) (f := e₁) (g := e₂) (f' := s₁) (g' := s₂)
        (by simp [l₁, s₁]) (by simp [l₂, s₂]) := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ ((pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _))
      ((pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _))
  rw [e]
  exact hw.comp (isWeakEquivalence_hoPullback_map (isWeakEquivalence_hoPullback_lift_id e₁)
    (isWeakEquivalence_hoPullback_lift_id e₂) _ _)

end HigherCat
