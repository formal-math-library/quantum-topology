import Canon.Lemmas.HigherCat.KanFibration

/-!
# Fibrations of homotopy fibre products

A map of homotopy fibre products induced by Kan fibrations in all three variables is a Kan
fibration: the map from the space of paths to the pairs of ends over the paths below is one, as
the product of a horn with the boundary of an interval fills anodynely.

## Main results

* `CobordismGeneral.Values.fibration_hoPullback_map`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat

namespace CobordismGeneral.Values

variable {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- The map out of the two ends of a cylinder followed by a map. -/
theorem boundaryOneTensorDesc_comp {K : SSet.{u}} (b₀ b₁ : K ⟶ Z) (γ : Z ⟶ Z') :
    boundaryOneTensorDesc b₀ b₁ ≫ γ = boundaryOneTensorDesc (b₀ ≫ γ) (b₁ ≫ γ) := by
  ext n s
  exact apply_ite (γ.app n) _ _ _

/-- **Kan fibrations in every variable give one of the homotopy fibre products.** -/
theorem fibration_hoPullback_map (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z') (h₁ : f ≫ γ = α ≫ f')
    (h₂ : g ≫ γ = β ≫ g') [Fibration α] [Fibration β] [Fibration γ] :
    Fibration (hoPullback.map α β γ h₁ h₂) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨k⟩⟩ := hj
  constructor
  intro a b sq
  have hlift : ∀ {P Q : SSet.{u}} (p : P ⟶ Q) [Fibration p],
      HasLiftingProperty (Λ[m + 1, k].ι) p := fun p _ =>
    SSet.anodyneExtensions.horn_ι k p ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have := hlift α
  have := hlift β
  have sqX : CommSq (a ≫ hoPullback.fst f g) (Λ[m + 1, k].ι) α (b ≫ hoPullback.fst f' g') :=
    ⟨by rw [Category.assoc, ← hoPullback.map_fst α β γ h₁ h₂, sq.w_assoc]⟩
  have sqY : CommSq (a ≫ hoPullback.snd f g) (Λ[m + 1, k].ι) β (b ≫ hoPullback.snd f' g') :=
    ⟨by rw [Category.assoc, ← hoPullback.map_snd α β γ h₁ h₂, sq.w_assoc]⟩
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (Λ[m + 1, k].ι)
  have han := SSet.anodyneExtensions_pushoutObjObjι sq₁₂ (SSet.anodyneExtensions.horn_ι k)
  let top : sq₁₂.pt ⟶ Z := sq₁₂.isPushout.desc (uncurry (a ≫ hoPullback.path f g))
    (boundaryOneTensorDesc (sqX.lift ≫ f) (sqY.lift ≫ g)) (by
      change (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ _ ≫ uncurry (a ≫ hoPullback.path f g) =
        (∂Δ[1] : SSet.{u}) ◁ Λ[m + 1, k].ι ≫ _
      rw [boundary_ι_whiskerRight_comp, whiskerLeft_boundaryOneTensorDesc, ← pathSpace.comp_ev,
        ← pathSpace.comp_ev]
      simp only [Category.assoc]
      rw [← hoPullback.condition₀, ← hoPullback.condition₁]
      exact congrArg₂ boundaryOneTensorDesc
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) sqX.fac_left.symm).trans
          (Category.assoc _ _ _)))
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) sqY.fac_left.symm).trans
          (Category.assoc _ _ _))))
  let bottom := uncurry (b ≫ hoPullback.path f' g')
  have e₀ : sqX.lift ≫ f ≫ γ = pathSpace.incl (Δ[m + 1] : SSet.{u}) 0 ≫ bottom := by
    rw [← pathSpace.comp_ev, h₁, ← Category.assoc, sqX.fac_right, Category.assoc, Category.assoc,
      hoPullback.condition₀]
  have e₁ : sqY.lift ≫ g ≫ γ = pathSpace.incl (Δ[m + 1] : SSet.{u}) 1 ≫ bottom := by
    rw [← pathSpace.comp_ev, h₂, ← Category.assoc, sqY.fac_right, Category.assoc, Category.assoc,
      hoPullback.condition₁]
  have w : CommSq top sq₁₂.ι γ bottom := ⟨sq₁₂.isPushout.hom_ext (by
      rw [sq₁₂.isPushout.inl_desc_assoc, ← Category.assoc, sq₁₂.inl_ι]
      change _ = (Δ[1] : SSet.{u}) ◁ Λ[m + 1, k].ι ≫ bottom
      rw [← uncurry_natural_left, ← uncurry_natural_right, Category.assoc,
        ← hoPullback.map_path α β γ h₁ h₂, sq.w_assoc])
    (by
      rw [sq₁₂.isPushout.inr_desc_assoc, ← Category.assoc, sq₁₂.inr_ι, boundaryOneTensorDesc_comp,
        Category.assoc, Category.assoc, e₀, e₁]
      exact (boundary_ι_whiskerRight_comp bottom).symm)⟩
  have : HasLiftingProperty sq₁₂.ι γ :=
    han γ ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have hl : (Δ[1] : SSet.{u}) ◁ Λ[m + 1, k].ι ≫ w.lift = uncurry (a ≫ hoPullback.path f g) := by
    have h : (Δ[1] : SSet.{u}) ◁ Λ[m + 1, k].ι = sq₁₂.inl ≫ sq₁₂.ι := by
      rw [sq₁₂.inl_ι]
      rfl
    rw [h, Category.assoc, w.fac_left]
    exact sq₁₂.isPushout.inl_desc _ _ _
  have hr : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (Δ[m + 1] : SSet.{u}) ≫ w.lift =
      boundaryOneTensorDesc (sqX.lift ≫ f) (sqY.lift ≫ g) := by
    have h : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (Δ[m + 1] : SSet.{u}) =
        sq₁₂.inr ≫ sq₁₂.ι := by
      rw [sq₁₂.inr_ι]
      rfl
    rw [h, Category.assoc, w.fac_left]
    exact sq₁₂.isPushout.inr_desc _ _ _
  obtain ⟨p₀, p₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hr
  refine CommSq.HasLift.mk' ⟨hoPullback.mk sqX.lift sqY.lift (curry w.lift)
    (by rw [pathSpace.comp_ev, uncurry_curry, p₀]) (by rw [pathSpace.comp_ev, uncurry_curry, p₁]),
    ?_, ?_⟩
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.mk_fst, sqX.fac_left]
    · rw [Category.assoc, hoPullback.mk_snd, sqY.fac_left]
    · rw [Category.assoc, hoPullback.mk_path, ← curry_natural_left]
      exact (congrArg curry hl).trans (curry_uncurry _)
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, sqX.fac_right]
    · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, sqY.fac_right]
    · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, ← curry_natural_right,
        w.fac_right, curry_uncurry]

end CobordismGeneral.Values
