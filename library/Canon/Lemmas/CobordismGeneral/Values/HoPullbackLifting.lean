import Canon.Lemmas.HigherCat.KanFibration
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

/-!
# Lifting properties of maps of homotopy fibre products

A map of homotopy fibre products lifts against a map when the maps of the two spaces do and the
map of the bases lifts against its pushout-product with the boundary of an interval.  So Kan
fibrations in the three variables give a Kan fibration, and maps lifting against all
monomorphisms give one that does.

## Main results

* `HigherCat.hoPullback.hasLiftingProperty_map`: the lifting property.
* `HigherCat.hoPullback.fibration_map`: Kan fibrations in every variable give one.
* `HigherCat.hoPullback.rlp_monomorphisms_map`: trivial fibrations in every variable give one.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- The map out of the two ends of a cylinder followed by a map. -/
theorem boundaryOneTensorDesc_comp {K : SSet.{u}} (b₀ b₁ : K ⟶ Z) (γ : Z ⟶ Z') :
    boundaryOneTensorDesc b₀ b₁ ≫ γ = boundaryOneTensorDesc (b₀ ≫ γ) (b₁ ≫ γ) := by
  ext n s
  exact apply_ite (γ.app n) _ _ _

variable (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z') (h₁ : f ≫ γ = α ≫ f') (h₂ : g ≫ γ = β ≫ g')

/-- **A map of homotopy fibre products lifts against `i`** when those of the spaces do and that
of the bases lifts against the product of `i` with the boundary of an interval. -/
theorem hoPullback.hasLiftingProperty_map {A B : SSet.{u}} {i : A ⟶ B}
    (sq₁₂ : (curriedTensor SSet.{u}).PushoutObjObj (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι i)
    [HasLiftingProperty i α] [HasLiftingProperty i β] [HasLiftingProperty sq₁₂.ι γ] :
    HasLiftingProperty i (hoPullback.map α β γ h₁ h₂) := by
  constructor
  intro a b sq
  have sqX : CommSq (a ≫ hoPullback.fst f g) (i) α (b ≫ hoPullback.fst f' g') :=
    ⟨by rw [Category.assoc, ← hoPullback.map_fst α β γ h₁ h₂, sq.w_assoc]⟩
  have sqY : CommSq (a ≫ hoPullback.snd f g) (i) β (b ≫ hoPullback.snd f' g') :=
    ⟨by rw [Category.assoc, ← hoPullback.map_snd α β γ h₁ h₂, sq.w_assoc]⟩
  let top : sq₁₂.pt ⟶ Z := sq₁₂.isPushout.desc (uncurry (a ≫ hoPullback.path f g))
    (boundaryOneTensorDesc (sqX.lift ≫ f) (sqY.lift ≫ g)) (by
      change (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ _ ≫ uncurry (a ≫ hoPullback.path f g) =
        (∂Δ[1] : SSet.{u}) ◁ i ≫ _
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
  have e₀ : sqX.lift ≫ f ≫ γ = pathSpace.incl B 0 ≫ bottom := by
    rw [← pathSpace.comp_ev, h₁, ← Category.assoc, sqX.fac_right, Category.assoc, Category.assoc,
      hoPullback.condition₀]
  have e₁ : sqY.lift ≫ g ≫ γ = pathSpace.incl B 1 ≫ bottom := by
    rw [← pathSpace.comp_ev, h₂, ← Category.assoc, sqY.fac_right, Category.assoc, Category.assoc,
      hoPullback.condition₁]
  have w : CommSq top sq₁₂.ι γ bottom := ⟨sq₁₂.isPushout.hom_ext (by
      rw [sq₁₂.isPushout.inl_desc_assoc, ← Category.assoc, sq₁₂.inl_ι]
      change _ = (Δ[1] : SSet.{u}) ◁ i ≫ bottom
      rw [← uncurry_natural_left, ← uncurry_natural_right, Category.assoc,
        ← hoPullback.map_path α β γ h₁ h₂, sq.w_assoc])
    (by
      rw [sq₁₂.isPushout.inr_desc_assoc, ← Category.assoc, sq₁₂.inr_ι, boundaryOneTensorDesc_comp,
        Category.assoc, Category.assoc, e₀, e₁]
      exact (boundary_ι_whiskerRight_comp bottom).symm)⟩
  have hl : (Δ[1] : SSet.{u}) ◁ i ≫ w.lift = uncurry (a ≫ hoPullback.path f g) := by
    have h : (Δ[1] : SSet.{u}) ◁ i = sq₁₂.inl ≫ sq₁₂.ι := by
      rw [sq₁₂.inl_ι]
      rfl
    rw [h, Category.assoc, w.fac_left]
    exact sq₁₂.isPushout.inl_desc _ _ _
  have hr : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ B ≫ w.lift =
      boundaryOneTensorDesc (sqX.lift ≫ f) (sqY.lift ≫ g) := by
    have h : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ B =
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

/-- **Kan fibrations in every variable give one of the homotopy fibre products.** -/
theorem hoPullback.fibration_map [Fibration α] [Fibration β] [Fibration γ] :
    Fibration (hoPullback.map α β γ h₁ h₂) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨k⟩⟩ := hj
  have hlift : ∀ {P Q : SSet.{u}} (p : P ⟶ Q) [Fibration p] {A B : SSet.{u}} {i : A ⟶ B},
      SSet.anodyneExtensions i → HasLiftingProperty i p := fun p _ _ _ _ hi =>
    hi p ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (Λ[m + 1, k].ι)
  have := hlift α (SSet.anodyneExtensions.horn_ι k)
  have := hlift β (SSet.anodyneExtensions.horn_ι k)
  have := hlift γ (SSet.anodyneExtensions_pushoutObjObjι sq (SSet.anodyneExtensions.horn_ι k))
  exact hoPullback.hasLiftingProperty_map α β γ h₁ h₂ sq

/-- **Maps lifting against monomorphisms in every variable give one of the homotopy fibre
products.** -/
theorem hoPullback.rlp_monomorphisms_map (hα : (MorphismProperty.monomorphisms SSet.{u}).rlp α)
    (hβ : (MorphismProperty.monomorphisms SSet.{u}).rlp β)
    (hγ : (MorphismProperty.monomorphisms SSet.{u}).rlp γ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (hoPullback.map α β γ h₁ h₂) := by
  intro A B i (hi : Mono i)
  let T := Subfunctor.range i
  let sq := SSet.Subcomplex.unionProd.pushoutObjObj (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) T
  have := hα T.ι (inferInstanceAs (Mono T.ι))
  have := hβ T.ι (inferInstanceAs (Mono T.ι))
  have := hγ sq.ι (inferInstanceAs (Mono (SSet.Subcomplex.unionProd _ T).ι))
  have := hoPullback.hasLiftingProperty_map α β γ h₁ h₂ sq
  exact HasLiftingProperty.of_arrow_iso_left
    (Arrow.isoMk' T.ι i (asIso (Subfunctor.toRange i)).symm (Iso.refl _) (by simp [T])) _

end HigherCat
