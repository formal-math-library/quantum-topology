import Canon.Bridge.Proofs.InfinityCat.SectionKan.Adjunction
import Canon.Lemmas.InfinityCat.SectionKan.StageReflection

/-!
# The adjunction of restriction of sections along a stage

For sections cut out by conditions on vertices, restriction to the subcategory at time `0` has a
left adjoint as soon as every section there extends to a section over the stage that is initial
over restriction (Lurie, *Higher topos theory*, Proposition 4.3.2.17).

## Main results

* `InfinityCat.SectionKan.exists_adjunction_restrict`: the adjunction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.SectionKan

variable {D : Type u} [Category.{0} D] {X : SSet.{u}}
variable {B : Type u} [Category.{0} B] {O : B → Prop} {W : MorphismProperty B}
  [W.IsMultiplicative] (p : X ⟶ nerve D) (G : B ⥤ D)
  (P₀ : Set (((ihom (nerve (Stage.Bottom O W))).obj X) _⦋0⦌))
  (P₁ : Set (((ihom (nerve B)).obj X) _⦋0⦌))

/-- **Restriction of sections has a left adjoint** as soon as every section over the
subcategory has an extension to the stage that is initial over restriction. -/
theorem exists_adjunction_restrict [InnerFibration p]
    (h₁₀ : ∀ s ∈ P₁, (sections p (nerveMap G)).obj (op ⦋0⦌) s →
      ((MonoidalClosed.pre (nerveMap (Stage.bottom O W ⋙ Stage.proj O W))).app X).app _ s ∈ P₀)
    (h : ∀ a, ∃ m, (restrictBottom p G P₀ P₁).app (op ⦋0⦌) m = a ∧
      IsInitialOver (restrictBottom p G P₀ P₁) m) :
    ∃ (hA : Quasicategory (fullSections p (nerveMap (Stage.bottom O W ⋙ Stage.proj O W ⋙ G)) P₀ :
        SSet.{u}))
      (hB : Quasicategory (fullSections p (nerveMap G) P₁ : SSet.{u}))
      (F : (⟨_, hA⟩ : QCat.{u}) ⟶ ⟨_, hB⟩),
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk
        (restrict (nerveMap (Stage.bottom O W ⋙ Stage.proj O W)) rfl h₁₀))) := by
  have hA := quasicategory_fullSections p (nerveMap (Stage.bottom O W ⋙ Stage.proj O W ⋙ G)) P₀
  have hB := quasicategory_fullSections p (nerveMap G) P₁
  have := quasicategory_fullSections p (nerveMap (Stage.proj O W ⋙ G)) (stageCondition P₀ P₁)
  have hpre : ∀ s : ((ihom (nerve B)).obj X) _⦋0⦌,
      ((MonoidalClosed.pre (nerveMap (Stage.top O W))).app X).app _
        (((MonoidalClosed.pre (nerveMap (Stage.proj O W))).app X).app _ s) = s := fun s ↦
    (homVertexEquiv (nerve B) X).symm.injective (by
      rw [homVertexEquiv_symm_pre_app, homVertexEquiv_symm_pre_app, ← Category.assoc,
        show nerveMap (Stage.top O W) ≫ nerveMap (Stage.proj O W) = 𝟙 (nerve B) from rfl,
        Category.id_comp])
  obtain ⟨j, r, T, hjι, hrι, hr, hT₀, hT₁, hTj, hrT, -⟩ := exists_stageReflection p (nerveMap G) P₁
    (stageCondition P₀ P₁) (O := O) (W := W) (fun _ h _ ↦ h.2)
    (fun s hs hs' ↦ ⟨h₁₀ s hs hs', show _ ∈ P₁ from (hpre s).symm ▸ hs⟩)
  obtain ⟨F, hF⟩ := exists_adjunction (A := ⟨_, hA⟩) (B := ⟨_, hB⟩) (restrictBottom p G P₀ P₁) j r T
    h hr hT₀ hT₁ hTj hrT
  refine ⟨hA, hB, F, ?_⟩
  convert hF using 3
  refine (cancel_mono (fullSections p _ P₀).ι).1 ?_
  refine (restrict_ι _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  rw [show restrictBottom p G P₀ P₁ ≫ _ = _ from restrict_ι _ _ _]
  erw [reassoc_of% hrι]
  refine congrArg ((fullSections p (nerveMap G) P₁).ι ≫ ·) ?_
  exact (congrArg (fun φ ↦ φ.app X)
    (MonoidalClosed.pre_map (nerveMap (Stage.bottom O W)) (nerveMap (Stage.proj O W))))

end InfinityCat.SectionKan
