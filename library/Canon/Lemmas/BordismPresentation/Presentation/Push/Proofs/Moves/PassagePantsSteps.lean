/-
A letter passes pants by a tracked cell.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PantsBehind
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PassMerge
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.ExchangeSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PassagePants
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.ScanStableInputs
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The passage of pants is tracked

A letter passes pants by their slide.  On open forests the slide scans to a unit of the effects
when merged colours are passed as their merge is, which holds when transpositions and the joins by
the reverse braiding are natural.

## Main results

* `Push.isInvertible_pantsPassage`: the slide past the pants is tracked.
* `Push.hasPassage_pants`, `Push.hasPassage_pants_of_transpose`: the passage of pants.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorHom tensorIso tensorObj)

noncomputable section

namespace BordismPresentation.Push

/-- The scans of pants slid past a letter differ by a unit. -/
theorem openConjugate_passPants {B : Type u₁} [Bicategory.{w, v} B] {W W' W'' V₁ V₂ X : B}
    {f h : W ⟶ V₁} {σ : V₁ ⟶ V₂} {s₁ : W ⟶ W'} {s₂ : W' ⟶ W''} {g g₀ : W'' ⟶ V₂}
    {O : W ⟶ X} {O₁ : V₁ ⟶ X} {O₂ : V₂ ⟶ X} {O₄ : W'' ⟶ X} {O₅ : W' ⟶ X} (F : f ≅ h)
    (G : g ≅ g₀) (T : h ≫ O₁ ≅ O) (x : σ ≫ O₂ ≅ O₁) (y₁ : s₁ ≫ O₅ ≅ O) (y₂ : s₂ ≫ O₄ ≅ O₅)
    (y₃ : g₀ ≫ O₂ ≅ O₄) (sl : (s₁ ≫ s₂) ≫ g₀ ≅ h ≫ σ)
    (e : whiskerLeftIso (s₁ ≫ s₂) y₃ ≪≫ (α_ _ _ _ ≪≫ whiskerLeftIso s₁ y₂ ≪≫ y₁) =
      (α_ _ _ _).symm ≪≫ whiskerRightIso sl O₂ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso h x ≪≫ T) :
    (BicatSquare.comp (whiskerRightIso F O₁ ≪≫ T ≪≫ (ρ_ O).symm : BicatSquare O O₁ f (𝟙 X))
        (BicatSquare.comp (x ≪≫ (ρ_ O₁).symm : BicatSquare O₁ O₂ σ (𝟙 X))
          (BicatSquare.idSides O₂))).inv ≫
        (whiskerLeftIso f (ρ_ σ) ≪≫ whiskerRightIso F σ ≪≫ sl.symm ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso s₁ (whiskerLeftIso s₂ (G.symm ≪≫ (ρ_ g).symm))).hom ▷ O₂ ≫
        (BicatSquare.comp (y₁ ≪≫ (ρ_ O).symm : BicatSquare O O₅ s₁ (𝟙 X))
          (BicatSquare.comp (y₂ ≪≫ (ρ_ O₅).symm : BicatSquare O₅ O₄ s₂ (𝟙 X))
            (BicatSquare.comp (whiskerRightIso G O₂ ≪≫ y₃ ≪≫ (ρ_ O₄).symm :
                BicatSquare O₄ O₂ g (𝟙 X))
              (BicatSquare.idSides O₂)))).hom =
      (Iso.refl O).hom ▷ (𝟙 X ≫ 𝟙 X ≫ 𝟙 X) ≫ O ◁ (λ_ (𝟙 X ≫ 𝟙 X ≫ 𝟙 X)).symm.hom := by
  rw [Iso.inv_comp_eq]
  have e' := congrArg Iso.hom e
  dsimp [whiskerLeftIso, whiskerRightIso] at e' ⊢
  calc
    _ = 𝟙 _ ⊗≫ F.hom ▷ (σ ≫ O₂) ⊗≫ sl.inv ▷ O₂ ⊗≫ (s₁ ≫ s₂) ◁ (G.inv ≫ G.hom) ▷ O₂ ⊗≫
          ((s₁ ≫ s₂) ◁ y₃.hom ≫ (α_ _ _ _).hom ≫ s₁ ◁ y₂.hom ≫ y₁.hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ F.hom ▷ (σ ≫ O₂) ⊗≫ (sl.inv ≫ sl.hom) ▷ O₂ ⊗≫ h ◁ x.hom ⊗≫ T.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, e']; bicategory
    _ = 𝟙 _ ⊗≫ (f ◁ x.hom ≫ F.hom ▷ O₁) ⊗≫ T.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, whisker_exchange]; bicategory
    _ = _ := by bicategory

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- A further kept effect changes nothing. -/
theorem effectsAgree_snocKeep {q p : ℕ} (E : Effects q p) :
    EffectsAgree D (E.snoc .keep) E (λ_ (E.hom D)) where
  carries c := Sigma.ext rfl
    (heq_of_eq (Forest.respects_leftUnitor (E.carries D c)).changeSides_eq)
  drop ps := by
    refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
    simp [Effects.dropIso, Effects.hom, Effects.pairs, Effect.dropIso, Effect.hom, Effect.pairs]

/-- The slide past pants is tracked when merges respect passages. -/
theorem isInvertible_pantsPassage
    (hM : ∀ (q : ℕ) (x c : Fin q), Forest.Respects (Forest.merge D.mul D.assoc q c)
      ((Forest.pass D.mul D.assoc D.braid q x c).shift.comp
        (Forest.pass D.mul D.assoc D.braid q x c))
      ((Forest.pantsCarries D.mul (Forest.act D.mul q x)).comp
        (Forest.pass D.mul D.assoc D.braid q x c)))
    (L : List PUnit.{u + 1}) :
    IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) (pantsPassage D L) := by
  refine isInvertible_of_openConjugate _ fun q c => ?_
  obtain ⟨c, x, cs⟩ := c
  let e := Forest.pass D.mul D.assoc D.braid q x c
  let M₁ := Forest.mergeCell (i := D.unit) D.assoc c cs
  let E := Forest.exchangeCell (i := D.unit) e cs
  have h₁ : scanActCell D (Layer.cons letter (.of (RibbonLayer.pants L)))
      ((x, c, cs) : NestColouring q (letter :: letter :: L)) =
      whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L)) _ ≪≫
        Forest.liftCell (L := letter :: letter :: L) (L' := letter :: L) x M₁ ≪≫ (ρ_ _).symm := by
    rw [← liftCellMap_keep (L := letter :: letter :: L) (L' := letter :: L) x M₁]
    exact liftCellMap_whiskerRight D (L := letter :: letter :: L) (L' := letter :: L)
      (pantsLayerIso D L) _ _
  have h₂ : scanActCell D (Layer.cons letter (.swap letter letter L))
      ((c, c, x, cs) : NestColouring q (letter :: letter :: letter :: L)) =
      Forest.liftCell c E ≪≫ (ρ_ _).symm :=
    liftCellMap_keep (L := letter :: letter :: L) (L' := letter :: letter :: L)
      (c := ((c, x, cs) : NestColouring q (letter :: letter :: L)))
      (col := ((x, c, cs) : NestColouring q (letter :: letter :: L))) c E
  dsimp only [openConjugate, pathOpenCell, pathScan, scanAct, scanRibbon]
  erw [h₁, h₂]
  refine (congrArg (IsOpenStep D) (openConjugate_passPants _ _ _ _ _ _ _ _
    (Forest.exchangePair_mergeCell (i := D.unit) D.assoc (hM q x c) cs))).mpr ?_
  have hφ : EffectsAgree D (((Effects.nil (q := q)).snoc .keep).snoc .keep)
      ((((Effects.nil (q := q)).snoc .keep).snoc .keep).snoc .keep)
      (λ_ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 (Forest.slots D.obj q))).symm :=
    EffectsAgree.symm (effectsAgree_snocKeep ((Effects.nil.snoc .keep).snoc .keep))
  exact IsOpenStep.mk (w := Iso.refl _) hφ (.refl _)

/-- **The passage of pants is tracked.** -/
theorem hasPassage_pants (hR : D.RigidityLaw)
    (hM : ∀ (q : ℕ) (x c : Fin q), Forest.Respects (Forest.merge D.mul D.assoc q c)
      ((Forest.pass D.mul D.assoc D.braid q x c).shift.comp
        (Forest.pass D.mul D.assoc D.braid q x c))
      ((Forest.pantsCarries D.mul (Forest.act D.mul q x)).comp
        (Forest.pass D.mul D.assoc D.braid q x c))) :
    HasPassage D
      (fun {_ _ _ _} m => IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) m)
      (pantsReading D) :=
  fun L => ⟨pantsPassage D L, isInvertible_pantsPassage hM L, matches_pantsPassage hR L⟩

/-- For ribbon data with the hexagon at the head, the passage of pants is tracked once
transpositions are natural. -/
theorem hasPassage_pants_of_transpose (hD : D.IsRibbon)
    (hx : Forest.HeadHexagon D.assoc D.braid (Forest.slots D.obj 0))
    (ht : ∀ k, (Forest.ColourMap.transpose (m := D.mul) k).IsNatural D.assoc D.leftUnit) :
    HasPassage D
      (fun {_ _ _ _} m => IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) m)
      (pantsReading D) :=
  hasPassage_pants (rigidityLaw_of_isRibbon hD) fun _ x c =>
    Forest.respects_merge_pass ht (isNatural_join_reverse_of_transpose D hD hx ht)
      (fun _ => by rw [reverseBraid_eq]; exact Forest.pantsBraid_reverse D.braid _) x c

end BordismPresentation.Push
