/-
The scan of a torus on the loop of its circle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.LinearLeft
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.PairSlot
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.SlotPlace
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.TorusFrameLoop

/-!
# The scan of a torus on its loop

The scan of a torus is the move of a torus along its layers.  So the cell of paths which matches
the twist of the circle goes, in the scan, to the loop of the pair which the torus leaves.

## Main results

* `Push.torusScan_eq`: the scan as the move.
* `Push.exists_torusScan_loop`: the cell of paths of the twist of the circle at the scan.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (Layer tensorIso)

noncomputable section

namespace BordismPresentation.Push

open MappingClass BordismPresentation.Generation

section Abstract

variable {B : Type*} [Bicategory B] {x₀ x₁ x₂ x₃ y : B}

/-- Three layers scanned one after another, their comparisons taken out first. -/
theorem threeScanned {LA A' : x₀ ⟶ x₁} {LB B' : x₁ ⟶ x₂} {LC C' : x₂ ⟶ x₃} {O : x₃ ⟶ y}
    {O₂ : x₂ ⟶ y} {O₁ : x₁ ⟶ y} {O₀ : x₀ ⟶ y} {P : y ⟶ y} (a : LA ≅ A') (b : LB ≅ B')
    (c : LC ≅ C') (C₀ : C' ≫ O ≅ O₂) (B₀ : B' ≫ O₂ ≅ O₁) (A₀ : A' ≫ O₁ ≅ O₀ ≫ P) :
    Canon.BicatSquare.comp (whiskerRightIso a O₁ ≪≫ A₀)
        (Canon.BicatSquare.comp (whiskerRightIso b O₂ ≪≫ B₀ ≪≫ (ρ_ _).symm)
          (Canon.BicatSquare.comp (whiskerRightIso c O ≪≫ C₀ ≪≫ (ρ_ _).symm)
            (Canon.BicatSquare.idSides O))) ≪≫
        whiskerLeftIso O₀ (whiskerLeftIso P (λ_ _ ≪≫ λ_ _) ≪≫ ρ_ _) =
      whiskerRightIso (whiskerRightIso a _ ≪≫ whiskerLeftIso A' (whiskerRightIso b _ ≪≫
          whiskerLeftIso B' (whiskerRightIso c _ ≪≫ ρ_ _))) O ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso A' (α_ _ _ _ ≪≫ whiskerLeftIso B' C₀ ≪≫ B₀) ≪≫ A₀ := by
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ LA ◁ LB ◁ c.hom ▷ O ⊗≫ LA ◁ LB ◁ C₀.hom ⊗≫ LA ◁ b.hom ▷ O₂ ⊗≫
        (LA ◁ B₀.hom ≫ a.hom ▷ O₁) ⊗≫ A₀.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ LA ◁ LB ◁ c.hom ▷ O ⊗≫ LA ◁ (LB ◁ C₀.hom ≫ b.hom ▷ O₂) ⊗≫
        a.hom ▷ (B' ≫ O₂) ⊗≫ A' ◁ B₀.hom ⊗≫ A₀.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ LA ◁ (LB ◁ c.hom ▷ O ≫ b.hom ▷ (C' ≫ O)) ⊗≫ (LA ◁ (B' ◁ C₀.hom) ≫
        a.hom ▷ (B' ≫ O₂)) ⊗≫ A' ◁ B₀.hom ⊗≫ A₀.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ LA ◁ b.hom ▷ (LC ≫ O) ⊗≫ (LA ◁ (B' ◁ c.hom ▷ O) ≫ a.hom ▷ (B' ≫ C' ≫ O)) ⊗≫
        A' ◁ B' ◁ C₀.hom ⊗≫ A' ◁ B₀.hom ⊗≫ A₀.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (LA ◁ (b.hom ▷ (LC ≫ O)) ≫ a.hom ▷ (B' ≫ LC ≫ O)) ⊗≫
        A' ◁ B' ◁ c.hom ▷ O ⊗≫ A' ◁ B' ◁ C₀.hom ⊗≫ A' ◁ B₀.hom ⊗≫ A₀.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Abstract

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The scan of a torus is the move of a torus along its layers. -/
theorem torusScan_eq (h : D.RigidityLaw) (q : ℕ) :
    torusScan.{w, v, u₁, u} D h q =
      whiskerRightIso (torusLayersIso D q ([] : List PUnit.{u + 1})) _ ≪≫
        (torusMove D q ([] : List PUnit.{u + 1})).iso := by
  have key : scanActCell D (.cons letter (.of (RibbonLayer.pair ([] : List PUnit.{u + 1}))))
      (constNest (0 : Fin (q + 1)) [letter, letter, letter]) =
      whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D [])) _ ≪≫
        (pairPast D q (pairFront D q ([] : List PUnit.{u + 1}))).iso :=
    liftCellMap_whiskerRight _ _ _ _
  refine Eq.trans ?_ (threeScanned (tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D []))
    (pantsLayerIso D [letter]) (pantsLayerIso D [])
    (mergeMove D (q := q) ([] : List PUnit.{u + 1})).iso
    (mergeMove D (q := q) [letter.{u}]).iso
    (pairPast D q (pairFront D q ([] : List PUnit.{u + 1}))).iso)
  rw [← key]
  show pathOpenCell D (torusPathAt ([] : List PUnit.{u + 1})) (newestLetter.{u} q) ≪≫ _ = _
  simp only [pathOpenCell]
  rfl

variable {D}

/-- **The loop of the twist of the circle on the scan of a torus**, matched on its path. -/
theorem exists_torusScan_loop (h : D.RigidityLaw) (hr : D.IsRibbon) {q : ℕ}
    {b : Aut (MappingClass.torus D)} (hb : b.hom = D.dehnTwistA)
    (hM : Forest.Respects (Forest.merge D.mul D.assoc (q + 1) 0)
      ((Forest.pass D.mul D.assoc D.braid (q + 1) 0 0).shift.comp
        (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0))
      ((Forest.pantsCarries D.mul (Forest.act D.mul (q + 1) 0)).comp
        (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)))
    (ha : IsMergeAssociative D (Forest.merge D.mul D.assoc (q + 1) 0)
      (row D.mul D.unit (0 : Fin (q + 1)) ([] : List PUnit.{u + 1}))) :
    ∃ z : Aut (pathValue D (torusPath.{w, v, u₁, u} D h)),
      carryHom (torusScan D h q) (afterHom _ _ z) = beforeHom _ _ (torusLoopHom D q b) ∧
      (ribbonReading D h).Matches (f := toLayered.{u} (RibbonGen₁.m.comp RibbonGen₁.Δ))
        (g := toLayered (RibbonGen₁.m.comp RibbonGen₁.Δ)) b.hom [] z.hom := by
  obtain ⟨m, hm, e⟩ := exists_matches_loop h hr ([] : List PUnit.{u + 1}) ha
    (loop_mem_carriedRight hr hb (Planar.isLinearLeft_dehnTwistIIInv hr))
    (Forest.respects_slotLoop D.assoc D.braid (D.unit ≫ D.comul) hM _)
  refine ⟨m, ?_, hm⟩
  rw [torusScan_eq]
  refine (carryHom_trans _ _ _).trans ?_
  refine (congrArg _ (carryHom_whiskerRight_afterHom _ _ _)).trans ?_
  exact e

end BordismPresentation.Push
