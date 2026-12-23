/-
The cells at the seam scan to a join and a split.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Bouquet
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.MuSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Join.Pairs

/-!
# The seam scanned

In front of a state of one circle of the newest colour `μ` at the head scans to the push of the
join at the pairs of the state, carried to older colours, and `μ†` to the pull.

## Main results

* `Push.conjugateCell_muHead_newest`, `Push.conjugateCell_muDaggerHead_newest`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Scan

variable {B : Type u₁} [Bicategory.{w, v} B] {x₀ x₁ z z₁ I : B} {fC C₀ : x₁ ⟶ x₀}
  {fU U₀ : x₀ ⟶ x₁} {F : x₀ ⟶ z} {G : x₁ ⟶ z} {G' : x₁ ⟶ z₁} {C : z₁ ⟶ z} (Tl : z ⟶ I)
  {Tl' : z₁ ⟶ I} (jC : fC ≅ C₀) (jU : fU ≅ U₀) (capC : C₀ ≫ F ≅ G' ≫ C) (unitC : U₀ ≫ G ≅ F)
  (j : C ≫ Tl ≅ Tl')

/-- The cell of a path of a cap and a cup at a state with pairs. -/
abbrev capCupTailScan : (fC ≫ fU ≫ 𝟙 x₁) ≫ G ≫ Tl ≅ G' ≫ Tl' :=
  α_ _ _ _ ≪≫
    whiskerLeftIso fC (α_ _ _ _ ≪≫ whiskerLeftIso fU (λ_ _) ≪≫
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso jU G ≪≫ unitC ≪≫ (ρ_ F).symm) Tl ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso F (λ_ Tl))) ≪≫
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso jC F ≪≫ capC) Tl ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso G' j)

/-- A dying cap and cup between the layers scan to the cell of the heads, beside pairs. -/
theorem dyingTailScan (μ : C₀ ≫ U₀ ⟶ 𝟙 x₁) :
    (capCupTailScan Tl jC jU capC unitC j).inv ≫ ((whiskerLeftIso fC (ρ_ fU) ≪≫
          whiskerRightIso jC fU ≪≫ whiskerLeftIso C₀ jU).hom ≫ μ) ▷ (G ≫ Tl) ≫ (λ_ _).hom =
      G' ◁ j.inv ≫ (α_ G' C Tl).inv ≫
        (capC.inv ≫ C₀ ◁ unitC.inv ≫ (α_ _ _ _).inv ≫ μ ▷ G ≫ (λ_ _).hom) ▷ Tl := by
  have h := dyingCapScan Tl jC jU capC unitC μ
  calc _ = G' ◁ (j.inv ≫ (λ_ (C ≫ Tl)).inv) ≫
        ((capCupScan Tl jC jU capC unitC).inv ≫ ((whiskerLeftIso fC (ρ_ fU) ≪≫
          whiskerRightIso jC fU ≪≫ whiskerLeftIso C₀ jU).hom ≫ μ) ▷ (G ≫ 𝟙 z ≫ Tl) ≫
            (λ_ _).hom) ≫ G ◁ (λ_ Tl).hom := by
        dsimp [capCupTailScan, capCupScan, whiskerLeftIso, whiskerRightIso]
        bicategory
    _ = _ := by rw [h]; simp

/-- A born cap and cup between the layers scan to the cell of the heads, beside pairs. -/
theorem bornTailScan (μ : 𝟙 x₁ ⟶ C₀ ≫ U₀) :
    (λ_ _).inv ≫ (μ ≫ (whiskerLeftIso fC (ρ_ fU) ≪≫ whiskerRightIso jC fU ≪≫
          whiskerLeftIso C₀ jU).inv) ▷ (G ≫ Tl) ≫
        (capCupTailScan Tl jC jU capC unitC j).hom =
      ((λ_ _).inv ≫ μ ▷ G ≫ (α_ _ _ _).hom ≫ C₀ ◁ unitC.hom ≫ capC.hom) ▷ Tl ≫
        (α_ _ _ _).hom ≫ G' ◁ j.hom := by
  have h := bornCapScan Tl jC jU capC unitC μ
  calc _ = G ◁ (λ_ Tl).inv ≫
        ((λ_ _).inv ≫ (μ ≫ (whiskerLeftIso fC (ρ_ fU) ≪≫ whiskerRightIso jC fU ≪≫
          whiskerLeftIso C₀ jU).inv) ▷ (G ≫ 𝟙 z ≫ Tl) ≫
            (capCupScan Tl jC jU capC unitC).hom) ≫ G' ◁ ((λ_ (C ≫ Tl)).hom ≫ j.hom) := by
        dsimp [capCupTailScan, capCupScan, whiskerLeftIso, whiskerRightIso]
        bicategory
    _ = _ := by rw [h]; simp

/-- A comparison at the head and a cell of forests, behind an open forest. -/
theorem whiskerLeft_seam {B : Type*} [Bicategory B] {A Q R Z : B} {O : A ⟶ Q} {O' : A ⟶ R}
    {C G : Q ⟶ R} {T : R ⟶ Z} {T' : Q ⟶ Z} (t : T' ⟶ C ≫ T) (κ : C ⟶ G) (P : O ≫ G ⟶ O') :
    O ◁ t ≫ (α_ O C T).inv ≫ (O ◁ κ ≫ P) ▷ T =
      O ◁ (t ≫ κ ▷ T) ≫ (α_ O G T).inv ≫ P ▷ T := by
  bicategory

/-- A cell of forests and a split at the head, behind an open forest. -/
theorem whiskerLeft_seam_back {B : Type*} [Bicategory B] {A Q R Z : B} {O : A ⟶ Q} {O' : A ⟶ R}
    {C G : Q ⟶ R} {T : R ⟶ Z} {T' : Q ⟶ Z} (t : C ≫ T ⟶ T') (κ : G ⟶ C) (P : O' ⟶ O ≫ G) :
    (P ≫ O ◁ κ) ▷ T ≫ (α_ O C T).hom ≫ O ◁ t =
      P ▷ T ≫ (α_ O G T).hom ≫ O ◁ (κ ▷ T ≫ t) := by
  bicategory

end Scan

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (hB : D.BiadjointLaw)
  (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
  (hb : Forest.BraidUnit D.assoc D.leftUnit D.braid)
  (hn : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
  (ht : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
include hB hu hb hn ht

/-- **`μ` at the head scans at the newest colour to the join at its pairs.** -/
theorem conjugateCell_muHead_newest {q : ℕ} (ps : List (Fin (q + 1) × Fin (q + 1)))
    (h' : (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).target = ps) :
    conjugateCell (muHead D []) (⟨q + 1, newestLetter.{u} q, ps⟩ : State.{u} [letter]) =
      Forest.openForest D.mul D.unit (q + 2) (newestLetter.{u} (q + 1)) ◁
          (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).homAt rfl h' ≫
        (α_ _ _ _).inv ≫
          (Forest.mapCell (Forest.ColourMap.join D.assoc D.braid q)
            (Forest.addJoin D.leftUnit q) (newestLetter.{u} (q + 1))).hom ▷ tail D ps := by
  rw [join_homAt_shift D hB hu hb hn ps h']
  have k := eq_of_heq (Sigma.mk.inj (Forest.capCupMu_openForest (e := D.counit)
    (L := ([] : List PUnit.{u + 1})) D.mu (ht q) hb (hn q) PUnit.unit)).2
  refine (dyingTailScan (tail D ps) (capLayerIso D []) (cupLayerIso D [])
    (Forest.capCell D.counit D.rightUnit PUnit.unit) (Forest.unitCell D.leftUnit 0 PUnit.unit)
    ((Effect.colour (q := q + 1)).dropIso D ps) (Forest.capMu D.mu _)).trans ?_
  refine (congrArg (fun z => _ ≫ _ ≫ z ▷ tail D ps) k).trans ?_
  have ej : ((Effect.colour (q := q + 1)).dropIso D ps).inv = (tailBehind D ps).hom := by
    exact Category.assoc _ _ _
  rw [ej]
  exact whiskerLeft_seam _ _ _

/-- **`μ†` at the head scans at the newest colour to the split at its pairs.** -/
theorem conjugateCell_muDaggerHead_newest {q : ℕ} (ps : List (Fin (q + 1) × Fin (q + 1)))
    (h' : (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).target = ps) :
    conjugateCell (muDaggerHead D []) (⟨q + 1, newestLetter.{u} q, ps⟩ : State.{u} [letter]) =
      (Forest.mapCell (Forest.ColourMap.join D.assoc D.braid q)
          (Forest.addJoin D.leftUnit q) (newestLetter.{u} (q + 1))).inv ▷ tail D ps ≫
        (α_ _ _ _).hom ≫
          Forest.openForest D.mul D.unit (q + 2) (newestLetter.{u} (q + 1)) ◁
            (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).invAt rfl h' := by
  rw [join_invAt_shift D hB hu hb hn ps h']
  have k := eq_of_heq (Sigma.mk.inj (Forest.capCupSplit_openForest (e := D.counit)
    (L := ([] : List PUnit.{u + 1})) D.muDagger (ht q) hb (hn q) PUnit.unit)).2
  have hm : muDaggerHead D [] = Forest.capSplit D.muDagger _ ≫
      (twoLayers D _ _ (capLayerIso.{w, v, u₁, u} D []) (cupLayerIso D [])).inv := by
    simp [muDaggerHead, Forest.capSplit]
  rw [hm]
  refine (bornTailScan (tail D ps) (capLayerIso D []) (cupLayerIso D [])
    (Forest.capCell D.counit D.rightUnit PUnit.unit) (Forest.unitCell D.leftUnit 0 PUnit.unit)
    ((Effect.colour (q := q + 1)).dropIso D ps) (Forest.capSplit D.muDagger _)).trans ?_
  refine (congrArg (fun z => z ▷ tail D ps ≫ _) k).trans ?_
  have ej : ((Effect.colour (q := q + 1)).dropIso D ps).hom = (tailBehind D ps).inv := by
    exact (Category.assoc _ _ _).symm
  rw [ej]
  exact whiskerLeft_seam_back _ _ _

end BordismPresentation.Push
