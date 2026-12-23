/-
Caps followed by cups dying and born at the head scan to joins and splits.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.AssocSquares
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TriangleHead
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.BirthSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.MuHead
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# `μ` and `μ†` at the head are tracked

Invertible steps between states carry conjugates to conjugates, and transpositions make the
colour of the first letter the newest.  At such a state without pairs `μ` at the head is the push
of a join and `μ†` is the pull, given the compatibility of the braiding with the unit at the head
and the naturality of transpositions.  So both are tracked with the structural moves.

## Main results

* `Push.step_of_inverse`: conjugates carried along invertible steps.
* `Push.step_newestColour`: the criterion at the newest colour.
* `Push.tracked_muHead`, `Push.tracked_muDaggerHead`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Scan

variable {B : Type u₁} [Bicategory.{w, v} B] {x₀ x₁ z z₁ I : B} {fC C₀ : x₁ ⟶ x₀}
  {fU U₀ : x₀ ⟶ x₁} {F : x₀ ⟶ z} {G : x₁ ⟶ z} {G' : x₁ ⟶ z₁} {C : z₁ ⟶ z} (Dr : z ⟶ I)
  (jC : fC ≅ C₀) (jU : fU ≅ U₀) (capC : C₀ ≫ F ≅ G' ≫ C) (unitC : U₀ ≫ G ≅ F)

/-- The cell of a path of a cap and a cup at a state without pairs. -/
abbrev capCupScan : (fC ≫ fU ≫ 𝟙 x₁) ≫ G ≫ 𝟙 z ≫ Dr ≅ G' ≫ 𝟙 z₁ ≫ C ≫ Dr :=
  α_ _ _ _ ≪≫ whiskerLeftIso fC (α_ _ _ _ ≪≫ whiskerLeftIso fU (λ_ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (whiskerRightIso jU G ≪≫ unitC ≪≫ (ρ_ F).symm) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso F (λ_ _)) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso jC F ≪≫ capC) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso G' ((α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ C ≪≫ (λ_ C).symm) Dr ≪≫ α_ _ _ _)

/-- A dying cap and cup between the layers scan to the cell of the heads. -/
theorem dyingCapScan (μ : C₀ ≫ U₀ ⟶ 𝟙 x₁) :
    (capCupScan Dr jC jU capC unitC).inv ≫ ((whiskerLeftIso fC (ρ_ fU) ≪≫
          whiskerRightIso jC fU ≪≫ whiskerLeftIso C₀ jU).hom ≫ μ) ▷ (G ≫ 𝟙 z ≫ Dr) ≫
        (λ_ _).hom =
      G' ◁ (λ_ (C ≫ Dr)).hom ≫ (α_ G' C Dr).inv ≫
        (capC.inv ≫ C₀ ◁ unitC.inv ≫ (α_ _ _ _).inv ≫ μ ▷ G ≫ (λ_ _).hom) ▷ Dr ≫
          G ◁ (λ_ Dr).inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ capC.inv ▷ Dr ⊗≫ (jC.inv ▷ F ≫ fC ◁ unitC.inv) ▷ Dr ⊗≫
        fC ◁ jU.inv ▷ G ▷ Dr ⊗≫
        jC.hom ▷ fU ▷ G ▷ Dr ⊗≫ C₀ ◁ jU.hom ▷ G ▷ Dr ⊗≫ μ ▷ G ▷ Dr ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ capC.inv ▷ Dr ⊗≫ C₀ ◁ unitC.inv ▷ Dr ⊗≫
        (jC.inv ▷ U₀ ≫ fC ◁ jU.inv) ▷ G ▷ Dr ⊗≫
        jC.hom ▷ fU ▷ G ▷ Dr ⊗≫ C₀ ◁ jU.hom ▷ G ▷ Dr ⊗≫ μ ▷ G ▷ Dr ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ capC.inv ▷ Dr ⊗≫ C₀ ◁ unitC.inv ▷ Dr ⊗≫ C₀ ◁ jU.inv ▷ G ▷ Dr ⊗≫
        (jC.inv ≫ jC.hom) ▷ fU ▷ G ▷ Dr ⊗≫ C₀ ◁ jU.hom ▷ G ▷ Dr ⊗≫ μ ▷ G ▷ Dr ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ capC.inv ▷ Dr ⊗≫ C₀ ◁ unitC.inv ▷ Dr ⊗≫
        C₀ ◁ (jU.inv ≫ jU.hom) ▷ G ▷ Dr ⊗≫ μ ▷ G ▷ Dr ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A born cap and cup between the layers scan to the cell of the heads. -/
theorem bornCapScan (μ : 𝟙 x₁ ⟶ C₀ ≫ U₀) :
    (λ_ _).inv ≫ (μ ≫ (whiskerLeftIso fC (ρ_ fU) ≪≫ whiskerRightIso jC fU ≪≫
          whiskerLeftIso C₀ jU).inv) ▷ (G ≫ 𝟙 z ≫ Dr) ≫
        (capCupScan Dr jC jU capC unitC).hom =
      G ◁ (λ_ Dr).hom ≫
        ((λ_ _).inv ≫ μ ▷ G ≫ (α_ _ _ _).hom ≫ C₀ ◁ unitC.hom ≫ capC.hom) ▷ Dr ≫
          (α_ _ _ _).hom ≫ G' ◁ (λ_ _).inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ μ ▷ G ▷ Dr ⊗≫ C₀ ◁ jU.inv ▷ G ▷ Dr ⊗≫ jC.inv ▷ fU ▷ G ▷ Dr ⊗≫
        (fC ◁ (jU.hom ▷ G ≫ unitC.hom) ≫ jC.hom ▷ F) ▷ Dr ⊗≫ capC.hom ▷ Dr ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ μ ▷ G ▷ Dr ⊗≫ C₀ ◁ jU.inv ▷ G ▷ Dr ⊗≫
        (jC.inv ≫ jC.hom) ▷ fU ▷ G ▷ Dr ⊗≫ C₀ ◁ (jU.hom ▷ G ≫ unitC.hom) ▷ Dr ⊗≫
        capC.hom ▷ Dr ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ μ ▷ G ▷ Dr ⊗≫ C₀ ◁ (jU.inv ≫ jU.hom) ▷ G ▷ Dr ⊗≫ C₀ ◁ unitC.hom ▷ Dr ⊗≫
        capC.hom ▷ Dr ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The cell forward of a drop of the newest slot between the identities of no pairs. -/
theorem pushTail_eq {Y : B} {O : Y ⟶ z₁} {O' : Y ⟶ z} {P : z₁ ⟶ z} (A : C ⟶ P)
    (j : O ≫ P ≅ O') :
    O ◁ (((α_ (𝟙 z₁) C Dr).symm ≪≫ whiskerRightIso (ρ_ C ≪≫ (λ_ C).symm).symm Dr ≪≫
          α_ C (𝟙 z) Dr).hom ≫ A ▷ (𝟙 z ≫ Dr)) ≫ (α_ _ _ _).inv ≫ j.hom ▷ (𝟙 z ≫ Dr) =
      O ◁ (λ_ (C ≫ Dr)).hom ≫ (α_ O C Dr).inv ≫ (O ◁ A ≫ j.hom) ▷ Dr ≫
        O' ◁ (λ_ Dr).inv := by
  dsimp [whiskerRightIso]
  bicategory

/-- The cell backward of a drop of the newest slot between the identities of no pairs. -/
theorem pullTail_eq {Y : B} {O : Y ⟶ z₁} {O' : Y ⟶ z} {P : z₁ ⟶ z} (A : P ⟶ C)
    (j : O ≫ P ≅ O') :
    j.inv ▷ (𝟙 z ≫ Dr) ≫ (α_ _ _ _).hom ≫ O ◁ (A ▷ (𝟙 z ≫ Dr) ≫
        ((α_ (𝟙 z₁) C Dr).symm ≪≫ whiskerRightIso (ρ_ C ≪≫ (λ_ C).symm).symm Dr ≪≫
          α_ C (𝟙 z) Dr).inv) =
      O' ◁ (λ_ Dr).hom ≫ (j.inv ≫ O ◁ A) ▷ Dr ≫ (α_ _ _ _).hom ≫
        O ◁ (λ_ (C ≫ Dr)).inv := by
  dsimp [whiskerRightIso]
  bicategory

end Scan

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}
  {S : StepClass.{w, v, u₁, u} D}

/-- A step is carried along a path. -/
theorem step_scanned (hS : IsScanStable S) : ∀ {L L' : List PUnit.{u + 1}}
    (p : Layers RibbonLayer L L') {s t : State L'} {z : s.value D ⟶ t.value D}, S s t z →
      S (scanPath p s) (scanPath p t)
        ((pathCell D p s).inv ≫ pathValue D p ◁ z ≫ (pathCell D p t).hom)
  | _, _, .nil _, s, t, z, h => by
    change S s t ((λ_ _).inv ≫ _ ◁ z ≫ (λ_ _).hom)
    simpa using h
  | _, _, .cons f p, s, t, z, h => by
    change S (scanState f (scanPath p s)) (scanState f (scanPath p t)) _
    convert hS.layer f (step_scanned hS p h) using 1
    simp [pathCell, scanPath]

/-- The conjugate of a cell at a state is a step once it is at a state joined to that one by
inverse steps. -/
theorem step_of_inverse (hS : IsScanStable S) {L L' : List PUnit.{u + 1}}
    {p q : Layers RibbonLayer L L'} (m : pathValue D p ⟶ pathValue D q) {s t : State L'}
    {z : s.value D ⟶ t.value D} {z' : t.value D ⟶ s.value D} (hz : S s t z) (hz' : S t s z')
    (e : z ≫ z' = 𝟙 _) (hm : S _ _ (conjugateCell m t)) : S _ _ (conjugateCell m s) := by
  convert hS.comp (step_scanned hS p hz) (hS.comp hm (step_scanned hS q hz')) using 1
  simp only [conjugateCell, Category.assoc, Iso.hom_inv_id_assoc]
  rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc, e]
  simp

variable (D) in
/-- Each older colour has a transposition behind newer ones which makes it one newer. -/
theorem exists_lowerColour : ∀ {q : ℕ} (c : Fin q) (d : ℕ), c.val = d + 1 →
    ∃ T : TailMove D q q, IsTailMove D T ∧ T.IsInverse ∧ T.source = [] ∧ T.target = [] ∧
      (T.map.toFun c).val = d
  | 0, c, _, _ => c.elim0
  | 1, c, _, h => by omega
  | q + 2, c, 0, h => by
    obtain rfl : c = Fin.succ 0 := Fin.ext h
    exact ⟨.transpose D q [], .transpose q [], TailMove.isInverse_transpose q [], rfl, rfl, rfl⟩
  | q + 2, c, d + 1, h => by
    obtain ⟨c, rfl⟩ : ∃ c' : Fin (q + 1), c = c'.succ :=
      ⟨⟨d + 1, by omega⟩, Fin.ext (by simpa using h)⟩
    obtain ⟨T, hT, hi, hs, ht, hv⟩ := exists_lowerColour c d (by simpa using h)
    refine ⟨T.behind, hT.behind, hi.behind, by simp [TailMove.behind, hs],
      by simp [TailMove.behind, ht], ?_⟩
    simp [TailMove.behind, Forest.ColourMap.behind, Forest.behindFun, hv]

/-- A cell scans to steps at the states without pairs with a first letter once it does at those
where this letter has the newest colour. -/
theorem step_newestColour (hS : IsScanStable (Step.{w, v, u₁, u} D))
    {L L' : List PUnit.{u + 1}} {p p' : Layers RibbonLayer L (letter :: L')}
    (m : pathValue D p ⟶ pathValue D p')
    (hm : ∀ (q : ℕ) (cs : NestColouring (q + 1) L'),
      Step D _ _ (conjugateCell m (⟨q + 1, (0, cs), []⟩ : State (PUnit.unit :: L')))) :
    ∀ (q : ℕ) (c : Fin q) (cs : NestColouring q L'),
      Step D _ _ (conjugateCell m (⟨q, (c, cs), []⟩ : State (PUnit.unit :: L'))) := by
  suffices key : ∀ (d : ℕ) (q : ℕ) (c : Fin q) (cs : NestColouring q L'), c.val = d →
      Step D _ _ (conjugateCell m (⟨q, (c, cs), []⟩ : State (PUnit.unit :: L'))) from
    fun q c cs => key c.val q c cs rfl
  intro d
  induction d with
  | zero =>
    rintro (_ | q) c cs h
    · exact c.elim0
    · obtain rfl : c = 0 := Fin.ext h
      exact hm q cs
  | succ d ih =>
    intro q c cs h
    obtain ⟨T, hT, hi, hs, ht, hv⟩ := exists_lowerColour D c d h
    obtain ⟨F, cu, ps, ps', d₁, d₂⟩ := T
    subst hs ht
    let T : TailMove D q q := ⟨F, cu, [], [], d₁, d₂⟩
    have hz := Step.push (D := D) (T := T) (L := PUnit.unit :: L') (c, cs) hT
    have hz' := Step.pull (D := D) (T := T) (L := PUnit.unit :: L') (c, cs) hT
    exact step_of_inverse hS m (s := ⟨q, (c, cs), []⟩) hz hz' (push_pull_eq hi.hom_inv)
      (ih q _ _ hv)

variable (D) (hB : D.BiadjointLaw) (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
include hB hu

/-- The push of a join at a letter of a new colour is the drop cell and the map of forests. -/
theorem join_push_eq {q : ℕ} {L : List PUnit.{u + 1}} (c : NestColouring (q + 2) L) :
    (TailMove.join D q []).push c =
      Forest.openForest D.mul D.unit (q + 2) c ◁ (λ_ _).hom ≫ (α_ _ _ _).inv ≫
        (Forest.openForest D.mul D.unit (q + 2) c ◁
            Forest.mergeHead D.leftUnit D.mu (Forest.slots D.obj q) ≫
          (Forest.mapCell (Forest.ColourMap.join D.assoc D.braid q)
            (Forest.addJoin D.leftUnit q) c).hom) ▷ Forest.dropAll D.counit (q + 1) ≫
        _ ◁ (λ_ _).inv := by
  refine Eq.trans ?_ (pushTail_eq (Forest.dropAll D.counit (q + 1))
    (Forest.mergeHead D.leftUnit D.mu (Forest.slots D.obj q))
    (Forest.mapCell (Forest.ColourMap.join D.assoc D.braid q) (Forest.addJoin D.leftUnit q) c))
  rw [TailMove.push, TailMove.join_hom_mate D hB hu]
  rfl

/-- The pull of a join at a letter of a new colour is the map of forests and the drop cell. -/
theorem join_pull_eq {q : ℕ} {L : List PUnit.{u + 1}} (c : NestColouring (q + 2) L) :
    (TailMove.join D q []).pull c =
      _ ◁ (λ_ _).hom ≫
        ((Forest.mapCell (Forest.ColourMap.join D.assoc D.braid q)
            (Forest.addJoin D.leftUnit q) c).inv ≫
          Forest.openForest D.mul D.unit (q + 2) c ◁
            Forest.splitHead D.leftUnit D.muDagger (Forest.slots D.obj q)) ▷
              Forest.dropAll D.counit (q + 1) ≫
        (α_ _ _ _).hom ≫ Forest.openForest D.mul D.unit (q + 2) c ◁ (λ_ _).inv := by
  refine Eq.trans ?_ (pullTail_eq (Forest.dropAll D.counit (q + 1))
    (Forest.splitHead D.leftUnit D.muDagger (Forest.slots D.obj q))
    (Forest.mapCell (Forest.ColourMap.join D.assoc D.braid q) (Forest.addJoin D.leftUnit q) c))
  rw [TailMove.pull, TailMove.join_inv_mate D hB hu]
  rfl

variable {h : D.RigidityLaw}
  (hb : Forest.BraidUnit D.assoc D.leftUnit D.braid)
  (hn : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
  (ht : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
include hb hn ht

/-- At the newest colour `μ` at the head scans to the push of a join. -/
theorem step_muHead_newest {q : ℕ} {L : List PUnit.{u + 1}} (cs : NestColouring (q + 1) L) :
    Step D _ _ (conjugateCell (muHead D L) (⟨q + 1, (0, cs), []⟩ : State (PUnit.unit :: L))) := by
  let G' := Forest.openForest D.mul D.unit (q + 2) (L := PUnit.unit :: L) (0, cs.map Fin.succ)
  let P : (Σ ds : NestColouring (q + 1) (PUnit.unit :: L),
      G' ≫ Forest.capHead D.counit (Forest.slots D.obj (q + 1)) ⟶
        Forest.openForest D.mul D.unit (q + 1) ds) → Prop := fun z =>
    Step D (⟨q + 2, (0, cs.map Fin.succ), []⟩ : State (PUnit.unit :: L))
      ⟨q + 1, z.1, []⟩
      (G' ◁ (λ_ _).hom ≫ (α_ G' _ _).inv ≫ z.2 ▷ Forest.dropAll D.counit (q + 1) ≫
        _ ◁ (λ_ _).inv)
  have e : Step D _ _ ((TailMove.join D q []).push
      (L := PUnit.unit :: L) (0, cs.map Fin.succ)) := .push _ (.join q [])
  rw [join_push_eq D hB hu] at e
  have k := (congrArg P (Forest.capCupMu_openForest (e := D.counit) D.mu (ht q) hb (hn q) cs)).mpr e
  have hs := dyingCapScan (Forest.dropAll D.counit (q + 1)) (capLayerIso D L) (cupLayerIso D L)
    (Forest.capCell D.counit D.rightUnit cs) (Forest.unitCell D.leftUnit (0 : Fin (q + 1)) cs)
    (Forest.capMu D.mu _)
  exact (congrArg (Step D (⟨q + 2, (0, cs.map Fin.succ), []⟩ : State (PUnit.unit :: L))
    ⟨q + 1, (0, cs), []⟩) hs).mpr k

/-- At the newest colour `μ†` at the head scans to the pull of a join. -/
theorem step_muDaggerHead_newest {q : ℕ} {L : List PUnit.{u + 1}}
    (cs : NestColouring (q + 1) L) :
    Step D _ _ (conjugateCell (muDaggerHead D L)
      (⟨q + 1, (0, cs), []⟩ : State (PUnit.unit :: L))) := by
  let G' := Forest.openForest D.mul D.unit (q + 2) (L := PUnit.unit :: L) (0, cs.map Fin.succ)
  let P : (Σ ds : NestColouring (q + 1) (PUnit.unit :: L),
      Forest.openForest D.mul D.unit (q + 1) ds ⟶
        G' ≫ Forest.capHead D.counit (Forest.slots D.obj (q + 1))) → Prop := fun z =>
    Step D ⟨q + 1, z.1, []⟩
      (⟨q + 2, (0, cs.map Fin.succ), []⟩ : State (PUnit.unit :: L))
      (_ ◁ (λ_ _).hom ≫ z.2 ▷ Forest.dropAll D.counit (q + 1) ≫
        (α_ G' _ _).hom ≫ G' ◁ (λ_ _).inv)
  have e : Step D _ _ ((TailMove.join D q []).pull
      (L := PUnit.unit :: L) (0, cs.map Fin.succ)) := .pull _ (.join q [])
  rw [join_pull_eq D hB hu] at e
  have k := (congrArg P
    (Forest.capCupSplit_openForest (e := D.counit) D.muDagger (ht q) hb (hn q) cs)).mpr e
  have hm : muDaggerHead D L = Forest.capSplit D.muDagger _ ≫
      (twoLayers D _ _ (capLayerIso D L) (cupLayerIso D L)).inv := by
    simp [muDaggerHead, Forest.capSplit]
  rw [hm]
  have hs := bornCapScan (Forest.dropAll D.counit (q + 1)) (capLayerIso D L) (cupLayerIso D L)
    (Forest.capCell D.counit D.rightUnit cs) (Forest.unitCell D.leftUnit (0 : Fin (q + 1)) cs)
    (Forest.capSplit D.muDagger _)
  exact (congrArg (Step D (⟨q + 1, (0, cs), []⟩ : State (PUnit.unit :: L))
    ⟨q + 2, (0, cs.map Fin.succ), []⟩) hs).mpr k

omit hu ht hB in
/-- `μ` at the head is tracked. -/
theorem tracked_muHead (hD : D.IsRibbon) (hS : IsScanStable (Step.{w, v, u₁, u} D))
    (hQ : HasStructuralMoves (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) h)
    (L : List PUnit.{u + 1}) : Tracked (Step.{w, v, u₁, u} D) (muHead D L) := by
  refine tracked_of_pairless hS hQ (matches_muHead h) (fun l q c => ?_) L
  exact step_newestColour hS (muHead D l)
      (fun q cs => step_muHead_newest D (biadjointLaw_of_isRibbon hD)
    (unitsAgree_of_isRibbon D hD) hb hn
    (fun q => headTriangle_slots D h (triangleLaw_of_isRibbon hD) q) cs) q c.1 c.2

omit hu ht hB in
/-- `μ†` at the head is tracked. -/
theorem tracked_muDaggerHead (hD : D.IsRibbon) (hS : IsScanStable (Step.{w, v, u₁, u} D))
    (hQ : HasStructuralMoves (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) h)
    (L : List PUnit.{u + 1}) : Tracked (Step.{w, v, u₁, u} D) (muDaggerHead D L) := by
  refine tracked_of_pairless hS hQ (matches_muDaggerHead h) (fun l q c => ?_) L
  exact step_newestColour hS (muDaggerHead D l) (fun q cs => step_muDaggerHead_newest D
    (biadjointLaw_of_isRibbon hD) (unitsAgree_of_isRibbon D hD) hb hn
    (fun q => headTriangle_slots D h (triangleLaw_of_isRibbon hD) q) cs) q c.1 c.2

end BordismPresentation.Push
