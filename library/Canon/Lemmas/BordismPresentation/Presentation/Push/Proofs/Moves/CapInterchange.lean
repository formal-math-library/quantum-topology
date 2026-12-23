/-
Interchanges of caps with the layers behind their letters are tracked.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapShift
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadIdentities
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.CapPair
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.CapTwice
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairInterchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.ScanNatural

/-!
# Interchanges of caps are tracked

A cap at the head and a layer behind it scan in either order to cells which differ by a shift: the
scan of the layer after the new colour of the cap is carried from the scan before it.  Without an
effect and with a pair behind the effects agree, as the cap passes the pair by the square of the
pair; two caps change places by the transposition of their colours, which is a move.  So the
interchange is tracked.

## Main results

* `Push.hasInterchanges_cap`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorIso tensorId compTensorLeft
  tensorHom)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- A cell carried past a new colour, along a change of the 1-morphism. -/
theorem moved_whiskerRight {B : Type u₁} [Bicategory.{w, v} B] {W W' X X₁ Y Y₁ : B}
    {f f' : W ⟶ W'} (η : f ≅ f') {O : W' ⟶ X} {U : X ⟶ X₁} {O₁ : W' ⟶ X₁} (A : O ≫ U ≅ O₁)
    {P : W ⟶ Y} {H : Y ⟶ X} {G : Y ⟶ Y₁} {P₁ : W ⟶ Y₁} {E : Y₁ ⟶ X₁} (S : f' ≫ O ≅ P ≫ H)
    (σ : H ≫ U ≅ G ≫ E) (C : P ≫ G ≅ P₁) :
    whiskerRightIso η O₁ ≪≫ (whiskerLeftIso f' A.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso S U ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso P σ ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso C E) =
      whiskerLeftIso f A.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso η O ≪≫ S) U ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso P σ ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso C E := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (η.hom ▷ O₁ ≫ f' ◁ A.inv) ⊗≫ S.hom ▷ U ⊗≫ P ◁ σ.hom ⊗≫ C.hom ▷ E ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A cap and an effect which keeps the slots, in either order. -/
theorem keepCap_eq {B : Type u₁} [Bicategory.{w, v} B] {W X Y : B} {O : W ⟶ X} {C : X ⟶ Y}
    {I : X ⟶ X} (τ : I ≅ 𝟙 X) :
    whiskerLeftIso O (whiskerLeftIso C (ρ_ (𝟙 Y))) ≪≫
        (whiskerLeftIso O
            ((BicatSquare.changeSides τ.symm (Iso.refl (𝟙 Y)) (BicatSquare.idSides C)).symm ≪≫
              whiskerRightIso (τ ≪≫ (λ_ (𝟙 X)).symm) C ≪≫ α_ (𝟙 X) (𝟙 X) C) ≪≫
          (α_ O (𝟙 X) (𝟙 X ≫ C)).symm ≪≫ whiskerRightIso (ρ_ O) (𝟙 X ≫ C)) ≪≫
        whiskerLeftIso O (whiskerLeftIso (𝟙 X) (ρ_ C).symm) =
      whiskerLeftIso O (whiskerLeftIso (𝟙 X) (ρ_ C) ≪≫ (λ_ C ≪≫ (ρ_ C).symm) ≪≫
        whiskerLeftIso C (ρ_ (𝟙 Y)).symm).symm := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso, BicatSquare.changeSides, BicatSquare.idSides]
  calc
    _ = 𝟙 _ ⊗≫ O ◁ (τ.inv ≫ τ.hom) ▷ C ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- Two caps exchanged, on open forests. -/
theorem capTwiceShift_eq {B : Type u₁} [Bicategory.{w, v} B] {W X Y Z : B} {O O' : W ⟶ X}
    {C : X ⟶ Y} {C' : Y ⟶ Z} {T : X ⟶ X} (φ : C ≫ C' ≅ T ≫ C ≫ C') (M : O ≫ T ≅ O') :
    whiskerLeftIso O (whiskerLeftIso C (ρ_ C')) ≪≫
        (whiskerLeftIso O φ ≪≫ (α_ O T (C ≫ C')).symm ≪≫ whiskerRightIso M (C ≫ C')) ≪≫
        whiskerLeftIso O' (whiskerLeftIso C (ρ_ C').symm) =
      whiskerLeftIso O (whiskerLeftIso C (ρ_ C') ≪≫ φ ≪≫
          whiskerLeftIso T (whiskerLeftIso C (ρ_ C').symm)) ≪≫
        (α_ O T (C ≫ C' ≫ 𝟙 Z)).symm ≪≫ whiskerRightIso M (C ≫ C' ≫ 𝟙 Z) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ O ◁ φ.hom ⊗≫ (M.hom ▷ (C ≫ C') ≫ O' ◁ C ◁ (ρ_ C').inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Compatible scans of a pair and a cap in either order, with the square of the pairs. -/
theorem capPairCells_eq {B : Type u₁} [Bicategory.{w, v} B] {P₀ P₁ Q₀ Q₁ Sp Sp₁ Sq Sq₁ : B}
    {g₁ : P₀ ⟶ P₁} {g₁' : Q₀ ⟶ Q₁} {G : P₀ ⟶ Q₀} {F : P₁ ⟶ Q₁} {u₀ : P₀ ⟶ Sp} {u₁ : P₁ ⟶ Sp₁}
    {v₀ : Q₀ ⟶ Sq} {v₁ : Q₁ ⟶ Sq₁} {H : Sp₁ ⟶ Sq₁} {H' : Sp ⟶ Sq} {K : Sp ⟶ Sp₁}
    {K' : Sq ⟶ Sq₁} (X : BicatSquare g₁ g₁' G F) (M : g₁ ≫ u₁ ≅ u₀ ≫ K)
    (s₁ : F ≫ v₁ ≅ u₁ ≫ H) (M' : g₁' ≫ v₁ ≅ v₀ ≫ K') (s₂ : G ≫ v₀ ≅ u₀ ≫ H')
    (π : BicatSquare K K' H' H)
    (k : BicatSquare.IsCompatible (BicatSquare.paste X (s₁ : BicatSquare u₁ v₁ F H))
      (BicatSquare.paste (s₂ : BicatSquare u₀ v₀ G H') π) M M') :
    G ◁ M'.hom ≫ (α_ G v₀ K').inv ≫ s₂.hom ▷ K' ≫ (α_ u₀ H' K').hom =
      (α_ G g₁' v₁).inv ≫ X.hom ▷ v₁ ≫ (α_ g₁ F v₁).hom ≫ g₁ ◁ s₁.hom ≫ (α_ g₁ u₁ H).inv ≫
        M.hom ▷ H ≫ (α_ u₀ K H).hom ≫ (whiskerLeftIso u₀ π.symm).hom := by
  simp only [BicatSquare.IsCompatible] at k
  dsimp [whiskerLeftIso, whiskerRightIso] at k ⊢
  calc
    _ = 𝟙 _ ⊗≫ G ◁ M'.hom ⊗≫ s₂.hom ▷ K' ⊗≫ u₀ ◁ (π.hom ≫ π.inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (G ◁ M'.hom ≫ (α_ _ _ _).inv ≫ s₂.hom ▷ K' ≫ (α_ _ _ _).hom ≫ u₀ ◁ π.hom ≫
          (α_ _ _ _).inv) ⊗≫ u₀ ◁ π.inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [k]; bicategory

/-- A cell moved past a new colour commutes with the square of the new colour. -/
theorem isCompatible_movedCell {B : Type u₁} [Bicategory.{w, v} B] {W W' X X₁ Y Y₁ : B}
    {g : W ⟶ W'} {O : W ⟶ X} {O' : W' ⟶ Y} {U : X ⟶ X₁} {U' : Y ⟶ Y₁} {O₁ : W ⟶ X₁}
    {O₁' : W' ⟶ Y₁} {H : X ⟶ Y} {E : X₁ ⟶ Y₁} (S : BicatSquare O O' g H)
    (σ : BicatSquare U U' H E) (A : O ≫ U ≅ O₁) (A' : O' ≫ U' ≅ O₁') :
    BicatSquare.IsCompatible (BicatSquare.paste S σ)
      (whiskerLeftIso g A'.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso O σ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso A E)
      A A' := by
  simp [BicatSquare.IsCompatible]

/-- The cell of a pair past a cap with the units of the effects. -/
theorem pairShiftCell_eq {B : Type u₁} [Bicategory.{w, v} B] {W X Y : B} (O : W ⟶ X)
    {K' : X ⟶ X} {C : X ⟶ Y} {K : Y ⟶ Y} (π : C ≫ K ≅ K' ≫ C) :
    whiskerLeftIso O (whiskerLeftIso C (ρ_ K)) ≪≫ whiskerLeftIso O π ≪≫
        whiskerLeftIso O (whiskerLeftIso K' (ρ_ C).symm) =
      (whiskerLeftIso O (whiskerLeftIso K' (ρ_ C) ≪≫ π.symm ≪≫
        whiskerLeftIso C (ρ_ K).symm)).symm := by
  ext
  simp

/-- A comparison undone behind a cell. -/
theorem whiskerLeftIso_self_symm {B : Type u₁} [Bicategory.{w, v} B] {a b c : B} (g : a ⟶ b)
    {h h' : b ⟶ c} (r : h ≅ h') {k : a ⟶ c} (C : g ≫ h ≅ k) :
    whiskerLeftIso g (r ≪≫ r.symm) ≪≫ C = C := by
  ext
  simp

/-- A cell with the unit of its target added and removed. -/
theorem whiskerRightIso_rightUnitor {B : Type u₁} [Bicategory.{w, v} B] {a b c : B} (O : a ⟶ b)
    (g : b ⟶ c) {k : a ⟶ c} (z : O ≫ g ≅ k) :
    whiskerLeftIso O (ρ_ g).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso z (𝟙 c) ≪≫ ρ_ k = z := by
  ext
  simp

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The interchanges of caps are tracked. -/
theorem hasInterchanges_cap (hN : IsHeadNatural D)
    (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
    (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit) :
    HasInterchanges D
      (fun {_ _ _ _} m => IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) m)
      (capReading D) := by
  intro L L' l
  refine tracked_of_openShifts _ fun q c => ?_
  let f := l.eval (letterValue D) fun g => layerValue D g
  let F := Forest.ColourMap.add D.mul D.unit q
  let O := Forest.openForest D.mul D.unit q c
  let m : pathValue D (.cons (.of (.cap L)) (.cons l (.nil _))) ≅
      pathValue D (.cons (.cons letter l) (.cons (.of (.cap L')) (.nil _))) :=
    (whiskerLeftIso _ (λ_ _).symm ≪≫ (α_ _ _ _).symm) ≪≫
      (whiskerRightIso (ρ_ _ ≪≫ capLayerIso D L) _ ≪≫ whiskerLeftIso _ (ρ_ _ ≪≫ (ρ_ f).symm) ≪≫
        (Forest.capHeadNat D.counit (f ≫ 𝟙 _)).symm ≪≫
        whiskerRightIso (ρ_ _ ≪≫ tensorIso (Iso.refl _) (ρ_ f).symm).symm _ ≪≫
          whiskerLeftIso _ ((capLayerIso D L').symm ≪≫ (ρ_ _).symm)) ≪≫
      (whiskerLeftIso _ (λ_ _).symm ≪≫ (α_ _ _ _).symm).symm
  let cellAt : ∀ t : (Σ s : NestScanned (q + 1) L,
      f ≫ Forest.openForest D.mul D.unit (q + 1) (c.map Fin.succ) ≅
        Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D),
      pathValue D (.cons (.cons letter l) (.cons (.of (.cap L')) (.nil _))) ≫ O ≅
        Forest.openForest D.mul D.unit t.1.count (L := letter :: L)
            (t.1.effect.shift 0, t.1.colouring) ≫
          ((Effects.nil.snoc Effect.colour).snoc t.1.effect).hom D := fun t =>
    BicatSquare.comp (Forest.liftCellMap (0 : Fin (q + 1)) (t.1.effect.carries D 0) t.2 :
        BicatSquare _ _ _ _)
      (BicatSquare.comp (whiskerRightIso (capLayerIso D L') O ≪≫
          Forest.capCell D.counit D.rightUnit c : BicatSquare _ _ _ _)
        (BicatSquare.idSides O))
  have hmoved := scanActCell_map_of_injective F (Iso.refl _) hb (ha q) (Fin.succ_injective _) l c
  let zAt := fun (s : NestScanned q L)
      (S : f ≫ O ≅ Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D)
      (t : Σ t : NestScanned (q + 1) L,
          f ≫ Forest.openForest D.mul D.unit (q + 1) (c.map Fin.succ) ≅
            Forest.openForest D.mul D.unit t.count t.colouring ≫ t.effect.hom D) =>
    (BicatSquare.comp (whiskerRightIso (capLayerIso D L) _ ≪≫
          Forest.capCell D.counit D.rightUnit s.colouring : BicatSquare _ _ _ _)
        (BicatSquare.comp (S : BicatSquare _ _ _ _) (BicatSquare.idSides O))).symm ≪≫
      whiskerRightIso m O ≪≫ cellAt t
  let Goal : ∀ (s : NestScanned q L)
      (_ : f ≫ O ≅ Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D)
      (_ : Σ t : NestScanned (q + 1) L,
          f ≫ Forest.openForest D.mul D.unit (q + 1) (c.map Fin.succ) ≅
            Forest.openForest D.mul D.unit t.count t.colouring ≫ t.effect.hom D), Prop :=
    fun s S t =>
      IsOpenShift D (L := letter :: L) (s := ⟨s.count + 1, (Effects.nil.snoc s.effect).snoc .colour,
            ((0, s.colouring.map Fin.succ) : NestColouring (s.count + 1) (letter :: L))⟩)
          (s' := ⟨t.1.count, (Effects.nil.snoc Effect.colour).snoc t.1.effect,
            ((t.1.effect.shift 0, t.1.colouring) : NestColouring _ (letter :: L))⟩)
          (zAt s S t).hom ∧
        IsOpenShift D (L := letter :: L)
          (s' := ⟨s.count + 1, (Effects.nil.snoc s.effect).snoc .colour,
            ((0, s.colouring.map Fin.succ) : NestColouring (s.count + 1) (letter :: L))⟩)
          (s := ⟨t.1.count, (Effects.nil.snoc Effect.colour).snoc t.1.effect,
            ((t.1.effect.shift 0, t.1.colouring) : NestColouring _ (letter :: L))⟩) (zAt s S t).inv
  suffices key : ∀ (s : NestScanned q L)
      (S : f ≫ O ≅ Forest.openForest D.mul D.unit s.count s.colouring ≫ s.effect.hom D),
      Goal s S ⟨movedOf F (Iso.refl _) s,
        whiskerLeftIso _ (Forest.mapCell F (Iso.refl _) c).symm ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso S _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (s.effect.moved D F (Iso.refl _)).square ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (Forest.mapCell (s.effect.moved D F (Iso.refl _)).map
            (s.effect.moved D F (Iso.refl _)).cups s.colouring) _⟩ by
    have k : Goal _ _ _ := (congrArg (Goal (scanAct l c) (scanActCell D l c)) hmoved).mpr
      (key (scanAct l c) (scanActCell D l c))
    have e : ∀ m' : pathValue D (.cons (.of (.cap L)) (.cons l (.nil _))) ≅
        pathValue D (.cons (.cons letter l) (.cons (.of (.cap L')) (.nil _))), m' = m →
        IsOpenShift D (openConjugate m'.hom c) ∧ IsOpenShift D (openConjugate m'.inv c) := by
      rintro _ rfl
      suffices h : ∀ X : (pathScan (.cons (.of (.cap L)) (.cons l (.nil _))) c).value D ≅
          (pathScan (.cons (.cons letter l) (.cons (.of (.cap L')) (.nil _))) c).value D,
          openConjugate m.hom c = X.hom → IsOpenShift D X.inv →
          IsOpenShift D (openConjugate m.inv c) from ⟨k.1, h _ rfl k.2⟩
      exact fun X h h' => openConjugate_inv m h ▸ h'
    refine e _ ?_
    rw [exchange_cap_head, evalLift_single_eq]
    simp only [Layers.evalAppend]
    refine congrArg (fun z => _ ≪≫ z ≪≫ _) (congrArg (fun z => _ ≪≫ z) ?_)
    exact (whiskerLeftIso_self_symm _ _ _).symm
  rintro ⟨p, e, col⟩ S
  have hlift : ∀ {p' : ℕ} {x₀ : Fin p'} {E : Forest.slots D.obj p' ⟶ Forest.slots D.obj (q + 1)}
      {ds : NestColouring p' L}
      (P : Forest.Carries (Forest.act D.mul p' x₀) (Forest.act D.mul (q + 1) 0) E)
      {G : Forest.slots D.obj p ⟶ Forest.slots D.obj p'}
      (σ : e.hom D ≫ Forest.cupHead D.unit (Forest.slots D.obj q) ≅ G ≫ E)
      (C : Forest.openForest D.mul D.unit p col ≫ G ≅ Forest.openForest D.mul D.unit p' ds),
      whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) (ρ_ f)) _ ≪≫
          Forest.liftCellMap (0 : Fin (q + 1)) P
            (whiskerLeftIso f (Forest.mapCell F (Iso.refl _) c).symm ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso S _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ σ ≪≫ (α_ _ _ _).symm ≪≫
                whiskerRightIso C E) =
        Forest.liftCellMap (0 : Fin (q + 1)) P
            (whiskerLeftIso (f ≫ 𝟙 _) (Forest.mapCell F (Iso.refl _) c).symm ≪≫
              (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso (ρ_ f) O ≪≫ S) _ ≪≫
              α_ _ _ _ ≪≫ whiskerLeftIso _ σ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C E) :=
    fun P _ σ C => (liftCellMap_whiskerRight D (ρ_ f) P _).symm.trans
      (congrArg (Forest.liftCellMap (0 : Fin (q + 1)) P)
        (moved_whiskerRight (ρ_ f) (Forest.mapCell F (Iso.refl _) c) S σ C))
  cases e with
  | keep =>
    have hC : whiskerLeftIso (Forest.openForest D.mul D.unit q col) (ρ_ F.hom).symm ≪≫
        (α_ _ (Forest.cupHead D.unit (Forest.slots D.obj q))
          (𝟙 (Forest.slots D.obj (q + 1)))).symm ≪≫
          whiskerRightIso (Forest.mapCell F (Iso.refl _) col) (𝟙 _) ≪≫ ρ_ _ =
        Forest.mapCell F (Iso.refl _) col :=
      whiskerRightIso_rightUnitor _ _ _
    have k := Forest.capShift_eq D.counit D.rightUnit (f := f ≫ 𝟙 _)
      (H := 𝟙 (Forest.slots D.obj q)) (E := 𝟙 (Forest.slots D.obj (q + 1)))
      (T := 𝟙 (Forest.slots D.obj (q + 1))) (κ := ρ_ F.hom)
      (σ := λ_ F.hom ≪≫ (ρ_ F.hom).symm)
      (θ := tensorId D.obj (Forest.slots D.obj q) ≪≫ (λ_ _).symm)
      (x₀ := (0 : Fin (q + 1))) (eT := Forest.Carries.id _) (P := Forest.Carries.id _)
      ?_ ?_ (cs := c) (whiskerRightIso (ρ_ f) O ≪≫ S)
      (Forest.mapCell F (Iso.refl _) col) (Forest.mapCell F (Iso.refl _) c) (ρ_ _)
    · dsimp only at k
      erw [hC, mapStep_id, Forest.capHeadNat_id] at k
      suffices fin : ∀ z, z = (whiskerLeftIso _ (whiskerLeftIso (𝟙 _)
            (ρ_ (Forest.capHead D.counit (Forest.slots D.obj q))) ≪≫
          (λ_ _ ≪≫ (ρ_ _).symm) ≪≫ whiskerLeftIso _ (ρ_ (𝟙 _)).symm).symm) →
          IsOpenShift D (L := letter :: L)
              (s := ⟨q + 1, (Effects.nil.snoc .keep).snoc .colour,
                ((0, col.map Fin.succ) : NestColouring (q + 1) (letter :: L))⟩)
              (s' := ⟨q + 1, (Effects.nil.snoc Effect.colour).snoc .keep,
                ((0, col.map Fin.succ) : NestColouring (q + 1) (letter :: L))⟩) z.hom ∧
            IsOpenShift D (L := letter :: L)
              (s' := ⟨q + 1, (Effects.nil.snoc .keep).snoc .colour,
                ((0, col.map Fin.succ) : NestColouring (q + 1) (letter :: L))⟩)
              (s := ⟨q + 1, (Effects.nil.snoc Effect.colour).snoc .keep,
                ((0, col.map Fin.succ) : NestColouring (q + 1) (letter :: L))⟩) z.inv by
        refine fin _ ?_
        refine Iso.ext ((interchangeScan_eq (capLayerIso D L) (capLayerIso D L') (ρ_ f).symm
          (tensorIso (Iso.refl _) (ρ_ f).symm) (Forest.capHeadNat D.counit (f ≫ 𝟙 _))
          (Forest.capCell D.counit D.rightUnit col) S (Forest.capCell D.counit D.rightUnit c)
          (Forest.liftCellMap (0 : Fin (q + 1)) (Forest.Carries.id _) _) _ ?_ m rfl).trans
            (congrArg Iso.hom (keepCap_eq (tensorId D.obj (Forest.slots D.obj q)))))
        refine (congrArg (fun w => _ ≫ _ ≫ w ▷ _ ≫ _) (congrArg Iso.hom
          (hlift (Forest.Carries.id _) (λ_ F.hom ≪≫ (ρ_ F.hom).symm)
            (Forest.mapCell F (Iso.refl _) col)))).trans ?_
        exact k
      rintro _ rfl
      have hA := (effectsAgree_keep (D := D) (Effect.colour (q := q))).symm
      constructor
      · refine .step ?_
        have h := IsOpenStep.mk (D := D) (L := letter :: L) (col := (0, col.map Fin.succ)) hA
          (.refl _)
        rw [Iso.refl_hom, id_whiskerRight, Category.id_comp] at h
        exact h
      · refine .step ?_
        have h := IsOpenStep.mk (D := D) (L := letter :: L) (col := (0, col.map Fin.succ)) hA.symm
          (.refl _)
        rw [Iso.refl_hom, id_whiskerRight, Category.id_comp] at h
        exact h
    · rw [Forest.cupHeadNat_id]
      ext
      dsimp [F, Forest.ColourMap.add, whiskerLeftIso, whiskerRightIso]
      simp
    · exact (Forest.respects_tensorId_newest _ _).trans (Forest.respects_leftUnitor _).symm
  | colour =>
    suffices key : ∀ B : (Σ ds : NestColouring (q + 2) L,
          Forest.openForest D.mul D.unit (q + 1) col ≫ F.behind.hom ≅
            Forest.openForest D.mul D.unit (q + 2) ds),
        B = ⟨((col.map Fin.succ).map (Forest.transposeFun q) : NestColouring (q + 2) L),
          whiskerLeftIso _ (Forest.cupSwap D.unit (Forest.slots D.obj q)).symm ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso
              (Forest.mapCell (Forest.ColourMap.add D.mul D.unit (q + 1)) (Iso.refl _) col) _ ≪≫
              Forest.mapCell (Forest.ColourMap.transpose D.mul q) (Forest.addTranspose D.unit q)
                (col.map Fin.succ)⟩ →
        Goal ⟨q + 1, .colour, col⟩ S ⟨⟨q + 2, .colour, B.1⟩,
          whiskerLeftIso _ (Forest.mapCell F (Iso.refl _) c).symm ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso S _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso _ ((Effect.colour (q := q)).moved D F (Iso.refl _)).square ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso B.2 _⟩ from
      key ⟨_, Forest.mapCell ((Effect.colour (q := q)).moved D F (Iso.refl _)).map
        ((Effect.colour (q := q)).moved D F (Iso.refl _)).cups col⟩
        (Forest.mapped_add_transpose D.unit col)
    rintro _ rfl
    have k := Forest.capShift_eq D.counit D.rightUnit (f := f ≫ 𝟙 _) (p := q + 1) (p' := q + 2)
      (H := Forest.capHead D.counit (Forest.slots D.obj q)) (x₀ := (Fin.succ 0 : Fin (q + 2)))
      (T := Canon.SymmetricMonoidalBicategoryData.swapHead D.obj D.obj (Forest.slots D.obj q))
      (E := Forest.capHead D.counit (Forest.slots D.obj (q + 1)))
      (eT := Forest.pantsSwap D.mul (Forest.slots D.obj q))
      (P := Forest.capCarries D.counit (Forest.act D.mul (q + 1) 0))
      (Forest.cupHeadNat_capSlide D.unit D.counit (Forest.slots D.obj q))
      (Forest.respects_capSlide_newest D.counit D.mul) (cs := c)
      (whiskerRightIso (ρ_ f) O ≪≫ S)
      (Forest.mapCell (Forest.ColourMap.add D.mul D.unit (q + 1)) (Iso.refl _) col)
      (Forest.mapCell F (Iso.refl _) c)
      (Forest.mapCell (Forest.ColourMap.transpose D.mul q) (Forest.addTranspose D.unit q)
        (col.map Fin.succ))
    have hs := effectsShift_capTwice (D := D) q
    suffices fin : ∀ z, z = shiftCell D _ _
        (E := (Effects.nil.snoc (Effect.colour (q := q))).snoc Effect.colour)
        (E' := (Effects.nil.snoc (Effect.colour (q := q))).snoc Effect.colour)
        (whiskerLeftIso _ (ρ_ _) ≪≫ capSwapIso D q ≪≫
          whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _).symm))
        (L := letter :: L) (0, col.map Fin.succ) →
        IsOpenShift D z.hom ∧ IsOpenShift D z.inv by
      refine fin _ ?_
      refine Iso.ext ((interchangeScan_eq (capLayerIso D L) (capLayerIso D L') (ρ_ f).symm
        (tensorIso (Iso.refl _) (ρ_ f).symm) (Forest.capHeadNat D.counit (f ≫ 𝟙 _))
        (Forest.capCell D.counit D.rightUnit col) S (Forest.capCell D.counit D.rightUnit c)
        (Forest.liftCellMap (0 : Fin (q + 1)) ((Effect.colour (q := q + 1)).carries D 0) _)
        _ ?_ m rfl).trans (congrArg Iso.hom (capTwiceShift_eq (capSwapIso D q)
          (Forest.mapCell (Forest.ColourMap.transpose D.mul q) (Forest.addTranspose D.unit q)
            (L := letter :: L) (0, col.map Fin.succ)))))
      refine (congrArg (fun w => _ ≫ _ ≫ w ▷ _ ≫ _) (congrArg Iso.hom
        (hlift ((Effect.colour (q := q + 1)).carries D 0)
          ((Effect.colour (q := q)).moved D F (Iso.refl _)).square _))).trans ?_
      exact k
    rintro _ rfl
    exact ⟨.push (L := letter :: L) (0, col.map Fin.succ) hs,
      .pull (L := letter :: L) (0, col.map Fin.succ) hs⟩
  | pair a b =>
    have k := capPairCells_eq (Forest.capHeadNat D.counit (f ≫ 𝟙 _))
      (Forest.capCell D.counit D.rightUnit col) (whiskerRightIso (ρ_ f) O ≪≫ S)
      (Forest.capCell D.counit D.rightUnit c) _ _
      (Forest.isCompatible_capCellOf_pair (D.unit ≫ D.comul) D.counit D.rightUnit D.assoc D.braid
        (c := a) (d := b) (s := whiskerRightIso (ρ_ f) O ≪≫ S)
        (isCompatible_movedCell _ _ (Forest.mapCell F (Iso.refl _) col)
          (Forest.mapCell F (Iso.refl _) c)))
    suffices fin : ∀ z, z = (whiskerLeftIso
          (Forest.openForest D.mul D.unit (q + 1) (L := letter :: L) (0, col.map Fin.succ))
          (pairShiftIso Effect.colour a b)).symm →
        IsOpenShift D (L := letter :: L)
            (s := ⟨q + 1, (Effects.nil.snoc (Effect.pair a b)).snoc .colour,
              ((0, col.map Fin.succ) : NestColouring (q + 1) (letter :: L))⟩)
            (s' := ⟨q + 1, (Effects.nil.snoc Effect.colour).snoc (.pair a.succ b.succ),
              ((0, col.map Fin.succ) : NestColouring (q + 1) (letter :: L))⟩) z.hom ∧
          IsOpenShift D (L := letter :: L)
            (s' := ⟨q + 1, (Effects.nil.snoc (Effect.pair a b)).snoc .colour,
              ((0, col.map Fin.succ) : NestColouring (q + 1) (letter :: L))⟩)
            (s := ⟨q + 1, (Effects.nil.snoc Effect.colour).snoc (.pair a.succ b.succ),
              ((0, col.map Fin.succ) : NestColouring (q + 1) (letter :: L))⟩) z.inv by
      refine fin _ ?_
      let π : Forest.capHead D.counit (Forest.slots D.obj q) ≫
            Forest.pairAct D.mul (D.unit ≫ D.comul) a b ≅
          Forest.pairAct D.mul (D.unit ≫ D.comul) a.succ b.succ ≫
            Forest.capHead D.counit (Forest.slots D.obj q) :=
        Forest.pairSquare (m := D.mul) (D.unit ≫ D.comul) (c := a.succ) (d := b.succ)
          (c' := a) (d' := b)
          (Forest.capCarries D.counit (Forest.act D.mul q a))
          (Forest.capCarries D.counit (Forest.act D.mul q b))
      let O₂ := Forest.openForest D.mul D.unit (q + 1) (L := letter :: L) (0, col.map Fin.succ)
      have h0 := fun hc => interchangeScan_eq (capLayerIso D L) (capLayerIso D L') (ρ_ f).symm
        (tensorIso (Iso.refl _) (ρ_ f).symm) (Forest.capHeadNat D.counit (f ≫ 𝟙 _))
        (Forest.capCell D.counit D.rightUnit col) S (Forest.capCell D.counit D.rightUnit c)
        (Forest.liftCellMap (0 : Fin (q + 1))
          ((Effect.pair (F.toFun a) (F.toFun b)).carries D 0)
          (whiskerLeftIso f (Forest.mapCell F (Iso.refl _) c).symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso S _ ≪≫ α_ _ _ _ ≪≫
              whiskerLeftIso _ (ColourMap.pairNat F a b).symm ≪≫ (α_ _ _ _).symm ≪≫
                whiskerRightIso (Forest.mapCell F (Iso.refl _) col) _))
        (whiskerLeftIso O₂ π) hc m rfl
      refine Iso.ext ((h0 ?_).trans (congrArg Iso.hom (pairShiftCell_eq O₂ π)))
      have hn : ColourMap.pairNat F a b = Forest.pairSquare (D.unit ≫ D.comul)
          (F.carries a) (F.carries b) := pairPass_eq
      refine (congrArg (fun w => _ ≫ _ ≫ w ▷ _ ≫ _) (congrArg Iso.hom
        ((hlift ((Effect.pair (F.toFun a) (F.toFun b)).carries D 0)
          (ColourMap.pairNat F a b).symm (Forest.mapCell F (Iso.refl _) col)).trans
            (liftCellMap_eq_stepSquare _ _)))).trans ?_
      rw [hn]
      exact k
    rintro _ rfl
    exact ⟨(isOpenShift_pairShift hN Effect.colour a b (L := letter :: L)
      (0, col.map Fin.succ)).2, (isOpenShift_pairShift hN Effect.colour a b (L := letter :: L)
      (0, col.map Fin.succ)).1⟩

end BordismPresentation.Push
