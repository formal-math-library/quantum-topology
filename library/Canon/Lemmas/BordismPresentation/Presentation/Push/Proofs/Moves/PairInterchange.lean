/-
Interchanges of pairs with the layers behind their letters are tracked.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadIdentities
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Interchanges
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairNaturality

/-!
# Interchanges of pairs are tracked

A pair at the head and a layer behind its letters scan in either order to the same colouring, and
the pair of colours passes the effect of the layer by its square, which respects what is carried.
When the effect is a pair itself the two pairs change places, which is a move; otherwise the
effects agree.  So the interchange is tracked.

## Main results

* `Push.hasInterchanges_pair`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalComputad (Word LayerReading)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorIso tensorId compTensorLeft
  tensorHom)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Forest

variable {M : Type u₁} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M] {a : M}
  {m : Canon.SymmetricMonoidalBicategoryData.tensorObj a a ⟶ a}
  {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a} {q : ℕ}

/-- A letter in front of an identity of slots. -/
theorem mapStep_id {W X : M} (O : W ⟶ X)
    (p : Canon.SymmetricMonoidalBicategoryData.tensorObj a X ⟶ X) :
    Forest.mapStep (Forest.Carries.id p) (ρ_ O) = ρ_ (tensorHom (𝟙 a) O ≫ p) := by
  have h := Canon.SymmetricMonoidalBicategoryData.compTensorLeft_comp_id a O
  ext
  simp only [Forest.mapStep, Forest.Carries.id, BicatSquare.changeSides, BicatSquare.idSides]
  generalize compTensorLeft a O (𝟙 X) = C, tensorId a X = J at h ⊢
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_inv, Iso.refl_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, comp_whiskerRight] at h ⊢
  rw [← comp_whiskerRight]
  calc
    _ = 𝟙 _ ⊗≫ (tensorHom (𝟙 a) O ◁ J.inv ≫ C.hom ≫ Canon.SymmetricMonoidalBicategoryData.tensorHom₂
          (𝟙 (𝟙 a)) (ρ_ O).hom) ▷ p ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [h]; bicategory

/-- The identity of the colours carries every open forest to itself by the right unitor. -/
theorem mapped_id : ∀ {L : List PUnit.{u + 1}} (cs : NestColouring q L),
    Forest.mapped (m := m) (i := i) (Forest.ColourMap.id q) (ρ_ _) cs = ⟨cs, ρ_ _⟩
  | [], _ => rfl
  | x :: L, (c, cs) => by
    let step : (Σ ds : NestColouring q L,
          Forest.openForest m i q cs ≫ 𝟙 _ ≅ Forest.openForest m i q ds) →
        Σ ds : NestColouring q (x :: L),
          Forest.openForest m i q (L := x :: L) (c, cs) ≫ 𝟙 _ ≅ Forest.openForest m i q ds :=
      fun z => ⟨(c, z.1), Forest.mapStep (Forest.Carries.id _) z.2⟩
    exact (congrArg step (mapped_id cs)).trans (Sigma.ext rfl (heq_of_eq (mapStep_id _ _)))

/-- Two kept colours give the square of the pair with identity sides. -/
theorem pairSquare_id (k : Canon.SymmetricMonoidalBicategoryData.unit ⟶
      Canon.SymmetricMonoidalBicategoryData.tensorObj a a) (c d : Fin q) :
    Forest.pairSquare (m := m) k (c := c) (d := d) (Forest.Carries.id _) (Forest.Carries.id _) =
      BicatSquare.idSides (Forest.pairAct m k c d) := by
  simp only [Forest.pairSquare, Forest.Carries.id]
  rw [Canon.SymmetricMonoidalBicategoryData.coevHeadNat_id]
  conv_lhs => arg 2; arg 1; rw [← BicatSquare.changeSides_refl (BicatSquare.id (𝟙 a)),
    BicatSquare.tensor_changeSides, Forest.tensor_id_idSides, BicatSquare.changeSides_changeSides]
  simp only [Canon.SymmetricMonoidalBicategoryData.tensorIso_refl, Iso.trans_refl]
  erw [BicatSquare.paste_changeSides, BicatSquare.paste_idSides, BicatSquare.paste_changeSides,
    BicatSquare.paste_idSides, BicatSquare.changeSides_refl]

end Forest

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- A shift along the identity of the colours is an agreement. -/
theorem shiftCell_id_eq {B : Type u₁} [Bicategory.{w, v} B] {W X Z : B} (O : W ⟶ X)
    {E E' : X ⟶ Z} (φ : E ≅ E') :
    whiskerLeftIso O (φ ≪≫ (λ_ E').symm) ≪≫ (α_ O (𝟙 X) E').symm ≪≫ whiskerRightIso (ρ_ O) E' =
      whiskerLeftIso O φ := by
  ext
  simp

/-- Compatible cells of two pairs, with the square of the pairs. -/
theorem pairCells_eq {B : Type u₁} [Bicategory.{w, v} B] {P₀ P₁ Q₀ Q₁ Sp Sq : B}
    {g₁ : P₀ ⟶ P₁} {g₁' : Q₀ ⟶ Q₁} {G : P₀ ⟶ Q₀} {F : P₁ ⟶ Q₁} {u₀ : P₀ ⟶ Sp} {u₁ : P₁ ⟶ Sp}
    {v₀ : Q₀ ⟶ Sq} {v₁ : Q₁ ⟶ Sq} {H : Sp ⟶ Sq} {K : Sp ⟶ Sp} {K' : Sq ⟶ Sq}
    (X : BicatSquare g₁ g₁' G F) (M : g₁ ≫ u₁ ≅ u₀ ≫ K) (s₁ : F ≫ v₁ ≅ u₁ ≫ H)
    (M' : g₁' ≫ v₁ ≅ v₀ ≫ K') (s₂ : G ≫ v₀ ≅ u₀ ≫ H) (π : BicatSquare K K' H H)
    (k : BicatSquare.IsCompatible (BicatSquare.paste X (s₁ : BicatSquare u₁ v₁ F H))
      (BicatSquare.paste (s₂ : BicatSquare u₀ v₀ G H) π) M M') :
    G ◁ M'.hom ≫ (α_ G v₀ K').inv ≫ s₂.hom ▷ K' ≫ (α_ u₀ H K').hom =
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

/-- The tails after a pair and no further effect, in either order. -/
theorem keepPairDrop_eq {B : Type u₁} [Bicategory.{w, v} B] {X Z Q : B} (K : X ⟶ X)
    (R : X ⟶ Z) (d : Z ⟶ Q) :
    (whiskerRightIso (whiskerLeftIso K (ρ_ (𝟙 X)) ≪≫ (BicatSquare.idSides K).symm ≪≫
          whiskerLeftIso (𝟙 X) (ρ_ K).symm).symm (R ≫ d) ≪≫
        α_ K (𝟙 X ≫ 𝟙 X) (R ≫ d) ≪≫
          whiskerLeftIso K (α_ (𝟙 X) (𝟙 X) (R ≫ d) ≪≫ whiskerLeftIso (𝟙 X) (λ_ (R ≫ d)) ≪≫
            λ_ (R ≫ d)) ≪≫ (α_ K R d).symm).hom =
      (α_ (𝟙 X) (K ≫ 𝟙 X) (R ≫ d) ≪≫
        whiskerLeftIso (𝟙 X) (α_ K (𝟙 X) (R ≫ d) ≪≫ whiskerLeftIso K (λ_ (R ≫ d)) ≪≫
          (α_ K R d).symm) ≪≫ λ_ ((K ≫ R) ≫ d)).hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The tails after a pair and an added colour, in either order. -/
theorem capPairDrop_eq {B : Type u₁} [Bicategory.{w, v} B] {X Y Q : B} {H : Y ⟶ X}
    {K : Y ⟶ Y} {K' : X ⟶ X} (π : H ≫ K' ≅ K ≫ H) {R : X ⟶ X} {R' : Y ⟶ Y}
    (P : H ≫ R ≅ R' ≫ H) (d : X ⟶ Q) :
    (whiskerRightIso (whiskerLeftIso K (ρ_ H) ≪≫ π.symm ≪≫
          whiskerLeftIso H (ρ_ K').symm).symm (R ≫ d) ≪≫
        α_ K (H ≫ 𝟙 X) (R ≫ d) ≪≫
          whiskerLeftIso K (α_ H (𝟙 X) (R ≫ d) ≪≫ whiskerLeftIso H (λ_ (R ≫ d)) ≪≫
            ((α_ H R d).symm ≪≫ whiskerRightIso P d ≪≫ α_ R' H d)) ≪≫
          (α_ K R' (H ≫ d)).symm).hom =
      (α_ H (K' ≫ 𝟙 X) (R ≫ d) ≪≫
        whiskerLeftIso H (α_ K' (𝟙 X) (R ≫ d) ≪≫ whiskerLeftIso K' (λ_ (R ≫ d)) ≪≫
          (α_ K' R d).symm) ≪≫
        (α_ H (K' ≫ R) d).symm ≪≫
          whiskerRightIso ((α_ H K' R).symm ≪≫ whiskerRightIso π R ≪≫ α_ K H R ≪≫
            whiskerLeftIso K P ≪≫ (α_ K R' H).symm) d ≪≫ α_ (K ≫ R') H d).hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The tails of two pairs in either order. -/
theorem reorderShift_eq {B : Type u₁} [Bicategory.{w, v} B] {X Z Q : B} {A K : X ⟶ X}
    (π : A ≫ K ≅ K ≫ A) (R : X ⟶ Z) (d : Z ⟶ Q) :
    (α_ A (K ≫ 𝟙 X) (R ≫ d) ≪≫
          whiskerLeftIso A (α_ K (𝟙 X) (R ≫ d) ≪≫ whiskerLeftIso K (λ_ (R ≫ d)) ≪≫
            (α_ K R d).symm) ≪≫ (α_ A (K ≫ R) d).symm).symm ≪≫
        whiskerRightIso ((whiskerLeftIso K (ρ_ A) ≪≫ π.symm ≪≫
          whiskerLeftIso A (ρ_ K).symm).symm ≪≫ (λ_ (K ≫ A ≫ 𝟙 X)).symm) (R ≫ d) ≪≫
        α_ (𝟙 X) (K ≫ A ≫ 𝟙 X) (R ≫ d) ≪≫
          whiskerLeftIso (𝟙 X) (α_ K (A ≫ 𝟙 X) (R ≫ d) ≪≫
            whiskerLeftIso K (α_ A (𝟙 X) (R ≫ d) ≪≫ whiskerLeftIso A (λ_ (R ≫ d)) ≪≫
              (α_ A R d).symm) ≪≫ (α_ K (A ≫ R) d).symm) =
      whiskerRightIso ((α_ A K R).symm ≪≫ whiskerRightIso π R ≪≫ α_ K A R) d ≪≫
        (λ_ ((K ≫ A ≫ R) ≫ d)).symm := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The units between an effect and a pair passed by it. -/
abbrev pairShiftIso {q p : ℕ} (e : Effect q p) (x y : Fin q) :
    ((Effects.nil.snoc e).snoc (.pair (e.shift x) (e.shift y))).hom D ≅
      ((Effects.nil.snoc (Effect.pair x y)).snoc e).hom D :=
  whiskerLeftIso _ (ρ_ (e.hom D)) ≪≫
    (Forest.pairSquare (D.unit ≫ D.comul) (e.carries D x) (e.carries D y)).symm ≪≫
      whiskerLeftIso _ (ρ_ _).symm

/-- The units between an effect and a pair passed by it respect what is carried. -/
theorem respects_pairShiftIso (hN : IsHeadNatural D) {q p : ℕ} (e : Effect q p) (x y c : Fin q) :
    Forest.Respects (pairShiftIso e x y)
      (((Effects.nil.snoc e).snoc (.pair (e.shift x) (e.shift y))).carries D c)
      (((Effects.nil.snoc (Effect.pair x y)).snoc e).carries D c) :=
  (Forest.Respects.whiskerLeft _ (Forest.respects_rightUnitor (e.carries D c))).trans
    ((Forest.respects_pairSquare (D.unit ≫ D.comul) D.assoc D.braid (e.carries D x)
        (e.carries D y) (e.carries D c) (hN.pass e c x) (hN.pass e c y)).symm.trans
      (Forest.Respects.whiskerLeft _ (Forest.respects_rightUnitor _).symm))

/-- A pair passed by a layer without effect is an agreement of effects. -/
theorem effectsAgree_pairShift_keep (hN : IsHeadNatural D) {q : ℕ} (x y : Fin q) :
    EffectsAgree D ((Effects.nil.snoc (Effect.keep : Effect q q)).snoc (.pair x y))
      ((Effects.nil.snoc (Effect.pair x y)).snoc .keep) (pairShiftIso Effect.keep x y) := by
  refine ⟨fun c => Sigma.ext rfl (heq_of_eq (BicatSquare.IsNatural.changeSides_eq
    (respects_pairShiftIso hN Effect.keep x y c))), fun ps => ?_⟩
  refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
  simp only [Effect.carries, pairShiftIso, Effect.shift]
  erw [pairSquare_id]
  exact keepPairDrop_eq _ (pairsRun D ps) (Forest.dropAll D.counit q)

/-- A pair passed by an effect gives open shifts. -/
theorem isOpenShift_pairShift (hN : IsHeadNatural D) {q p : ℕ} (e : Effect q p) (x y : Fin q)
    {L : List PUnit.{u + 1}} (col : NestColouring p L) :
    IsOpenShift D (s := ⟨p, (Effects.nil.snoc e).snoc (.pair (e.shift x) (e.shift y)), col⟩)
        (s' := ⟨p, (Effects.nil.snoc (Effect.pair x y)).snoc e, col⟩)
        (whiskerLeftIso (Forest.openForest D.mul D.unit p col) (pairShiftIso e x y)).hom ∧
      IsOpenShift D (s := ⟨p, (Effects.nil.snoc (Effect.pair x y)).snoc e, col⟩)
        (s' := ⟨p, (Effects.nil.snoc e).snoc (.pair (e.shift x) (e.shift y)), col⟩)
        (whiskerLeftIso (Forest.openForest D.mul D.unit p col) (pairShiftIso e x y)).inv := by
  have hr := respects_pairShiftIso hN e x y
  have agree : EffectsAgree D ((Effects.nil.snoc e).snoc (.pair (e.shift x) (e.shift y)))
        ((Effects.nil.snoc (Effect.pair x y)).snoc e) (pairShiftIso e x y) →
      IsOpenShift D (s := ⟨p, (Effects.nil.snoc e).snoc (.pair (e.shift x) (e.shift y)), col⟩)
          (s' := ⟨p, (Effects.nil.snoc (Effect.pair x y)).snoc e, col⟩)
          (whiskerLeftIso (Forest.openForest D.mul D.unit p col) (pairShiftIso e x y)).hom ∧
        IsOpenShift D (s := ⟨p, (Effects.nil.snoc (Effect.pair x y)).snoc e, col⟩)
          (s' := ⟨p, (Effects.nil.snoc e).snoc (.pair (e.shift x) (e.shift y)), col⟩)
          (whiskerLeftIso (Forest.openForest D.mul D.unit p col) (pairShiftIso e x y)).inv := by
    intro hφ
    constructor
    · refine .step ?_
      convert IsOpenStep.mk (D := D) (col := col) hφ (.refl col) using 1
      simp
    · refine .step ?_
      convert IsOpenStep.mk (D := D) (col := col) hφ.symm (.refl col) using 1
      simp
  cases e with
  | keep => exact agree (effectsAgree_pairShift_keep hN x y)
  | colour =>
    refine agree ⟨fun c => Sigma.ext rfl
      (heq_of_eq (BicatSquare.IsNatural.changeSides_eq (hr c))), fun ps => ?_⟩
    refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
    simp only [pairShiftIso]
    erw [← pairPass_eq]
    exact capPairDrop_eq _ (capPairs D ps) (Forest.dropAll D.counit q)
  | pair a b =>
    let φ' : ((Effects.nil.snoc (Effect.pair x y)).snoc (Effect.pair a b)).hom D ≅
        (Forest.ColourMap.id (m := D.mul) q).hom ≫ ((Effects.nil.snoc (Effect.pair a b)).snoc
          (.pair x y)).hom D :=
      (pairShiftIso (Effect.pair a b) x y).symm ≪≫ (λ_ _).symm
    have hs : EffectsShift D ((Effects.nil.snoc (Effect.pair x y)).snoc (Effect.pair a b))
        ((Effects.nil.snoc (Effect.pair a b)).snoc (.pair x y)) (Forest.ColourMap.id q) (ρ_ _)
        φ' := by
      refine ⟨fun c => ⟨_, rfl, (hr c).symm.trans (Forest.respects_leftUnitor _).symm⟩,
        fun ps => ?_⟩
      have h := reorderShift_eq (Forest.pairSquare (D.unit ≫ D.comul)
        ((Effect.pair a b).carries D x) ((Effect.pair a b).carries D y)) (pairsRun D ps)
          (Forest.dropAll D.counit q)
      have e : shiftMove D (Forest.ColourMap.id q) (ρ_ _) φ' ps =
          TailMove.reorder D a b x y ps := by
        refine (TailMove.mk.injEq ..).mpr ⟨rfl, HEq.rfl, rfl, rfl,
          heq_of_eq ((congrArg Iso.hom h).trans ?_), heq_of_eq ((congrArg Iso.inv h).trans ?_)⟩ <;>
        · simp only [ColourMap.pairNat, pairPass_eq, Iso.trans_inv, Iso.symm_inv,
            whiskerRightIso_inv, Category.assoc]
          rfl
      exact e ▸ .reorder a b x y ps
    have key : ∀ A : Σ ds : NestColouring q L,
          Forest.openForest D.mul D.unit q col ≫ 𝟙 _ ≅ Forest.openForest D.mul D.unit q ds,
        Forest.mapped (Forest.ColourMap.id q) (ρ_ _) col = A →
        IsOpenShift D (s := ⟨q, _, col⟩) (s' := ⟨q, _, A.1⟩)
            (whiskerLeftIso _ φ' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso A.2 _).hom ∧
          IsOpenShift D (s := ⟨q, _, A.1⟩) (s' := ⟨q, _, col⟩)
            (whiskerLeftIso _ φ' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso A.2 _).inv := by
      rintro _ rfl
      exact ⟨.push col hs, .pull col hs⟩
    have k := key _ (mapped_id col)
    have e : whiskerLeftIso (Forest.openForest D.mul D.unit q col) φ' ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (ρ_ (Forest.openForest D.mul D.unit q col)) _ =
        (whiskerLeftIso (Forest.openForest D.mul D.unit q col)
          (pairShiftIso (Effect.pair a b) x y)).symm := by
      exact shiftCell_id_eq _ _
    dsimp only at k
    erw [e] at k
    exact ⟨k.2, k.1⟩

/-- The interchange of a pair scans, on open forests, to the units between the effect and the
pair passed by it. -/
theorem openConjugate_interchange_pair {L L' : List PUnit.{u + 1}}
    (l : Layer RibbonLayer L L') {q : ℕ} (x y : Fin q) (cs : NestColouring q L') :
    openConjugate (p := ((pairReading D).path L).append
          (Word.liftLayers (.tensor circle circle) (Layers.single l)))
        (p' := (Word.liftLayers (.unit : Word PUnit.{u + 1}) (Layers.single l)).append
          ((pairReading D).path L'))
        (((pairReading D).path L).evalAppend (letterValue D) (fun f => layerValue D f) _ ≪≫
          LayerReading.exchange ((pairReading D).square L) ((pairReading D).square L')
            (Layers.single l) ≪≫
          ((Word.liftLayers (.unit : Word PUnit.{u + 1}) (Layers.single l)).evalAppend
            (letterValue D) (fun f => layerValue D f) ((pairReading D).path L')).symm).hom
        ((x, y, cs) : NestColouring q (letter :: letter :: L')) =
      (whiskerLeftIso (Forest.openForest D.mul D.unit (scanAct l cs).count (scanAct l cs).colouring)
        (pairShiftIso (scanAct l cs).effect x y)).hom := by
  let e := (scanAct l cs).effect
  let f := l.eval (letterValue D) fun g => layerValue D g
  rw [exchange_pair_head]
  let S : (f ≫ 𝟙 _) ≫ Forest.openForest D.mul D.unit q cs ≅
      Forest.openForest D.mul D.unit (scanAct l cs).count (scanAct l cs).colouring ≫ e.hom D :=
    whiskerRightIso (ρ_ f) _ ≪≫ scanActCell D l cs
  dsimp only [openConjugate, pathOpenCell, scanActCell, scanRibbonCell, pathScan, scanAct,
    scanRibbon]
  refine (interchangeScan_eq (pairLayerIso D L) (pairLayerIso D L')
    (tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (ρ_ f).symm)) (ρ_ f).symm
    (Canon.SymmetricMonoidalBicategoryData.coevHeadNat (D.unit ≫ D.comul) (f ≫ 𝟙 _))
    (Forest.pairCell (D.unit ≫ D.comul) (e.shift x) (e.shift y) (scanAct l cs).colouring)
    (Forest.liftCellMap (L := letter :: L) (L' := letter :: L')
      (cs := ((y, cs) : NestColouring q (letter :: L')))
      (cs' := ((e.shift y, (scanAct l cs).colouring) :
        NestColouring (scanAct l cs).count (letter :: L)))
      x (e.carries D x) (Forest.liftCellMap y (e.carries D y) (scanActCell D l cs)))
    (Forest.pairCell (D.unit ≫ D.comul) x y cs) (scanActCell D l cs)
    (whiskerLeftIso _
      (Forest.pairSquare (D.unit ≫ D.comul) (e.carries D x) (e.carries D y)).symm)
    ?_ _ ?_).trans ?_
  · have h₂ := congrArg Iso.hom ((congrArg (Forest.liftCellMap x (e.carries D x))
      (liftCellMap_whiskerRight D (ρ_ f) (e.carries D y) (scanActCell D l cs))).trans
        (liftCellMap_whiskerRight D (L := letter :: L) (L' := letter :: L')
          (tensorIso (Iso.refl _) (ρ_ f)) (e.carries D x) _))
    refine Eq.trans ?_ (congrArg (fun z => _ ≫ _ ≫ _ ≫ _ ◁ z ≫ _) h₂)
    refine pairCells_eq _ _ (Forest.liftCellMap (L := letter :: L) (L' := letter :: L')
      (cs := ((y, cs) : NestColouring q (letter :: L')))
      (cs' := ((e.shift y, (scanAct l cs).colouring) :
        NestColouring (scanAct l cs).count (letter :: L)))
      x (e.carries D x) (Forest.liftCellMap y (e.carries D y) S)) _ S _ ?_
    rw [liftCellMap_eq_stepSquare, liftCellMap_eq_stepSquare]
    exact Forest.isCompatible_pairCell (D.unit ≫ D.comul) (s := S) (e.carries D x)
      (e.carries D y)
  · erw [evalLift_single_eq, evalLift_single_eq, tensorIso_lift_trans]
    simp only [Layers.evalAppend]
    refine congrArg (fun z => _ ≪≫ z ≪≫ _) ?_
    exact congrArg (fun z => _ ≪≫ _ ≪≫ _ ≪≫ z)
      (whiskerRightIso_self_symm (ρ_ f) _ _).symm
  · exact congrArg Iso.hom (whiskerLeftIso_trans₃ _ _ _ _).symm

/-- The interchanges of pairs are tracked. -/
theorem hasInterchanges_pair (hN : IsHeadNatural D) :
    HasInterchanges D
      (fun {_ _ _ _} m => IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) m)
      (pairReading D) := by
  intro L L' l
  refine tracked_of_openShifts _ fun q c => ?_
  obtain ⟨x, y, cs⟩ := c
  have hs := isOpenShift_pairShift hN (scanAct l cs).effect x y (scanAct l cs).colouring
  have h := openConjugate_interchange_pair (D := D) l x y cs
  exact ⟨h ▸ hs.1, openConjugate_inv _ h ▸ hs.2⟩

end BordismPresentation.Push
