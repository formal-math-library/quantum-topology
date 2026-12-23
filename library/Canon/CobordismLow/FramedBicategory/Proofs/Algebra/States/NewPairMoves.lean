import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.NewPair
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.StageMoves

/-!
# The moves of the new pair at the head

The new pair inserted at the head commutes with every layer, and a letter slides past it.

## Main results

* `CobordismLow.Inserted.slideNew`: a letter slides past the new pair.
* `CobordismLow.Inserted.natNew_image`, `CobordismLow.Inserted.natNew_ins`: its interchanges.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u t

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {a b : O} {G : List O → List O → Type t}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {d : unit ⟶ tensorObj (obj a) (obj b)}
  {C : ∀ {L L' : List O} {p q : Layers G L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop}

/-- A slide, undone by the cancellation of the passages it is made from. -/
theorem shift_cancel {B : Type u} [Bicategory.{w, v} B] {p q r : B} {P : p ⟶ q} {W : q ⟶ r}
    {W' : r ⟶ q} {C' : p ⟶ r} (i : W ≫ W' ≅ 𝟙 q) (j : W' ≫ W ≅ 𝟙 r) (S₀ : P ≫ W ≅ C')
    (h : i.inv ▷ W ≫ (α_ W W' W).hom ≫ W ◁ j.hom = (λ_ W).hom ≫ (ρ_ W).inv) :
    ((ρ_ P).inv ≫ P ◁ i.inv ≫ (α_ _ _ _).inv ≫ S₀.hom ▷ W') ▷ W ≫ (α_ _ _ _).hom ≫
      C' ◁ j.hom = S₀.hom ≫ (ρ_ C').inv := by
  calc
    _ = 𝟙 _ ⊗≫ P ◁ i.inv ▷ W ⊗≫ (S₀.hom ▷ (W' ≫ W) ≫ C' ◁ j.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P ◁ (i.inv ▷ W ≫ (α_ W W' W).hom ≫ W ◁ j.hom) ⊗≫ S₀.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

/-- A slide past the new pair, through comparisons of words and paths. -/
theorem slide_new_step {B : Type u} [Bicategory.{w, v} B] {p q r : B} {P : p ⟶ q} {W Wp : q ⟶ r}
    {C' : p ⟶ r} {W' V : r ⟶ q} {VW : r ⟶ r} (S : P ⟶ C' ≫ W') (Sl : P ≫ W ⟶ C') (π : W' ≅ V)
    (πW : W ≅ Wp) (EV : VW ≅ V ≫ Wp) (m : W' ≫ W ≅ 𝟙 r)
    (h : S ▷ W ≫ (α_ _ _ _).hom ≫ C' ◁ m.hom = Sl ≫ (ρ_ C').inv) :
    ((S ≫ C' ◁ π.hom) ▷ Wp ≫ (α_ _ _ _).hom ≫ C' ◁ EV.inv) ≫
        C' ◁ ((whiskerRightIso π W ≪≫ whiskerLeftIso V πW ≪≫ EV.symm).inv ≫ m.hom) =
      P ◁ πW.inv ≫ Sl ≫ (ρ_ C').inv := by
  rw [← h]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ S ▷ Wp ⊗≫ C' ◁ (π.hom ▷ Wp ≫ (EV.inv ≫ EV.hom) ≫ V ◁ πW.inv) ⊗≫
          C' ◁ (π.inv ▷ W ≫ m.hom) := by bicategory
    _ = 𝟙 _ ⊗≫ S ▷ Wp ⊗≫ C' ◁ (W' ◁ πW.inv ≫ (π.hom ≫ π.inv) ▷ W ≫ m.hom) := by
      rw [Iso.inv_hom_id EV, Category.id_comp, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (S ▷ Wp ≫ (C' ≫ W') ◁ πW.inv) ⊗≫ C' ◁ m.hom := by
      rw [Iso.hom_inv_id π]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A letter slides past the new pair. -/
theorem Inserted.slideNew
    (hw : ∀ {L L' : List O} {u u' : SwapWord L L'} (m : SwapMove u u'),
      C ((u.pathIso hom).symm ≪≫ m.eval obj ≪≫ u'.pathIso hom))
    (x : O) (L : List O) :
    Inserted d C (insertSlide (hom := InsertLayer.eval hom d) (ins := InsertLayer.ins (G := G))
      (c := d) (fun _ => Iso.refl _) x L) := by
  let W : SwapWord (x :: a :: b :: L) (a :: b :: x :: L) :=
    .comp (.swap x a (b :: L)) (.lift a (.swap x b L))
  let mW : SwapMove (.comp W (shiftWord a b x L)) (.id _) :=
    (SwapMove.assoc _ _ _).trans
      ((SwapMove.whiskerLeft _ ((SwapMove.assoc _ _ _).symm.trans
        ((SwapMove.whiskerRight ((SwapMove.liftComp a (.swap x b L) (.swap b x L)).trans
            ((SwapMove.lift a (SwapMove.involution x b L)).trans (SwapMove.liftId a _))) _).trans
          (SwapMove.leftUnit _)))).trans (SwapMove.involution x a (b :: L)))
  let mW' : SwapMove (.comp (shiftWord a b x L) W) (.id _) :=
    (SwapMove.assoc _ _ _).trans
      ((SwapMove.whiskerLeft _ ((SwapMove.assoc _ _ _).symm.trans
        ((SwapMove.whiskerRight (SwapMove.involution a x (b :: L)) _).trans
          (SwapMove.leftUnit _)))).trans
        ((SwapMove.liftComp a (.swap b x L) (.swap x b L)).trans
          ((SwapMove.lift a (SwapMove.involution b x L)).trans (SwapMove.liftId a _))))
  have hshift : (coevHeadShift d (obj x) (nest obj L)).hom =
      (ρ_ _).inv ≫ _ ◁ (mW.eval obj).inv ≫ (α_ _ _ _).inv ≫
        ((whiskerLeftIso _ (Iso.refl (W.eval obj))) ≪≫
          coevHeadSlide d (obj x) (nest obj L)).hom ▷ (shiftWord a b x L).eval obj := by
    simp only [coevHeadShift, mW, SwapMove.eval]
    dsimp [bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso]
    bicategory
  have key := shift_cancel (mW.eval obj) (mW'.eval obj) (whiskerLeftIso _ (Iso.refl (W.eval obj)) ≪≫
      coevHeadSlide d (obj x) (nest obj L))
    (congrArg Iso.hom (SwapMove.eval_eq obj
      ((SwapMove.whiskerRight mW.symm W).trans ((SwapMove.assoc _ _ _).trans
        (SwapMove.whiskerLeft W mW')))
      ((SwapMove.leftUnit W).trans (SwapMove.rightUnit W).symm)))
  rw [← hshift] at key
  refine (Agrees.once (hw mW')).of_eq ?_
  rw [Iso.trans_hom, Iso.symm_hom, Iso.eq_inv_comp]
  have k := slide_new_step _ _ ((shiftWord a b x L).pathIso hom (G := G))
    (W.pathIso hom (G := G)) ((shiftWord a b x L).path.evalAppend obj hom W.path)
    (mW'.eval obj) key
  rw [← insertSplitIso_cons_ins x L] at k
  refine (Eq.trans ?_ k).trans ?_
  · simp only [extractIso, Extracted.consIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.comp_id, Category.assoc,
      show ∀ (u v : O) (K : List O), insertSplitIso (G := G) hom d (.swap u v K) = Iso.refl _
        from fun _ _ _ => rfl,
      show insertSplitIso (G := G) hom d (.cons a (.swap x b L)) =
        tensorIso (Iso.refl _) (Iso.refl _) ≪≫ Iso.refl _ from rfl, tensorIso_refl,
      show (SwapWord.id (a :: b :: x :: L)).pathIso hom (G := G) = Iso.refl _ from rfl,
      show ((shiftWord a b x L).comp W).pathIso hom (G := G) =
        whiskerRightIso ((shiftWord a b x L).pathIso hom) _ ≪≫ whiskerLeftIso _ (W.pathIso hom) ≪≫
          ((shiftWord a b x L).path.evalAppend obj hom W.path).symm from rfl]
    rfl
  · simp only [extractIso, Extracted.consIso, insertSplitIso, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc,
      tensorIso_refl]
    have hW : (W.pathIso hom (G := G)).inv = swapHead (obj x) (obj a) (nest obj (b :: L)) ◁
        (ρ_ (tensorHom (𝟙 (obj a)) (swapHead (obj x) (obj b) (nest obj L)))).hom := by
      have hl : tensorIso (Iso.refl (𝟙 (obj a))) (ρ_ ((SwapWord.swap x b L).eval obj)).symm ≪≫
          ((SwapWord.swap x b L).path.evalLift obj hom a).symm =
          (ρ_ (tensorHom (𝟙 (obj a)) ((SwapWord.swap x b L).eval obj))).symm := by
        rw [evalLift_single, Iso.trans_symm, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
      simp only [W, SwapWord.pathIso, Layers.evalAppend]
      rw [hl]
      dsimp [whiskerLeftIso, whiskerRightIso]
      bicategory
    rw [hW]
    simp only [Layers.evalAppend, Iso.symm_inv]
    bicategory

/-- The new pair commutes with the image of a layer. -/
theorem Inserted.natNew_image (hC : IsLayerCongruence (obj := obj) (hom := hom) C) {L L' : List O}
    {f : Layer (InsertLayer a b G) L L'} {g : Layer G L L'}
    {ι : f.eval obj (InsertLayer.eval hom d) ≅ g.eval obj hom} (hf : IsImageLayer hom d f g ι) :
    Inserted d C (insertInterchange (hom := InsertLayer.eval hom d)
      (ins := InsertLayer.ins (G := G))
      (c := d) (fun _ => Iso.refl _) f) := by
  obtain ⟨e, he⟩ := IsImageLayer.split_eq hom d hf
  obtain ⟨e', he'⟩ := IsImageLayer.split_eq hom d ((hf.cons b).cons a)
  have key : ∀ (s : InsertSplit a b G L L') (j : f.eval obj (InsertLayer.eval hom d) ≅
      s.eval hom d) (s' : InsertSplit a b G (a :: b :: L) (a :: b :: L'))
      (j' : (Layer.cons a (Layer.cons b f)).eval obj (InsertLayer.eval hom d) ≅ s'.eval hom d)
      (h : s = .base g) (h' : s' = .base (.cons a (.cons b g))),
      j.hom ≫ eqToHom (congrArg (InsertSplit.eval hom d) h) = ι.hom →
      j'.hom ≫ eqToHom (congrArg (InsertSplit.eval hom d) h') =
        tensorHom₂ (𝟙 (𝟙 (obj a))) (tensorHom₂ (𝟙 (𝟙 (obj b))) ι.hom) →
      Agrees d C
        (Extracted.cons (.cons f (.single (.of (InsertLayer.ins L')))) s
          (extract (Layers.single (G := InsertLayer a b G) (.of (InsertLayer.ins L')))))
        (Extracted.cons
          (.cons (.of (InsertLayer.ins L)) (.single (.cons a (.cons b f)))) (.ins (.nil _))
          (Extracted.cons (.single (.cons a (.cons b f))) s' (.none (.nil _))))
        ((Extracted.consIso hom d f (Layers.single (.of (InsertLayer.ins L'))) s j _
            (extractIso hom d _)).symm ≪≫
          insertInterchange (hom := InsertLayer.eval hom d) (ins := InsertLayer.ins (G := G))
            (c := d) (fun _ => Iso.refl _) f ≪≫
          Extracted.consIso hom d (.of (InsertLayer.ins L)) (Layers.single (.cons a (.cons b f))) _
            (ρ_ _).symm _ (Extracted.consIso hom d _ (.nil _) s' j' _ (Iso.refl _))) := by
    intro s j s' j' h h' hj hj'
    subst h h'
    simp only [eqToHom_refl, Category.comp_id] at hj hj'
    refine (Agrees.refl hC _).of_eq ?_
    have hn := coevHeadNat_natural d ι.hom
    simp only [BicatSquare.IsNatural] at hn
    rw [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.eq_inv_comp, Category.comp_id]
    simp only [extractIso, Extracted.consIso, insertSplitIso, insertNat, Layers.evalAppend,
      Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom,
      Iso.symm_inv, hj, hj']
    dsimp [Layers.eval, Layers.append, Layers.single, InsertSplit.eval, Extracted.eval, Layer.eval,
      InsertLayer.eval]
    calc
      _ = 𝟙 _ ⊗≫ (ι.hom ▷ coevHead d (nest obj L') ≫
          (coevHeadNat d (g.eval obj hom)).hom) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by
        rw [hn]
        bicategory
  exact key _ _ _ _ e e' he he'

/-- The new pair commutes with itself, as several insertions are not compared. -/
theorem Inserted.natNew_ins (L : List O) :
    Inserted d C (insertInterchange (hom := InsertLayer.eval hom d)
      (ins := InsertLayer.ins (G := G))
      (c := d) (fun _ => Iso.refl _) (Layer.of (InsertLayer.ins L))) :=
  Agrees.many _

end CobordismLow
