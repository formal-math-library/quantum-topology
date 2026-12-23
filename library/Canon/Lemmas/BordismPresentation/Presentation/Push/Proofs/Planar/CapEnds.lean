/-
The ends of pairs of older colours past the cap of a new one.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.EndsValues
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.RowPairs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.ScannedMoves

/-!
# The ends of older pairs past a new cap

A new colour reaches the front of the letters from the front of the ends past each pair of older
colours.  With the pairs put in and the new slot dropped, automorphisms mapped to the colours
after it are those before it, carried by the cap and the passages of the pairs past the cap.

## Main definitions

* `Push.capTail`: the cap at the head in front of pairs.

## Main results

* `Push.agrees_capTail_step`: one further pair.
* `Push.afterHom_endsInsert_endsMapped`: the ends past a new cap.
-/

universe o w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest coevHead coevHeadNat tensorHom)

noncomputable section

namespace BordismPresentation.Push

open MappingClass

section Abstract

variable {B : Type u₁} [Bicategory.{w, v} B] {X X' Y Y' Y₂ Y₂' Y₃ : B}

/-- A move onto a 1-cell followed by a passing one, in front of what passes it. -/
def capTail {O : Y ⟶ X} {O' : Y' ⟶ X'} {H : X' ⟶ X} {R : X ⟶ X} {R' : X' ⟶ X'}
    (κ : Move O (O' ≫ H)) (n : H ≫ R ≅ R' ≫ H) : Move (O ≫ R) ((O' ≫ R') ≫ H) where
  map := κ.map
  iso := (α_ _ _ _).symm ≪≫ whiskerRightIso κ.iso R ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ n ≪≫
    (α_ _ _ _).symm

/-- **A further pair in front of the pairs passing a cap.** -/
theorem agrees_capTail_step {O : Y ⟶ X} {O₀ : Y₂ ⟶ X} {O₂ : Y₂' ⟶ X'} {O₃ : Y₃ ⟶ X'}
    {O' : Y' ⟶ X'} {H : X' ⟶ X} {P R : X ⟶ X} {P' R' : X' ⟶ X'}
    (δ : Move O₀ (O ≫ P)) (κ : Move O (O' ≫ H)) (κ₂ : Move O₀ (O₂ ≫ H)) (ε : Move O₂ O₃)
    (δ' : Move O₃ (O' ≫ P')) (π : H ≫ P ≅ P' ≫ H) (n : H ≫ R ≅ R' ≫ H)
    (h : Move.Agrees (δ.comp (κ.after P))
      (Move.mk ((κ₂.comp (ε.after H)).comp (δ'.after H)).map
        (((κ₂.comp (ε.after H)).comp (δ'.after H)).iso ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ π.symm ≪≫ (α_ _ _ _).symm))) :
    Move.Agrees
      ((δ.andAfter R).comp (capTail κ ((α_ _ _ _).symm ≪≫ whiskerRightIso π R ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso P' n ≪≫ (α_ _ _ _).symm)))
      (((capTail κ₂ n).comp ((ε.after R').after H)).comp ((δ'.andAfter R').after H)) := by
  obtain ⟨(θ : κ.map ≫ δ.map ≅ δ'.map ≫ ε.map ≫ κ₂.map), hθ⟩ := h
  refine ⟨θ, Iso.ext ?_⟩
  have h' := congrArg Iso.hom hθ
  simp only [Move.comp, Move.after, Move.andAfter, capTail, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom] at h' ⊢
  calc
    _ = 𝟙 _ ⊗≫ ((α_ κ.map δ.map O₀).hom ≫ κ.map ◁ δ.iso.hom ≫ (α_ κ.map O P).inv ≫
          κ.iso.hom ▷ P) ▷ R ⊗≫ O' ◁ π.hom ▷ R ⊗≫ (O' ≫ P') ◁ n.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ θ.hom ▷ (O₀ ≫ R) ⊗≫ δ'.map ◁ ε.map ◁ κ₂.iso.hom ▷ R ⊗≫
          δ'.map ◁ ε.iso.hom ▷ (H ≫ R) ⊗≫ δ'.iso.hom ▷ (H ≫ R) ⊗≫
          O' ◁ (π.inv ≫ π.hom) ▷ R ⊗≫ (O' ≫ P') ◁ n.hom ⊗≫ 𝟙 _ := by rw [h']; bicategory
    _ = 𝟙 _ ⊗≫ θ.hom ▷ (O₀ ≫ R) ⊗≫ δ'.map ◁ ε.map ◁ κ₂.iso.hom ▷ R ⊗≫
          δ'.map ◁ ε.iso.hom ▷ (H ≫ R) ⊗≫
          (δ'.iso.hom ▷ (H ≫ R) ≫ (O' ≫ P') ◁ n.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ θ.hom ▷ (O₀ ≫ R) ⊗≫ δ'.map ◁ ε.map ◁ κ₂.iso.hom ▷ R ⊗≫
          δ'.map ◁ (ε.iso.hom ▷ (H ≫ R) ≫ O₃ ◁ n.hom) ⊗≫
          δ'.iso.hom ▷ (R' ≫ H) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A cell at a cap carried through the passage of the cap and a new colour. -/
theorem capConj {A A' A'' W W' : B} {u : A ⟶ W} {O : W ⟶ W'} {P : A ⟶ A'} {v : A' ⟶ W'}
    {Q : A' ⟶ A''} {pa : A'' ⟶ A'} {R R' : A ⟶ A''} (K : P ≫ v ≅ u ≫ O) (U : Q ≫ pa ≅ 𝟙 A')
    (C : P ≫ Q ≅ R) (T : R ≅ R') (y : O ⟶ O) (η : P ⟶ P) (η' : R ⟶ R) (η'' : R' ⟶ R')
    (hn : η ▷ v ≫ K.hom = K.hom ≫ u ◁ y) (hc : η ▷ Q ≫ C.hom = C.hom ≫ η')
    (ht : T.hom ≫ η'' = η' ≫ T.hom) :
    u ◁ y ≫ (K.symm ≪≫ whiskerRightIso ((ρ_ P).symm ≪≫ whiskerLeftIso P U.symm ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (C ≪≫ T) pa) v).hom =
      (K.symm ≪≫ whiskerRightIso ((ρ_ P).symm ≪≫ whiskerLeftIso P U.symm ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (C ≪≫ T) pa) v).hom ≫ (η'' ▷ pa) ▷ v := by
  have hk : u ◁ y ≫ K.inv = K.inv ≫ η ▷ v := by
    rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [reassoc_of% hk]
  calc
    _ = K.inv ⊗≫ (η ▷ 𝟙 A' ≫ P ◁ U.inv) ▷ v ⊗≫ (C.hom ≫ T.hom) ▷ pa ▷ v ⊗≫ 𝟙 _ := by
      bicategory
    _ = K.inv ⊗≫ P ◁ U.inv ▷ v ⊗≫ ((η ▷ Q ≫ C.hom) ≫ T.hom) ▷ pa ▷ v ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = K.inv ⊗≫ P ◁ U.inv ▷ v ⊗≫ (C.hom ≫ T.hom ≫ η'') ▷ pa ▷ v ⊗≫ 𝟙 _ := by
      rw [ht, hc, Category.assoc]
    _ = _ := by bicategory

/-- A cap carries automorphisms in front of no pairs as its cell does. -/
theorem capTail_base {O : Y ⟶ X} {O' : Y' ⟶ X'} {H : X' ⟶ X} (κ : Move O (O' ≫ H))
    (x : Aut O) (z : Aut O') (hk : κ.map ◁ x.hom ≫ κ.iso.hom = κ.iso.hom ≫ z.hom ▷ H) :
    afterHom _ H ((Move.mk (𝟙 Y') (λ_ O' ≪≫ (ρ_ O').symm)).pull ((Move.refl O').pull z)) =
      (capTail κ (ρ_ H ≪≫ (λ_ H).symm)).pull ((Move.mk (𝟙 Y) (λ_ O ≪≫ (ρ_ O).symm)).pull x) := by
  refine Iso.ext ?_
  show ((Move.mk (𝟙 Y') (λ_ O' ≪≫ (ρ_ O').symm)).pull ((Move.refl O').pull z)).hom ▷ H = _
  simp only [Move.pull_hom, Move.pull_refl, capTail, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  generalize x.hom = xh at hk ⊢
  generalize z.hom = zh at hk ⊢
  calc
    _ = 𝟙 _ ⊗≫ (κ.iso.inv ≫ κ.iso.hom ≫ zh ▷ H) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id_assoc]
      bicategory
    _ = _ := by rw [← hk]; bicategory

end Abstract

section Pairs

open Canon Canon.SymmetricMonoidalBicategoryData

variable {M : Type u₁} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a} {q q' : ℕ}
  {L L' : List PUnit.{o + 1}}

/-- A pair in front of a cell is the pair behind it, up to the square of the pair. -/
theorem Move.agrees_pairSquare (k : Canon.SymmetricMonoidalBicategoryData.unit ⟶ tensorObj a a)
    {c d : Fin q} {c' d' : Fin q'} {cs : NestColouring q L} {cs' : NestColouring q' L'}
    {f : nest (Forest.letterObj a) L ⟶ nest (Forest.letterObj a) L'}
    {H : Forest.slots a q ⟶ Forest.slots a q'}
    (s : f ≫ Forest.openForest m i q' cs' ≅ Forest.openForest m i q cs ≫ H)
    (e : Forest.Carries (Forest.act m q c) (Forest.act m q' c') H)
    (e' : Forest.Carries (Forest.act m q d) (Forest.act m q' d') H) :
    let behind :=
      (Move.mk (tensorHom (𝟙 a) (tensorHom (𝟙 a) f))
          (Forest.liftCellMap (L := PUnit.unit :: L) (L' := PUnit.unit :: L') (cs := (d', cs'))
            (cs' := (d, cs)) c' e (Forest.liftCellMap d' e' s))).comp
        ((Move.mk (coevHead k (nest (Forest.letterObj a) L))
          (Forest.pairCell (i := i) k c d cs)).after H)
    Move.Agrees
      ((Move.mk (coevHead k (nest (Forest.letterObj a) L'))
          (Forest.pairCell (i := i) k c' d' cs')).comp
        ((Move.mk f s).after (Forest.pairAct m k c' d')))
      (Move.mk behind.map (behind.iso ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (Forest.pairSquare k e e').symm ≪≫ (α_ _ _ _).symm)) := by
  intro behind
  refine ⟨coevHeadNat k f, Iso.ext ?_⟩
  have hc := Forest.isCompatible_pairCell (i := i) (L := L) (L' := L') (f := f) (H := H)
    (cs := cs) (cs' := cs') (s := s) k e e'
  simp only [BicatSquare.IsCompatible] at hc
  simp only [behind, Move.comp, Move.after, liftCellMap_eq_stepSquare]
  generalize Forest.pairSquare k e e' = π at hc ⊢
  generalize coevHeadNat k f = N at hc ⊢
  generalize Forest.stepSquare (Forest.stepSquare s e') e = S at hc ⊢
  generalize Forest.pairCell (i := i) k c' d' cs' = P at hc ⊢
  generalize Forest.pairCell (i := i) k c d cs = P₀ at hc ⊢
  simp only [BicatSquare.paste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc] at hc ⊢
  have h := congrArg (fun t => (α_ _ _ _).hom ≫ t ≫ (α_ _ _ _).hom ≫
    Forest.openForest m i q cs ◁ π.inv ≫ (α_ _ _ _).inv) hc
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    Bicategory.whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact h

/-- A cap of a new colour carries an automorphism in front of it to the mapped one behind the
letter of that colour. -/
theorem capCell_behind (e : a ⟶ Canon.SymmetricMonoidalBicategoryData.unit)
    (r : tensorHom (𝟙 a) i ≫ m ≅ (Canon.SymmetricMonoidalBicategoryData.rightUnitor a).inv)
    (cs : NestColouring q L) (y : Forest.openForest m i q cs ⟶ Forest.openForest m i q cs) :
    Forest.capHead e (nest (Forest.letterObj a) L) ◁ y ≫ (Forest.capCell e r cs).hom =
      (Forest.capCell e r cs).hom ≫
        (tensorHom₂ (𝟙 (𝟙 a))
            ((Forest.mapCell (Forest.ColourMap.add m i q) (Iso.refl _) cs).inv ≫
              y ▷ Forest.cupHead i (Forest.slots a q) ≫
              (Forest.mapCell (Forest.ColourMap.add m i q) (Iso.refl _) cs).hom) ▷
          Forest.pantsHead m (Forest.slots a q)) ▷ Forest.capHead e (Forest.slots a q) := by
  have hn := Forest.capHeadNat_natural e y
  simp only [BicatSquare.IsNatural] at hn
  have hc := HomFunctor.compTensorLeft_natural_left a y (Forest.cupHead i (Forest.slots a q))
  refine capConj _ _ _ _ y _ _ _ hn hc ?_
  show tensorHom₂ _ _ ≫ tensorHom₂ _ _ = tensorHom₂ _ _ ≫ tensorHom₂ _ _
  refine (HomFunctor.tensorHom₂_comp _ _ _ _).symm.trans (Eq.trans ?_
    (HomFunctor.tensorHom₂_comp _ _ _ _))
  exact congrArg₂ tensorHom₂ (Category.comp_id _ |>.trans (Category.id_comp _).symm)
    (Iso.hom_inv_id_assoc _ _)

end Pairs

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

attribute [local instance] Canon.Bridge.symMon

variable (D) in
/-- The cap of a new colour in front of the pairs of older colours. -/
def capEndsMove (ps : List (Fin q × Fin q)) {L : List PUnit.{u + 1}} (cs : NestColouring q L) :
    Move (Forest.openForest D.mul D.unit q cs ≫ pairsRun D ps)
      ((Forest.openForest D.mul D.unit (q + 1) (L := PUnit.unit :: L) (0, cs.map Fin.succ) ≫
          pairsRun D (ps.map fun x => (x.1.succ, x.2.succ))) ≫
        Forest.capHead D.counit (Forest.slots D.obj q)) :=
  capTail ⟨Forest.capHead D.counit (nest (letterValue D) L),
    Forest.capCell D.counit D.rightUnit cs⟩ (capPairs D ps)

/-- Two letters pass a cap. -/
theorem agrees_capTwo (x y : Fin q) {L : List PUnit.{u + 1}} (cs : NestColouring q L) :
    Move.Agrees
      ((Move.mk (Forest.capHead D.counit (nest (letterValue D) (PUnit.unit :: PUnit.unit :: L)))
          (Forest.capCell (i := D.unit) (m := D.mul) (L := PUnit.unit :: PUnit.unit :: L)
            D.counit D.rightUnit (x, y, cs))).comp
        (((Move.exchange _ (Forest.pass D.mul D.assoc D.braid (q + 1) x.succ 0)).comp
            (Move.exchange (Forest.openForest D.mul D.unit (q + 1) (cs.map Fin.succ))
              (Forest.pass D.mul D.assoc D.braid (q + 1) y.succ 0)).lift).after
          (Forest.capHead D.counit (Forest.slots D.obj q))))
      ⟨tensorHom (𝟙 D.obj) (tensorHom (𝟙 D.obj)
          (Forest.capHead D.counit (nest (letterValue D) L))),
        Forest.liftCellMap (L := PUnit.unit :: PUnit.unit :: L) (L' := PUnit.unit :: L)
          (cs := (y, cs)) (cs' := (y.succ, (0 : Fin (q + 1)), cs.map Fin.succ)) x
          (x' := x.succ) (Forest.capCarries D.counit (Forest.act D.mul q x))
          (Forest.liftCellMap (L := PUnit.unit :: L) (L' := L) (cs := cs)
            (cs' := ((0 : Fin (q + 1)), cs.map Fin.succ)) y (x' := y.succ)
            (Forest.capCarries D.counit (Forest.act D.mul q y))
            (Forest.capCell D.counit D.rightUnit cs))⟩ := by
  have hx := agrees_capPast (m := D.mul) (i := D.unit) (L := PUnit.unit :: L) D.counit
    D.rightUnit x (y, cs)
  have hy := agrees_capPast (m := D.mul) (i := D.unit) D.counit D.rightUnit y cs
  rw [← Forest.pass_succ_zero (α := D.assoc) (β := D.braid) (m := D.mul) x] at hx
  rw [← Forest.pass_succ_zero (α := D.assoc) (β := D.braid) (m := D.mul) y] at hy
  let e : Forest.Carries (Forest.act D.mul (q + 1) x.succ) (Forest.act D.mul q x)
      (Forest.capHead D.counit (Forest.slots D.obj q)) :=
    Forest.capCarries D.counit (Forest.act D.mul q x)
  have h₁ := (hy.liftAlong e).trans (Move.agrees_liftAlong_after _ _ _)
  have ex := fun κ => Move.Agrees.of_eq (liftAlong_eq (L := PUnit.unit :: PUnit.unit :: L)
    (L' := PUnit.unit :: L) (c := (y, cs))
    (cs := (y.succ, (0 : Fin (q + 1)), cs.map Fin.succ)) x e κ)
  have ey := fun κ => Move.Agrees.of_eq (liftAlong_eq (L := PUnit.unit :: PUnit.unit :: L)
    (L' := PUnit.unit :: L) (c := (y, cs))
    (cs := ((0 : Fin (q + 1)), y.succ, cs.map Fin.succ)) x e κ)
  refine Move.Agrees.symm (((ex _).symm.trans h₁).trans ?_)
  exact ((((ey _).trans hx)).comp_right _).trans ((Move.agrees_assoc _ _ _).trans
    (Move.Agrees.comp_left _ (Move.agrees_after_comp _ _ _).symm))

/-- One further pair in front of the pairs past a new cap. -/
theorem agrees_capStep (p : Fin q × Fin q) (ps : List (Fin q × Fin q)) {L : List PUnit.{u + 1}}
    (cs : NestColouring q L) :
    let ps' := ps.map fun x => (x.1.succ, x.2.succ)
    Move.Agrees
      (((Move.mk (coevHead (D.unit ≫ D.comul) (nest (letterValue D) L))
          (Forest.pairCell (i := D.unit) (D.unit ≫ D.comul) p.1 p.2 cs)).andAfter
          (pairsRun D ps)).comp (capEndsMove D (p :: ps) cs))
      (((capEndsMove D ps (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs)).comp
          ((((Move.exchange _ (Forest.pass D.mul D.assoc D.braid (q + 1) p.1.succ 0)).comp
            (Move.exchange (Forest.openForest D.mul D.unit (q + 1) (cs.map Fin.succ))
              (Forest.pass D.mul D.assoc D.braid (q + 1) p.2.succ 0)).lift).after
            (pairsRun D ps')).after (Forest.capHead D.counit (Forest.slots D.obj q)))).comp
        (((Move.mk (coevHead (D.unit ≫ D.comul) (nest (letterValue D) (PUnit.unit :: L)))
          (Forest.pairCell (i := D.unit) (L := PUnit.unit :: L) (D.unit ≫ D.comul) p.1.succ
            p.2.succ (0, cs.map Fin.succ))).andAfter (pairsRun D ps')).after
          (Forest.capHead D.counit (Forest.slots D.obj q)))) := by
  intro ps'
  have h := ((Move.agrees_pairSquare (L := PUnit.unit :: L) (L' := L) (i := D.unit)
    (c := p.1.succ) (d := p.2.succ) (c' := p.1) (d' := p.2)
    (cs := ((0 : Fin (q + 1)), cs.map Fin.succ)) (cs' := cs)
    (s := Forest.capCell D.counit D.rightUnit cs)
    (D.unit ≫ D.comul) (Forest.capCarries D.counit (Forest.act D.mul q p.1))
    (Forest.capCarries D.counit (Forest.act D.mul q p.2))).trans
      (((agrees_capTwo p.1 p.2 cs).symm.comp_right _).retarget _))
  simp only [capEndsMove, capPairs, pairPass_eq]
  exact agrees_capTail_step _ _ _ _ _ _ _ h

/-- **Ends of older colours past a new cap**: with the pairs put in and the slot dropped, the
mapped automorphisms are those before, carried by the cap. -/
theorem afterHom_endsInsert_endsMapped : ∀ (ps : List (Fin q × Fin q)) {L : List PUnit.{u + 1}}
    (cs : NestColouring q L) (x : Aut (Forest.openForest D.mul D.unit q (endsColouring ps cs))),
    let F : ColourMap D q (q + 1) := Forest.ColourMap.add D.mul D.unit q
    afterHom _ (Forest.capHead D.counit (Forest.slots D.obj q))
        ((endsMove D (F.mapPairs ps) (L := PUnit.unit :: L) (0, cs.map Fin.succ)).pull
          ((endsInsert D (F.mapPairs ps) 0 (cs.map Fin.succ)).pull
            (behindLetter (Forest.act D.mul (q + 1) 0) _
              (endsMapped D F (Iso.refl _) ps cs x)))) =
      (capEndsMove D ps cs).pull ((endsMove D ps cs).pull x)
  | [], L, cs, x => by
    refine capTail_base _ x _ ?_
    exact capCell_behind D.counit D.rightUnit cs x.hom
  | p :: ps, L, cs, x => by
    intro F
    have hF := afterHom_endsInsert_endsMapped ps (L := PUnit.unit :: PUnit.unit :: L)
      (p.1, p.2, cs) x
    simp only [capEndsMove] at hF ⊢
    show afterHom _ _
      ((endsMove D ((p.1.succ, p.2.succ) :: F.mapPairs ps) (L := PUnit.unit :: L)
          (0, cs.map Fin.succ)).pull
        ((endsInsert D ((p.1.succ, p.2.succ) :: F.mapPairs ps) 0 (cs.map Fin.succ)).pull
          (behindLetter (Forest.act D.mul (q + 1) 0) _
            (endsMapped D F (Iso.refl _) ps (L := PUnit.unit :: PUnit.unit :: L)
              (p.1, p.2, cs) x)))) = _
    rw [endsMove, endsInsert, Move.pull_comp, Move.pull_comp, endsMove_endsLift,
      endsMove, Move.pull_comp, ← Move.pull_after, ← Move.pull_after, hF]
    generalize (endsMove D ps (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs)).pull x = z
    refine (congrArg _ (Move.pull_comp _ _ _).symm).trans ((Move.pull_comp _ _ _).symm.trans ?_)
    exact (DFunLike.congr_fun (agrees_capStep p ps cs).pull_eq z).symm.trans
      (Move.pull_comp _ _ _)

end BordismPresentation.Push
