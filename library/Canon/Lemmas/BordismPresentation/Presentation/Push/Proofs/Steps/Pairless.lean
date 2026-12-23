/-
Moves of colours as moves without pairs carrying pairs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadSquares
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairPassSquare
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Reduced

/-!
# Moves without pairs carrying pairs

A move with a further pair commutes with keeping a further colour, as pairs pass the cap
naturally; a move given by a comparison of dropped colours has a further pair by carrying it.

## Main definitions

* `Push.TailMove.withPairs`: a move carrying further pairs.
* `Push.IsBareMove`: the moves of colours without pairs.

## Main results

* `Push.isCompatible_pairPass`: pairs pass the cap naturally.
* `Push.TailMove.behind_cons`, `Push.TailMove.ofDrop_cons`.
* `Push.IsColourMove.exists_bare`: every move of colours carries pairs along one without.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r p s : ℕ}
  {A : Forest.slots D.obj q ⟶ Forest.slots D.obj p}
  {A' : Forest.slots D.obj r ⟶ Forest.slots D.obj s}
  {F : Forest.slots D.obj q ⟶ Forest.slots D.obj r}
  {G : Forest.slots D.obj p ⟶ Forest.slots D.obj s}
  {Φ : BicatSquare A A' F G}
  {a b : Fin q} {c d : Fin p} {a' b' : Fin r} {c' d' : Fin s}
  {fa : Forest.Carries (Forest.act D.mul q a) (Forest.act D.mul r a') F}
  {fb : Forest.Carries (Forest.act D.mul q b) (Forest.act D.mul r b') F}
  {gc : Forest.Carries (Forest.act D.mul p c) (Forest.act D.mul s c') G}
  {gd : Forest.Carries (Forest.act D.mul p d) (Forest.act D.mul s d') G}
  {ea : Forest.Carries (Forest.act D.mul q a) (Forest.act D.mul p c) A}
  {eb : Forest.Carries (Forest.act D.mul q b) (Forest.act D.mul p d) A}
  {ea' : Forest.Carries (Forest.act D.mul r a') (Forest.act D.mul s c') A'}
  {eb' : Forest.Carries (Forest.act D.mul r b') (Forest.act D.mul s d') A'}

open Canon Canon.SymmetricMonoidalBicategoryData Canon.BicatSquare in
/-- Pairs carried along two sides of a natural square pass it. -/
theorem isCompatible_pairPass
    (ha : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) Φ) gc)
      (BicatSquare.paste fa Φ) ea ea')
    (hb : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) Φ) gd)
      (BicatSquare.paste fb Φ) eb eb') :
    BicatSquare.IsCompatible
      (BicatSquare.paste Φ (pairPass D gc gd))
      (BicatSquare.paste (pairPass D fa fb) Φ)
      (pairPass D ea eb) (pairPass D ea' eb') := by
  suffices key : BicatSquare.IsCompatible
      (BicatSquare.paste Φ (Forest.pairSquare (D.unit ≫ D.comul) gc gd))
      (BicatSquare.paste (Forest.pairSquare (D.unit ≫ D.comul) fa fb) Φ)
      (pairPass D ea eb) (pairPass D ea' eb') by
    rwa [← pairPass_eq, ← pairPass_eq] at key
  dsimp only [pairPass, Forest.pairSquare]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact ha
      | exact hb
      | exact isCompatible_refl _
      | exact isCompatible_compTensorLeft _ _ _
      | exact (isCompatible_compTensorLeft _ _ _).symm
      | exact (isCompatible_coevHeadNat_squares (obj := fun _ : PUnit.{1} => D.obj)
          (a := PUnit.unit) (b := PUnit.unit) (D.unit ≫ D.comul) Φ)
      | apply IsCompatible.trans
      | apply IsCompatible.tensor
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm


section Cells

variable {B : Type*} [Bicategory B] {Q₁ Q R₁ R U : B} {X : Q₁ ⟶ Q} {X' : R₁ ⟶ R}
  {K : Q₁ ⟶ R₁} {F : Q ⟶ R} {A₁ P₁ : Q₁ ⟶ Q₁} {A P : Q ⟶ Q} {A₁' P₁' : R₁ ⟶ R₁} {A' P' : R ⟶ R}
  {d : Q ⟶ U} {d' : R ⟶ U}

/-- The cell forward of a cell on tails, behind and with a pair, in either order. -/
theorem behind_cons_hom (c : X ≫ A ≅ A₁ ≫ X) (k : X ≫ P ≅ P₁ ≫ X) (c' : X' ≫ A' ≅ A₁' ≫ X')
    (k' : X' ≫ P' ≅ P₁' ≫ X') (Φ : K ≫ X' ≅ X ≫ F) (n : F ≫ A' ≅ A ≫ F)
    (n₁ : K ≫ A₁' ≅ A₁ ≫ K)
    (h : K ◁ c'.hom ≫ (BicatSquare.paste n₁ Φ).hom = (BicatSquare.paste Φ n).hom ≫ c.hom ▷ F)
    (τ : P ≫ d ⟶ F ≫ P' ≫ d') :
    ((α_ (A₁ ≫ P₁) X d).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso c P ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso A₁ k ≪≫ (α_ _ _ _).symm).symm d ≪≫ α_ X (A ≫ P) d).hom ≫
      X ◁ ((α_ A P d).hom ≫ A ◁ τ ≫ (α_ A F (P' ≫ d')).inv ≫ n.inv ▷ (P' ≫ d') ≫
        (α_ F A' (P' ≫ d')).hom ≫ F ◁ (α_ A' P' d').inv) ≫
      (α_ X F ((A' ≫ P') ≫ d')).inv ≫ Φ.inv ▷ ((A' ≫ P') ≫ d') ≫ (α_ K X' _).hom ≫
      K ◁ ((α_ (A₁' ≫ P₁') X' d').symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫
          whiskerRightIso c' P' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso A₁' k' ≪≫
          (α_ _ _ _).symm).symm d' ≪≫ α_ X' (A' ≫ P') d').inv =
    (α_ A₁ P₁ (X ≫ d)).hom ≫
      A₁ ◁ (((α_ P₁ X d).symm ≪≫ whiskerRightIso k.symm d ≪≫ α_ X P d).hom ≫ X ◁ τ ≫
        (α_ X F (P' ≫ d')).inv ≫ Φ.inv ▷ (P' ≫ d') ≫ (α_ K X' _).hom ≫
        K ◁ ((α_ P₁' X' d').symm ≪≫ whiskerRightIso k'.symm d' ≪≫ α_ X' P' d').inv) ≫
      (α_ A₁ K (P₁' ≫ X' ≫ d')).inv ≫ n₁.inv ▷ (P₁' ≫ X' ≫ d') ≫ (α_ K A₁' _).hom ≫
      K ◁ (α_ A₁' P₁' (X' ≫ d')).inv := by
  have hz : c.inv ▷ F ⊗≫ X ◁ n.inv ⊗≫ Φ.inv ▷ A' ⊗≫ K ◁ c'.hom =
      𝟙 _ ⊗≫ A₁ ◁ Φ.inv ⊗≫ n₁.inv ▷ X' ⊗≫ 𝟙 _ := by
    calc
      _ = c.inv ▷ F ≫ (BicatSquare.paste Φ n).inv ≫
            (K ◁ c'.hom ≫ (BicatSquare.paste n₁ Φ).hom) ≫ (BicatSquare.paste n₁ Φ).inv := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        simp only [BicatSquare.paste]
        dsimp [whiskerLeftIso, whiskerRightIso]
        bicategory
      _ = (BicatSquare.paste n₁ Φ).inv := by
        rw [h]; simp
      _ = _ := by simp only [BicatSquare.paste]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ A₁ ◁ k.inv ▷ d ⊗≫ (c.inv ▷ (P ≫ d) ≫ (X ≫ A) ◁ τ) ⊗≫
          X ◁ n.inv ▷ (P' ≫ d') ⊗≫ Φ.inv ▷ (A' ≫ P' ≫ d') ⊗≫ K ◁ c'.hom ▷ (P' ≫ d') ⊗≫
            (K ≫ A₁') ◁ k'.hom ▷ d' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ A₁ ◁ k.inv ▷ d ⊗≫ (A₁ ≫ X) ◁ τ ⊗≫
          (c.inv ▷ F ⊗≫ X ◁ n.inv ⊗≫ Φ.inv ▷ A' ⊗≫ K ◁ c'.hom) ▷ (P' ≫ d') ⊗≫
            (K ≫ A₁') ◁ k'.hom ▷ d' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ A₁ ◁ k.inv ▷ d ⊗≫ (A₁ ≫ X) ◁ τ ⊗≫ A₁ ◁ Φ.inv ▷ (P' ≫ d') ⊗≫
          (n₁.inv ▷ ((X' ≫ P') ≫ d') ≫ (K ≫ A₁') ◁ k'.hom ▷ d') ⊗≫ 𝟙 _ := by
      rw [hz]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The cell backward of a cell on tails, behind and with a pair, in either order. -/
theorem behind_cons_inv (c : X ≫ A ≅ A₁ ≫ X) (k : X ≫ P ≅ P₁ ≫ X) (c' : X' ≫ A' ≅ A₁' ≫ X')
    (k' : X' ≫ P' ≅ P₁' ≫ X') (Φ : K ≫ X' ≅ X ≫ F) (n : F ≫ A' ≅ A ≫ F)
    (n₁ : K ≫ A₁' ≅ A₁ ≫ K)
    (h : K ◁ c'.hom ≫ (BicatSquare.paste n₁ Φ).hom = (BicatSquare.paste Φ n).hom ≫ c.hom ▷ F)
    (τ : F ≫ P' ≫ d' ⟶ P ≫ d) :
    K ◁ ((α_ (A₁' ≫ P₁') X' d').symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫
          whiskerRightIso c' P' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso A₁' k' ≪≫
          (α_ _ _ _).symm).symm d' ≪≫ α_ X' (A' ≫ P') d').hom ≫
      (α_ K X' _).inv ≫ Φ.hom ▷ ((A' ≫ P') ≫ d') ≫ (α_ X F ((A' ≫ P') ≫ d')).hom ≫
      X ◁ (F ◁ (α_ A' P' d').hom ≫ (α_ F A' (P' ≫ d')).inv ≫ n.hom ▷ (P' ≫ d') ≫
        (α_ A F (P' ≫ d')).hom ≫ A ◁ τ ≫ (α_ A P d).inv) ≫
      ((α_ (A₁ ≫ P₁) X d).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso c P ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso A₁ k ≪≫ (α_ _ _ _).symm).symm d ≪≫ α_ X (A ≫ P) d).inv =
    K ◁ (α_ A₁' P₁' (X' ≫ d')).hom ≫ (α_ K A₁' _).inv ≫ n₁.hom ▷ (P₁' ≫ X' ≫ d') ≫
      (α_ A₁ K (P₁' ≫ X' ≫ d')).hom ≫
      A₁ ◁ (K ◁ ((α_ P₁' X' d').symm ≪≫ whiskerRightIso k'.symm d' ≪≫ α_ X' P' d').hom ≫
        (α_ K X' _).inv ≫ Φ.hom ▷ (P' ≫ d') ≫ (α_ X F (P' ≫ d')).hom ≫ X ◁ τ ≫
        ((α_ P₁ X d).symm ≪≫ whiskerRightIso k.symm d ≪≫ α_ X P d).inv) ≫
      (α_ A₁ P₁ (X ≫ d)).inv := by
  have hz : K ◁ c'.inv ⊗≫ Φ.hom ▷ A' ⊗≫ X ◁ n.hom ⊗≫ c.hom ▷ F =
      𝟙 _ ⊗≫ n₁.hom ▷ X' ⊗≫ A₁ ◁ Φ.hom ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ (K ◁ c'.inv ≫ ((BicatSquare.paste Φ n).hom ≫ c.hom ▷ F)) := by
        simp only [BicatSquare.paste]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
      _ = 𝟙 _ ⊗≫ (BicatSquare.paste n₁ Φ).hom := by
        rw [← h]; simp
      _ = _ := by simp only [BicatSquare.paste]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (K ≫ A₁') ◁ k'.inv ▷ d' ⊗≫ K ◁ c'.inv ▷ (P' ≫ d') ⊗≫
          Φ.hom ▷ (A' ≫ P' ≫ d') ⊗≫ X ◁ n.hom ▷ (P' ≫ d') ⊗≫
            ((X ≫ A) ◁ τ ≫ c.hom ▷ (P ≫ d)) ⊗≫ A₁ ◁ k.hom ▷ d ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (K ≫ A₁') ◁ k'.inv ▷ d' ⊗≫
          (K ◁ c'.inv ⊗≫ Φ.hom ▷ A' ⊗≫ X ◁ n.hom ⊗≫ c.hom ▷ F) ▷ (P' ≫ d') ⊗≫
            (A₁ ≫ X) ◁ τ ⊗≫ A₁ ◁ k.hom ▷ d ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((K ≫ A₁') ◁ k'.inv ▷ d' ≫ n₁.hom ▷ ((X' ≫ P') ≫ d')) ⊗≫
          A₁ ◁ Φ.hom ▷ (P' ≫ d') ⊗≫ (A₁ ≫ X) ◁ τ ⊗≫ A₁ ◁ k.hom ▷ d ⊗≫ 𝟙 _ := by
      rw [hz]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The cell forward of carried pairs with one more. -/
theorem carried_cons_hom (n : F ≫ A' ≅ A ≫ F) (ns : F ≫ P' ≅ P ≫ F) (δ : d ⟶ F ≫ d') :
    (α_ A P d).hom ≫ A ◁ (P ◁ δ ≫ (α_ P F d').inv ≫ ns.inv ▷ d' ≫ (α_ F P' d').hom) ≫
        (α_ A F (P' ≫ d')).inv ≫ n.inv ▷ (P' ≫ d') ≫ (α_ F A' (P' ≫ d')).hom ≫
          F ◁ (α_ A' P' d').inv =
      (A ≫ P) ◁ δ ≫ (α_ (A ≫ P) F d').inv ≫
        ((α_ F A' P').symm ≪≫ whiskerRightIso n P' ≪≫ α_ A F P' ≪≫ whiskerLeftIso A ns ≪≫
          (α_ A P F).symm).inv ▷ d' ≫ (α_ F (A' ≫ P') d').hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The cell backward of carried pairs with one more. -/
theorem carried_cons_inv (n : F ≫ A' ≅ A ≫ F) (ns : F ≫ P' ≅ P ≫ F) (δ : F ≫ d' ⟶ d) :
    F ◁ (α_ A' P' d').hom ≫ (α_ F A' (P' ≫ d')).inv ≫ n.hom ▷ (P' ≫ d') ≫
        (α_ A F (P' ≫ d')).hom ≫
          A ◁ ((α_ F P' d').inv ≫ ns.hom ▷ d' ≫ (α_ P F d').hom ≫ P ◁ δ) ≫ (α_ A P d).inv =
      (α_ F (A' ≫ P') d').inv ≫
        ((α_ F A' P').symm ≪≫ whiskerRightIso n P' ≪≫ α_ A F P' ≪≫ whiskerLeftIso A ns ≪≫
          (α_ A P F).symm).hom ▷ d' ≫ (α_ (A ≫ P) F d').hom ≫ (A ≫ P) ◁ δ := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

end Cells

/-- A move with a further pair and colour is that with the further colour first. -/
theorem TailMove.behind_cons {q r : ℕ} (T : TailMove D q r) (a b : Fin q) :
    (T.cons a b).behind = T.behind.cons a.succ b.succ := by
  have hc : ∀ x : Fin q, BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj))
        (Forest.capHeadNat D.counit T.map.hom)) (T.map.carries x))
      (BicatSquare.paste (T.map.behind.carries x.succ) (Forest.capHeadNat D.counit T.map.hom))
      (Effect.colour.carries D x) (Effect.colour.carries D (T.map.toFun x)) := fun x =>
    Forest.isCompatible_capCarries D.counit (T.map.carries x)
  have h := isCompatible_pairPass (q := q + 1) (r := r + 1) (a := a.succ) (b := b.succ)
    (a' := (T.map.toFun a).succ) (b' := (T.map.toFun b).succ)
    (Φ := Forest.capHeadNat D.counit T.map.hom) (hc a) (hc b)
  simp only [BicatSquare.IsCompatible] at h
  obtain ⟨map, cups, source, target, hom, inv⟩ := T
  simp only [TailMove.behind, TailMove.cons, ColourMap.pairNat, tailBehind, capPairs] at h ⊢
  congr 1
  · exact behind_cons_hom _ _ _ _ _ _ _ h hom
  · exact behind_cons_inv _ _ _ _ _ _ _ h inv

variable (D) in
/-- A move given by a comparison of dropped colours has a further pair by carrying it. -/
theorem TailMove.ofDrop_cons (F : ColourMap D q r)
    (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)
    (δ : Forest.dropAll D.counit q ⟶ F.hom ≫ Forest.dropAll D.counit r)
    (δ' : F.hom ≫ Forest.dropAll D.counit r ⟶ Forest.dropAll D.counit q)
    (ps : List (Fin q × Fin q)) (a b : Fin q) :
    (TailMove.ofDrop D F h δ δ' ps).cons a b = TailMove.ofDrop D F h δ δ' ((a, b) :: ps) := by
  simp only [TailMove.ofDrop, TailMove.cons, ColourMap.pairsNat]
  congr 1
  · exact carried_cons_hom (F.pairNat a b) (F.pairsNat ps) δ
  · exact carried_cons_inv (F.pairNat a b) (F.pairsNat ps) δ'

/-- A move carrying further pairs, the head of the list the newest. -/
def TailMove.withPairs (T : TailMove D q r) : List (Fin q × Fin q) → TailMove D q r
  | [] => T
  | (a, b) :: ps => (T.withPairs ps).cons a b

variable (D) in
/-- A move given by a comparison of dropped colours carries pairs. -/
theorem TailMove.ofDrop_withPairs (F : ColourMap D q r)
    (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)
    (δ : Forest.dropAll D.counit q ⟶ F.hom ≫ Forest.dropAll D.counit r)
    (δ' : F.hom ≫ Forest.dropAll D.counit r ⟶ Forest.dropAll D.counit q) :
    ∀ ps, (TailMove.ofDrop D F h δ δ' []).withPairs ps = TailMove.ofDrop D F h δ δ' ps
  | [] => rfl
  | (a, b) :: ps => by
    rw [TailMove.withPairs, ofDrop_withPairs F h δ δ' ps, ofDrop_cons]

/-- A further colour passes further pairs. -/
theorem TailMove.behind_withPairs (T : TailMove D q r) :
    ∀ ps : List (Fin q × Fin q), (T.withPairs ps).behind =
      T.behind.withPairs (ps.map fun x => (x.1.succ, x.2.succ))
  | [] => rfl
  | (a, b) :: ps => by
    rw [TailMove.withPairs, behind_cons, behind_withPairs T ps, List.map_cons, TailMove.withPairs]

variable (D) in
/-- The moves which transpose, join or add colours, without pairs, also with further colours. -/
inductive IsBareMove : ∀ {q r : ℕ}, TailMove D q r → Prop
  /-- Two colours transposed. -/
  | transpose (q : ℕ) : IsBareMove (.transpose D q [])
  /-- Two colours joined. -/
  | join (q : ℕ) : IsBareMove (.join D q [])
  /-- A colour born. -/
  | birth (q : ℕ) : IsBareMove (.birth D q [])
  /-- A further colour. -/
  | behind {q r : ℕ} {T : TailMove D q r} : IsBareMove T → IsBareMove T.behind

/-- A move without pairs is one of colours. -/
theorem IsBareMove.isColourMove {T : TailMove D q r} (hT : IsBareMove D T) :
    IsColourMove D T := by
  induction hT with
  | transpose q => exact .transpose q []
  | join q => exact .join q []
  | birth q => exact .birth q []
  | behind _ ih => exact ih.behind

/-- A move without pairs has none. -/
theorem IsBareMove.source_eq {T : TailMove D q r} (hT : IsBareMove D T) : T.source = [] := by
  induction hT with
  | transpose | join | birth => rfl
  | behind _ ih => simp [TailMove.behind, ih]

/-- Every move of colours carries pairs along one without. -/
theorem IsColourMove.exists_bare {T : TailMove D q r} (hT : IsColourMove D T) :
    ∃ (T₀ : TailMove D q r) (ps : List (Fin q × Fin q)),
      IsBareMove D T₀ ∧ T = T₀.withPairs ps := by
  induction hT with
  | transpose q ps => exact ⟨_, ps, .transpose q, (TailMove.ofDrop_withPairs D _ _ _ _ ps).symm⟩
  | join q ps => exact ⟨_, ps, .join q, (TailMove.ofDrop_withPairs D _ _ _ _ ps).symm⟩
  | birth q ps => exact ⟨_, ps, .birth q, (TailMove.ofDrop_withPairs D _ _ _ _ ps).symm⟩
  | behind _ ih =>
    obtain ⟨T₀, ps, h₀, rfl⟩ := ih
    exact ⟨_, _, h₀.behind, T₀.behind_withPairs ps⟩
  | cons a b _ ih =>
    obtain ⟨T₀, ps, h₀, rfl⟩ := ih
    exact ⟨T₀, (a, b) :: ps, h₀, rfl⟩

end BordismPresentation.Push
