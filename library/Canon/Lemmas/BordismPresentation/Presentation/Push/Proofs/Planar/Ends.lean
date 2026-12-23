/-
The ends of the pairs of a state as letters in front of its letters.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Moves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.StateScan

/-!
# The ends of pairs

The pairs of a state are the scans of pair layers at the head, the oldest pair first, so the ends
of the pairs are letters in front of those of the state, the oldest pair leftmost, and the
automorphisms of the open forest of all these letters give automorphisms of the value.  Scanning a
further pair at the head keeps this.

## Main definitions

* `Push.endsList`, `Push.endsColouring`: the ends in front of the letters.
* `Push.endsMove`: the pairs as a move from the forest of all letters.
* `Push.endsHom`: automorphisms of that forest as automorphisms of the value.

## Main results

* `Push.endsHom_pair`: a pair scanned at the head is a newest pair.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest coevHead Layer)

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}

/-- The letters of a list with the ends of pairs in front, the oldest pair leftmost. -/
@[reducible]
def endsList : List (Fin q × Fin q) → List PUnit.{u + 1} → List PUnit.{u + 1}
  | [], L => L
  | _ :: ps, L => endsList ps (PUnit.unit :: PUnit.unit :: L)

/-- The colours of the ends and of the letters. -/
@[reducible]
def endsColouring : (ps : List (Fin q × Fin q)) → {L : List PUnit.{u + 1}} →
    NestColouring q L → NestColouring q (endsList ps L)
  | [], _, cs => cs
  | p :: ps, L, cs => endsColouring ps (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs)

/-- Pairs lead from the forest of the ends and the letters to the forest of the letters. -/
def endsMove : (ps : List (Fin q × Fin q)) → {L : List PUnit.{u + 1}} →
    (cs : NestColouring q L) →
      Move (Forest.openForest D.mul D.unit q (endsColouring ps cs))
        (Forest.openForest D.mul D.unit q cs ≫ pairsRun D ps)
  | [], L, _ => ⟨𝟙 (nest (letterValue D) L), λ_ _ ≪≫ (ρ_ _).symm⟩
  | p :: ps, L, cs =>
    (endsMove ps (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs)).comp
      ⟨coevHead (D.unit ≫ D.comul) (nest (letterValue D) L), (α_ _ _ _).symm ≪≫
        whiskerRightIso (Forest.pairCell (D.unit ≫ D.comul) p.1 p.2 cs) _ ≪≫ α_ _ _ _⟩

/-- Automorphisms of the forest of the ends and the letters, on the value of a state. -/
def endsHom (ps : List (Fin q × Fin q)) {L : List PUnit.{u + 1}} (cs : NestColouring q L) :
    Aut (Forest.openForest D.mul D.unit q (endsColouring ps cs)) →*
      Aut ((⟨q, cs, ps⟩ : State L).value D) :=
  (carryHom (α_ _ _ _)).comp ((afterHom _ (Forest.dropAll D.counit q)).comp
    (endsMove D ps cs).pull)

/-- A cell carried along a 1-cell and an isomorphic one, before a last 1-cell. -/
theorem pairConj {B : Type*} [Bicategory B] {A A' X U : B} {ℓ ℓ' : A ⟶ A'} (k : ℓ ≅ ℓ')
    {o : A' ⟶ X} {o' : A ⟶ X} {P : X ⟶ X} (c : ℓ' ≫ o ≅ o' ≫ P) (R : X ⟶ X) (E : X ⟶ U)
    (y : o ≫ R ⟶ o ≫ R) :
    (α_ o' (P ≫ R) E).inv ≫
        (((α_ ℓ' o R).symm ≪≫ whiskerRightIso c R ≪≫ α_ _ _ _).inv ≫ ℓ' ◁ y ≫
          ((α_ ℓ' o R).symm ≪≫ whiskerRightIso c R ≪≫ α_ _ _ _).hom) ▷ E ≫
        (α_ _ _ _).hom =
      ((α_ ℓ o (R ≫ E)).symm ≪≫ whiskerRightIso (whiskerRightIso k o ≪≫ c) (R ≫ E) ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso o' (α_ P R E).symm).inv ≫
        ℓ ◁ ((α_ o R E).inv ≫ y ▷ E ≫ (α_ _ _ _).hom) ≫
        ((α_ ℓ o (R ≫ E)).symm ≪≫ whiskerRightIso (whiskerRightIso k o ≪≫ c) (R ≫ E) ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso o' (α_ P R E).symm).hom := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, comp_whiskerRight,
    Category.assoc]
  symm
  calc _ = 𝟙 _ ⊗≫ c.inv ▷ (R ≫ E) ⊗≫
        (k.inv ▷ (o ≫ R ≫ E) ≫ ℓ ◁ ((α_ o R E).inv ≫ y ▷ E ≫ (α_ _ _ _).hom)) ≫
          k.hom ▷ (o ≫ R ≫ E) ⊗≫ c.hom ▷ (R ≫ E) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ c.inv ▷ (R ≫ E) ⊗≫ ℓ' ◁ ((α_ o R E).inv ≫ y ▷ E ≫ (α_ _ _ _).hom) ⊗≫
          ((k.inv ≫ k.hom) ▷ (o ≫ R ≫ E)) ⊗≫ c.hom ▷ (R ≫ E) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- **A pair scanned at the head is a newest pair.** -/
theorem endsHom_pair (p : Fin q × Fin q) (ps : List (Fin q × Fin q)) {L : List PUnit.{u + 1}}
    (cs : NestColouring q L)
    (x : Aut (Forest.openForest D.mul D.unit q (endsColouring (p :: ps) cs))) :
    (endsHom D (p :: ps) cs x).hom =
      (stateCell D (.of (.pair L)) ⟨q, (p.1, p.2, cs), ps⟩).inv ≫
        layerValue D (.pair L) ◁
          (endsHom D ps (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs) x).hom ≫
        (stateCell D (.of (.pair L)) ⟨q, (p.1, p.2, cs), ps⟩).hom := by
  let y := (endsMove D ps (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs)).pull x
  let ν : Move (Forest.openForest D.mul D.unit q (L := PUnit.unit :: PUnit.unit :: L)
      (p.1, p.2, cs) ≫ pairsRun D ps) (Forest.openForest D.mul D.unit q cs ≫
        pairsRun D (p :: ps)) :=
    ⟨coevHead (D.unit ≫ D.comul) (nest (letterValue D) L), (α_ _ _ _).symm ≪≫
      whiskerRightIso (Forest.pairCell (D.unit ≫ D.comul) p.1 p.2 cs) _ ≪≫ α_ _ _ _⟩
  have hx : (endsHom D (p :: ps) cs x).hom =
      (α_ _ _ _).inv ≫ (ν.pull y).hom ▷ Forest.dropAll D.counit q ≫ (α_ _ _ _).hom := by
    rw [← Move.pull_comp]
    rfl
  rw [hx]
  exact pairConj (pairLayerIso D L) (Forest.pairCell (D.unit ≫ D.comul) p.1 p.2 cs)
    (pairsRun D ps) (Forest.dropAll D.counit q) y.hom

end BordismPresentation.Push
