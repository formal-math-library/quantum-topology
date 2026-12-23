/-
The moves behind the ends on the values of states.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.OpenPlanar
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairInterchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.EndsMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.MoveComposites

/-!
# Behind the ends on values

The pairs of a state commute with moves of its letters.  So a move behind the ends is, after the
pairs are put in, the move in front of them, and an automorphism behind the ends is the same one
in front of them.

## Main results

* `Push.agrees_pairMove`: a move of letters passes a pair.
* `Push.endsMove_endsLift`, `Push.endsMove_endsBehind`: behind the ends on values.
* `Push.endsHom_endsBehind`, `Push.endsHom_twist`: on the values of states.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest coevHead coevHeadNat)

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

section Pair

open Canon.SymmetricMonoidalBicategoryData (tensorObj tensorHom tensorHom₂ compTensorLeft)

variable {M : Type*} [Bicategory M] [Canon.SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a} {n : ℕ}
  (k : Canon.SymmetricMonoidalBicategoryData.unit ⟶ tensorObj a a)

/-- A pair carries an automorphism behind its two letters in front of it. -/
theorem pairCell_behind (c d : Fin n) {L : List PUnit.{u + 1}} (cs : NestColouring n L)
    (y : Forest.openForest m i n cs ⟶ Forest.openForest m i n cs) :
    coevHead k (nest (Forest.letterObj a) L) ◁
        (tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ (𝟙 (𝟙 a)) y ▷ Forest.act m n d) ▷ Forest.act m n c) ≫
        (Forest.pairCell k c d cs).hom =
      (Forest.pairCell k c d cs).hom ≫ y ▷ Forest.pairAct m k c d := by
  have hn := Canon.SymmetricMonoidalBicategoryData.coevHeadNat_natural k y
  simp only [Canon.BicatSquare.IsNatural] at hn
  have hc := Canon.HomFunctor.compTensorLeft_natural_left a (tensorHom₂ (𝟙 (𝟙 a)) y)
    (Forest.act m n d)
  simp only [Forest.pairCell]
  generalize compTensorLeft a (tensorHom (𝟙 a) (Forest.openForest m i n cs))
    (Forest.act m n d) = C at hc ⊢
  generalize coevHeadNat k (Forest.openForest m i n cs) = E at hn ⊢
  generalize tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ (𝟙 (𝟙 a)) y ▷ Forest.act m n d) = w at hc ⊢
  generalize tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ (𝟙 (𝟙 a)) y) = y₂ at hn hc ⊢
  have hc' : w ≫ C.inv = C.inv ≫ y₂ ▷ _ := by
    rw [Iso.comp_inv_eq, Category.assoc, hc, Iso.inv_hom_id_assoc]
  have he : coevHead k (nest (Forest.letterObj a) L) ◁ y₂ ≫ E.inv =
      E.inv ≫ y ▷ coevHead k (Forest.slots a n) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hn]
    simp
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc, hc']
  calc
    _ = coevHead k (nest (Forest.letterObj a) L) ◁ C.inv ▷ Forest.act m n c ⊗≫
        (coevHead k (nest (Forest.letterObj a) L) ◁ y₂ ≫ E.inv) ▷
          (tensorHom (𝟙 a) (Forest.act m n d) ≫ Forest.act m n c) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [he]; bicategory

/-- A cell which carries one automorphism to another, in front of a 1-cell. -/
theorem pairConj_after {B : Type*} [Bicategory B] {Y W X Z : B} {k : Y ⟶ W} {g : W ⟶ X}
    {O : Y ⟶ X} {P : X ⟶ X} (δ : k ≫ g ≅ O ≫ P) (z : g ⟶ g) (y : O ⟶ O)
    (h : k ◁ z ≫ δ.hom = δ.hom ≫ y ▷ P) (R : X ⟶ Z) :
    ((α_ k g R).symm ≪≫ whiskerRightIso δ R ≪≫ α_ O P R).inv ≫ k ◁ (z ▷ R) ≫
        ((α_ k g R).symm ≪≫ whiskerRightIso δ R ≪≫ α_ O P R).hom = y ▷ (P ≫ R) := by
  rw [Iso.inv_comp_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h,
    comp_whiskerRight_assoc, associator_naturality_left]

/-- Without pairs a move passes. -/
theorem base_after {B : Type*} [Bicategory B] {Y Y' X : B} {f : Y ⟶ X} {f' : Y' ⟶ X}
    (g : Y' ⟶ Y) (j : g ≫ f ≅ f') (x : f ⟶ f) :
    (λ_ f' ≪≫ (ρ_ f').symm).inv ≫ 𝟙 Y' ◁ (j.inv ≫ g ◁ x ≫ j.hom) ≫
        (λ_ f' ≪≫ (ρ_ f').symm).hom =
      ((α_ g f (𝟙 X)).symm ≪≫ whiskerRightIso j (𝟙 X)).inv ≫
        g ◁ ((λ_ f ≪≫ (ρ_ f).symm).inv ≫ 𝟙 Y ◁ x ≫ (λ_ f ≪≫ (ρ_ f).symm).hom) ≫
          ((α_ g f (𝟙 X)).symm ≪≫ whiskerRightIso j (𝟙 X)).hom := by
  simp

/-- Without pairs an automorphism stays. -/
theorem base_behind {B : Type*} [Bicategory B] {Y X : B} {f : Y ⟶ X} (x : f ⟶ f) :
    (λ_ f ≪≫ (ρ_ f).symm).inv ≫ 𝟙 Y ◁ x ≫ (λ_ f ≪≫ (ρ_ f).symm).hom = x ▷ 𝟙 X := by
  simp

end Pair

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- A cell of a move past a letter, as a square with a letter in front. -/
theorem stepSquare_keep {L L' : List PUnit.{u + 1}} (x : Fin q) {cs : NestColouring q L}
    {cs' : NestColouring q L'}
    (ν : Move (Forest.openForest D.mul D.unit q cs') (Forest.openForest D.mul D.unit q cs)) :
    Forest.stepSquare (ν.iso ≪≫ (ρ_ _).symm) (Forest.Carries.id (Forest.act D.mul q x)) =
      (ν.lift (p := Forest.act D.mul q x)).iso ≪≫ (ρ_ _).symm :=
  (liftCellMap_eq_stepSquare (cs := cs') (cs' := cs) (Forest.Carries.id _)
    (ν.iso ≪≫ (ρ_ _).symm)).symm.trans (liftCellMap_keep x ν.iso)

/-- **A move of letters passes a pair.** -/
theorem agrees_pairMove {L L' : List PUnit.{u + 1}} (c d : Fin q) {cs : NestColouring q L}
    {cs' : NestColouring q L'}
    (ν : Move (Forest.openForest D.mul D.unit q cs') (Forest.openForest D.mul D.unit q cs)) :
    Move.Agrees
      ((ν.lift (p := Forest.act D.mul q d)).lift.comp
        ⟨coevHead (D.unit ≫ D.comul) (nest (letterValue D) L),
          Forest.pairCell (D.unit ≫ D.comul) c d cs⟩)
      ((Move.mk (coevHead (D.unit ≫ D.comul) (nest (letterValue D) L'))
          (Forest.pairCell (i := D.unit) (D.unit ≫ D.comul) c d cs')).comp
        (ν.after (Forest.pairAct D.mul (D.unit ≫ D.comul) c d))) := by
  refine Move.agrees_of_compatible (ν.lift (p := Forest.act D.mul q d)).lift.iso ν.iso _ _
    (coevHeadNat (D.unit ≫ D.comul) ν.map) ?_
  have k := Forest.isCompatible_pairCell (D.unit ≫ D.comul)
    (s := (ν.iso ≪≫ (ρ_ _).symm : Canon.BicatSquare (Forest.openForest D.mul D.unit q cs)
      (Forest.openForest D.mul D.unit q cs') ν.map (𝟙 _)))
    (Forest.Carries.id (Forest.act D.mul q c)) (Forest.Carries.id (Forest.act D.mul q d))
  have e := (congrArg (fun t => Forest.stepSquare t (Forest.Carries.id (Forest.act D.mul q c)))
    (stepSquare_keep d ν)).trans (stepSquare_keep (L := PUnit.unit :: L) (L' := PUnit.unit :: L')
      (cs := (d, cs)) (cs' := (d, cs')) c (ν.lift (p := Forest.act D.mul q d)))
  rw [pairSquare_id] at k
  exact (congrArg (fun t => Canon.BicatSquare.IsCompatible
    (Canon.BicatSquare.paste (coevHeadNat (D.unit ≫ D.comul) ν.map) t)
    (Canon.BicatSquare.paste (ν.iso ≪≫ (ρ_ _).symm) (Canon.BicatSquare.idSides _)) _ _) e).mp k

/-- **A move behind the ends is, on values, the move in front of the pairs.** -/
theorem endsMove_endsLift : ∀ (ps : List (Fin q × Fin q)) {L L' : List PUnit.{u + 1}}
    {cs : NestColouring q L} {cs' : NestColouring q L'}
    (ν : Move (Forest.openForest D.mul D.unit q cs') (Forest.openForest D.mul D.unit q cs))
    (x : Aut (Forest.openForest D.mul D.unit q (endsColouring ps cs'))),
    (endsMove D ps cs).pull ((endsLift D ps ν).pull x) =
      (ν.after (pairsRun D ps)).pull ((endsMove D ps cs').pull x)
  | [], L, L', cs, cs', ν, x => by
    refine Iso.ext ?_
    exact base_after _ _ _
  | p :: ps, L, L', cs, cs', ν, x => by
    have h := endsMove_endsLift ps (L := PUnit.unit :: PUnit.unit :: L)
      (L' := PUnit.unit :: PUnit.unit :: L') (cs := (p.1, p.2, cs)) (cs' := (p.1, p.2, cs'))
      ν.lift.lift x
    rw [endsMove, endsLift, Move.pull_comp, h, endsMove, Move.pull_comp]
    exact (agrees_pairMove p.1 p.2 ν).pull_after_square (pairsRun D ps) _

/-- **An automorphism behind the ends is, on values, the same in front of the pairs.** -/
theorem endsMove_endsBehind : ∀ (ps : List (Fin q × Fin q)) {L : List PUnit.{u + 1}}
    (cs : NestColouring q L) (y : Aut (Forest.openForest D.mul D.unit q cs)),
    (endsMove D ps cs).pull (endsBehind D ps cs y) = afterHom _ (pairsRun D ps) y
  | [], L, cs, y => by
    refine Iso.ext ?_
    exact base_behind _
  | p :: ps, L, cs, y => by
    have h := endsMove_endsBehind ps (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs)
      (behindLetter _ _ (behindLetter _ _ y))
    rw [endsMove, endsBehind, Move.pull_comp]
    refine (congrArg (Move.pull _) h).trans ?_
    refine Iso.ext ?_
    have hn := pairCell_behind (m := D.mul) (i := D.unit) (D.unit ≫ D.comul) p.1 p.2 cs y.hom
    exact pairConj_after _ _ _ hn (pairsRun D ps)

/-- **An automorphism behind the ends acts on the value of a state in front of its tail.** -/
theorem endsHom_endsBehind (ps : List (Fin q × Fin q)) {L : List PUnit.{u + 1}}
    (cs : NestColouring q L) (z : Aut (Forest.openForest D.mul D.unit q cs)) :
    (endsHom D ps cs (endsBehind D ps cs z)).hom = z.hom ▷ tail D ps := by
  have key : ∀ {B : Type u₁} [Bicategory.{w, v} B] {Y X Z W : B} {f : Y ⟶ X} (R : X ⟶ Z)
      (E : Z ⟶ W) (y : f ⟶ f), (α_ f R E).inv ≫ (y ▷ R) ▷ E ≫ (α_ f R E).hom = y ▷ (R ≫ E) :=
    fun R E y => by simp
  refine Eq.trans ?_ (key (pairsRun D ps) (Forest.dropAll D.counit q) z.hom)
  exact congrArg (fun x : Aut (Forest.openForest D.mul D.unit q cs ≫ pairsRun D ps) =>
    (α_ _ _ _).inv ≫ x.hom ▷ Forest.dropAll D.counit q ≫ (α_ _ _ _).hom)
    (endsMove_endsBehind ps cs z)

/-- The twist of the first letter acts on the value of a state as its twist cell. -/
theorem endsHom_twist {L : List PUnit.{u + 1}} (c : Fin q) (cs : NestColouring q L)
    (ps : List (Fin q × Fin q)) :
    (endsHom D ps (L := PUnit.unit :: L) (c, cs)
      (endsBehind D ps (L := PUnit.unit :: L) (c, cs)
        (letterLoop (Forest.act D.mul q c) (Forest.openForest D.mul D.unit q cs) D.twist))).hom =
      (twistCell D c cs ps).hom :=
  endsHom_endsBehind ps (L := PUnit.unit :: L) (c, cs) _

end BordismPresentation.Push
