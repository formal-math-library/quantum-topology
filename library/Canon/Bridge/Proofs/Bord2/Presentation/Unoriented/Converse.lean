/-
The relations of the unoriented bordism presentation give those of cusps and twists.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.CoherenceParagraphs
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.Relations

/-!
# From the relations of the bordism presentation to the presentation with twists

If the translated relations hold for an interpretation of the ten generators, the turned cusp is
the reflected one, up to the comparison of their zigzags, and the interpretation of cusps and
twists is reduced, so all relations of `Canon.Bord2.Unoriented.presentation` hold for it.

## Main results

* `Canon.Bridge.UnorientedDictionary.isReduced_ofPlain`.
* `Canon.Bridge.UnorientedDictionary.eval₂_cell_ofPlain`: the two readings of each generator
  agree.
-/

noncomputable section

open CategoryTheory Bicategory

namespace Canon.Bridge.UnorientedDictionary

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 Canon.Bord2.Unoriented
open Bordism (BordTwoGen₁)
open FurtherNotions.UnorientedBordism (Generator turnedCusp turnedCuspInv)

universe w v t

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {P : plainComputad.Interpretation M} (hP : PlainRelationsHold P)

/-- The value of a concatenation is the composite of the values. -/
theorem plain_append (P : plainComputad.Interpretation M)
    {a b : FreeMonoidalCategory PUnit.{2}} {f g h : BinarySentence BordTwoGen₁ a b}
    (q : Paragraph @Generator g h) (p : Paragraph @Generator f g) :
    P.eval₂ (plainParagraph (q.append p)) =
      P.eval₂ (plainParagraph p) ≫ P.eval₂ (plainParagraph q) :=
  toParagraph_append (P' := plainComputad.freePresentation) point elbow plainCell P q p

/-- The two ways to write the triangle of a unit and a counit on the first leg. -/
theorem leftTriangle_eq {B : Type*} [Bicategory B] {x y : B} (c : x ⟶ y) (e : y ⟶ x)
    (k : 𝟙 x ⟶ c ≫ e) (s : e ≫ c ⟶ 𝟙 y) :
    (λ_ c).inv ≫ k ▷ c ⊗≫ c ◁ s ≫ (ρ_ c).hom =
      ((((λ_ c).inv ≫ (k ▷ c ≫ (c ≫ e) ◁ 𝟙 c)) ≫ (α_ c e c).hom) ≫
        (𝟙 c ▷ (e ≫ c) ≫ c ◁ s)) ≫ (ρ_ c).hom := by
  bicategory

/-- The two ways to write the triangle of a unit and a counit on the second leg. -/
theorem rightTriangle_eq {B : Type*} [Bicategory B] {x y : B} (c : x ⟶ y) (e : y ⟶ x)
    (k : 𝟙 x ⟶ c ≫ e) (s : e ≫ c ⟶ 𝟙 y) :
    (ρ_ e).inv ≫ e ◁ k ⊗≫ s ▷ e ≫ (λ_ e).hom =
      ((((ρ_ e).inv ≫ (𝟙 e ▷ 𝟙 x ≫ e ◁ k)) ≫ (α_ e c e).inv) ≫
        (s ▷ e ≫ 𝟙 y ◁ 𝟙 e)) ≫ (λ_ e).hom := by
  bicategory

section Morse

include hP

/-- The circle born and removed by a saddle, on the coevaluation. -/
theorem cupSaddle_ofPlain : (cellsOf (ofPlain P)).cupSaddle = 𝟙 _ := by
  exact (leftTriangle_eq (plainCoev P) (plainEv P) _ _).trans (hP _ _ (Or.inl .birthSaddle))

/-- The circle born and removed by a saddle, on the evaluation. -/
theorem cupSaddleEv_ofPlain : (cellsOf (ofPlain P)).cupSaddleEv = 𝟙 _ := by
  exact (rightTriangle_eq (plainCoev P) (plainEv P) _ _).trans (hP _ _ (Or.inl .saddleBirth))

/-- The circle made by a saddle and removed, on the evaluation. -/
theorem saddleCapEv_ofPlain : (cellsOf (ofPlain P)).saddleCapEv = 𝟙 _ := by
  exact (leftTriangle_eq (plainEv P) (plainCoev P) _ _).trans (hP _ _ (Or.inl .cosaddleDeath))

/-- The circle made by a saddle and removed, on the coevaluation. -/
theorem saddleCap_ofPlain : (cellsOf (ofPlain P)).saddleCap = 𝟙 _ := by
  exact (rightTriangle_eq (plainEv P) (plainCoev P) _ _).trans (hP _ _ (Or.inl .deathCosaddle))

end Morse

section Twists

include hP

/-- The untwisting of the coevaluation squares to the syllepsis. -/
theorem coev_square :
    P.hom₂ PlainCell.symmetryR ▷ braiding (P.obj ()) (P.obj ()) ≫ P.hom₂ PlainCell.symmetryR =
      (coevBraidTwice (plainCoev P)).inv := by
  let c := plainCoev P
  let β := braiding (P.obj ()) (P.obj ())
  have h : (P.hom₂ PlainCell.symmetryR ▷ β ≫ c ◁ 𝟙 β) ≫ P.hom₂ PlainCell.symmetryR =
      ((α_ c β β).hom ≫ (𝟙 c ▷ (β ≫ β) ≫ c ◁ (syllepsis (P.obj ()) (P.obj ())).inv)) ≫
        (ρ_ c).hom := hP _ _ (Or.inr .squareR)
  simpa [coevBraidTwice, c, β] using h

/-- The untwisting of the evaluation squares to the syllepsis. -/
theorem ev_square :
    braiding (P.obj ()) (P.obj ()) ◁ P.hom₂ PlainCell.symmetryL ≫ P.hom₂ PlainCell.symmetryL =
      (evBraidTwice (plainEv P)).inv := by
  let e := plainEv P
  let β := braiding (P.obj ()) (P.obj ())
  have h : (𝟙 β ▷ (β ≫ e) ≫ β ◁ P.hom₂ PlainCell.symmetryL) ≫ P.hom₂ PlainCell.symmetryL =
      ((α_ β β e).inv ≫ ((syllepsis (P.obj ()) (P.obj ())).inv ▷ e ≫ 𝟙 _ ◁ 𝟙 e)) ≫
        (λ_ e).hom := hP _ _ (Or.inr .squareL)
  simpa [evBraidTwice, e, β] using h

/-- The cap does not see which elbow is untwisted. -/
theorem symmetryCap_ofPlain :
    plainCoev P ◁ P.hom₂ PlainCell.symmetryL ≫ P.hom₂ PlainCell.death =
      (α_ (plainCoev P) (braiding (P.obj ()) (P.obj ())) (plainEv P)).inv ≫
        P.hom₂ PlainCell.symmetryR ▷ plainEv P ≫ P.hom₂ PlainCell.death := by
  let c := plainCoev P
  let e := plainEv P
  let β := braiding (P.obj ()) (P.obj ())
  have h : (𝟙 c ▷ (β ≫ e) ≫ c ◁ P.hom₂ PlainCell.symmetryL) ≫ P.hom₂ PlainCell.death =
      ((α_ c β e).inv ≫ (P.hom₂ PlainCell.symmetryR ▷ e ≫ c ◁ 𝟙 e)) ≫
        P.hom₂ PlainCell.death := hP _ _ (Or.inr .deathSymmetry)
  simpa [c, e, β] using h

/-- The twist of the evaluation as an isomorphism. -/
abbrev evTurn : plainEv P ≅ braiding (P.obj ()) (P.obj ()) ≫ plainEv P :=
  ⟨P.hom₂ PlainCell.symmetryLInv, P.hom₂ PlainCell.symmetryL,
    hP _ _ (Or.inr .symmetryLSymmetryLInv), hP _ _ (Or.inr .symmetryLInvSymmetryL)⟩

/-- The twist of the coevaluation as an isomorphism. -/
abbrev coevTurn : plainCoev P ≅ plainCoev P ≫ braiding (P.obj ()) (P.obj ()) :=
  ⟨P.hom₂ PlainCell.symmetryRInv, P.hom₂ PlainCell.symmetryR,
    hP _ _ (Or.inr .symmetryRSymmetryRInv), hP _ _ (Or.inr .symmetryRInvSymmetryR)⟩

/-- The twist of the evaluation squares to the syllepsis. -/
theorem evTurn_twice :
    evTurn hP ≪≫ whiskerLeftIso (braiding (P.obj ()) (P.obj ())) (evTurn hP) =
      evBraidTwice (plainEv P) :=
  Iso.symm_eq_iff.1 (Iso.ext (ev_square hP))

/-- The twist of the coevaluation squares to the syllepsis. -/
theorem coevTurn_twice :
    coevTurn hP ≪≫ whiskerRightIso (coevTurn hP) (braiding (P.obj ()) (P.obj ())) =
      coevBraidTwice (plainCoev P) :=
  Iso.symm_eq_iff.1 (Iso.ext (coev_square hP))

/-- The cusps as an isomorphism. -/
abbrev cuspIso : zigzagFst (plainEv P) (plainCoev P) ≅ 𝟙 (P.obj ()) :=
  (rebracket _ _ _ _ _).symm ≪≫ ⟨P.hom₂ PlainCell.cusp, P.hom₂ PlainCell.cuspInv,
    hP _ _ (Or.inl .cuspInvCusp), hP _ _ (Or.inl .cuspCuspInv)⟩

end Twists

section Reflected

/-- Changing both elbows of a first zigzag bracketed from the left is changing those of the zigzag,
up to the rebracketing. -/
theorem untwist_eq {x : M} {e e₁ : tensorObj x x ⟶ unit} {c c₁ : unit ⟶ tensorObj x x}
    (i : e ≅ e₁) (j : c ≅ c₁) :
    let r := (SymmetricMonoidalBicategoryData.rightUnitor x).hom
    let l := (SymmetricMonoidalBicategoryData.leftUnitor x).hom
    let α := (SymmetricMonoidalBicategoryData.associator x x x).inv
    (((𝟙 r ▷ tensorHom (𝟙 x) c ≫ r ◁ tensorHom₂ (𝟙 (𝟙 x)) j.hom) ▷ α ≫
            (r ≫ tensorHom (𝟙 x) c₁) ◁ 𝟙 α) ▷ tensorHom e (𝟙 x) ≫
          ((r ≫ tensorHom (𝟙 x) c₁) ≫ α) ◁ tensorHom₂ i.hom (𝟙 (𝟙 x))) ▷ l ≫
        (((r ≫ tensorHom (𝟙 x) c₁) ≫ α) ≫ tensorHom e₁ (𝟙 x)) ◁ 𝟙 l =
      (rebracket _ _ _ _ _).hom ≫ (zigzagFstCongr i j).hom ≫ (rebracket _ _ _ _ _).inv := by
  intro r l α
  simp only [zigzagFstCongr, rebracket, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- Turning back both elbows of a first zigzag is the comparison with the second zigzag, the twists
of its elbows and the flip. -/
theorem turnedZigzagIso_flip {x : M} {e : tensorObj x x ⟶ unit} {c : unit ⟶ tensorObj x x}
    {T : e ≅ braiding x x ≫ e} {C : c ≅ c ≫ braiding x x}
    (hT : T ≪≫ whiskerLeftIso (braiding x x) T = evBraidTwice e)
    (hC : C ≪≫ whiskerRightIso C (braiding x x) = coevBraidTwice c) :
    turnedZigzagIso e c ≪≫ zigzagSndCongr T C ≪≫ zigzagFlip e c =
      rebracket _ _ _ _ _ ≪≫ (zigzagFstCongr T C).symm := by
  have h : zigzagFlip e c ≪≫ zigzagFstCongr T C =
      zigzagSndCongr (whiskerLeftIso (braiding x x) T) (whiskerRightIso C (braiding x x)) ≪≫
        zigzagFlip (braiding x x ≫ e) (c ≫ braiding x x) := Iso.ext (zigzagFlip_natural T C)
  have h' := congrArg Iso.inv h
  simp only [Iso.trans_inv] at h'
  rw [turnedZigzagIso, ← hT, ← hC, zigzagSndCongr_trans]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← reassoc_of% h', Iso.inv_hom_id, Category.comp_id]

/-- The two halves of a change of both elbows of a second zigzag, and of its inverse. -/
theorem zigzagSndCongr_halves {x : M} {e e₁ : tensorObj x x ⟶ unit} {c c₁ : unit ⟶ tensorObj x x}
    (i : e ≅ e₁) (j : c ≅ c₁) :
    let l := (SymmetricMonoidalBicategoryData.leftUnitor x).inv
    let α := (SymmetricMonoidalBicategoryData.associator x x x).hom
    let r := (SymmetricMonoidalBicategoryData.rightUnitor x).inv
    (zigzagSndCongr i j).hom =
        l ◁ (tensorHom₂ j.hom (𝟙 (𝟙 x)) ▷ (α ≫ tensorHom (𝟙 x) e ≫ r)) ≫
          l ◁ (tensorHom c₁ (𝟙 x) ◁ (α ◁ (tensorHom₂ (𝟙 (𝟙 x)) i.hom ▷ r))) ∧
      (zigzagSndCongr i j).inv =
        l ◁ (tensorHom c₁ (𝟙 x) ◁ (α ◁ (tensorHom₂ (𝟙 (𝟙 x)) i.inv ▷ r))) ≫
          l ◁ (tensorHom₂ j.inv (𝟙 (𝟙 x)) ▷ (α ≫ tensorHom (𝟙 x) e ≫ r)) :=
  ⟨Bicategory.whiskerLeft_comp _ _ _, Bicategory.whiskerLeft_comp _ _ _⟩

include hP

/-- The reflected cusps are the cusps moved along the twists and the flip of the zigzag. -/
theorem reflected_ofPlain :
    let i := zigzagSndCongr (evTurn hP) (coevTurn hP) ≪≫ zigzagFlip _ _ ≪≫ cuspIso hP
    (cellsOf (ofPlain P)).cuspSnd.hom = i.hom ∧ (cellsOf (ofPlain P)).cuspSnd.inv = i.inv :=
  ⟨((congrArg (· ≫ _) (zigzagSndCongr_halves (evTurn hP) (coevTurn hP)).1).trans
      (Category.assoc _ _ _)).symm,
    ((congrArg (_ ≫ ·) (zigzagSndCongr_halves (evTurn hP) (coevTurn hP)).2).trans
      (Category.assoc _ _ _)).symm⟩

/-- The turned cusps are the reflected cusps, up to the comparison of their zigzags. -/
theorem turnedCusp_ofPlain :
    P.eval₂ (plainParagraph turnedCusp) =
        (turnedZigzagIso (plainEv P) (plainCoev P)).hom ≫ (cellsOf (ofPlain P)).cuspSnd.hom ∧
      P.eval₂ (plainParagraph turnedCuspInv) =
        (cellsOf (ofPlain P)).cuspSnd.inv ≫ (turnedZigzagIso (plainEv P) (plainCoev P)).inv := by
  let F := zigzagFstCongr (evTurn hP) (coevTurn hP)
  have h : turnedZigzagIso _ _ ≪≫ zigzagSndCongr (evTurn hP) (coevTurn hP) ≪≫ zigzagFlip _ _ ≪≫
      cuspIso hP = (rebracket _ _ _ _ _ ≪≫ F.symm) ≪≫ cuspIso hP := by
    rw [← turnedZigzagIso_flip (evTurn_twice hP) (coevTurn_twice hP)]
    simp only [Iso.trans_assoc]
  obtain ⟨h₁, h₂⟩ := reflected_ofPlain hP
  constructor
  · refine (congrArg (· ≫ P.hom₂ PlainCell.cusp)
      (untwist_eq (evTurn hP).symm (coevTurn hP).symm)).trans ?_
    rw [h₁, zigzagFstCongr_symm]
    refine Eq.trans ?_ (congrArg Iso.hom h).symm
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
      (Category.assoc _ _ _).symm
  · refine (congrArg (P.hom₂ PlainCell.cuspInv ≫ ·)
      (untwist_eq (evTurn hP) (coevTurn hP))).trans ?_
    rw [h₂]
    exact (Category.assoc _ _ _).symm.trans (congrArg Iso.inv h).symm

end Reflected

section Swallowtails

/-- A creation, a comparison and a cancellation that give the identity make a trivial
swallowtail. -/
theorem swallowtail_of_relation {x : M} {c : unit ⟶ tensorObj x x} {z z' w w' : x ⟶ x}
    (R : z ≅ z') (S : w ≅ w') (q : 𝟙 x ⟶ z') (p : w' ⟶ 𝟙 x)
    (F : c ≫ tensorHom z' (𝟙 x) ⟶ c ≫ tensorHom (𝟙 x) w')
    {q' : 𝟙 x ⟶ z} (hq : q' = q ≫ R.inv) {p' : w ⟶ 𝟙 x} (hp : p' = S.hom ≫ p)
    {F' : c ≫ tensorHom z (𝟙 x) ⟶ c ≫ tensorHom (𝟙 x) w}
    (hF : F' = c ◁ tensorHom₂ R.hom (𝟙 (𝟙 x)) ≫ F ≫ c ◁ tensorHom₂ (𝟙 (𝟙 x)) S.inv)
    (h : ((𝟙 c ▷ tensorHom (𝟙 x) (𝟙 x) ≫ c ◁ tensorHom₂ q' (𝟙 (𝟙 x))) ≫ F') ≫
        (𝟙 c ▷ tensorHom (𝟙 x) w ≫ c ◁ tensorHom₂ (𝟙 (𝟙 x)) p') = 𝟙 _) :
    (ρ_ c).inv ≫ c ◁ ((tensorId x x).inv ≫ tensorHom₂ q (𝟙 (𝟙 x))) ≫ F ≫
      c ◁ (tensorHom₂ (𝟙 (𝟙 x)) p ≫ (tensorId x x).hom) ≫ (ρ_ c).hom = 𝟙 c := by
  subst hq hp hF
  have e₁ : tensorHom₂ (q ≫ R.inv) (𝟙 (𝟙 x)) ≫ tensorHom₂ R.hom (𝟙 (𝟙 x)) =
      tensorHom₂ q (𝟙 (𝟙 x)) := by
    rw [← HomFunctor.tensorHom₂_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.comp_id]
  have e₂ : tensorHom₂ (𝟙 (𝟙 x)) S.inv ≫ tensorHom₂ (𝟙 (𝟙 x)) (S.hom ≫ p) =
      tensorHom₂ (𝟙 (𝟙 x)) p := by
    rw [← HomFunctor.tensorHom₂_comp, Iso.inv_hom_id_assoc, Category.comp_id]
  simp only [id_whiskerRight, Category.id_comp, Category.assoc] at h
  rw [← Bicategory.whiskerLeft_comp_assoc, e₁, ← Bicategory.whiskerLeft_comp, e₂] at h
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- A creation, a comparison and a cancellation that give the identity make a trivial swallowtail
on the evaluation. -/
theorem swallowtailEv_of_relation {x : M} {e : tensorObj x x ⟶ unit} {z z' w w' : x ⟶ x}
    (R : z ≅ z') (S : w ≅ w') (q : 𝟙 x ⟶ z') (p : w' ⟶ 𝟙 x)
    (F : tensorHom (𝟙 x) z' ≫ e ⟶ tensorHom w' (𝟙 x) ≫ e)
    {q' : 𝟙 x ⟶ z} (hq : q' = q ≫ R.inv) {p' : w ⟶ 𝟙 x} (hp : p' = S.hom ≫ p)
    {F' : tensorHom (𝟙 x) z ≫ e ⟶ tensorHom w (𝟙 x) ≫ e}
    (hF : F' = tensorHom₂ (𝟙 (𝟙 x)) R.hom ▷ e ≫ F ≫ tensorHom₂ S.inv (𝟙 (𝟙 x)) ▷ e)
    (h : ((tensorHom₂ (𝟙 (𝟙 x)) q' ▷ e ≫ tensorHom (𝟙 x) z ◁ 𝟙 e) ≫ F') ≫
        (tensorHom₂ p' (𝟙 (𝟙 x)) ▷ e ≫ tensorHom (𝟙 x) (𝟙 x) ◁ 𝟙 e) = 𝟙 _) :
    (λ_ e).inv ≫ ((tensorId x x).inv ≫ tensorHom₂ (𝟙 (𝟙 x)) q) ▷ e ≫ F ≫
      (tensorHom₂ p (𝟙 (𝟙 x)) ≫ (tensorId x x).hom) ▷ e ≫ (λ_ e).hom = 𝟙 e := by
  subst hq hp hF
  have e₁ : tensorHom₂ (𝟙 (𝟙 x)) (q ≫ R.inv) ≫ tensorHom₂ (𝟙 (𝟙 x)) R.hom =
      tensorHom₂ (𝟙 (𝟙 x)) q := by
    rw [← HomFunctor.tensorHom₂_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.comp_id]
  have e₂ : tensorHom₂ S.inv (𝟙 (𝟙 x)) ≫ tensorHom₂ (S.hom ≫ p) (𝟙 (𝟙 x)) =
      tensorHom₂ p (𝟙 (𝟙 x)) := by
    rw [← HomFunctor.tensorHom₂_comp, Iso.inv_hom_id_assoc, Category.comp_id]
  simp only [Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc] at h
  rw [← comp_whiskerRight_assoc, e₁, ← comp_whiskerRight, e₂] at h
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

include hP

/-- The permuted swallowtails. -/
theorem swallowtailRev_ofPlain :
    (cellsOf (ofPlain P)).swallowtailRev = 𝟙 _ ∧
      (cellsOf (ofPlain P)).swallowtailEvRev = 𝟙 _ := by
  obtain ⟨⟨φ, hφ, hv⟩, φ', hφ', hv'⟩ := exists_swallowtail_paragraphs (P := P)
  let x := P.obj ()
  let c := plainCoev P
  let e := plainEv P
  have hp : P.hom₂ PlainCell.cusp =
      (rebracket _ _ _ _ _).hom ≫ (cellsOf (ofPlain P)).cuspFst.hom :=
    (Iso.hom_inv_id_assoc _ _).symm
  let R₂ := turnedZigzagIso e c
  let R₁ := rebracket (SymmetricMonoidalBicategoryData.rightUnitor x).hom (tensorHom (𝟙 x) c)
    (SymmetricMonoidalBicategoryData.associator x x x).inv (tensorHom e (𝟙 x))
    (SymmetricMonoidalBicategoryData.leftUnitor x).hom
  exact ⟨swallowtail_of_relation R₂ R₁ _ _ _ (turnedCusp_ofPlain hP).2 hp hv
      ((congrArg (· ≫ _) (plain_append P φ _).symm).trans
        (hP _ _ (Or.inl (.swallowtailR φ hφ)))),
    swallowtailEv_of_relation R₂ R₁ _ _ _ (turnedCusp_ofPlain hP).2 hp hv'
      ((congrArg (· ≫ _) (plain_append P φ' _).symm).trans
        (hP _ _ (Or.inl (.swallowtailL φ' hφ'))))⟩

end Swallowtails

section Flip

/-- A comparison cancels between two cells. -/
theorem cancel_comparison {B : Type*} [Bicategory B] {a b c : B} {f g : a ⟶ c} {k : a ⟶ b}
    {i j l : b ⟶ c} (X : f ⟶ g) (Y : g ⟶ k ≫ j) (R : i ≅ j) (p : j ⟶ l) :
    (X ≫ Y ≫ k ◁ R.inv) ≫ (𝟙 k ▷ i ≫ k ◁ (R.hom ≫ p)) = (X ≫ Y) ≫ k ◁ p := by
  simp only [id_whiskerRight, Category.id_comp, Category.assoc, ← Bicategory.whiskerLeft_comp,
    Iso.inv_hom_id_assoc]

set_option maxHeartbeats 1000000 in
-- The two sides of the flip are long pastings.
/-- A relation between a cosaddle and a cancelled zigzag and a zigzag born and a saddle, with the
comparisons of the folds, is the reversed flip. -/
theorem flip_of_relation {x : M} {e : tensorObj x x ⟶ unit} {c : unit ⟶ tensorObj x x}
    (d : ElbowCells x x e c e c) (hs : d.saddle.hom = d.saddle'.hom) :
    let α := SymmetricMonoidalBicategoryData.associator x x x
    let I := tensorHom (𝟙 (tensorObj x x)) (𝟙 x)
    let J := tensorHom (e ≫ c) (𝟙 x)
    let S := tensorHom (𝟙 x) (e ≫ c)
    let T := tensorHom (𝟙 x) (𝟙 (tensorObj x x))
    let upC := (α.hom ≫ tensorHom (𝟙 x) e) ≫ (SymmetricMonoidalBicategoryData.rightUnitor x).inv
    let lowC := tensorHom e (𝟙 x) ≫ (SymmetricMonoidalBicategoryData.leftUnitor x).hom
    let R₁ := rebracket (SymmetricMonoidalBicategoryData.rightUnitor x).hom (tensorHom (𝟙 x) c)
      α.inv (tensorHom e (𝟙 x)) (SymmetricMonoidalBicategoryData.leftUnitor x).hom
    ∀ {q'} (_ : q' = d.cuspFst.inv ≫ R₁.inv) {z} (R₂ : z ≅ zigzagSnd e c) {p'}
      (_ : p' = R₂.hom ≫ d.cuspFst'.hom) {F} (_ : F = flipLast e c ≫ _ ◁ R₂.inv) {G}
      (_ : G = flipFirst e c),
    ((((tensorHom₂ d.saddle.inv (𝟙 (𝟙 x)) ▷ upC ≫ J ◁ 𝟙 upC) ▷ 𝟙 x ≫
          (J ≫ upC) ◁ 𝟙 (𝟙 x)) ≫ F) ≫
        (𝟙 ((α.hom ≫ (T ≫ α.inv)) ≫ lowC) ▷ z ≫ ((α.hom ≫ (T ≫ α.inv)) ≫ lowC) ◁ p') =
      ((𝟙 (I ≫ upC) ▷ 𝟙 x ≫ (I ≫ upC) ◁ q') ≫ G) ≫
        ((((𝟙 α.hom ▷ (S ≫ α.inv) ≫
          α.hom ◁ (tensorHom₂ (𝟙 (𝟙 x)) d.saddle.hom ▷ α.inv ≫ T ◁ 𝟙 α.inv)) ▷ lowC ≫
            (α.hom ≫ (T ≫ α.inv)) ◁ 𝟙 lowC) ▷ 𝟙 x ≫
          ((α.hom ≫ (T ≫ α.inv)) ≫ lowC) ◁ 𝟙 (𝟙 x)))) →
    d.flipCuspSaddleRev = d.flipSaddleCuspRev := by
  intro α I J S T upC lowC R₁ q' hq z R₂ p' hp F hF G hG h
  subst hq hp hF hG
  replace h := (cancel_comparison _ _ R₂ _).symm.trans h
  let A : ElbowCells.foldRight e ⟶ (I ≫ upC) ≫ 𝟙 x :=
    𝟙 (ElbowCells.foldRight e) ⊗≫ (tensorId (tensorObj x x) x).inv ▷ ElbowCells.foldRight e ⊗≫
      𝟙 ((I ≫ upC) ≫ 𝟙 x)
  let Y := α.unit.hom ▷ ElbowCells.foldLeft e ⊗≫
    (α.hom ◁ ((tensorId x (tensorObj x x)).inv ▷ α.inv)) ▷ ElbowCells.foldLeft e ⊗≫
      𝟙 ((α.hom ≫ (T ≫ α.inv)) ≫ lowC)
  let B : ((α.hom ≫ (T ≫ α.inv)) ≫ lowC) ≫ 𝟙 x ⟶ ElbowCells.foldLeft e :=
    𝟙 (((α.hom ≫ (T ≫ α.inv)) ≫ lowC) ≫ 𝟙 x) ⊗≫
      (α.hom ◁ ((tensorId x (tensorObj x x)).hom ▷ α.inv)) ▷ ElbowCells.foldLeft e ⊗≫
      α.unit.inv ▷ ElbowCells.foldLeft e ⊗≫ 𝟙 (ElbowCells.foldLeft e)
  calc d.flipCuspSaddleRev
      = 𝟙 _ ⊗≫ (𝟙 (tensorObj (tensorObj x x) x) ≫ ElbowCells.foldRight e) ◁ d.cuspFst.inv ⊗≫
          ((tensorId (tensorObj x x) x).inv ≫ (tensorId (tensorObj x x) x).hom) ▷
            (ElbowCells.foldRight e ≫ zigzagFst e c) ⊗≫
          (α.hom ≫ tensorHom (𝟙 x) e) ◁
            (SymmetricMonoidalBicategoryData.rightUnitor x).counit.hom ▷
              (tensorHom (𝟙 x) c ≫ α.inv ≫ ElbowCells.foldLeft e) ⊗≫
          α.hom ◁ ((compTensorLeft x e c).hom ≫ tensorHom₂ (𝟙 (𝟙 x)) d.saddle.hom ≫
            (tensorId x (tensorObj x x)).hom) ▷ (α.inv ≫ ElbowCells.foldLeft e) ⊗≫
          α.unit.inv ▷ ElbowCells.foldLeft e ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, hs]
        dsimp [A, B, Y, flipFirst, flipLast, R₁, rebracket, upC, lowC, α, I, J, S, T,
          ElbowCells.flipCuspSaddleRev, ElbowCells.flipSaddleCuspRev, zigzagFst, zigzagSnd]
        bicategory
    _ = 𝟙 _ ⊗≫ ((tensorId (tensorObj x x) x).inv ▷ ElbowCells.foldRight e ▷ 𝟙 x ≫
            (I ≫ ElbowCells.foldRight e) ◁ d.cuspFst.inv) ⊗≫
          (tensorId (tensorObj x x) x).hom ▷ (ElbowCells.foldRight e ≫ zigzagFst e c) ⊗≫
          (α.hom ≫ tensorHom (𝟙 x) e) ◁
            (SymmetricMonoidalBicategoryData.rightUnitor x).counit.hom ▷
              (tensorHom (𝟙 x) c ≫ α.inv ≫ ElbowCells.foldLeft e) ⊗≫
          α.hom ◁ ((compTensorLeft x e c).hom ≫ tensorHom₂ (𝟙 (𝟙 x)) d.saddle.hom ≫
            (tensorId x (tensorObj x x)).hom) ▷ (α.inv ≫ ElbowCells.foldLeft e) ⊗≫
          α.unit.inv ▷ ElbowCells.foldLeft e ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        dsimp [A, B, Y, flipFirst, flipLast, R₁, rebracket, upC, lowC, α, I, J, S, T,
          ElbowCells.flipCuspSaddleRev, ElbowCells.flipSaddleCuspRev, zigzagFst, zigzagSnd]
        bicategory
    _ = A ≫ (((𝟙 (I ≫ upC) ▷ 𝟙 x ≫ (I ≫ upC) ◁ (d.cuspFst.inv ≫ R₁.inv)) ≫ flipFirst e c) ≫
        ((((𝟙 α.hom ▷ (S ≫ α.inv) ≫
          α.hom ◁ (tensorHom₂ (𝟙 (𝟙 x)) d.saddle.hom ▷ α.inv ≫ T ◁ 𝟙 α.inv)) ▷ lowC ≫
            (α.hom ≫ (T ≫ α.inv)) ◁ 𝟙 lowC) ▷ 𝟙 x ≫
          ((α.hom ≫ (T ≫ α.inv)) ≫ lowC) ◁ 𝟙 (𝟙 x)))) ≫ B := by
        dsimp [A, B, Y, flipFirst, flipLast, R₁, rebracket, upC, lowC, α, I, J, S, T,
          ElbowCells.flipCuspSaddleRev, ElbowCells.flipSaddleCuspRev, zigzagFst, zigzagSnd]
        bicategory
    _ = A ≫ (((((tensorHom₂ d.saddle.inv (𝟙 (𝟙 x)) ▷ upC ≫ J ◁ 𝟙 upC) ▷ 𝟙 x ≫
          (J ≫ upC) ◁ 𝟙 (𝟙 x)) ≫ flipLast e c) ≫
        ((α.hom ≫ (T ≫ α.inv)) ≫ lowC) ◁ d.cuspFst'.hom)) ≫ B := by
        rw [h]
    _ = 𝟙 _ ⊗≫ ((tensorId (tensorObj x x) x).inv ≫ tensorHom₂ d.saddle.inv (𝟙 (𝟙 x)) ≫
          (compTensorRight e c x).inv) ▷ ElbowCells.foldRight e ⊗≫
        tensorHom e (𝟙 x) ◁ (SymmetricMonoidalBicategoryData.leftUnitor x).unit.hom ▷
          (tensorHom c (𝟙 x) ≫ ElbowCells.foldRight e) ⊗≫
        (Y ▷ zigzagSnd e c ≫ ((α.hom ≫ (T ≫ α.inv)) ≫ lowC) ◁ d.cuspFst'.hom) ≫ B := by
        dsimp [A, B, Y, flipFirst, flipLast, R₁, rebracket, upC, lowC, α, I, J, S, T,
          ElbowCells.flipCuspSaddleRev, ElbowCells.flipSaddleCuspRev, zigzagFst, zigzagSnd]
        bicategory
    _ = d.flipSaddleCuspRev ⊗≫
        α.unit.hom ▷ ElbowCells.foldLeft e ⊗≫
          (α.hom ◁ (((tensorId x (tensorObj x x)).inv ≫ (tensorId x (tensorObj x x)).hom) ▷
            α.inv)) ▷ ElbowCells.foldLeft e ⊗≫
        α.unit.inv ▷ ElbowCells.foldLeft e ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        dsimp [A, B, Y, flipFirst, flipLast, R₁, rebracket, upC, lowC, α, I, J, S, T,
          ElbowCells.flipCuspSaddleRev, ElbowCells.flipSaddleCuspRev, zigzagFst, zigzagSnd]
        bicategory
    _ = d.flipSaddleCuspRev ⊗≫ (α.unit.hom ≫ α.unit.inv) ▷ ElbowCells.foldLeft e ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]
        dsimp [A, B, Y, flipFirst, flipLast, R₁, rebracket, upC, lowC, α, I, J, S, T,
          ElbowCells.flipCuspSaddleRev, ElbowCells.flipSaddleCuspRev, zigzagFst, zigzagSnd]
        bicategory
    _ = d.flipSaddleCuspRev := by
        rw [Iso.hom_inv_id]
        dsimp [A, B, Y, flipFirst, flipLast, R₁, rebracket, upC, lowC, α, I, J, S, T,
          ElbowCells.flipCuspSaddleRev, ElbowCells.flipSaddleCuspRev, zigzagFst, zigzagSnd]
        bicategory

include hP

/-- The reversed cusp flip. -/
theorem flipRev_ofPlain :
    (cellsOf (ofPlain P)).flipCuspSaddleRev = (cellsOf (ofPlain P)).flipSaddleCuspRev := by
  obtain ⟨⟨φ, hφ, hv⟩, ψ, hψ, hw⟩ := exists_flip_paragraphs (P := P)
  have hp₁ : P.hom₂ PlainCell.cuspInv =
      (cellsOf (ofPlain P)).cuspFst.inv ≫ (rebracket _ _ _ _ _).inv :=
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
      (Category.comp_id _))).symm
  exact flip_of_relation (cellsOf (ofPlain P)) rfl hp₁ _ (turnedCusp_ofPlain hP).1 hv hw
    (((congrArg (· ≫ _) (plain_append P φ _).symm).trans
      (hP _ _ (Or.inl (.cuspFlipCap φ ψ hφ hψ)))).trans
        (congrArg (· ≫ _) (plain_append P ψ _)))

end Flip

section Reduced

/-- The two readings of each generator have the same value. -/
theorem eval₂_cell_ofPlain {a b : FreeMonoidalCategory PUnit.{2}}
    {f g : BinarySentence BordTwoGen₁ a b} (η : Generator f g) :
    HEq ((ofPlain P).eval₂ (cell η)) (P.eval₂ (plainCell η)) := by
  obtain ⟨h₁, h₂⟩ := eval₂_cell_cusp (ofPlain P)
  cases η with
  | cusp => exact heq_of_eq (h₁.trans (Iso.hom_inv_id_assoc _ _))
  | cuspInv =>
    exact heq_of_eq (h₂.trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))))
  | _ => exact HEq.rfl

include hP

/-- The interpretation of cusps and twists is reduced. -/
theorem isReduced_ofPlain : IsReduced (ofPlain P) where
  cupSaddle := cupSaddle_ofPlain hP
  cupSaddleEv := cupSaddleEv_ofPlain hP
  saddleCap := saddleCap_ofPlain hP
  saddleCapEv := saddleCapEv_ofPlain hP
  cusp_hom_inv := (cuspIso hP).hom_inv_id
  cusp_inv_hom := (cuspIso hP).inv_hom_id
  evTwist_untwist := (evTurn hP).hom_inv_id
  evUntwist_twist := (evTurn hP).inv_hom_id
  coevTwist_untwist := (coevTurn hP).hom_inv_id
  coevUntwist_twist := (coevTurn hP).inv_hom_id
  evTwistTwice := congrArg Iso.hom (evTurn_twice hP)
  coevTwistTwice := congrArg Iso.hom (coevTurn_twice hP)
  symmetryCap := symmetryCap_ofPlain hP
  swallowtailRev := (swallowtailRev_ofPlain hP).1
  swallowtailEvRev := (swallowtailRev_ofPlain hP).2
  flipRev := flipRev_ofPlain hP

end Reduced

end Canon.Bridge.UnorientedDictionary
