import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.FoldIso
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetCells
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.MorseCells
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.OrientedModel
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The two adjoints of the framed evaluation

The birth and the saddle of the elbows folded with `k = 1` make `evLeft` a left adjoint of the
evaluation, and the saddle and the death folded with `k = -1` make `evRight` a right adjoint. In
each triangle the composite is a class from an elbow to itself whose oriented class is one of the
cancellations of a circle with a saddle, hence the identity, and so it is the identity.

## Main definitions

* `CobordismLow.FramedModel.adjLeft`: `evLeft ⊣ ev`.
* `CobordismLow.FramedModel.adjRight`: `ev ⊣ evRight`.
-/

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

namespace FramedTwoCell

variable {X Y Z : FramedPoints}

/-- The oriented class of a whiskering on the left. -/
theorem oriented_whiskerLeft (L : X ⟶ Y) {A B : Y ⟶ Z} (x : A ⟶ B) :
    FramedTwoCell.oriented (L ◁ x) = eqToHom (FramedBordism.oriented_comp L A) ≫
      Canon.TwoCell.hcomp (𝟙 (FramedBordism.oriented L)) (FramedTwoCell.oriented x) ≫
        eqToHom (FramedBordism.oriented_comp L B).symm := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isWhiskerLeft L S
  exact (congrArg FramedTwoCell.oriented (whiskerLeft_mk hU)).trans (oriented_isWhiskerLeft hU)

/-- The oriented class of a whiskering on the right. -/
theorem oriented_whiskerRight {A B : X ⟶ Y} (x : A ⟶ B) (L : Y ⟶ Z) :
    FramedTwoCell.oriented (x ▷ L) = eqToHom (FramedBordism.oriented_comp A L) ≫
      Canon.TwoCell.hcomp (FramedTwoCell.oriented x) (𝟙 (FramedBordism.oriented L)) ≫
        eqToHom (FramedBordism.oriented_comp B L).symm := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isWhiskerRight S L
  exact (congrArg FramedTwoCell.oriented (whiskerRight_mk hU)).trans (oriented_isWhiskerRight hU)

end FramedTwoCell

section Heq

variable {B : Type*} [Bicategory B] {a a' b b' c c' : B}

/-- Heterogeneously equal 2-cells whiskered on the right stay so. -/
theorem heq_whiskerRight (ha : a = a') (hb : b = b') (hc : c = c') {f g : a ⟶ b}
    {f' g' : a' ⟶ b'} {h : b ⟶ c} {h' : b' ⟶ c'} (hf : HEq f f') (hg : HEq g g') (hh : HEq h h')
    {η : f ⟶ g} {η' : f' ⟶ g'} (hη : HEq η η') : HEq (η ▷ h) (η' ▷ h') := by
  subst ha hb hc hf hg hh hη
  rfl

/-- Heterogeneously equal 2-cells whiskered on the left stay so. -/
theorem heq_whiskerLeft (ha : a = a') (hb : b = b') (hc : c = c') {h : a ⟶ b} {h' : a' ⟶ b'}
    {f g : b ⟶ c} {f' g' : b' ⟶ c'} (hh : HEq h h') (hf : HEq f f') (hg : HEq g g')
    {η : f ⟶ g} {η' : f' ⟶ g'} (hη : HEq η η') : HEq (h ◁ η) (h' ◁ η') := by
  subst ha hb hc hh hf hg hη
  rfl

/-- Heterogeneously equal 1-morphisms compose to heterogeneously equal ones. -/
theorem heq_comp_hom (ha : a = a') (hb : b = b') (hc : c = c') {f : a ⟶ b} {f' : a' ⟶ b'}
    {g : b ⟶ c} {g' : b' ⟶ c'} (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst ha hb hc hf hg
  rfl

/-- A chain of two 2-cells and identifications is an identity if one with heterogeneously equal
parts is. -/
theorem chain_eq_id (ha : a = a') (hb : b = b') {c₀ u₀ u₁ v₀ v₁ : a ⟶ b}
    {c₀' u₀' u₁' v₀' v₁' : a' ⟶ b'} (hc : HEq c₀ c₀') (h₀ : HEq u₀ u₀') (h₁ : HEq u₁ u₁')
    (h₂ : HEq v₀ v₀') (h₃ : HEq v₁ v₁') {u : u₀ ⟶ u₁} {v : v₀ ⟶ v₁} {u' : u₀' ⟶ u₁'}
    {v' : v₀' ⟶ v₁'} (hu : HEq u u') (hv : HEq v v') (p : c₀ = u₀) (q : u₁ = v₀) (r : v₁ = c₀)
    {p' : c₀' = u₀'} {q' : u₁' = v₀'} {r' : v₁' = c₀'}
    (h : eqToHom p' ≫ u' ≫ eqToHom q' ≫ v' ≫ eqToHom r' = 𝟙 c₀') :
    eqToHom p ≫ u ≫ eqToHom q ≫ v ≫ eqToHom r = 𝟙 c₀ := by
  subst ha hb hc h₀ h₁ h₂ h₃ hu hv
  exact h

end Heq

namespace FramedModel

open Canon Canon.Bord2

/-- Bordisms between equal objects with one length and one curve are heterogeneously equal. -/
theorem heq_bordism {X X' Y Y' : BordismPoints ℤˣ} (hX : X = X') (hY : Y = Y')
    {A : MooreBordism X Y} {A' : MooreBordism X' Y'} (hl : A.length = A'.length)
    (h : A.toSubmanifold = A'.toSubmanifold) : HEq A A' := by
  subst hX hY
  exact heq_of_eq (MooreBordism.ext hl h)

/-- Classes of 2-bordisms with one surface between heterogeneously equal bordisms are
heterogeneously equal. -/
theorem heq_mk {X X' Y Y' : BordismPoints ℤˣ} (hX : X = X') (hY : Y = Y')
    {A B : MooreBordism X Y} {A' B' : MooreBordism X' Y'} (hA : HEq A A') (hB : HEq B B')
    {S : TwoBordism A B} {T : TwoBordism A' B'} (h : S.toSubmanifold = T.toSubmanifold) :
    HEq (TwoCell.mk S) (TwoCell.mk T) := by
  subst hX hY hA hB
  exact heq_of_eq (congrArg TwoCell.mk (TwoBordism.ext h))

/-- The evaluation underlies the oriented evaluation. -/
theorem heq_oriented_ev : HEq ev.oriented (evaluation (1 : ℤˣ)) :=
  heq_bordism orientedPoints_pairEnd FramedPoints.orientedPoints_empty rfl
    toSubmanifold_oriented_ev

/-- A folded evaluation underlies the oriented evaluation. -/
theorem heq_oriented_evFold (k : ℤˣ) : HEq (evFold k).oriented (evaluation (1 : ℤˣ)) :=
  heq_bordism orientedPoints_pairEnd FramedPoints.orientedPoints_empty rfl
    (toSubmanifold_oriented_evFold k)

/-- A folded coevaluation underlies the oriented coevaluation. -/
theorem heq_oriented_coevFold (k : ℤˣ) : HEq (coevFold k).oriented (coevaluation (1 : ℤˣ)) :=
  heq_bordism FramedPoints.orientedPoints_empty orientedPoints_pairEnd rfl
    (toSubmanifold_oriented_coevFold k)

/-- The identity of the empty set underlies the oriented one. -/
theorem heq_oriented_id_empty : HEq (FramedBordism.id FramedPoints.empty).oriented
    (𝟙 (BordismPoints.empty : BordismPoints ℤˣ)) := by
  rw [FramedBordism.oriented_id]
  exact congr_arg_heq (fun X ↦ MooreBordism.id X) FramedPoints.orientedPoints_empty

/-- The identity of the pair underlies the oriented one. -/
theorem heq_oriented_id_pairEnd : HEq (FramedBordism.id pairEnd).oriented
    (𝟙 (pairPoints (1 : ℤˣ))) := by
  rw [FramedBordism.oriented_id]
  exact congr_arg_heq (fun X ↦ MooreBordism.id X) orientedPoints_pairEnd

/-- A folded coevaluation followed by an evaluation underlies the oriented circle. -/
theorem heq_oriented_comp_circle {e : FramedBordism pairEnd FramedPoints.empty} (k : ℤˣ)
    (he : HEq e.oriented (evaluation (1 : ℤˣ))) :
    HEq ((coevFold k).comp e).oriented (coevHom (1 : ℤˣ) ≫ evHom 1) := by
  rw [FramedBordism.oriented_comp]
  exact heq_comp_hom (B := BordismPoints ℤˣ) FramedPoints.orientedPoints_empty
    orientedPoints_pairEnd FramedPoints.orientedPoints_empty (heq_oriented_coevFold k) he

/-- An evaluation followed by a folded coevaluation underlies the oriented pair of elbows. -/
theorem heq_oriented_comp_elbows {e : FramedBordism pairEnd FramedPoints.empty} (k : ℤˣ)
    (he : HEq e.oriented (evaluation (1 : ℤˣ))) :
    HEq (e.comp (coevFold k)).oriented (evHom (1 : ℤˣ) ≫ coevHom 1) := by
  rw [FramedBordism.oriented_comp]
  exact heq_comp_hom (B := BordismPoints ℤˣ) orientedPoints_pairEnd
    FramedPoints.orientedPoints_empty orientedPoints_pairEnd he (heq_oriented_coevFold k)

/-- The birth underlies the oriented birth of a circle. -/
theorem heq_oriented_birth :
    HEq (FramedTwoCell.mk birth).oriented (circleBirth (1 : ℤˣ)) := by
  refine HEq.trans ?_ ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  exact heq_mk FramedPoints.orientedPoints_empty FramedPoints.orientedPoints_empty
    (heq_oriented_id_empty.trans (heq_of_eq (emptyId_bordism 1).symm))
    ((heq_oriented_comp_circle 1 (heq_oriented_evFold 1)).trans
      (heq_of_eq (coevaluation_comp_evaluation 1))) toSubmanifold_oriented_birth

/-- The death underlies the oriented death of a circle. -/
theorem heq_oriented_death :
    HEq (FramedTwoCell.mk death).oriented (circleDeath (1 : ℤˣ)) := by
  refine HEq.trans ?_ ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  exact heq_mk FramedPoints.orientedPoints_empty FramedPoints.orientedPoints_empty
    ((heq_oriented_comp_circle (-1) (heq_oriented_evFold (-1))).trans
      (heq_of_eq (coevaluation_comp_evaluation 1)))
    (heq_oriented_id_empty.trans (heq_of_eq (emptyId_bordism 1).symm))
    toSubmanifold_oriented_death

/-- The split underlies the oriented saddle. -/
theorem heq_oriented_split :
    HEq (FramedTwoCell.mk split).oriented (saddlePair (1 : ℤˣ)).hom := by
  refine HEq.trans ?_ ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  exact heq_mk orientedPoints_pairEnd orientedPoints_pairEnd
    ((heq_oriented_comp_elbows 1 (heq_oriented_evFold 1)).trans
      (heq_of_eq (evaluation_comp_coevaluation 1)))
    (heq_oriented_id_pairEnd.trans (heq_of_eq (pairId_bordism 1).symm))
    toSubmanifold_oriented_split

/-- The merge underlies the inverse direction of the oriented saddle. -/
theorem heq_oriented_merge :
    HEq (FramedTwoCell.mk merge).oriented (saddlePair (1 : ℤˣ)).inv := by
  refine HEq.trans ?_ ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  exact heq_mk orientedPoints_pairEnd orientedPoints_pairEnd
    (heq_oriented_id_pairEnd.trans (heq_of_eq (pairId_bordism 1).symm))
    ((heq_oriented_comp_elbows (-1) (heq_oriented_evFold (-1))).trans
      (heq_of_eq (evaluation_comp_coevaluation 1))) toSubmanifold_oriented_merge

/-- The isomorphism of the evaluation with the folded one. -/
def evFoldIso (k : ℤˣ) : ev ≅ evFold k := (exists_evFoldIso k).choose

/-- The evaluation and a folded one underlie one oriented bordism. -/
theorem oriented_evFold_eq (k : ℤˣ) : ev.oriented = (evFold k).oriented :=
  (isTurningAngle_evFold k).oriented_eq rfl

/-- The turning into a folded evaluation underlies an identification. -/
theorem oriented_evFoldIso_hom (k : ℤˣ) :
    FramedTwoCell.oriented (evFoldIso k).hom = eqToHom (oriented_evFold_eq k) :=
  (exists_evFoldIso k).choose_spec

/-- The turning out of a folded evaluation underlies an identification. -/
theorem oriented_evFoldIso_inv (k : ℤˣ) :
    FramedTwoCell.oriented (evFoldIso k).inv = eqToHom (oriented_evFold_eq k).symm := by
  have h : (orientedFunctor _ _).mapIso (evFoldIso k) = eqToIso (oriented_evFold_eq k) :=
    Iso.ext (oriented_evFoldIso_hom k)
  exact congrArg Iso.inv h

/-- The evaluation as a 1-morphism of the framed bicategory. -/
abbrev evArrow : pairEnd ⟶ FramedPoints.empty := ev

/-- The folded evaluation as a 1-morphism of the framed bicategory. -/
abbrev evFoldArrow (k : ℤˣ) : pairEnd ⟶ FramedPoints.empty := evFold k

/-- The folded coevaluation as a 1-morphism of the framed bicategory. -/
abbrev coevFoldArrow (k : ℤˣ) : FramedPoints.empty ⟶ pairEnd := coevFold k

/-- The birth as a 2-morphism. -/
abbrev birthCell : 𝟙 FramedPoints.empty ⟶ coevFoldArrow 1 ≫ evFoldArrow 1 := FramedTwoCell.mk birth

/-- The death as a 2-morphism. -/
abbrev deathCell : coevFoldArrow (-1) ≫ evFoldArrow (-1) ⟶ 𝟙 FramedPoints.empty :=
  FramedTwoCell.mk death

/-- The saddle to two strands as a 2-morphism. -/
abbrev splitCell : evFoldArrow 1 ≫ coevFoldArrow 1 ⟶ 𝟙 pairEnd := FramedTwoCell.mk split

/-- The saddle to two elbows as a 2-morphism. -/
abbrev mergeCell : 𝟙 pairEnd ⟶ evFoldArrow (-1) ≫ coevFoldArrow (-1) := FramedTwoCell.mk merge

/-- The unit of `evLeft ⊣ ev`: a birth. -/
def leftUnit : 𝟙 FramedPoints.empty ⟶ coevFoldArrow 1 ≫ evArrow :=
  birthCell ≫ coevFoldArrow 1 ◁ (evFoldIso 1).inv

/-- The counit of `evLeft ⊣ ev`: a saddle. -/
def leftCounit : evArrow ≫ coevFoldArrow 1 ⟶ 𝟙 pairEnd :=
  (evFoldIso 1).hom ▷ coevFoldArrow 1 ≫ splitCell

/-- The unit of `ev ⊣ evRight`: a saddle. -/
def rightUnit : 𝟙 pairEnd ⟶ evArrow ≫ coevFoldArrow (-1) :=
  mergeCell ≫ (evFoldIso (-1)).inv ▷ coevFoldArrow (-1)

/-- The counit of `ev ⊣ evRight`: a death. -/
def rightCounit : coevFoldArrow (-1) ≫ evArrow ⟶ 𝟙 FramedPoints.empty :=
  coevFoldArrow (-1) ◁ (evFoldIso (-1)).hom ≫ deathCell

/-- A class with the oriented class of an identification stays so whiskered on the left. -/
theorem oriented_whiskerLeft_eqToHom {X Y Z : FramedPoints} (L : X ⟶ Y) {A B : Y ⟶ Z} (x : A ⟶ B)
    (h : FramedBordism.oriented A = FramedBordism.oriented B)
    (hx : FramedTwoCell.oriented x = eqToHom h) :
    FramedTwoCell.oriented (L ◁ x) = eqToHom (by rw [show L ≫ A = FramedBordism.comp L A from rfl,
      show L ≫ B = FramedBordism.comp L B from rfl, FramedBordism.oriented_comp,
      FramedBordism.oriented_comp, h]) := by
  rw [FramedTwoCell.oriented_whiskerLeft, hx]
  refine (congrArg (fun η ↦ eqToHom _ ≫ η ≫ eqToHom _)
    (Bicategory.whiskerLeft_eqToHom (B := BordismPoints ℤˣ) (FramedBordism.oriented L) h)).trans ?_
  erw [eqToHom_trans, eqToHom_trans]

/-- A class with the oriented class of an identification stays so whiskered on the right. -/
theorem oriented_whiskerRight_eqToHom {X Y Z : FramedPoints} {A B : X ⟶ Y} (x : A ⟶ B)
    (L : Y ⟶ Z) (h : FramedBordism.oriented A = FramedBordism.oriented B)
    (hx : FramedTwoCell.oriented x = eqToHom h) :
    FramedTwoCell.oriented (x ▷ L) = eqToHom (by rw [show A ≫ L = FramedBordism.comp A L from rfl,
      show B ≫ L = FramedBordism.comp B L from rfl, FramedBordism.oriented_comp,
      FramedBordism.oriented_comp, h]) := by
  rw [FramedTwoCell.oriented_whiskerRight, hx]
  refine (congrArg (fun η ↦ eqToHom _ ≫ η ≫ eqToHom _)
    (Bicategory.eqToHom_whiskerRight (B := BordismPoints ℤˣ) h (FramedBordism.oriented L))).trans ?_
  erw [eqToHom_trans, eqToHom_trans]

/-- The unit on the left underlies the birth of a circle. -/
theorem heq_oriented_leftUnit :
    HEq (FramedTwoCell.oriented leftUnit) (circleBirth (1 : ℤˣ)) := by
  rw [leftUnit, ← orientedFunctor_map, Functor.map_comp, orientedFunctor_map, orientedFunctor_map,
    oriented_whiskerLeft_eqToHom _ _ _ (oriented_evFoldIso_inv 1)]
  exact (comp_eqToHom_heq _ _).trans heq_oriented_birth

/-- The counit on the left underlies a saddle. -/
theorem heq_oriented_leftCounit :
    HEq (FramedTwoCell.oriented leftCounit) (saddlePair (1 : ℤˣ)).hom := by
  rw [leftCounit, ← orientedFunctor_map, Functor.map_comp, orientedFunctor_map,
    orientedFunctor_map, oriented_whiskerRight_eqToHom _ _ _ (oriented_evFoldIso_hom 1)]
  exact (eqToHom_comp_heq _ _).trans heq_oriented_split

/-- The unit on the right underlies a saddle. -/
theorem heq_oriented_rightUnit :
    HEq (FramedTwoCell.oriented rightUnit) (saddlePair (1 : ℤˣ)).inv := by
  rw [rightUnit, ← orientedFunctor_map, Functor.map_comp, orientedFunctor_map, orientedFunctor_map,
    oriented_whiskerRight_eqToHom _ _ _ (oriented_evFoldIso_inv (-1))]
  exact (comp_eqToHom_heq _ _).trans heq_oriented_merge

/-- The counit on the right underlies the death of a circle. -/
theorem heq_oriented_rightCounit :
    HEq (FramedTwoCell.oriented rightCounit) (circleDeath (1 : ℤˣ)) := by
  rw [rightCounit, ← orientedFunctor_map, Functor.map_comp, orientedFunctor_map,
    orientedFunctor_map, oriented_whiskerLeft_eqToHom _ _ _ (oriented_evFoldIso_hom (-1))]
  exact (eqToHom_comp_heq _ _).trans heq_oriented_death

/-- The oriented class of a chain of two classes and identifications. -/
theorem oriented_chain {X Y : FramedPoints} {c u₀ u₁ v₀ v₁ : X ⟶ Y} (u : u₀ ⟶ u₁) (v : v₀ ⟶ v₁)
    (p : c = u₀) (q : u₁ = v₀) (r : v₁ = c) :
    FramedTwoCell.oriented (eqToHom p ≫ u ≫ eqToHom q ≫ v ≫ eqToHom r) =
      eqToHom (congrArg FramedBordism.oriented p) ≫ FramedTwoCell.oriented u ≫
        eqToHom (congrArg FramedBordism.oriented q) ≫ FramedTwoCell.oriented v ≫
          eqToHom (congrArg FramedBordism.oriented r) := by
  subst p q r
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact FramedTwoCell.oriented_vcomp u v

/-- A unit whiskered on the right and a counit whiskered on the left, on an elbow, compose to the
identity if oriented classes of the same shape do. -/
theorem leftChain_eq_id {X Y : FramedPoints} {f : X ⟶ Y} {g : Y ⟶ X}
    (hf : FramedSurface.ReachesEnds (FramedBordism.toSurface f)) (η : 𝟙 X ⟶ f ≫ g)
    (ε : g ≫ f ⟶ 𝟙 Y) {A B : BordismPoints ℤˣ} (hX : X.orientedPoints = A)
    (hY : Y.orientedPoints = B) {f' : A ⟶ B} {g' : B ⟶ A}
    (hf' : HEq (FramedBordism.oriented f) f') (hg' : HEq (FramedBordism.oriented g) g')
    {η' : 𝟙 A ⟶ f' ≫ g'} {ε' : g' ≫ f' ⟶ 𝟙 B}
    (hη : HEq (FramedTwoCell.oriented η) η') (hε : HEq (FramedTwoCell.oriented ε) ε')
    {p' : f' = 𝟙 A ≫ f'} {q' : (f' ≫ g') ≫ f' = f' ≫ g' ≫ f'} {r' : f' ≫ 𝟙 B = f'}
    (h : eqToHom p' ≫ η' ▷ f' ≫ eqToHom q' ≫ f' ◁ ε' ≫ eqToHom r' = 𝟙 f') :
    leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv := by
  have hid : ∀ (Z : FramedPoints) {C : BordismPoints ℤˣ}, Z.orientedPoints = C →
      HEq (FramedBordism.id Z).oriented (𝟙 C) := fun Z C hC ↦ by
    rw [FramedBordism.oriented_id]
    exact congr_arg_heq (fun W ↦ MooreBordism.id W) hC
  have hfg : HEq (FramedBordism.oriented (f ≫ g)) (f' ≫ g') :=
    (heq_of_eq (FramedBordism.oriented_comp f g)).trans
      (heq_comp_hom (B := BordismPoints ℤˣ) hX hY hX hf' hg')
  have hgf : HEq (FramedBordism.oriented (g ≫ f)) (g' ≫ f') :=
    (heq_of_eq (FramedBordism.oriented_comp g f)).trans
      (heq_comp_hom (B := BordismPoints ℤˣ) hY hX hY hg' hf')
  rw [← cancel_epi (λ_ f).inv, ← cancel_mono (ρ_ f).hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  refine FramedTwoCell.eq_id_of_oriented hf _ ?_
  have hshape : (λ_ f).inv ≫ leftZigzag η ε ≫ (ρ_ f).hom =
      eqToHom (Category.id_comp f).symm ≫ η ▷ f ≫ eqToHom (Category.assoc f g f) ≫ f ◁ ε ≫
        eqToHom (Category.comp_id f) := by
    simp [leftZigzag, bicategoricalComp, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso]
  rw [hshape, oriented_chain, FramedTwoCell.oriented_whiskerRight,
    FramedTwoCell.oriented_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact chain_eq_id (B := BordismPoints ℤˣ) hX hY hf'
    (heq_comp_hom (B := BordismPoints ℤˣ) hX hX hY (hid X hX) hf')
    (heq_comp_hom (B := BordismPoints ℤˣ) hX hX hY hfg hf')
    (heq_comp_hom (B := BordismPoints ℤˣ) hX hY hY hf' hgf)
    (heq_comp_hom (B := BordismPoints ℤˣ) hX hY hY hf' (hid Y hY))
    (heq_whiskerRight (B := BordismPoints ℤˣ) hX hX hY (hid X hX) hfg hf' hη)
    (heq_whiskerLeft (B := BordismPoints ℤˣ) hX hY hY hf' hgf (hid Y hY) hε) _ _ _ h

/-- A unit whiskered on the left and a counit whiskered on the right, on an elbow, compose to the
identity if oriented classes of the same shape do. -/
theorem rightChain_eq_id {X Y : FramedPoints} {f : X ⟶ Y} {g : Y ⟶ X}
    (hg : FramedSurface.ReachesEnds (FramedBordism.toSurface g)) (η : 𝟙 X ⟶ f ≫ g)
    (ε : g ≫ f ⟶ 𝟙 Y) {A B : BordismPoints ℤˣ} (hX : X.orientedPoints = A)
    (hY : Y.orientedPoints = B) {f' : A ⟶ B} {g' : B ⟶ A}
    (hf' : HEq (FramedBordism.oriented f) f') (hg' : HEq (FramedBordism.oriented g) g')
    {η' : 𝟙 A ⟶ f' ≫ g'} {ε' : g' ≫ f' ⟶ 𝟙 B}
    (hη : HEq (FramedTwoCell.oriented η) η') (hε : HEq (FramedTwoCell.oriented ε) ε')
    {p' : g' = g' ≫ 𝟙 A} {q' : g' ≫ f' ≫ g' = (g' ≫ f') ≫ g'} {r' : 𝟙 B ≫ g' = g'}
    (h : eqToHom p' ≫ g' ◁ η' ≫ eqToHom q' ≫ ε' ▷ g' ≫ eqToHom r' = 𝟙 g') :
    rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv := by
  have hid : ∀ (Z : FramedPoints) {C : BordismPoints ℤˣ}, Z.orientedPoints = C →
      HEq (FramedBordism.id Z).oriented (𝟙 C) := fun Z C hC ↦ by
    rw [FramedBordism.oriented_id]
    exact congr_arg_heq (fun W ↦ MooreBordism.id W) hC
  have hfg : HEq (FramedBordism.oriented (f ≫ g)) (f' ≫ g') :=
    (heq_of_eq (FramedBordism.oriented_comp f g)).trans
      (heq_comp_hom (B := BordismPoints ℤˣ) hX hY hX hf' hg')
  have hgf : HEq (FramedBordism.oriented (g ≫ f)) (g' ≫ f') :=
    (heq_of_eq (FramedBordism.oriented_comp g f)).trans
      (heq_comp_hom (B := BordismPoints ℤˣ) hY hX hY hg' hf')
  rw [← cancel_epi (ρ_ g).inv, ← cancel_mono (λ_ g).hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  refine FramedTwoCell.eq_id_of_oriented hg _ ?_
  have hshape : (ρ_ g).inv ≫ rightZigzag η ε ≫ (λ_ g).hom =
      eqToHom (Category.comp_id g).symm ≫ g ◁ η ≫ eqToHom (Category.assoc g f g).symm ≫
        ε ▷ g ≫ eqToHom (Category.id_comp g) := by
    simp [rightZigzag, bicategoricalComp, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso]
  rw [hshape, oriented_chain, FramedTwoCell.oriented_whiskerRight,
    FramedTwoCell.oriented_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact chain_eq_id (B := BordismPoints ℤˣ) hY hX hg'
    (heq_comp_hom (B := BordismPoints ℤˣ) hY hX hX hg' (hid X hX))
    (heq_comp_hom (B := BordismPoints ℤˣ) hY hX hX hg' hfg)
    (heq_comp_hom (B := BordismPoints ℤˣ) hY hY hX hgf hg')
    (heq_comp_hom (B := BordismPoints ℤˣ) hY hY hX (hid Y hY) hg')
    (heq_whiskerLeft (B := BordismPoints ℤˣ) hY hX hX hg' (hid X hX) hfg hη)
    (heq_whiskerRight (B := BordismPoints ℤˣ) hY hY hX hgf (hid Y hY) hg' hε) _ _ _ h

/-- `evLeft` is left adjoint to the evaluation. -/
def adjLeft : coevFoldArrow 1 ⊣ evArrow where
  unit := leftUnit
  counit := leftCounit
  left_triangle :=
    leftChain_eq_id (reachesEnds_coevFold 1) _ _ FramedPoints.orientedPoints_empty
      orientedPoints_pairEnd
      (f' := coevHom (1 : ℤˣ)) (g' := evHom (1 : ℤˣ)) (heq_oriented_coevFold 1) heq_oriented_ev
      heq_oriented_leftUnit heq_oriented_leftCounit
      (p' := (Category.id_comp _).symm) (q' := Category.assoc _ _ _) (r' := Category.comp_id _) (by
        have h := cupSaddle_eq_id (1 : ℤˣ) (Oriented.pointCellData (1 : ℤˣ)).elbowCells rfl rfl
        simp [ElbowCells.cupSaddle, bicategoricalComp, Bicategory.Strict.leftUnitor_eqToIso,
          Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso] at h
        exact h)
  right_triangle :=
    rightChain_eq_id reachesEnds_ev _ _ FramedPoints.orientedPoints_empty orientedPoints_pairEnd
      (f' := coevHom (1 : ℤˣ)) (g' := evHom (1 : ℤˣ)) (heq_oriented_coevFold 1) heq_oriented_ev
      heq_oriented_leftUnit heq_oriented_leftCounit
      (p' := (Category.comp_id _).symm) (q' := (Category.assoc _ _ _).symm)
      (r' := Category.id_comp _) (by
        have h := cupSaddleEv_eq_id (1 : ℤˣ) (Oriented.pointCellData (1 : ℤˣ)).elbowCells rfl rfl
        simp [ElbowCells.cupSaddleEv, bicategoricalComp, Bicategory.Strict.leftUnitor_eqToIso,
          Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso] at h
        exact h)

/-- `evRight` is right adjoint to the evaluation. -/
def adjRight : evArrow ⊣ coevFoldArrow (-1) where
  unit := rightUnit
  counit := rightCounit
  left_triangle :=
    leftChain_eq_id reachesEnds_ev _ _ orientedPoints_pairEnd FramedPoints.orientedPoints_empty
      (f' := evHom (1 : ℤˣ)) (g' := coevHom (1 : ℤˣ)) heq_oriented_ev (heq_oriented_coevFold (-1))
      heq_oriented_rightUnit heq_oriented_rightCounit
      (p' := (Category.id_comp _).symm) (q' := Category.assoc _ _ _) (r' := Category.comp_id _) (by
        have h := saddleCapEv_eq_id (1 : ℤˣ) (Oriented.pointCellData (1 : ℤˣ)).elbowCells rfl rfl
        simp [ElbowCells.saddleCapEv, bicategoricalComp, Bicategory.Strict.leftUnitor_eqToIso,
          Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso] at h
        exact h)
  right_triangle :=
    rightChain_eq_id (reachesEnds_coevFold (-1)) _ _ orientedPoints_pairEnd
      FramedPoints.orientedPoints_empty
      (f' := evHom (1 : ℤˣ)) (g' := coevHom (1 : ℤˣ)) heq_oriented_ev (heq_oriented_coevFold (-1))
      heq_oriented_rightUnit heq_oriented_rightCounit
      (p' := (Category.comp_id _).symm) (q' := (Category.assoc _ _ _).symm)
      (r' := Category.id_comp _) (by
        have h := saddleCap_eq_id (1 : ℤˣ) (Oriented.pointCellData (1 : ℤˣ)).elbowCells rfl rfl
        simp [ElbowCells.saddleCap, bicategoricalComp, Bicategory.Strict.leftUnitor_eqToIso,
          Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso] at h
        exact h)

end FramedModel

end CobordismLow
