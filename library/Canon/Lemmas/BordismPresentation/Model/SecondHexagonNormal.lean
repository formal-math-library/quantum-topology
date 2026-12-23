/-
The second hexagon law of cylinder multiplications, reduced to one equation of mapping cylinders.
-/
import Canon.Lemmas.BordismPresentation.Model.HexagonNormal

/-!
# The second hexagon law as an equation of mapping cylinders

The associator read through the inverse regrouping has, in normal form, the mapping cylinder of
the inverse isomorphism.  With this, each side of the equation for braiding the product of two
factors past the third is in normal form one mapping cylinder on the surface of `(1 ⊗ μ) ≫ μ`,
and the law follows from the equality of the two classes.

## Main definitions

* `BordismPresentation.Model.regroupBackDiffeo`: the isomorphism of the inverse associator.
* `BordismPresentation.Model.secondHexagonLeftDiffeo`, `secondHexagonRightDiffeo`: the two sides.

## Main results

* `BordismPresentation.Model.normalIn_assocInv`: the normal form of the inverse associator.
* `BordismPresentation.Model.secondHexagonLaw_of_ofDiffeo_eq`: the law follows from the classes.
-/

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation

namespace Model

variable {n : ℕ} {A : CobBicat n} {μ : A.sum A ⟶ A}

/-- The inverse of an isomorphism of regrouping, read on the regrouped ends. -/
def regroupBackDiffeo
    (P : CollarDiffeo (leftTree μ) (BordismB.readIn (rightTree μ) (Tight.sumAssoc A A A))) :
    CollarDiffeo (rightTree μ) (BordismB.readIn (leftTree μ) (Tight.sumAssoc A A A).symm) :=
  (readInCast (Tight.symm_trans (Tight.sumAssoc A A A)).symm (rightTree μ)).trans
    (P.symm.relabelIn (Tight.sumAssoc A A A).symm)

/-- The isomorphism of regrouping back has the inverse point map. -/
theorem regroupBackDiffeo_apply
    (P : CollarDiffeo (leftTree μ) (BordismB.readIn (rightTree μ) (Tight.sumAssoc A A A)))
    (x : BordismB.carrier (rightTree μ)) : regroupBackDiffeo P x = P.symm x :=
  congrArg P.symm (readInCast_apply _ _ _)

/-- A bicategorical pasting: a cell behind a cancelled pair of companions. -/
theorem paste_cancel {B : Type*} [Bicategory B] {a b c : B} {cψ : a ⟶ b} {cφ : b ⟶ a}
    {one cc : a ⟶ a} {R : a ⟶ c} {L iR : b ⟶ c} {iL iiR : a ⟶ c} (l : R ⟶ one ≫ R)
    (k : one ⟶ cψ ≫ cφ) (J : cφ ≫ R ⟶ iR) (Q : iR ⟶ L) (K : cψ ≫ L ⟶ iL)
    (I : cψ ≫ iR ⟶ iiR) (r : iiR ⟶ iL) (C : cψ ≫ cφ ⟶ cc) (Icc : cc ≫ R ⟶ iiR)
    (e : one ⟶ cc) (N : R ⟶ iiR) (hnat : cψ ◁ Q ≫ K = I ≫ r)
    (hC : C ▷ R ≫ Icc = (α_ cψ cφ R).hom ≫ cψ ◁ J ≫ I) (hk : k ≫ C = e)
    (hN : (l ≫ e ▷ R) ≫ Icc = N) :
    (l ≫ k ▷ R ≫ (α_ cψ cφ R).hom ≫ cψ ◁ (J ≫ Q)) ≫ K = N ≫ r := by
  subst hk
  rw [← hN]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
  rw [hnat, ← reassoc_of% hC]

/-- The normal form of the inverse associator is the mapping cylinder of regrouping back. -/
theorem normalIn_assocInv
    (P : CollarDiffeo (leftTree μ) (BordismB.readIn (rightTree μ) (Tight.sumAssoc A A A)))
    (α : (CobBicat.tensorAssociator n).tensorHom μ (𝟙 A) ≫ μ ≅
      (CobBicat.tensorAssociator n).assocApp A A A ≫
        (CobBicat.tensorAssociator n).tensorHom (𝟙 A) μ ≫ μ)
    (hα : α.hom = (mapCyl (X := (A.sum A).sum A) (Y := A) P).hom ≫
      (inUnit (Tight.sumAssoc A A A) (rightTree μ)).inv) :
    normalIn (φ := (Tight.sumAssoc A A A).symm) (f := rightTree μ) (g := leftTree μ)
        (Pseudomonoid.assocInv (S := CobBicat.tensorAssociator n) (A := A) μ α).hom =
      (mapCyl (X := A.sum (A.sum A)) (Y := A) (regroupBackDiffeo P)).hom := by
  have hinv : α.inv = (inUnit (Tight.sumAssoc A A A) (rightTree μ)).hom ≫
      (mapCyl (X := (A.sum A).sum A) (Y := A) P).inv :=
    congrArg Iso.inv (Iso.ext hα : α = mapCyl (X := (A.sum A).sum A) (Y := A) P ≪≫
      (inUnit (Tight.sumAssoc A A A) (rightTree μ)).symm)
  have hm : (mapCyl (X := (A.sum A).sum A) (Y := A) P).inv =
      (mapCyl (X := (A.sum A).sum A) (Y := A) P.symm).hom := rfl
  have hk : ((CobBicat.tensorAssociator n).assocCounitIso A A A).inv ≫
      (companionComp (Tight.sumAssoc A A A).symm (Tight.sumAssoc A A A)).hom =
        eqToHom (congrArg companion (Tight.symm_trans (Tight.sumAssoc A A A)).symm) := by
    change (companionComp (Tight.sumAssoc A A A).symm (Tight.sumAssoc A A A) ≪≫
      eqToIso (congrArg companion (Tight.symm_trans (Tight.sumAssoc A A A))) ≪≫
        (Iso.refl (𝟙 (A.sum (A.sum A)))).symm).inv ≫ _ = _
    simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact Category.id_comp _
  have hN : normalIn (φ := Tight.trans (Tight.sumAssoc A A A).symm (Tight.sumAssoc A A A))
      (f := rightTree μ) (g := rightTree μ) ((λ_ (rightTree μ)).inv ≫
        eqToHom (congrArg companion (Tight.symm_trans (Tight.sumAssoc A A A)).symm) ▷ rightTree μ) =
      (mapCyl (X := A.sum (A.sum A)) (Y := A)
        (readInCast (Tight.symm_trans (Tight.sumAssoc A A A)).symm (rightTree μ))).hom := by
    refine (normalIn_eqToHom (φ := Tight.refl _) (Tight.symm_trans (Tight.sumAssoc A A A)).symm
      (λ_ (rightTree μ)).inv).trans ?_
    refine (congrArg (· ≫ _) ?_).trans ((Category.id_comp _).trans (eqToHom_readIn _ _))
    exact (congrArg (fun t : companion (Tight.refl _) ≫ rightTree μ ≅ rightTree μ =>
      (λ_ (rightTree μ)).inv ≫ t.hom) (inUnit_refl (rightTree μ))).trans
        (λ_ (rightTree μ)).inv_hom_id
  refine Eq.trans ?_ ((paste_cancel (λ_ (rightTree μ)).inv
    ((CobBicat.tensorAssociator n).assocCounitIso A A A).inv
    (inUnit (Tight.sumAssoc A A A) (rightTree μ)).hom
    (mapCyl (X := (A.sum A).sum A) (Y := A) P.symm).hom
    (inUnit (Tight.sumAssoc A A A).symm (leftTree μ)).hom
    _ _ _ _ _ _ (inUnit_natural (Tight.sumAssoc A A A).symm _)
    (companionComp_inUnit _ _ _) hk hN).trans
    ((congrArg (fun t => _ ≫ t) (relIn_mapCyl _ P.symm)).trans (mapCyl_trans_hom _ _)))
  refine congrArg normalIn ?_
  exact congrArg (fun t => (λ_ (rightTree μ)).inv ≫
    ((CobBicat.tensorAssociator n).assocCounitIso A A A).inv ▷ rightTree μ ≫
      (α_ _ _ _).hom ≫ _ ◁ t) (hinv.trans (congrArg (fun t => _ ≫ t) hm))

/-- The exchange of the two summands of the middle bordism, the other way round, as a square. -/
def secondMiddleSquare (μ : A.sum A ⟶ A) :
    CollarDiffeo (BordismB.readOut (homSum μ (𝟙 A)) (Tight.sumComm A A))
      (BordismB.readIn (homSum (𝟙 A) μ) (Tight.sumComm (A.sum A) A)) :=
  squareDiffeo (isCellMap_of_isOver (isOver_sumCommBordism μ (𝟙 A)))

/-- The step at which the outer multiplication is braided and the braiding moves through the
inner one on its left. -/
def secondMiddleDiffeo (T : CollarDiffeo μ (BordismB.readIn μ (Tight.sumComm A A))) :
    CollarDiffeo (leftTree μ) (BordismB.readIn (rightTree μ) (Tight.sumComm (A.sum A) A)) :=
  ((glueDiffeo (CollarDiffeo.refl (homSum μ (𝟙 A))) T).trans
    (slideDiffeo (Tight.sumComm A A) (homSum μ (𝟙 A)) μ).symm).trans
      (glueDiffeo (secondMiddleSquare μ) (CollarDiffeo.refl μ))

/-- The normal form of braiding the outer multiplication and moving the braiding through the
inner one on its left. -/
theorem normalIn_secondMiddle (T : CollarDiffeo μ (BordismB.readIn μ (Tight.sumComm A A)))
    (b : μ ⟶ (CobBicat.braiding n).bApp A A ≫ μ)
    (hb : b = (mapCyl (X := A.sum A) (Y := A) T).hom ≫ (inUnit (Tight.sumComm A A) μ).inv) :
    normalIn (φ := Tight.sumComm (A.sum A) A) (f := leftTree μ) (g := rightTree μ)
      (homSum μ (𝟙 A) ◁ b ≫ (α_ _ _ _).inv ≫
        ((CobBicat.braiding n).bNat μ (𝟙 A)).hom ▷ μ ≫ (α_ _ _ _).hom) =
      (mapCyl (X := (A.sum A).sum A) (Y := A) (secondMiddleDiffeo T)).hom := by
  subst hb
  refine (congrArg normalIn ((congrArg (· ≫ _) (Bicategory.whiskerLeft_comp _ _ _)).trans
    (Category.assoc _ _ _))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun t => homSum μ (𝟙 A) ◁ (mapCyl (X := A.sum A) (Y := A) T).hom ≫ t)
    (normalIn_cell_whiskerRight (secondMiddleSquare μ) μ)).trans ?_
  refine (congrArg₂ (fun u v => u ≫ (slide (Tight.sumComm A A) (homSum μ (𝟙 A)) μ).inv ≫ v)
    (mapCyl_whiskerLeft _ T) (mapCyl_whiskerRight (secondMiddleSquare μ) μ)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (mapCyl_trans_hom (X := (A.sum A).sum A) (Y := A) _
      (slideDiffeo (Tight.sumComm A A) (homSum μ (𝟙 A)) μ).symm)).trans (mapCyl_trans_hom _ _))

/-- The diffeomorphism of the permutation on one side of the second hexagon. -/
abbrev secondHexagonLeftPerm (A : CobBicat n) : Tight (A.sum (A.sum A)) ((A.sum A).sum A) :=
  Tight.trans (Tight.sumAssoc A A A).symm
    ((Tight.sumComm (A.sum A) A).trans (Tight.sumAssoc A A A).symm)

/-- The diffeomorphism of the permutation on the other side of the second hexagon. -/
abbrev secondHexagonRightPerm (A : CobBicat n) : Tight (A.sum (A.sum A)) ((A.sum A).sum A) :=
  ((Tight.refl A).sum (Tight.sumComm A A)).trans
    (Tight.trans (Tight.sumAssoc A A A).symm ((Tight.sumComm A A).sum (Tight.refl A)))

/-- The two permutations agree. -/
theorem secondHexagonPerm_eq (A : CobBicat n) :
    secondHexagonLeftPerm A = secondHexagonRightPerm A :=
  (symMonCompanions n).hexS_app A A A

variable (T : CollarDiffeo μ (BordismB.readIn μ (Tight.sumComm A A)))
  (P : CollarDiffeo (leftTree μ) (BordismB.readIn (rightTree μ) (Tight.sumAssoc A A A)))

/-- The isomorphism behind the first side: regroup back, braid, regroup back. -/
def secondHexagonLeftDiffeo :
    CollarDiffeo (rightTree μ) (BordismB.readIn (leftTree μ) (secondHexagonLeftPerm A)) :=
  (regroupBackDiffeo P).trans (((secondMiddleDiffeo T).trans
    ((regroupBackDiffeo P).relabelIn (Tight.sumComm (A.sum A) A))).relabelIn
      (Tight.sumAssoc A A A).symm)

/-- The isomorphism behind the second side: braid, regroup back, braid. -/
def secondHexagonRightDiffeo :
    CollarDiffeo (rightTree μ) (BordismB.readIn (leftTree μ) (secondHexagonRightPerm A)) :=
  (rightLegDiffeo T).trans (((regroupBackDiffeo P).trans ((leftLegDiffeo T).relabelIn
    (Tight.sumAssoc A A A).symm)).relabelIn ((Tight.refl A).sum (Tight.sumComm A A)))

/-- The companions of the first side of the second hexagon, contracted. -/
theorem hexS_inv_contract (A : CobBicat n) :
    ((CobBicat.hexagonators n).hexS A A A).inv ≫
        companion (Tight.sumAssoc A A A).symm ◁
          (companionComp (Tight.sumComm (A.sum A) A) (Tight.sumAssoc A A A).symm).hom ≫
        (companionComp (Tight.sumAssoc A A A).symm
          ((Tight.sumComm (A.sum A) A).trans (Tight.sumAssoc A A A).symm)).hom =
      (companionSum (Tight.refl A) (Tight.sumComm A A)).hom ▷
          (companion (Tight.sumAssoc A A A).symm ≫
            homSum ((CobBicat.braiding n).bApp A A) (𝟙 A)) ≫
        companion ((Tight.refl A).sum (Tight.sumComm A A)) ◁
          (companion (Tight.sumAssoc A A A).symm ◁
              (companionSum (Tight.sumComm A A) (Tight.refl A)).hom ≫
            (companionComp (Tight.sumAssoc A A A).symm
              ((Tight.sumComm A A).sum (Tight.refl A))).hom) ≫
        (companionComp ((Tight.refl A).sum (Tight.sumComm A A))
          (Tight.trans (Tight.sumAssoc A A A).symm
            ((Tight.sumComm A A).sum (Tight.refl A)))).hom ≫
        eqToHom (congrArg companion (secondHexagonPerm_eq A).symm) := by
  have mk : ∀ {X X' Y Y' : CobBicat n} (φ : Tight X Y) (ψ : Tight X' Y'),
      (markSum (Iso.refl (companion φ)) (Iso.refl (companion ψ))).hom =
        (companionSum φ ψ).hom := fun φ ψ =>
    (congrArg (· ≫ _) (Class.sum_id_id _ _)).trans (Category.id_comp _)
  refine paste_compare_inv _ _ _ _ _ _ _ _
    (I := markComp (Iso.refl (companion (Tight.sumAssoc A A A).symm))
      (markComp (Iso.refl (companion (Tight.sumComm (A.sum A) A)))
        (Iso.refl (companion (Tight.sumAssoc A A A).symm)))) rfl ?_
  refine (Category.assoc _ _ _).trans (congrArg₂ (fun u v => u ≫ v) ?_ ?_)
  · exact congrArg₂ (fun u v => u ▷ _ ≫ _ ◁ (_ ≫ _ ◁ v ≫ _) ≫ _) (mk _ _) (mk _ _)
  · exact rfl

/-- **The second hexagon law from one equation of mapping cylinders.** If the associator and the
braiding are mapping cylinders followed by expansions of companions, the law for braiding the
product of two factors past the third holds as soon as the two composite isomorphisms have equal
classes. -/
theorem secondHexagonLaw_of_ofDiffeo_eq
    (α : (CobBicat.tensorAssociator n).tensorHom μ (𝟙 A) ≫ μ ≅
      (CobBicat.tensorAssociator n).assocApp A A A ≫
        (CobBicat.tensorAssociator n).tensorHom (𝟙 A) μ ≫ μ)
    (β : μ ≅ (CobBicat.braiding n).bApp A A ≫ μ)
    (hα : α.hom = (mapCyl (X := (A.sum A).sum A) (Y := A) P).hom ≫
      (inUnit (Tight.sumAssoc A A A) (rightTree μ)).inv)
    (hβ : β.hom = (mapCyl (X := A.sum A) (Y := A) T).hom ≫ (inUnit (Tight.sumComm A A) μ).inv)
    (h : Class.ofDiffeo (secondHexagonLeftDiffeo T P) =
      Class.ofDiffeo ((secondHexagonRightDiffeo T P).trans
        (readInCast (secondHexagonPerm_eq A).symm (leftTree μ)))) :
    BalancedPseudomonoid.HexagonLaw' (CobBicat.hexagonators n) μ α β := by
  have nα := normalIn_assocInv P α hα
  let α' : rightTree μ ⟶ companion (Tight.sumAssoc A A A).symm ≫ leftTree μ :=
    (Pseudomonoid.assocInv (S := CobBicat.tensorAssociator n) (A := A) μ α).hom
  have nβ : normalIn (φ := Tight.sumComm A A) (g := μ) β.hom =
      (mapCyl (X := A.sum A) (Y := A) T).hom := by
    rw [hβ]; exact normalIn_comp_inv _
  refine paste_hexagon_mul α' β.hom
    ((CobBicat.braiding n).bNat μ (𝟙 A)).hom α'
    (rightLegCell β) α' (leftLegCell β) _ _
    (companionComp (Tight.sumComm (A.sum A) A) (Tight.sumAssoc A A A).symm)
    (companionComp (Tight.sumAssoc A A A).symm
      ((Tight.sumComm (A.sum A) A).trans (Tight.sumAssoc A A A).symm))
    _ _ _ ((CobBicat.hexagonators n).hexS A A A).inv (hexS_inv_contract A)
    (normalIn_injective ?_)
  have l := (normalIn_comp (φ := Tight.sumComm (A.sum A) A)
    (ψ := (Tight.sumAssoc A A A).symm) (h := leftTree μ) _
    α').trans ((congrArg₂ (fun u v => u ≫ (relIn _).map v)
      (normalIn_secondMiddle T β.hom hβ) nα).trans
      ((congrArg (fun t => _ ≫ t) (relIn_mapCyl _ (regroupBackDiffeo P))).trans
        (mapCyl_trans_hom _ _)))
  have l' := (normalIn_comp (φ := (Tight.sumAssoc A A A).symm) (h := leftTree μ)
    α' _).trans
    ((congrArg₂ (fun u v => u ≫ (relIn _).map v) nα l).trans
      ((congrArg (fun t => _ ≫ t) (relIn_mapCyl _ _)).trans (mapCyl_trans_hom _ _)))
  have r := (normalIn_comp (φ := (Tight.sumAssoc A A A).symm)
    (ψ := (Tight.sumComm A A).sum (Tight.refl A)) (h := leftTree μ)
    α' _).trans
    ((congrArg₂ (fun u v => u ≫ (relIn _).map v) nα (normalIn_leftLeg T β nβ)).trans
      ((congrArg (fun t => _ ≫ t) (relIn_mapCyl _ _)).trans (mapCyl_trans_hom _ _)))
  have r' := (normalIn_comp (φ := (Tight.refl A).sum (Tight.sumComm A A))
    (ψ := Tight.trans (Tight.sumAssoc A A A).symm ((Tight.sumComm A A).sum (Tight.refl A)))
    (h := leftTree μ) _ _).trans
    ((congrArg₂ (fun u v => u ≫ (relIn _).map v) (normalIn_rightLeg T β nβ) r).trans
      ((congrArg (fun t => _ ≫ t) (relIn_mapCyl _ _)).trans (mapCyl_trans_hom _ _)))
  refine l'.trans (Eq.trans ?_ (normalIn_eqToHom (secondHexagonPerm_eq A).symm _).symm)
  refine h.trans ?_
  exact ((congrArg₂ (fun u v => u ≫ v) r'
    (eqToHom_readIn (secondHexagonPerm_eq A).symm _)).trans (mapCyl_trans_hom _ _)).symm

end Model

end BordismPresentation
