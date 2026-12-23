/-
The hexagon law of cylinder multiplications, reduced to one equation of mapping cylinders.
-/
import Canon.Bordism.BordismBicat
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid
import Canon.Lemmas.Bordism.CircleBalance
import Canon.Lemmas.BordismPresentation.Model.CompanionNormal
import Canon.Lemmas.BordismPresentation.Model.HexagonPaste

/-!
# The hexagon law as an equation of mapping cylinders

Let the associator and the braiding of a multiplication in the bordism bicategory be mapping
cylinders followed by the expansions of the cylinders of the regrouping and of the exchange.
Then each side of the hexagon equation is, in normal form, the mapping cylinder of one
isomorphism of the surface of `(μ ⊗ 1) ≫ μ`, and the law follows from the equality of the two
classes.

## Main definitions

* `BordismPresentation.Model.hexagonLeftDiffeo`, `hexagonRightDiffeo`: the two isomorphisms.

## Main results

* `BordismPresentation.Model.hexagonLaw_of_ofDiffeo_eq`: the law follows from their classes.
-/

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation

namespace Model

variable {n : ℕ} {A : CobBicat n} {μ : A.sum A ⟶ A}

/-- The surface of `(μ ⊗ 1) ≫ μ`. -/
abbrev leftTree (μ : A.sum A ⟶ A) : (A.sum A).sum A ⟶ A := homSum μ (𝟙 A) ≫ μ

/-- The surface of `(1 ⊗ μ) ≫ μ`. -/
abbrev rightTree (μ : A.sum A ⟶ A) : A.sum (A.sum A) ⟶ A := homSum (𝟙 A) μ ≫ μ

/-- The exchange of the two summands of the middle bordism, as a square. -/
def middleSquare (μ : A.sum A ⟶ A) :
    CollarDiffeo (BordismB.readOut (homSum (𝟙 A) μ) (Tight.sumComm A A))
      (BordismB.readIn (homSum μ (𝟙 A)) (Tight.sumComm A (A.sum A))) :=
  squareDiffeo (isCellMap_of_isOver (isOver_sumCommBordism (𝟙 A) μ))

/-- The step of the hexagon at which the outer multiplication is braided and the braiding moves
through the inner one. -/
def middleDiffeo (T : CollarDiffeo μ (BordismB.readIn μ (Tight.sumComm A A))) :
    CollarDiffeo (rightTree μ) (BordismB.readIn (leftTree μ) (Tight.sumComm A (A.sum A))) :=
  ((glueDiffeo (CollarDiffeo.refl (homSum (𝟙 A) μ)) T).trans
    (slideDiffeo (Tight.sumComm A A) (homSum (𝟙 A) μ) μ).symm).trans
      (glueDiffeo (middleSquare μ) (CollarDiffeo.refl μ))

/-- The braiding of the left inner multiplication. -/
def leftLegDiffeo (T : CollarDiffeo μ (BordismB.readIn μ (Tight.sumComm A A))) :
    CollarDiffeo (leftTree μ)
      (BordismB.readIn (leftTree μ) ((Tight.sumComm A A).sum (Tight.refl A))) :=
  glueDiffeo ((T.sum (CollarDiffeo.refl (𝟙 A))).trans
    (sumRelabelIn μ (𝟙 A) (Tight.sumComm A A) (Tight.refl A))) (CollarDiffeo.refl μ)

/-- The braiding of the right inner multiplication. -/
def rightLegDiffeo (T : CollarDiffeo μ (BordismB.readIn μ (Tight.sumComm A A))) :
    CollarDiffeo (rightTree μ)
      (BordismB.readIn (rightTree μ) ((Tight.refl A).sum (Tight.sumComm A A))) :=
  glueDiffeo (((CollarDiffeo.refl (𝟙 A)).sum T).trans
    (sumRelabelIn (𝟙 A) μ (Tight.refl A) (Tight.sumComm A A))) (CollarDiffeo.refl μ)

/-- The diffeomorphism of the permutation on one side of the hexagon. -/
abbrev hexagonLeftPerm (A : CobBicat n) : Tight ((A.sum A).sum A) (A.sum (A.sum A)) :=
  (Tight.sumAssoc A A A).trans
    ((Tight.sumComm A (A.sum A)).trans (Tight.sumAssoc A A A))

/-- The diffeomorphism of the permutation on the other side of the hexagon. -/
abbrev hexagonRightPerm (A : CobBicat n) : Tight ((A.sum A).sum A) (A.sum (A.sum A)) :=
  ((Tight.sumComm A A).sum (Tight.refl A)).trans
    ((Tight.sumAssoc A A A).trans ((Tight.refl A).sum (Tight.sumComm A A)))

/-- The two permutations agree. -/
theorem hexagonPerm_eq (A : CobBicat n) : hexagonLeftPerm A = hexagonRightPerm A :=
  (symMonCompanions n).hexR_app A A A

variable (T : CollarDiffeo μ (BordismB.readIn μ (Tight.sumComm A A)))
  (P : CollarDiffeo (leftTree μ) (BordismB.readIn (rightTree μ) (Tight.sumAssoc A A A)))

/-- The isomorphism behind the first side of the hexagon: regroup, braid, regroup. -/
def hexagonLeftDiffeo :
    CollarDiffeo (leftTree μ) (BordismB.readIn (rightTree μ) (hexagonLeftPerm A)) :=
  P.trans (((middleDiffeo T).trans (P.relabelIn (Tight.sumComm A (A.sum A)))).relabelIn
    (Tight.sumAssoc A A A))

/-- The isomorphism behind the second side of the hexagon: braid, regroup, braid. -/
def hexagonRightDiffeo :
    CollarDiffeo (leftTree μ) (BordismB.readIn (rightTree μ) (hexagonRightPerm A)) :=
  (leftLegDiffeo T).trans ((P.trans ((rightLegDiffeo T).relabelIn
    (Tight.sumAssoc A A A))).relabelIn ((Tight.sumComm A A).sum (Tight.refl A)))

/-- The normal form of the inverse left unitor, as a cell into the identity companion. -/
theorem normalIn_leftUnitor_inv (A : CobBicat n) :
    normalIn (φ := Tight.refl A) (f := 𝟙 A) (g := 𝟙 A) (λ_ (𝟙 A)).inv = 𝟙 (𝟙 A) :=
  (congrArg (fun t : companion (Tight.refl A) ≫ 𝟙 A ≅ 𝟙 A => (λ_ (𝟙 A)).inv ≫ t.hom)
    (inUnit_refl (𝟙 A))).trans (λ_ (𝟙 A)).inv_hom_id

/-- A bicategorical pasting: a normal form whiskered on the right. -/
theorem paste_normalIn_whiskerRight {B : Type*} [Bicategory B] {a a' b c : B} {n₀ : a ⟶ b}
    {p p' : a ⟶ a'} {n₁ : a' ⟶ b} {g : b ⟶ c} {r : a ⟶ b} {r' : a ⟶ c} (X : n₀ ⟶ p ≫ n₁)
    (k : p ⟶ p') (I : p' ≫ n₁ ⟶ r) (I' : p' ≫ n₁ ≫ g ⟶ r') (e : r ≫ g = r')
    (hI : I' = (α_ p' n₁ g).inv ≫ I ▷ g ≫ eqToHom e) {N : n₀ ⟶ r}
    (hX : (X ≫ k ▷ n₁) ≫ I = N) :
    ((X ▷ g ≫ (α_ p n₁ g).hom) ≫ k ▷ (n₁ ≫ g)) ≫ I' = N ▷ g ≫ eqToHom e := by
  subst e hX
  rw [hI]
  simp only [eqToHom_refl, Category.comp_id, comp_whiskerRight, Category.assoc]
  bicategory

/-- The normal form of braiding the outer multiplication and moving the braiding through the
inner one. -/
theorem normalIn_middle (b : μ ⟶ (CobBicat.braiding n).bApp A A ≫ μ)
    (hb : b = (mapCyl (X := A.sum A) (Y := A) T).hom ≫ (inUnit (Tight.sumComm A A) μ).inv) :
    normalIn (φ := Tight.sumComm A (A.sum A)) (f := rightTree μ) (g := leftTree μ)
      (homSum (𝟙 A) μ ◁ b ≫ (α_ _ _ _).inv ≫
        ((CobBicat.braiding n).bNat (𝟙 A) μ).hom ▷ μ ≫ (α_ _ _ _).hom) =
      (mapCyl (X := A.sum (A.sum A)) (Y := A) (middleDiffeo T)).hom := by
  subst hb
  refine (congrArg normalIn ((congrArg (· ≫ _) (Bicategory.whiskerLeft_comp _ _ _)).trans
    (Category.assoc _ _ _))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun t => homSum (𝟙 A) μ ◁ (mapCyl (X := A.sum A) (Y := A) T).hom ≫ t)
    (normalIn_cell_whiskerRight (middleSquare μ) μ)).trans ?_
  refine (congrArg₂ (fun u v => u ≫ (slide (Tight.sumComm A A) (homSum (𝟙 A) μ) μ).inv ≫ v)
    (mapCyl_whiskerLeft _ T) (mapCyl_whiskerRight (middleSquare μ) μ)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (mapCyl_trans_hom (X := A.sum (A.sum A)) (Y := A) _
      (slideDiffeo (Tight.sumComm A A) (homSum (𝟙 A) μ) μ).symm)).trans (mapCyl_trans_hom _ _))

/-- The braiding of the left inner multiplication, as a cell. -/
abbrev leftLegCell (β : μ ≅ (CobBicat.braiding n).bApp A A ≫ μ) :
    homSum μ (𝟙 A) ⟶ homSum ((CobBicat.braiding n).bApp A A) (𝟙 A) ≫ homSum μ (𝟙 A) :=
  ((CobBicat.tensorAssociator n).tensorHomIso β (Iso.refl (𝟙 A)) ≪≫
    (CobBicat.tensorAssociator n).tensorCompRight ((CobBicat.braiding n).bApp A A) μ A).hom

/-- The braiding of the right inner multiplication, as a cell. -/
abbrev rightLegCell (β : μ ≅ (CobBicat.braiding n).bApp A A ≫ μ) :
    homSum (𝟙 A) μ ⟶ homSum (𝟙 A) ((CobBicat.braiding n).bApp A A) ≫ homSum (𝟙 A) μ :=
  ((CobBicat.tensorAssociator n).tensorHomIso (Iso.refl (𝟙 A)) β ≪≫
    (CobBicat.tensorAssociator n).tensorCompLeft A ((CobBicat.braiding n).bApp A A) μ).hom

/-- The normal form of braiding the left inner multiplication. -/
theorem normalIn_leftLeg (β : μ ≅ (CobBicat.braiding n).bApp A A ≫ μ)
    (nβ : normalIn (φ := Tight.sumComm A A) (g := μ) β.hom =
      (mapCyl (X := A.sum A) (Y := A) T).hom) :
    normalIn (φ := (Tight.sumComm A A).sum (Tight.refl A)) (g := leftTree μ)
      ((leftLegCell β ▷ μ ≫ (α_ _ _ _).hom) ≫
        (companionSum (Tight.sumComm A A) (Tight.refl A)).hom ▷ leftTree μ) =
      (mapCyl (X := (A.sum A).sum A) (Y := A) (leftLegDiffeo T)).hom := by
  have e : leftLegCell β = Class.sum β.hom (λ_ (𝟙 A)).inv ≫
      (tensorMapComp (companion (Tight.sumComm A A)) μ (companion (Tight.refl A)) (𝟙 A)).hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((Class.sum_vcomp β.hom (Class.id _) (Class.id (𝟙 A)) (λ_ (𝟙 A)).inv).symm.trans
        (congrArg₂ Class.sum (Class.vcomp_id β.hom) (Class.id_vcomp (λ_ (𝟙 A)).inv))))
  have n₁ : (leftLegCell β ≫
      (companionSum (Tight.sumComm A A) (Tight.refl A)).hom ▷ homSum μ (𝟙 A)) ≫
        (inUnit ((Tight.sumComm A A).sum (Tight.refl A)) (homSum μ (𝟙 A))).hom =
      (mapCyl (X := (A.sum A).sum A) (Y := A.sum A) ((T.sum (CollarDiffeo.refl (𝟙 A))).trans
        (sumRelabelIn μ (𝟙 A) (Tight.sumComm A A) (Tight.refl A)))).hom := by
    rw [e]
    refine ((congrArg normalIn (Category.assoc _ _ _)).trans
      (normalIn_sum (φ := Tight.sumComm A A) (φ' := Tight.refl A) _ _)).trans ?_
    refine (congrArg (· ≫ _) (congrArg₂ Class.sum nβ (normalIn_leftUnitor_inv A))).trans ?_
    exact (congrArg (· ≫ _) ((congrArg (Class.sum _) (Class.ofDiffeo_refl _).symm).trans
      (Class.sum_ofDiffeo T (CollarDiffeo.refl (𝟙 A))))).trans (mapCyl_trans_hom _ _)
  have w := inUnit_comp ((Tight.sumComm A A).sum (Tight.refl A)) (homSum μ (𝟙 A)) μ
  refine (paste_normalIn_whiskerRight (leftLegCell β) _ _
    (inUnit ((Tight.sumComm A A).sum (Tight.refl A)) (leftTree μ)).hom rfl ?_
    n₁).trans ?_
  · exact w.trans (congrArg (fun t => _ ≫ t) (Category.comp_id _).symm)
  · exact (Category.comp_id _).trans (mapCyl_whiskerRight _ μ)

/-- The normal form of braiding the right inner multiplication. -/
theorem normalIn_rightLeg (β : μ ≅ (CobBicat.braiding n).bApp A A ≫ μ)
    (nβ : normalIn (φ := Tight.sumComm A A) (g := μ) β.hom =
      (mapCyl (X := A.sum A) (Y := A) T).hom) :
    normalIn (φ := (Tight.refl A).sum (Tight.sumComm A A)) (g := rightTree μ)
      ((rightLegCell β ▷ μ ≫ (α_ _ _ _).hom) ≫
        (companionSum (Tight.refl A) (Tight.sumComm A A)).hom ▷ rightTree μ) =
      (mapCyl (X := A.sum (A.sum A)) (Y := A) (rightLegDiffeo T)).hom := by
  have e : rightLegCell β = Class.sum (λ_ (𝟙 A)).inv β.hom ≫
      (tensorMapComp (companion (Tight.refl A)) (𝟙 A) (companion (Tight.sumComm A A)) μ).hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((Class.sum_vcomp (Class.id (𝟙 A)) (λ_ (𝟙 A)).inv β.hom (Class.id _)).symm.trans
        (congrArg₂ Class.sum (Class.id_vcomp (λ_ (𝟙 A)).inv) (Class.vcomp_id β.hom))))
  have n₃ : (rightLegCell β ≫
      (companionSum (Tight.refl A) (Tight.sumComm A A)).hom ▷ homSum (𝟙 A) μ) ≫
        (inUnit ((Tight.refl A).sum (Tight.sumComm A A)) (homSum (𝟙 A) μ)).hom =
      (mapCyl (X := A.sum (A.sum A)) (Y := A.sum A) (((CollarDiffeo.refl (𝟙 A)).sum T).trans
        (sumRelabelIn (𝟙 A) μ (Tight.refl A) (Tight.sumComm A A)))).hom := by
    rw [e]
    refine ((congrArg normalIn (Category.assoc _ _ _)).trans
      (normalIn_sum (φ := Tight.refl A) (φ' := Tight.sumComm A A) _ _)).trans ?_
    refine (congrArg (· ≫ _) (congrArg₂ Class.sum (normalIn_leftUnitor_inv A) nβ)).trans ?_
    exact (congrArg (· ≫ _)
      ((congrArg (fun t => Class.sum t _) (Class.ofDiffeo_refl _).symm).trans
        (Class.sum_ofDiffeo (CollarDiffeo.refl (𝟙 A)) T))).trans (mapCyl_trans_hom _ _)
  have w := inUnit_comp ((Tight.refl A).sum (Tight.sumComm A A)) (homSum (𝟙 A) μ) μ
  refine (paste_normalIn_whiskerRight (rightLegCell β) _ _
    (inUnit ((Tight.refl A).sum (Tight.sumComm A A)) (rightTree μ)).hom rfl ?_
    n₃).trans ?_
  · exact w.trans (congrArg (fun t => _ ≫ t) (Category.comp_id _).symm)
  · exact (Category.comp_id _).trans (mapCyl_whiskerRight _ μ)

/-- The companions of the first side of the hexagon, contracted. -/
theorem hexR_inv_contract (A : CobBicat n) :
    ((CobBicat.hexagonators n).hexR A A A).inv ≫
        companion (Tight.sumAssoc A A A) ◁
          (companionComp (Tight.sumComm A (A.sum A)) (Tight.sumAssoc A A A)).hom ≫
        (companionComp (Tight.sumAssoc A A A)
          ((Tight.sumComm A (A.sum A)).trans (Tight.sumAssoc A A A))).hom =
      (companionSum (Tight.sumComm A A) (Tight.refl A)).hom ▷
          (companion (Tight.sumAssoc A A A) ≫ homSum (𝟙 A) ((CobBicat.braiding n).bApp A A)) ≫
        companion ((Tight.sumComm A A).sum (Tight.refl A)) ◁
          (companion (Tight.sumAssoc A A A) ◁
              (companionSum (Tight.refl A) (Tight.sumComm A A)).hom ≫
            (companionComp (Tight.sumAssoc A A A)
              ((Tight.refl A).sum (Tight.sumComm A A))).hom) ≫
        (companionComp ((Tight.sumComm A A).sum (Tight.refl A))
          ((Tight.sumAssoc A A A).trans ((Tight.refl A).sum (Tight.sumComm A A)))).hom ≫
        eqToHom (congrArg companion (hexagonPerm_eq A).symm) := by
  have mk : ∀ {X X' Y Y' : CobBicat n} (φ : Tight X Y) (ψ : Tight X' Y'),
      (markSum (Iso.refl (companion φ)) (Iso.refl (companion ψ))).hom =
        (companionSum φ ψ).hom := fun φ ψ =>
    (congrArg (· ≫ _) (Class.sum_id_id _ _)).trans (Category.id_comp _)
  refine paste_compare_inv _ _ _ _ _ _ _ _
    (I := markComp (Iso.refl (companion (Tight.sumAssoc A A A)))
      (markComp (Iso.refl (companion (Tight.sumComm A (A.sum A))))
        (Iso.refl (companion (Tight.sumAssoc A A A))))) rfl ?_
  refine (Category.assoc _ _ _).trans (congrArg₂ (fun u v => u ≫ v) ?_ ?_)
  · exact congrArg₂ (fun u v => u ▷ _ ≫ _ ◁ (_ ≫ _ ◁ v ≫ _) ≫ _) (mk _ _) (mk _ _)
  · exact rfl

/-- **The hexagon law from one equation of mapping cylinders.** If the associator and the
braiding are mapping cylinders followed by expansions of companions, the hexagon law holds as
soon as the two composite isomorphisms have equal classes. -/
theorem hexagonLaw_of_ofDiffeo_eq
    (α : (CobBicat.tensorAssociator n).tensorHom μ (𝟙 A) ≫ μ ≅
      (CobBicat.tensorAssociator n).assocApp A A A ≫
        (CobBicat.tensorAssociator n).tensorHom (𝟙 A) μ ≫ μ)
    (β : μ ≅ (CobBicat.braiding n).bApp A A ≫ μ)
    (hα : α.hom = (mapCyl (X := (A.sum A).sum A) (Y := A) P).hom ≫
      (inUnit (Tight.sumAssoc A A A) (rightTree μ)).inv)
    (hβ : β.hom = (mapCyl (X := A.sum A) (Y := A) T).hom ≫ (inUnit (Tight.sumComm A A) μ).inv)
    (h : Class.ofDiffeo (hexagonLeftDiffeo T P) = Class.ofDiffeo ((hexagonRightDiffeo T P).trans
      (readInCast (hexagonPerm_eq A).symm (rightTree μ)))) :
    BalancedPseudomonoid.HexagonLaw (CobBicat.hexagonators n) μ α β := by
  have nα : normalIn (φ := Tight.sumAssoc A A A) (g := rightTree μ) α.hom =
      (mapCyl (X := (A.sum A).sum A) (Y := A) P).hom := by
    rw [hα]; exact normalIn_comp_inv _
  have nβ : normalIn (φ := Tight.sumComm A A) (g := μ) β.hom =
      (mapCyl (X := A.sum A) (Y := A) T).hom := by
    rw [hβ]; exact normalIn_comp_inv _
  refine paste_hexagon_mul α.hom β.hom ((CobBicat.braiding n).bNat (𝟙 A) μ).hom α.hom
    (leftLegCell β) α.hom (rightLegCell β) _ _
    (companionComp (Tight.sumComm A (A.sum A)) (Tight.sumAssoc A A A))
    (companionComp (Tight.sumAssoc A A A)
      ((Tight.sumComm A (A.sum A)).trans (Tight.sumAssoc A A A)))
    _ _ _ ((CobBicat.hexagonators n).hexR A A A).inv (hexR_inv_contract A) (normalIn_injective ?_)
  have l := (normalIn_comp (φ := Tight.sumComm A (A.sum A)) (ψ := Tight.sumAssoc A A A)
    (h := rightTree μ) _ α.hom).trans ((congrArg₂ (fun u v => u ≫ (relIn _).map v)
      (normalIn_middle T β.hom hβ) nα).trans
      ((congrArg (fun t => _ ≫ t) (relIn_mapCyl _ P)).trans (mapCyl_trans_hom _ _)))
  have l' := (normalIn_comp (φ := Tight.sumAssoc A A A) (h := rightTree μ) α.hom _).trans
    ((congrArg₂ (fun u v => u ≫ (relIn _).map v) nα l).trans
      ((congrArg (fun t => _ ≫ t) (relIn_mapCyl _ _)).trans (mapCyl_trans_hom _ _)))
  have r := (normalIn_comp (φ := Tight.sumAssoc A A A)
    (ψ := (Tight.refl A).sum (Tight.sumComm A A)) (h := rightTree μ) α.hom _).trans
    ((congrArg₂ (fun u v => u ≫ (relIn _).map v) nα (normalIn_rightLeg T β nβ)).trans
      ((congrArg (fun t => _ ≫ t) (relIn_mapCyl _ _)).trans (mapCyl_trans_hom _ _)))
  have r' := (normalIn_comp (φ := (Tight.sumComm A A).sum (Tight.refl A))
    (ψ := (Tight.sumAssoc A A A).trans ((Tight.refl A).sum (Tight.sumComm A A)))
    (h := rightTree μ) _ _).trans
    ((congrArg₂ (fun u v => u ≫ (relIn _).map v) (normalIn_leftLeg T β nβ) r).trans
      ((congrArg (fun t => _ ≫ t) (relIn_mapCyl _ _)).trans (mapCyl_trans_hom _ _)))
  refine l'.trans (Eq.trans ?_ (normalIn_eqToHom (hexagonPerm_eq A).symm _).symm)
  refine h.trans ?_
  exact ((congrArg₂ (fun u v => u ≫ v) r' (eqToHom_readIn (hexagonPerm_eq A).symm _)).trans
    (mapCyl_trans_hom _ _)).symm

end Model

end BordismPresentation
