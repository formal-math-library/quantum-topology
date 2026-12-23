/-
Sheets over two families of wells one of which is empty.
-/
import Canon.Lemmas.CircleCore.Columns.SingleLabels
import Canon.Lemmas.CircleCore.States.ColumnValue

/-!
# Sheets with one empty family of wells

A sheet may lie over two families of wells one of which is empty. It is then a sheet over the other
family alone.

## Main definitions and results

* `AdditionalLemmas.CircleCore.labelledPairs.toLeft`: the sheet over the left family, with the middle
  surface as a further level.
* `AdditionalLemmas.CircleCore.labelledPairs.comp_toLeft`: the case of an empty right family.
* `AdditionalLemmas.CircleCore.labelledPairs.comp_right_ofRight`: the case of an empty left family.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open SegalGamma (ofFun)
open SimplexCategory (δ σ)

noncomputable section

namespace AdditionalLemmas.CircleCore.labelledPairs

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x : (R.obj (1 : ℕ)).Obj}
  {a : SimplexCategory} {b : ℕ} {W : NUpleSimplicialSpace.{0} 1}

section Rim

variable {s : (labelledPairs b).space x a ⟶ (filledPairs b).space x a}
  (hs : s ≫ toLabelledPairs = 𝟙 _)

include hs in
theorem rim_eq : rim x a b = (s ≫ filledPairs.rim x a b) ≫ stepMap (𝟙 _) (δ 0).op :=
  ((Category.id_comp _).symm.trans (congrArg (· ≫ rim x a b) hs.symm)).trans
    ((Category.assoc _ _ _).trans (Category.assoc _ _ _).symm)

theorem comp_rim_low (s : W ⟶ (filledPairs b).space x a) :
    (s ≫ filledPairs.rim x a b) ≫ stepMap (𝟙 _) (vertices _ 0) = constAt x (ofFun ![1]) _ _ _ :=
  (Category.assoc _ _ _).trans (congrArg (s ≫ ·) (filledPairs.rim_low x a b))

/-- The sheet over the left family, in which the rim is a further level. -/
def toLeft : (labelledPairs b).space x a ⟶ (labelledWells (b + 1)).space x a :=
  labelledWells.lift ((s ≫ filledPairs.rim x a b) ≫ stepMap (ofFun ![0, 1]) (𝟙 _)) (rim x a b)
    (side x a b)
    ((stepMap_stepMap _ _ _ _ _).trans ((comp_stepMap_of_eq (rim_eq hs).symm (ofFun ![0, 1]) (𝟙 _)
      (id_comm _).symm (id_comm _)).trans (congrArg (rim x a b ≫ stepMap · (𝟙 _))
        (SegalGamma.hom_ext (by decide)))))
    (by
      rw [show SegalGamma.fold = ofFun (m' := 1) ![1, 1] from SegalGamma.hom_ext (by decide)]
      exact (side_rim x a b).symm)
    (faces_eq_constAt (comp_stepMap_eq_constAt (comp_rim_low s) (ofFun ![0, 1]) (𝟙 _)
      (id_comm _).symm (id_comm _) (SegalGamma.hom_ext (by decide))) rfl rfl)
    (by
      rw [show SegalGamma.segalMorphism 2 0 = ofFun (m' := 1) ![1, 0] from
        SegalGamma.hom_ext (by decide)]
      exact rim_line x a b)
    (side_top x a b)
    ((IsWalled.comp (filledPairs.rim_wall x a b) s).map (SegalGamma.hom_ext (by decide)))
    (fun v => (rim_wall x a b v).trans (congrArg (constAt x · _ _ _)
      (SegalGamma.hom_ext (by decide))))
    (side_wall x a b)

include hs in
theorem state_eq : state x a b = (s ≫ filledPairs.floor x a b) ≫ stepMap (ofFun ![0, 1, 2]) (𝟙 _) :=
  ((Category.id_comp _).symm.trans (congrArg (· ≫ state x a b) hs.symm)).trans
    ((Category.assoc _ _ _).trans (Category.assoc _ _ _).symm)

theorem comp_rim_state (s : W ⟶ (filledPairs b).space x a) :
    (s ≫ filledPairs.rim x a b) ≫ stepMap (ofFun (m' := 1) ![0, 1]) (δ (Fin.last _)).op =
      (s ≫ filledPairs.floor x a b) ≫ stepMap (ofFun ![0, 1, 0]) (𝟙 _) :=
  (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (filledPairs.rim_state x a b)).trans
    (Category.assoc _ _ _).symm)

theorem toLeft_state : toLeft hs ≫ ofLeft ≫ face (Fin.last (b + 1)) ≫ state x a b =
    state x a b ≫ stepMap (ofFun (m' := 2) ![1, 0]) (𝟙 _) := by
  have h : (((s ≫ filledPairs.rim x a b) ≫ stepMap (ofFun ![0, 1]) (𝟙 _)) ≫
      stepMap (ofFun (m' := 2) ![1]) (𝟙 _)) ≫ stepMap (𝟙 _) (δ (Fin.last (b + 2))).op =
        state x a b ≫ stepMap (ofFun (m' := 2) ![1, 0]) (𝟙 _) := by
    rw [stepMap_stepMap, stepMap_stepMap, state_eq hs, stepMap_stepMap]
    exact comp_stepMap_eq (comp_rim_state s) (ofFun (m' := 2) ![1]) (𝟙 _)
      (Category.comp_id _).symm rfl (SegalGamma.hom_ext (by decide)) rfl
  exact h

theorem toLeft_floor : toLeft hs ≫ ofLeft ≫ face (Fin.last (b + 1)) ≫ floor x a b =
    rim x a b ≫ stepMap (ofFun (m' := 3) ![1, 2]) (δ (Fin.last (b + 1))).op := by
  have h : (rim x a b ≫ stepMap (ofFun (m' := 3) ![1, 2]) (𝟙 _)) ≫
      stepMap (𝟙 _) (δ (Fin.last (b + 1))).op =
        rim x a b ≫ stepMap (ofFun (m' := 3) ![1, 2]) (δ (Fin.last (b + 1))).op := by
    rw [stepMap_stepMap, Category.comp_id, Category.id_comp]
  exact h

theorem toLeft_lower : toLeft hs ≫ ofLeft ≫ face (Fin.last (b + 1)) ≫ lower x a b = rim x a b := by
  have h : (rim x a b ≫ stepMap (𝟙 _) (σ (Fin.last (b + 1))).op) ≫
      stepMap (𝟙 _) (δ (Fin.last (b + 1)).castSucc).op = rim x a b :=
    faces_eq_self _ (Category.comp_id _)
      (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_self (i := Fin.last (b + 1))))
  exact h

theorem toLeft_sheet : toLeft hs ≫ ofLeft ≫ face (Fin.last (b + 1)) ≫ sheet x a b = side x a b := by
  have h : (side x a b ≫ stepMap (𝟙 _) (σ (Fin.last (b + 1)).castSucc).op) ≫
      stepMap (𝟙 _) (δ (Fin.last (b + 1)).castSucc.castSucc).op = side x a b :=
    faces_eq_self _ (Category.comp_id _)
      (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_self (i := (Fin.last (b + 1)).castSucc)))
  exact h

/-- **If the right family is empty** the sheet is one over the left family alone. -/
theorem comp_toLeft (P : W ⟶ (labelledPairs b).space x a)
    (hv : (P ≫ state x a b) ≫ stepMap (ofFun (m' := 2) ![1, 0]) (𝟙 _) = P ≫ state x a b)
    (hl : (P ≫ rim x a b) ≫ stepMap (ofFun (m' := 3) ![1, 2]) (δ (Fin.last (b + 1))).op =
      P ≫ floor x a b)
    (hq : P ≫ rim x a b = P ≫ lower x a b) (hz : P ≫ side x a b = P ≫ sheet x a b) :
    ((P ≫ toLeft hs) ≫ ofLeft) ≫ face (Fin.last (b + 1)) = P := by
  have key {j} {g h : (labelledPairs b).space x a ⟶ (grids R).obj j}
      (e : toLeft hs ≫ ofLeft ≫ face (Fin.last (b + 1)) ≫ g = h) :
      (((P ≫ toLeft hs) ≫ ofLeft) ≫ face (Fin.last (b + 1))) ≫ g = P ≫ h := by
    rw [Category.assoc, Category.assoc, Category.assoc, e]
  exact hom_ext ((key (toLeft_state hs)).trans ((Category.assoc _ _ _).symm.trans hv))
    ((key (toLeft_floor hs)).trans ((Category.assoc _ _ _).symm.trans hl))
    ((key (toLeft_lower hs)).trans hq) ((key (toLeft_sheet hs)).trans hz) (key (toLeft_lower hs))
    (key (toLeft_sheet hs))

end Rim

section Right

variable {hR₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)}

/-- **If the left family is empty** and the sheet has passed the right one at its top, it is one
over the right family alone. -/
theorem comp_right_ofRight (P : W ⟶ (labelledPairs b).space x a)
    (hv : (P ≫ state x a b) ≫ stepMap (ofFun (m' := 2) ![0, 2]) (𝟙 _) = P ≫ state x a b)
    (hl : (P ≫ floor x a b) ≫ stepMap (ofFun (m' := 3) ![1, 0, 3]) (𝟙 _) = P ≫ floor x a b)
    (hq : (P ≫ lower x a b) ≫ stepMap (ofFun (m' := 2) ![1, 0]) (𝟙 _) = P ≫ lower x a b)
    (hz : (P ≫ lower x a b) ≫ stepMap (ofFun (m' := 1) ![1, 0]) (σ (Fin.last (b + 1))).op =
      P ≫ sheet x a b) (hr : P ≫ rim x a b = constAt x (ofFun ![1]) _ _ _)
    (hs : P ≫ side x a b = constAt x (𝟙 _) _ _ _) : (P ≫ right) ≫ ofRight hR₀ = P := by
  have key {m m' m'' : SegalGamma} {c c' c'' : SimplexCategoryᵒᵖ}
      (y : (labelledPairs b).space x a ⟶ (grids R).obj (m, op a, c))
      {γ : m ⟶ m'} {β : c ⟶ c'} {γ' : m' ⟶ m''} {β' : c' ⟶ c''} {γ'' : m ⟶ m''} {β'' : c ⟶ c''}
      (h : γ ≫ γ' = γ'') (h' : β ≫ β' = β'') :
      P ≫ (y ≫ stepMap γ β) ≫ stepMap γ' β' = (P ≫ y) ≫ stepMap γ'' β'' := by
    rw [stepMap_stepMap, h, h', Category.assoc]
  refine hom_ext ?_ ?_ ?_ ?_ ?_ ?_
  · exact (key (state x a b) (γ := ofFun (m' := 1) ![0, 1]) (β := 𝟙 _) (γ' := ofFun (m' := 2) ![2])
      (β' := 𝟙 _) (SegalGamma.hom_ext (by decide)) rfl).trans hv
  · exact (key (floor x a b) (γ := ofFun (m' := 2) ![1, 0, 2]) (β := 𝟙 _)
      (γ' := ofFun (m' := 3) ![1, 3]) (β' := 𝟙 _) (SegalGamma.hom_ext (by decide)) rfl).trans hl
  · exact (key (lower x a b) (γ := ofFun (m' := 1) ![1, 0]) (β := 𝟙 _) (γ' := ofFun (m' := 2) ![1])
      (β' := 𝟙 _) (SegalGamma.hom_ext (by decide)) rfl).trans hq
  · exact (key (lower x a b) (γ := ofFun (m' := 1) ![1, 0]) (β := 𝟙 _) (γ' := 𝟙 _)
      (β' := (σ (Fin.last (b + 1))).op) rfl rfl).trans hz
  · exact hr.symm
  · exact hs.symm

end Right

end AdditionalLemmas.CircleCore.labelledPairs

end
