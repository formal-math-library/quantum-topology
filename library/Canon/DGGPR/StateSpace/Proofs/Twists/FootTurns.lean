/-
Turns of segments of the row of a filling that are feet of loops.
-/
import Canon.DGGPR.StateSpace.Proofs.Twists.ColumnPlaces
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnedReadings
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Rows

/-!
# Turns of feet

The twist of the middle part of a row `L ⊗ (P ⊗ R)` is, on the list of its ends, the turn of a
segment.  On the ends of the coupon of a filling the turn of the two feet between adjacent loops is
their inner twist.

## Main results

* `FieldTheoryResults.DGGPR.rowObjIso_comp_twist`: the middle part of a row is a segment.
* `FieldTheoryResults.DGGPR.comp_rowTurn_feet`: turned coupons.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR.Spanning DGGPR.StateSpace
open DefectTQFT.HandlebodyModel (pairRow rowTurn rowAppendIso rowConsIso rowTurn_cons
  rowTurn_eq rowTurn_append_zero rowTurn_append_right rowAppendIso_cons rowAppendIso_nil)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Rows

variable [RightRigidCategory C]

/-- The object of a juxtaposition read on the concatenation of the ends of the two rows. -/
theorem rowObjIso_tensor (A B : FreeMonoidalCategory (C × Bool)) :
    (rowObjIso (A.tensor B) (l := RibbonDiagramB.ends A ++ RibbonDiagramB.ends B) rfl).hom =
      (rowAppendIso (RibbonDiagramB.ends A) (RibbonDiagramB.ends B)).inv ≫
        ((rowObjIso A rfl).hom ⊗ₘ (rowObjIso B rfl).hom) := by
  have key : ∀ {a b c a' b' : List C} {Z W : C} (ha : a = a') (hb : b = b') (hc : a ++ b = c)
      (hc' : c = a' ++ b') (p : RibbonGraphB.tensorList a' ≅ Z)
      (q : RibbonGraphB.tensorList b' ≅ W),
      ((RibbonGraphB.tensorListAppend a b).hom ≫
          eqToHom (congrArg RibbonGraphB.tensorList hc)) ≫
          eqToHom (congrArg RibbonGraphB.tensorList hc') ≫
            (RibbonDiagramB.tensorListAppend a' b').hom ≫ (p.hom ⊗ₘ q.hom) =
        (eqToHom (congrArg RibbonGraphB.tensorList ha) ≫ p.hom) ⊗ₘ
          (eqToHom (congrArg RibbonGraphB.tensorList hb) ≫ q.hom) := by
    intro a b c a' b' Z W ha hb hc hc' p q
    subst ha hb hc
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rw [reassoc_of% RibbonDiagramB.tensorListAppend_comp_tensorListAppend a b]
  exact (Iso.eq_inv_comp _).2 (key (endObjs_eq_map_endColour A).symm
    (endObjs_eq_map_endColour B).symm List.map_append.symm
    (endObjs_eq_map_endColour (A.tensor B)).symm
    (RibbonDiagramB.rowIso A) (RibbonDiagramB.rowIso B))

variable (θ : 𝟭 C ≅ 𝟭 C)

omit [RightRigidCategory C] in
/-- A twist of the middle of three parts, carried. -/
theorem comp_twist_middle {oL oP oR rL rP rR Y T : C} (iL : rL ≅ oL) (iP : rP ≅ oP) (iR : rR ≅ oR)
    (A : rP ⊗ rR ≅ T) (B : rL ⊗ T ≅ Y) (f : Y ≅ oL ⊗ (oP ⊗ oR)) (g : T ≅ oP ⊗ oR)
    (hf : f.hom = B.inv ≫ (iL.hom ⊗ₘ g.hom)) (hg : g.hom = A.inv ≫ (iP.hom ⊗ₘ iR.hom))
    (t : rP ⟶ rP) (u : oP ⟶ oP) (hn : t ≫ iP.hom = iP.hom ≫ u) :
    f.hom ≫ oL ◁ (u ▷ oR) ≫ f.inv = B.inv ≫ rL ◁ (A.inv ≫ t ▷ rR ≫ A.hom) ≫ B.hom := by
  rw [← Category.assoc, Iso.comp_inv_eq, hf]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  congr 1
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp, hg]
  congr 1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  congr 1
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp, hn]

/-- **The middle part of a row is a segment of its ends.** -/
theorem rowObjIso_comp_twist (L P R : FreeMonoidalCategory (C × Bool)) {l : List (C × Bool)}
    (h : RibbonDiagramB.ends (L.tensor (P.tensor R)) = l) :
    (rowObjIso (L.tensor (P.tensor R)) h).hom ≫ RibbonDiagramB.obj L ◁
        (θ.hom.app (RibbonDiagramB.obj P) ▷ RibbonDiagramB.obj R) ≫
          (rowObjIso (L.tensor (P.tensor R)) h).inv =
      rowTurn θ l (RibbonDiagramB.ends L).length (RibbonDiagramB.ends P).length := by
  subst h
  refine Eq.trans ?_ (rowTurn_eq θ (P := RibbonDiagramB.ends L) (S := RibbonDiagramB.ends P)
    (Q := RibbonDiagramB.ends R) (by simp) (by simp)
    (by simp) rfl).symm
  refine (comp_twist_middle (rowObjIso L rfl) (rowObjIso P rfl) (rowObjIso R rfl) _ _
    (rowObjIso (L.tensor (P.tensor R)) rfl) (rowObjIso (P.tensor R) rfl)
    (rowObjIso_tensor L (P.tensor R)) (rowObjIso_tensor P R) _ _
    (θ.hom.naturality (rowObjIso P rfl).hom).symm).trans ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Two ends taken off the front of a row. -/
abbrev splitTwo (a b : C × Bool) (R : List (C × Bool)) :
    rowObj (a :: b :: R) ≅ (endColour a ⊗ endColour b) ⊗ rowObj R :=
  rowConsIso a (b :: R) ≪≫ whiskerLeftIso (endColour a) (rowConsIso b R) ≪≫ (α_ _ _ _).symm

/-- The turn of the first end. -/
theorem rowTurn_zero_one (b : C × Bool) (R : List (C × Bool)) :
    rowTurn θ (b :: R) 0 1 =
      (rowConsIso b R).hom ≫ θ.hom.app (endColour b) ▷ rowObj R ≫ (rowConsIso b R).inv := by
  have e : (rowAppendIso [b] R).hom = (rowConsIso b R).inv := by
    rw [rowAppendIso_cons, rowAppendIso_nil]
    show (ρ_ (endColour b)).inv ▷ rowObj R ≫ (α_ _ _ _).hom ≫
      endColour b ◁ (λ_ (rowObj R)).hom ≫ (rowConsIso b R).inv = _
    simp
  have h : (rowAppendIso [b] R).hom ≫ rowTurn θ (b :: R) 0 1 =
      θ.hom.app (endColour b) ▷ rowObj R ≫ (rowAppendIso [b] R).hom :=
    rowTurn_append_zero θ [b] R
  have h' : (rowConsIso b R).inv ≫ rowTurn θ (b :: R) 0 1 =
      θ.hom.app (endColour b) ▷ rowObj R ≫ (rowConsIso b R).inv :=
    ((congrArg (· ≫ rowTurn θ (b :: R) 0 1) e).symm.trans h).trans (congrArg (_ ≫ ·) e)
  exact (Iso.inv_comp_eq _).1 h'

/-- The turn of the first two ends. -/
theorem rowTurn_zero_two (b c : C × Bool) (R : List (C × Bool)) :
    rowTurn θ (b :: c :: R) 0 2 = (splitTwo b c R).hom ≫
      θ.hom.app (endColour b ⊗ endColour c) ▷ rowObj R ≫ (splitTwo b c R).inv := by
  have e : (rowAppendIso [b, c] R).hom = (splitTwo b c R).inv := by
    rw [rowAppendIso_cons, rowAppendIso_cons, rowAppendIso_nil]
    show 𝟙 (endColour b ⊗ endColour c) ▷ rowObj R ≫ (α_ _ _ _).hom ≫
      endColour b ◁ ((ρ_ (endColour c)).inv ▷ rowObj R ≫ (α_ _ _ _).hom ≫
        endColour c ◁ (λ_ (rowObj R)).hom ≫ (rowConsIso c R).inv) ≫
          (rowConsIso b (c :: R)).inv =
      ((α_ _ _ _).hom ≫ endColour b ◁ (rowConsIso c R).inv) ≫ (rowConsIso b (c :: R)).inv
    simp
  have h : (rowAppendIso [b, c] R).hom ≫ rowTurn θ (b :: c :: R) 0 2 =
      θ.hom.app (endColour b ⊗ endColour c) ▷ rowObj R ≫ (rowAppendIso [b, c] R).hom :=
    rowTurn_append_zero θ [b, c] R
  have h' : (splitTwo b c R).inv ≫ rowTurn θ (b :: c :: R) 0 2 =
      θ.hom.app (endColour b ⊗ endColour c) ▷ rowObj R ≫ (splitTwo b c R).inv :=
    ((congrArg (· ≫ rowTurn θ (b :: c :: R) 0 2) e).symm.trans h).trans (congrArg (_ ≫ ·) e)
  exact (Iso.inv_comp_eq _).1 h'

/-- The turn of a segment behind the first two ends. -/
theorem rowTurn_behind_two (a b : C × Bool) (R : List (C × Bool)) (i m : ℕ) :
    rowTurn θ (a :: b :: R) (i + 2) m = (splitTwo a b R).hom ≫
      (endColour a ⊗ endColour b) ◁ rowTurn θ R i m ≫ (splitTwo a b R).inv := by
  rw [show i + 2 = i + 1 + 1 from rfl, rowTurn_cons, rowTurn_cons]
  simp [splitTwo]

/-- The turn of the second and third ends. -/
theorem rowTurn_one_two (a b c d : C × Bool) (R : List (C × Bool)) :
    rowTurn θ (a :: b :: c :: d :: R) 1 2 =
      ((splitTwo a b (c :: d :: R)).hom ≫
          (endColour a ⊗ endColour b) ◁ (splitTwo c d R).hom ≫ (α_ _ _ _).inv) ≫
        ((α_ (endColour a) (endColour b) (endColour c ⊗ endColour d)).hom ≫
          endColour a ◁ ((α_ (endColour b) (endColour c) (endColour d)).inv ≫
            θ.hom.app (endColour b ⊗ endColour c) ▷ endColour d ≫
              (α_ (endColour b) (endColour c) (endColour d)).hom) ≫
          (α_ (endColour a) (endColour b) (endColour c ⊗ endColour d)).inv) ▷ rowObj R ≫
      ((α_ _ _ _).hom ≫ (endColour a ⊗ endColour b) ◁ (splitTwo c d R).inv ≫
        (splitTwo a b (c :: d :: R)).inv) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, rowTurn_cons, rowTurn_zero_two]
  have h2 : ∀ {Z : C} (e : rowObj (d :: R) ≅ Z)
      (t : endColour b ⊗ endColour c ⟶ endColour b ⊗ endColour c),
      t ▷ rowObj (d :: R) = (endColour b ⊗ endColour c) ◁ e.hom ≫
        t ▷ Z ≫ (endColour b ⊗ endColour c) ◁ e.inv :=
    fun e t => by rw [← whisker_exchange, whiskerLeft_hom_inv_assoc]
  rw [h2 (rowConsIso d R)]
  simp only [splitTwo, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_inv]
  monoidal

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The feet of the first loop come first. -/
theorem pairRow_cons (n : ℕ) (X : Fin (n + 1) → C) :
    pairRow X =
      (X 0, false) :: (X 0, true) :: pairRow fun j => X j.succ := by
  simp only [pairRow, List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append]

/-- The feet of the first loop taken off. -/
theorem loopRowSplit_succ (n : ℕ) (X : Fin (n + 1) → C) :
    (loopRowSplit (n + 1) X).hom = eqToHom (congrArg rowObj (pairRow_cons n X)) ≫
      (splitTwo (X 0, false) (X 0, true) (pairRow fun j => X j.succ)).hom ≫
        (((X 0)ᘁ : C) ⊗ X 0) ◁ (loopRowSplit n fun j => X j.succ).hom := by
  have key : ∀ {A A' B M D : C} (e : A ≅ A') (w : A' ≅ B) (a : B ≅ M) (l : M ≅ D),
      (e ≪≫ w ≪≫ a ≪≫ l).hom = e.hom ≫ (Iso.refl A' ≪≫ w ≪≫ a).hom ≫ l.hom :=
    fun e w a l => by simp
  exact key _ _ _ _

/-- An endomorphism carried along an equality of rows. -/
theorem conj_congr {R R' : List (C × Bool)} (h : R = R')
    (F : ∀ R, rowObj R ⟶ rowObj R) {Z : C} {S : rowObj R ≅ Z} {S' : rowObj R' ⟶ Z} {a : Z ⟶ Z}
    (hS : S.hom = eqToHom (congrArg rowObj h) ≫ S') (he : F R' ≫ S' = S' ≫ a) :
    F R = S.hom ≫ a ≫ S.inv := by
  subst h
  rw [← Category.assoc, Iso.eq_comp_inv, hS, eqToHom_refl, Category.id_comp]
  exact he

omit [RightRigidCategory C] in
/-- An endomorphism of the first part, carried. -/
theorem conj_head {Z P R T : C} (S : Z ≅ P ⊗ R) (L : R ⟶ T) {x : P ⟶ P} {t : Z ⟶ Z}
    (ht : t = S.hom ≫ x ▷ R ≫ S.inv) : t ≫ S.hom ≫ P ◁ L = (S.hom ≫ P ◁ L) ≫ x ▷ T := by
  simp [ht, whisker_exchange]

omit [RightRigidCategory C] in
/-- An endomorphism of the second part, carried. -/
theorem conj_behind {Z P R T : C} (S : Z ≅ P ⊗ R) (L : R ≅ T) {a : T ⟶ T} {t : Z ⟶ Z}
    {t' : R ⟶ R} (ht : t = S.hom ≫ P ◁ t' ≫ S.inv) (ht' : t' = L.hom ≫ a ≫ L.inv) :
    t ≫ S.hom ≫ P ◁ L.hom = (S.hom ≫ P ◁ L.hom) ≫ P ◁ a := by
  simp [ht, ht']

/-- The turn of the inner of two pairs of ends, read on the pairs. -/
theorem rowTurn_inner (a b c d : C × Bool) {Rc R : List (C × Bool)} (e : Rc = c :: d :: R)
    {T : C} {L₁ : rowObj Rc ⟶ (endColour c ⊗ endColour d) ⊗ T} {L : rowObj R ⟶ T}
    (h₁ : L₁ = eqToHom (congrArg rowObj e) ≫ (splitTwo c d R).hom ≫
      (endColour c ⊗ endColour d) ◁ L) :
    rowTurn θ (a :: b :: Rc) 1 2 ≫ (splitTwo a b Rc).hom ≫
        (endColour a ⊗ endColour b) ◁ L₁ =
      ((splitTwo a b Rc).hom ≫ (endColour a ⊗ endColour b) ◁ L₁) ≫
        (α_ (endColour a ⊗ endColour b) (endColour c ⊗ endColour d) T).inv ≫
          ((α_ (endColour a) (endColour b) (endColour c ⊗ endColour d)).hom ≫
            endColour a ◁ ((α_ (endColour b) (endColour c) (endColour d)).inv ≫
              θ.hom.app (endColour b ⊗ endColour c) ▷ endColour d ≫
                (α_ (endColour b) (endColour c) (endColour d)).hom) ≫
            (α_ (endColour a) (endColour b) (endColour c ⊗ endColour d)).inv) ▷ T ≫
          (α_ (endColour a ⊗ endColour b) (endColour c ⊗ endColour d) T).hom := by
  subst e h₁
  rw [rowTurn_one_two, eqToHom_refl, Category.id_comp]
  generalize ((α_ (endColour a) (endColour b) (endColour c ⊗ endColour d)).hom ≫ _ ≫
    (α_ (endColour a) (endColour b) (endColour c ⊗ endColour d)).inv) = x
  generalize splitTwo a b (c :: d :: R) = S
  generalize splitTwo c d R = S'
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
    whiskerLeft_inv_hom_assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

end Rows

section Feet

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable [RigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- **The turn of the two feet between adjacent loops is their inner twist.** -/
theorem rowTurn_pairRow_two : ∀ (n : ℕ) (X : Fin (n + 1) → C) (j : Fin n),
    rowTurn θ (pairRow X) (2 * j + 1) 2 =
      (loopRowSplit (n + 1) X).hom ≫
        atLoopPair n X j (innerTwist θ (X j.castSucc) (X j.succ)).hom ≫
          (loopRowSplit (n + 1) X).inv
  | 0, _, j => j.elim0
  | n + 1, X, j => by
    refine Fin.cases ?_ (fun l => ?_) j
    · exact conj_congr (pairRow_cons (n + 1) X) (fun R => rowTurn θ R 1 2)
        (loopRowSplit_succ (n + 1) X) (rowTurn_inner θ _ _ _ _
          (pairRow_cons n fun j => X j.succ) (loopRowSplit_succ n fun j => X j.succ))
    · rw [show 2 * ((l.succ : Fin (n + 1)) : ℕ) + 1 = 2 * (l : ℕ) + 1 + 2 by simp; ring]
      exact conj_congr (pairRow_cons (n + 1) X)
        (fun R => rowTurn θ R (2 * (l : ℕ) + 1 + 2) 2) (loopRowSplit_succ (n + 1) X)
        (conj_behind _ _ (rowTurn_behind_two θ _ _ _ _ _)
          (rowTurn_pairRow_two n (fun j => X j.succ) l))

/-- The turn of a segment of the feet, beside the row, turns the coupon. -/
theorem comp_rowTurn_behind {g : ℕ} {r : List (C × Bool)} {X : Fin (g + 1) → C} {i m : ℕ}
    {a : RibbonDiagramB.obj (loopRow (g + 1) X) ⟶ RibbonDiagramB.obj (loopRow (g + 1) X)}
    (h : rowTurn θ (pairRow X) i m =
      (loopRowSplit (g + 1) X).hom ≫ a ≫ (loopRowSplit (g + 1) X).inv)
    (φ : 𝟙_ C ⟶ rowObj (Handlebody.handleRow g r (DefectTQFT.HandlebodyModel.loopColours g X))) :
    φ ≫ rowTurn θ (Handlebody.handleRow g r (DefectTQFT.HandlebodyModel.loopColours g X))
        (r.length + i) m = turnCoupon a φ := by
  have e := (Iso.eq_inv_comp _).2 (rowTurn_append_right θ (pairRow X) i m r)
  have key : ∀ {Z P Q T : C} (A : P ⊗ Q ≅ Z) (L : Q ≅ T) (x : T ⟶ T),
      A.inv ≫ P ◁ (L.hom ≫ x ≫ L.inv) ≫ A.hom =
        (A.symm ≪≫ whiskerLeftIso P L).hom ≫ P ◁ x ≫ (A.symm ≪≫ whiskerLeftIso P L).inv :=
    fun A L x => by simp
  refine congrArg (φ ≫ ·) (e.trans ?_)
  rw [h]
  exact key _ _ _

/-- **A coupon with the two feet between adjacent loops turned.** -/
theorem comp_rowTurn_feet {g : ℕ} {r : List (C × Bool)} {X : Fin (g + 1) → C} (j : Fin g)
    (φ : 𝟙_ C ⟶ rowObj (Handlebody.handleRow g r (DefectTQFT.HandlebodyModel.loopColours g X))) :
    φ ≫ rowTurn θ (Handlebody.handleRow g r (DefectTQFT.HandlebodyModel.loopColours g X))
        (r.length + (2 * j + 1)) 2 =
      turnCoupon (atLoopPair g X j (innerTwist θ (X j.castSucc) (X j.succ)).hom) φ :=
  comp_rowTurn_behind θ (rowTurn_pairRow_two θ g X j) φ

end Feet

end FieldTheoryResults.DGGPR

end
