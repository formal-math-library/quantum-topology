/-
The coupon with two adjacent ends joined by a cap, read on lists of ends.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.CapExpression
import Canon.DGGPR.StateSpace.Proofs.Model.Coupons
import Canon.DGGPR.StateSpace.Proofs.Twists.FootTurns

/-!
# Capped coupons

A cap on the middle part of a row `L ⊗ ((B, +)(B, -) ⊗ R)` is, on the lists of ends, the cap of a
finger on a part of the row of marks.  So the coupons of a filling followed by it are the coupons
with the left or with the right part capped.

## Main definitions

* `FieldTheoryResults.DGGPR.middleCap`: the cap of the middle part, on the lists of ends.

## Main results

* `FieldTheoryResults.DGGPR.capLeftCoupon_eq`, `FieldTheoryResults.DGGPR.capRightCoupon_eq`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR.Spanning DGGPR.StateSpace
open DefectTQFT.HandlebodyModel (rowAppendIso rowAppendIso_cons rowAppendIso_nil
  rowAppendIso_assoc)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The cap of the middle part of a row, read on lists of ends. -/
def middleCap (L R : FreeMonoidalCategory (C × Bool)) (B : C) {l l' : List (C × Bool)}
    (h : RibbonDiagramB.ends (L.tensor ((capRow B).tensor R)) = l)
    (h' : RibbonDiagramB.ends (L.tensor (FreeMonoidalCategory.unit.tensor R)) = l') :
    rowObj l ⟶ rowObj l' :=
  (rowObjIso (L.tensor ((capRow B).tensor R)) h).hom ≫ RibbonDiagramB.obj L ◁
      (ModifiedTrace.twistedEvaluation θ B ▷ RibbonDiagramB.obj R) ≫
    (rowObjIso (L.tensor (FreeMonoidalCategory.unit.tensor R)) h').inv

omit [BraidedCategory C] in
/-- The object of a juxtaposition read on the ends of a row. -/
theorem rowObjIso_tensor_rfl (A B : FreeMonoidalCategory (C × Bool)) :
    (rowObjIso (A.tensor B) rfl).hom =
      (rowAppendIso (RibbonDiagramB.ends A) (RibbonDiagramB.ends B)).inv ≫
        ((rowObjIso A rfl).hom ⊗ₘ (rowObjIso B rfl).hom) :=
  rowObjIso_tensor A B

omit [BraidedCategory C] in
/-- The object of a row along an equality of lists. -/
theorem rowObjIso_cast (Y : FreeMonoidalCategory (C × Bool)) {l : List (C × Bool)}
    (h : RibbonDiagramB.ends Y = l) :
    (rowObjIso Y h).hom = eqToHom (congrArg rowObj h.symm) ≫ (rowObjIso Y rfl).hom := by
  subst h
  simp

omit [BraidedCategory C] in
theorem rowAppendIso_nil_inv (T : List (C × Bool)) :
    (rowAppendIso [] T).inv = (λ_ (rowObj T)).inv := by
  exact Iso.inv_ext ((congrArg (· ≫ _) (rowAppendIso_nil T)).trans (Iso.hom_inv_id _))

omit [BraidedCategory C] in
/-- The object of a row behind nothing. -/
theorem rowObjIso_unit_tensor (R : FreeMonoidalCategory (C × Bool)) :
    (rowObjIso (FreeMonoidalCategory.unit.tensor R) rfl).hom =
      (λ_ (rowObj (RibbonDiagramB.ends R))).inv ≫ 𝟙_ C ◁ (rowObjIso R rfl).hom := by
  refine (rowObjIso_tensor_rfl _ R).trans ?_
  rw [← id_tensorHom, show (rowObjIso (FreeMonoidalCategory.unit :
    FreeMonoidalCategory (C × Bool)) rfl).hom = 𝟙 (𝟙_ C) from Category.id_comp _]
  exact congrArg (· ≫ _) (rowAppendIso_nil_inv _)

omit [RightRigidCategory C] [BraidedCategory C] in
/-- The cap of the first part, carried. -/
theorem cap_head {Z rP rR P O : C} (A : rP ⊗ rR ≅ Z) (iP : rP ≅ P) (iR : rR ≅ O)
    (Y : Z ≅ 𝟙_ C ⊗ (P ⊗ O)) (Y₀ : rR ≅ 𝟙_ C ⊗ (𝟙_ C ⊗ O)) (v : P ⟶ 𝟙_ C)
    (hY : Y.hom = (λ_ Z).inv ≫ 𝟙_ C ◁ (A.inv ≫ (iP.hom ⊗ₘ iR.hom)))
    (hY₀ : Y₀.hom = (λ_ rR).inv ≫ 𝟙_ C ◁ ((λ_ rR).inv ≫ 𝟙_ C ◁ iR.hom)) :
    Y.hom ≫ 𝟙_ C ◁ (v ▷ O) ≫ Y₀.inv = A.inv ≫ (iP.hom ≫ v) ▷ rR ≫ (λ_ rR).hom := by
  have core : (iP.hom ⊗ₘ iR.hom) ≫ v ▷ O =
      (iP.hom ≫ v) ▷ rR ≫ 𝟙_ C ◁ iR.hom := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, ← tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [← Category.assoc, Iso.comp_inv_eq, hY, hY₀]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, core]
  simp

omit [RightRigidCategory C] [BraidedCategory C] in
/-- The cap of the middle part, carried. -/
theorem cap_middle {Z Z' rT rL rP rR rLP Z₀ oL P O : C} (cast : Z ⟶ Z') (A : rP ⊗ rR ≅ rT)
    (B : rL ⊗ rT ≅ Z') (A₁ : rLP ⊗ rR ≅ Z) (A₂ : rL ⊗ rP ≅ rLP) (B₀ : rL ⊗ rR ≅ Z₀)
    (iL : rL ≅ oL) (iP : rP ≅ P) (iR : rR ≅ O) (Y : Z ≅ oL ⊗ (P ⊗ O))
    (Y₀ : Z₀ ≅ oL ⊗ (𝟙_ C ⊗ O)) (v : P ⟶ 𝟙_ C)
    (ha : A₂.hom ▷ rR ≫ A₁.hom ≫ cast = (α_ rL rP rR).hom ≫ rL ◁ A.hom ≫ B.hom)
    (hY : Y.hom = cast ≫ B.inv ≫ (iL.hom ⊗ₘ (A.inv ≫ (iP.hom ⊗ₘ iR.hom))))
    (hY₀ : Y₀.hom = B₀.inv ≫ (iL.hom ⊗ₘ ((λ_ rR).inv ≫ 𝟙_ C ◁ iR.hom))) :
    Y.hom ≫ oL ◁ (v ▷ O) ≫ Y₀.inv =
      A₁.inv ≫ (A₂.inv ≫ rL ◁ (iP.hom ≫ v) ≫ (ρ_ rL).hom) ▷ rR ≫ B₀.hom := by
  have hc : cast ≫ B.inv ≫ rL ◁ A.inv = A₁.inv ≫ A₂.inv ▷ rR ≫ (α_ rL rP rR).hom := by
    rw [Iso.eq_inv_comp, ← cancel_epi (A₂.hom ▷ rR), reassoc_of% ha]
    simp
  have core : (iP.hom ⊗ₘ iR.hom) ≫ v ▷ O = ((iP.hom ≫ v) ▷ rR ≫ (λ_ rR).hom) ≫
      (λ_ rR).inv ≫ 𝟙_ C ◁ iR.hom := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    simp [MonoidalCategory.tensorHom_def]
  have e : Y.hom ≫ oL ◁ (v ▷ O) = cast ≫ B.inv ≫ rL ◁ A.inv ≫
      rL ◁ ((iP.hom ≫ v) ▷ rR ≫ (λ_ rR).hom) ≫
        (iL.hom ⊗ₘ ((λ_ rR).inv ≫ 𝟙_ C ◁ iR.hom)) := by
    rw [hY, Category.assoc, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.assoc, core]
    simp only [← id_tensorHom rL, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]
  rw [← Category.assoc, Iso.comp_inv_eq, e, hY₀, reassoc_of% hc]
  simp

/-- The cap of the middle part is the cap of a finger. -/
theorem rowObjIso_capRow_comp (B : C) :
    (rowObjIso (capRow B) rfl).hom ≫ ModifiedTrace.twistedEvaluation θ B = fingerCap θ B := by
  have e : (rowAppendIso [(B, true)] [(B, false)]).hom = 𝟙 (B ⊗ (Bᘁ : C)) := by
    refine (rowAppendIso_cons (B, true) [] [(B, false)]).trans ?_
    rw [rowAppendIso_nil]
    show (ρ_ B).inv ▷ (Bᘁ : C) ≫ (α_ B (𝟙_ C) (Bᘁ : C)).hom ≫ B ◁ (λ_ (Bᘁ : C)).hom ≫
      𝟙 (B ⊗ (Bᘁ : C)) = _
    simp
  have h : (rowObjIso (capRow B) rfl).hom = 𝟙 (B ⊗ (Bᘁ : C)) := by
    refine (rowObjIso_tensor_rfl _ _).trans ?_
    refine (Iso.inv_comp_eq _).2 ?_
    show (𝟙 B ≫ 𝟙 B) ⊗ₘ (𝟙 (Bᘁ : C) ≫ 𝟙 (Bᘁ : C)) =
      (rowAppendIso [(B, true)] [(B, false)]).hom ≫ 𝟙 (B ⊗ (Bᘁ : C))
    rw [Category.id_comp, Category.id_comp, id_tensorHom_id]
    exact ((congrArg (· ≫ 𝟙 _) e).trans (Category.comp_id _)).symm
  exact (congrArg (· ≫ _) h).trans (Category.id_comp _)

/-- The middle cap with nothing on its left. -/
theorem middleCap_nil (R : FreeMonoidalCategory (C × Bool)) (B : C) {S : List (C × Bool)}
    (hR : RibbonDiagramB.ends R = S) {h : RibbonDiagramB.ends
      (FreeMonoidalCategory.unit.tensor ((capRow B).tensor R)) = fingerRow B ++ S} {h'} :
    middleCap θ FreeMonoidalCategory.unit R B (l' := S) h h' =
      (rowAppendIso (fingerRow B) S).inv ≫ fingerCap θ B ▷ rowObj S ≫ (λ_ (rowObj S)).hom := by
  subst hR
  refine (cap_head (rowAppendIso (fingerRow B) (RibbonDiagramB.ends R))
    (rowObjIso (capRow B) rfl) (rowObjIso R rfl)
    (rowObjIso (FreeMonoidalCategory.unit.tensor ((capRow B).tensor R)) rfl)
    (rowObjIso (FreeMonoidalCategory.unit.tensor (FreeMonoidalCategory.unit.tensor R)) rfl)
    (ModifiedTrace.twistedEvaluation θ B)
    ((rowObjIso_unit_tensor _).trans (congrArg (fun m => (λ_ _).inv ≫ 𝟙_ C ◁ m)
      (rowObjIso_tensor_rfl _ R)))
    ((rowObjIso_unit_tensor _).trans (congrArg (fun m => (λ_ _).inv ≫ 𝟙_ C ◁ m)
      (rowObjIso_unit_tensor R)))).trans ?_
  exact congrArg (fun m => (rowAppendIso (fingerRow B) (RibbonDiagramB.ends R)).inv ≫
    m ▷ rowObj (RibbonDiagramB.ends R) ≫ (λ_ _).hom) (rowObjIso_capRow_comp θ B)

/-- The middle cap behind a part. -/
theorem middleCap_behind (L R : FreeMonoidalCategory (C × Bool)) (B : C) {r F : List (C × Bool)}
    (hL : RibbonDiagramB.ends L = r) (hR : RibbonDiagramB.ends R = F)
    {h : RibbonDiagramB.ends (L.tensor ((capRow B).tensor R)) = (r ++ fingerRow B) ++ F}
    {h' : RibbonDiagramB.ends (L.tensor (FreeMonoidalCategory.unit.tensor R)) = r ++ F} :
    middleCap θ L R B h h' =
      (rowAppendIso (r ++ fingerRow B) F).inv ≫ ((rowAppendIso r (fingerRow B)).inv ≫
        rowObj r ◁ fingerCap θ B ≫ (ρ_ (rowObj r)).hom) ▷ rowObj F ≫ (rowAppendIso r F).hom := by
  subst hL hR
  have ha := rowAppendIso_assoc (RibbonDiagramB.ends L) (fingerRow B) (RibbonDiagramB.ends R)
  refine (cap_middle (eqToHom (congrArg rowObj h.symm))
    (rowAppendIso (fingerRow B) (RibbonDiagramB.ends R))
    (rowAppendIso (RibbonDiagramB.ends L) (fingerRow B ++ RibbonDiagramB.ends R))
    (rowAppendIso (RibbonDiagramB.ends L ++ fingerRow B) (RibbonDiagramB.ends R))
    (rowAppendIso (RibbonDiagramB.ends L) (fingerRow B))
    (rowAppendIso (RibbonDiagramB.ends L) (RibbonDiagramB.ends R))
    (rowObjIso L rfl) (rowObjIso (capRow B) rfl) (rowObjIso R rfl) (rowObjIso _ h)
    (rowObjIso _ h') (ModifiedTrace.twistedEvaluation θ B) ha ?_ ?_).trans ?_
  · exact (rowObjIso_cast _ h).trans (congrArg (_ ≫ ·) ((rowObjIso_tensor_rfl L _).trans
      (congrArg (fun m => _ ≫ ((rowObjIso L rfl).hom ⊗ₘ m)) (rowObjIso_tensor_rfl _ R))))
  · exact (rowObjIso_tensor_rfl L _).trans
      (congrArg (fun m => _ ≫ ((rowObjIso L rfl).hom ⊗ₘ m)) (rowObjIso_unit_tensor R))
  · exact congrArg (fun m => (rowAppendIso (RibbonDiagramB.ends L ++ fingerRow B)
      (RibbonDiagramB.ends R)).inv ≫ ((rowAppendIso (RibbonDiagramB.ends L) (fingerRow B)).inv ≫
        rowObj (RibbonDiagramB.ends L) ◁ m ≫ (ρ_ _).hom) ▷ rowObj (RibbonDiagramB.ends R) ≫
          (rowAppendIso (RibbonDiagramB.ends L) (RibbonDiagramB.ends R)).hom)
      (rowObjIso_capRow_comp θ B)

variable {g : ℕ} {X : Fin (g + 1) → C}

/-- The ends of the feet. -/
abbrev footRows (X : Fin (g + 1) → C) : List (C × Bool) :=
  (List.ofFn fun j => [(X j, false), (X j, true)]).flatten

/-- **The coupon with the left part capped.** -/
theorem capLeftCoupon_eq {A B : C} (R : FreeMonoidalCategory (C × Bool))
    (hR : RibbonDiagramB.ends R = fingerRow A ++ footRows X)
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g (fingerRow B ++ fingerRow A) X)) {h h'} :
    capLeftCoupon (fingerCap θ B) φ =
      φ ≫ middleCap θ FreeMonoidalCategory.unit R B
        (l := fillingRow g (fingerRow B ++ fingerRow A) X)
        (l' := fillingRow g (fingerRow A) X) h h' := by
  refine Eq.trans ?_ (congrArg (φ ≫ ·) (middleCap_nil θ R B hR)).symm
  have ha := rowAppendIso_assoc (fingerRow B) (fingerRow A) (footRows X)
  have key : ∀ {rC rA F O Z ZA W : C} (a₁ : rC ⊗ rA ≅ W) (a₂ : W ⊗ F ≅ Z) (a₃ : rA ⊗ F ≅ ZA)
      (a₄ : rC ⊗ ZA ≅ Z) (s : F ≅ O) (c : rC ⟶ 𝟙_ C),
      a₁.hom ▷ F ≫ a₂.hom = (α_ rC rA F).hom ≫ rC ◁ a₃.hom ≫ a₄.hom →
        (a₂.symm ≪≫ whiskerLeftIso W s).hom ≫ (a₁.inv ≫ c ▷ rA ≫ (λ_ rA).hom) ▷ O ≫
            (a₃.symm ≪≫ whiskerLeftIso rA s).inv =
          a₄.inv ≫ c ▷ ZA ≫ (λ_ ZA).hom := by
    intro rC rA F O Z ZA W a₁ a₂ a₃ a₄ s c ha
    have ha' : a₂ = whiskerRightIso a₁.symm F ≪≫ α_ rC rA F ≪≫ whiskerLeftIso rC a₃ ≪≫ a₄ :=
      Iso.ext ((cancel_epi (a₁.hom ▷ F)).1 (ha.trans (by simp)))
    subst ha'
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_inv, comp_whiskerRight, Category.assoc]
    have hx : ∀ {P Q : C} (x : P ≅ Q), rC ◁ x.hom ≫ c ▷ Q ≫ (λ_ Q).hom ≫ x.inv =
        c ▷ P ≫ (λ_ P).hom := fun x => by simp [whisker_exchange_assoc]
    refine Eq.trans ?_ (congrArg (a₄.inv ≫ ·) (hx (a₃.symm ≪≫ whiskerLeftIso rA s)))
    simp [← whisker_exchange_assoc a₁.hom]
  exact congrArg (φ ≫ ·) (key (rowAppendIso (fingerRow B) (fingerRow A))
    (rowAppendIso (fingerRow B ++ fingerRow A) (footRows X))
    (rowAppendIso (fingerRow A) (footRows X))
    (rowAppendIso (fingerRow B) (fingerRow A ++ footRows X)) (loopRowSplit (g + 1) X)
    (fingerCap θ B) ((congrArg ((rowAppendIso (fingerRow B) (fingerRow A)).hom ▷ _ ≫ ·)
      (Category.comp_id _).symm).trans ha))

/-- **The coupon with the right part capped.** -/
theorem capRightCoupon_eq {A B : C} (L R : FreeMonoidalCategory (C × Bool))
    (hL : RibbonDiagramB.ends L = fingerRow B) (hR : RibbonDiagramB.ends R = footRows X)
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g (fingerRow B ++ fingerRow A) X)) {h h'} :
    capRightCoupon (fingerCap θ A) φ =
      φ ≫ middleCap θ L R A (l := fillingRow g (fingerRow B ++ fingerRow A) X)
        (l' := fillingRow g (fingerRow B) X) h h' := by
  refine Eq.trans ?_ (congrArg (φ ≫ ·) (middleCap_behind θ L R A hL hR)).symm
  refine congrArg (φ ≫ ·) ?_
  show ((rowAppendIso _ _).symm ≪≫ whiskerLeftIso _ (loopRowSplit (g + 1) X)).hom ≫ _ ≫
    ((rowAppendIso _ _).symm ≪≫ whiskerLeftIso _ (loopRowSplit (g + 1) X)).inv = _
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Category.assoc]
  rw [whisker_exchange_assoc, whiskerLeft_hom_inv_assoc]

end FieldTheoryResults.DGGPR

end
