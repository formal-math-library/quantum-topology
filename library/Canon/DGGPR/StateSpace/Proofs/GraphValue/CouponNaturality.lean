import Canon.DGGPR.StateSpace.Proofs.GraphValue.Balanced
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.Lyubashenko.Proofs.Bichrome.MappedReading

/-!
# The coupons of a word are dinatural in the labels of the cycles

The labels of the red cycles are functors of one object. The structure morphisms of the coend and
of the end are dinatural in it, and blue coupons do not depend on it.

## Main definitions

* `DGGPR.labels`: the colours for labels that depend on an object.

## Main results

* `DGGPR.isDinaturalCoupon_labels`: the coupons are dinatural in the object.
* `DGGPR.lineIdem_labelBox`: choices of a summand that differ at a coupon give zero.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.ColourSplit Lyubashenko.Bichrome Lyubashenko.Contraction

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C} {n : ℕ}

/-- The structure morphisms of the end are dinatural. -/
theorem endLeg_comp_whiskerRight {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hi : TensorCat.IsDinaturalDual (𝟭 C) i) {A B : C} (f : A ⟶ B) :
    endLeg i A ≫ f ▷ (Aᘁ : C) = endLeg i B ≫ B ◁ (fᘁ) := by
  have ev : ∀ X : C, endLeg i X ▷ (X ⊗ (ᘁX : C)) ≫ ε_ (X ⊗ (ᘁX : C)) (X ⊗ (Xᘁ : C)) =
      (Fᘁ : C) ◁ i X ≫ ε_ F (Fᘁ : C) := fun X => by
    have h := Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation (X := X ⊗ (ᘁX : C))
      HasRightDual.exact (ExactPairing.tensor (X₁ := X) (X₂ := (ᘁX : C)) (Y₁ := Xᘁ) (Y₂ := X))
    rw [endLeg, comp_whiskerRight, Category.assoc, rightDualTensorIso, h,
      rightAdjointMate_comp_evaluation]
  have hB : (B ◁ (fᘁ : (Bᘁ : C) ⟶ Aᘁ)) ▷ (A ⊗ (ᘁB : C)) ≫ ε_ (A ⊗ (ᘁB : C)) (B ⊗ (Aᘁ : C)) =
      (B ⊗ (Bᘁ : C)) ◁ (f ▷ (ᘁB : C)) ≫ ε_ (B ⊗ (ᘁB : C)) (B ⊗ (Bᘁ : C)) := by
    rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
    calc _ = 𝟙 _ ⊗≫ B ◁ ((fᘁ ▷ A ≫ ε_ A (Aᘁ : C)) ▷ (ᘁB : C)) ⊗≫ ε_ (ᘁB : C) B := by monoidal
      _ = _ := by rw [rightAdjointMate_comp_evaluation]; monoidal
  have hA : (f ▷ (Aᘁ : C)) ▷ (A ⊗ (ᘁB : C)) ≫ ε_ (A ⊗ (ᘁB : C)) (B ⊗ (Aᘁ : C)) =
      (A ⊗ (Aᘁ : C)) ◁ (A ◁ (ᘁf)) ≫ ε_ (A ⊗ (ᘁA : C)) (A ⊗ (Aᘁ : C)) := by
    rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
    calc _ = 𝟙 _ ⊗≫ (f ▷ (((Aᘁ : C) ⊗ A) ⊗ (ᘁB : C)) ≫ B ◁ (ε_ A (Aᘁ : C) ▷ (ᘁB : C))) ⊗≫
          ε_ (ᘁB : C) B := by monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (ε_ A (Aᘁ : C) ▷ (ᘁB : C)) ⊗≫ (f ▷ (ᘁB : C) ≫ ε_ (ᘁB : C) B) := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (ε_ A (Aᘁ : C) ▷ (ᘁB : C) ≫ 𝟙_ C ◁ (ᘁf)) ⊗≫ ε_ (ᘁA : C) A := by
        rw [← leftAdjointMate_comp_evaluation]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  refine Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := A ⊗ (ᘁB : C)) ?_
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hA, hB,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, ev, ev,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  exact congrArg (fun g => (Fᘁ : C) ◁ g ≫ ε_ F (Fᘁ : C)) (hi f).symm

/-- The colours of a word, when the labels of the cycles depend on an object. -/
def labels (T : Fin n → C ⥤ C) : C ⥤ (C ⊕ Fin n → C) where
  obj Y := Sum.elim _root_.id fun k => (T k).obj Y
  map f
    | .inl A => 𝟙 A
    | .inr k => (T k).map f
  map_id Y := by
    funext c
    obtain A | k := c
    · rfl
    · exact (T k).map_id Y
  map_comp f g := by
    funext c
    obtain A | k := c
    · exact (Category.id_comp (𝟙 A)).symm
    · exact (T k).map_comp f g

variable (T : Fin n → C ⥤ C)

theorem biLine_labels {s : List (TangleEnd (C ⊕ Fin n))} (hs : ∀ a ∈ s, a.1.isLeft = true)
    (Y Z Y' Z' : C) : biLine (labels T) Y Z s = biLine (labels T) Y' Z' s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨A | k, o⟩ := a
    · exact congrArg (_ ⊗ ·) (ih fun b hb => hs b (List.mem_cons_of_mem _ hb))
    · simpa using hs _ List.mem_cons_self

/-- A blue line does not depend on the label. -/
theorem biMap_labels {s : List (TangleEnd (C ⊕ Fin n))} (hs : ∀ a ∈ s, a.1.isLeft = true)
    {Y Z Y' Z' : C} (f : Y' ⟶ Y) (g : Z ⟶ Z') :
    biMap (labels T) f g s = eqToHom (biLine_labels T hs Y Z Y' Z') := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨A | k, o⟩ := a
    · have h := ih fun b hb => hs b (List.mem_cons_of_mem _ hb)
      have key : ∀ {X P Q : C} (e : X ⟶ X) (he : e = 𝟙 X) (h : P = Q) (h' : X ⊗ P = X ⊗ Q),
          e ⊗ₘ eqToHom h = eqToHom h' := by
        rintro X P _ _ rfl rfl _
        simp
      refine (congrArg (_ ⊗ₘ ·) h).trans (key _ ?_ _ _)
      cases o
      · exact rightAdjointMate_id
      · rfl
    · simpa using hs _ List.mem_cons_self

variable (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

/-- The coupons, when the labels of the cycles depend on an object. -/
abbrev labelBox (Y : C) : ∀ ⦃s t : List (TangleEnd (C ⊕ Fin n))⦄, CycleBox F n s t →
    (endsObject ((labels T).obj Y) s ⟶ endsObject ((labels T).obj Y) t) :=
  pullCoupon _root_.id ((labels T).obj Y) boxMap fun {_ _} x => fillBox i (fun k => (T k).obj Y) x

variable {i}

/-- **The coupons are dinatural** in the object on which the labels depend. -/
theorem isDinaturalCoupon_labels (hi : TensorCat.IsDinaturalDual (𝟭 C) i) :
    IsDinaturalCoupon (labels T) (labelBox T i) := by
  intro Y Z f s t x
  cases x with
  | blue x =>
    rw [biMap_labels T fun a ha => x.2 a (List.mem_append_left _ ha),
      biMap_labels T fun a ha => x.2 a (List.mem_append_left _ ha),
      biMap_labels T fun a ha => x.2 a (List.mem_append_right _ ha),
      biMap_labels T fun a ha => x.2 a (List.mem_append_right _ ha)]
    have key : ∀ {A B P Q P' Q' : C} (m : A ⟶ B) (a : P' = A) (b : B = Q') (p : P = P')
        (q : Q' = Q), eqToHom p ≫ (eqToHom a ≫ m ≫ eqToHom b) ≫ eqToHom q =
          eqToHom (p.trans a) ≫ m ≫ eqToHom (b.trans q) := by
      rintro A B _ _ _ _ m rfl rfl rfl rfl
      simp
    exact ((congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) (key x.1 _ _ _ _)).trans
      (key x.1 _ _ _ _)).trans ((congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _)
        (key x.1 _ _ _ _)).trans (key x.1 _ _ _ _)).symm
  | coend j =>
    have key : ∀ {X X' : C} (h : X ⟶ X') {a : X ⟶ X} {b : X' ⟶ X'} (_ : a = 𝟙 X) (_ : b = 𝟙 X'),
        (hᘁ ⊗ₘ (a ⊗ₘ 𝟙 (𝟙_ C))) ≫ ((Xᘁ : C) ◁ (ρ_ X).hom ≫
            TensorCat.toRightCoendLeg i X ≫ (ρ_ F).inv) ≫ (𝟙 F ⊗ₘ 𝟙 (𝟙_ C)) =
          (bᘁ ⊗ₘ (h ⊗ₘ 𝟙 (𝟙_ C))) ≫ ((X'ᘁ : C) ◁ (ρ_ X').hom ≫
            TensorCat.toRightCoendLeg i X' ≫ (ρ_ F).inv) ≫ (𝟙 F ⊗ₘ 𝟙 (𝟙_ C)) := by
      rintro X X' h _ _ rfl rfl
      have hi' := TensorCat.dinatural_toRightCoendLeg hi h
      simp only [rightAdjointMate_id, id_tensorHom, tensorHom_id, id_whiskerRight,
        Category.comp_id]
      rw [← whisker_exchange_assoc, reassoc_of% hi', ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, rightUnitor_naturality]
    refine (congrArg (fun m => _ ≫ m ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).trans
      ((key ((T j).map f) ((T j).map_id Y) ((T j).map_id Z)).trans
        (congrArg (fun m => _ ≫ m ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).symm)
  | endLeg j =>
    have key : ∀ {X X' : C} (h : X ⟶ X') {a : X ⟶ X} {b : X' ⟶ X'} (_ : a = 𝟙 X) (_ : b = 𝟙 X'),
        (𝟙 (Fᘁ : C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((ρ_ (Fᘁ : C)).hom ≫ endLeg i X ≫ X ◁ (ρ_ (Xᘁ : C)).inv) ≫
            (h ⊗ₘ (aᘁ ⊗ₘ 𝟙 (𝟙_ C))) =
          (𝟙 (Fᘁ : C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((ρ_ (Fᘁ : C)).hom ≫ endLeg i X' ≫
            X' ◁ (ρ_ (X'ᘁ : C)).inv) ≫ (b ⊗ₘ (hᘁ ⊗ₘ 𝟙 (𝟙_ C))) := by
      rintro X X' h _ _ rfl rfl
      have hi' := endLeg_comp_whiskerRight hi h
      simp only [rightAdjointMate_id, id_tensorHom, tensorHom_id, id_whiskerRight,
        Category.id_comp, Category.assoc]
      rw [whisker_exchange, reassoc_of% hi', ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, rightUnitor_inv_naturality]
    refine (congrArg (fun m => _ ≫ m ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).trans
      ((key ((T j).map f) ((T j).map_id Y) ((T j).map_id Z)).trans
        (congrArg (fun m => _ ≫ m ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).symm)

section Split

variable [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C] {T} {j : Fin n}
  (hadd : ∀ {Y Z : C} (f g : Y ⟶ Z), (labels T).map (f + g) (.inr j) =
    (labels T).map f (.inr j) + (labels T).map g (.inr j))
  (hne : ∀ {Y Z : C} (f g : Y ⟶ Z) (c : C ⊕ Fin n), c ≠ .inr j →
    (labels T).map f c = (labels T).map g c)

/-- **Choices of a summand that differ at a coupon give zero.** -/
theorem lineIdem_labelBox (hi : TensorCat.IsDinaturalDual (𝟭 C) i) (A B : C)
    ⦃s t : List (TangleEnd (C ⊕ Fin n))⦄ (x : CycleBox F n s t) :
    ∀ M ∈ patterns (.inr j) s, ∀ N ∈ patterns (.inr j) t,
      (¬ ∃ b, M = constPattern (.inr j) b s ∧ N = constPattern (.inr j) b t) →
        (labelSplit (labels T) hadd hne A B).lineIdem s M ≫ labelBox T i (A ⊞ B) x ≫
          (labelSplit (labels T) hadd hne A B).lineIdem t N = 0 := by
  intro M hM N hN h
  set D := labelSplit (labels T) hadd hne A B
  cases x with
  | blue x =>
    have hx : ∀ {e : TangleEnd (C ⊕ Fin n)}, e ∈ s ++ t → e.1 ≠ .inr j := fun {e} he he' => by
      simpa [he'] using x.2 e he
    exact (h ⟨true,
      Canon.Skein.eq_constPattern hM fun m hm e =>
        absurd e (hx (List.mem_append_left _ (List.of_mem_zip hm).1)),
      Canon.Skein.eq_constPattern hN fun m hm e =>
        absurd e (hx (List.mem_append_right _ (List.of_mem_zip hm).1))⟩).elim
  | coend k =>
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 (length_of_mem_patterns hM)
    have hpq : q ≠ p := fun e => h ⟨p, Canon.Skein.eq_constPattern hM (by simp [e]),
      Canon.Skein.eq_constPattern hN fun m hm e' => by
        have := (List.of_mem_zip hm).1
        simp_all⟩
    have key : ∀ {X Z : C} {f g : X ⟶ X} (_ : g ≫ f = 0) (m : F ⊗ 𝟙_ C ⟶ Z),
        (fᘁ ⊗ₘ (g ⊗ₘ 𝟙 (𝟙_ C))) ≫ ((Xᘁ : C) ◁ (ρ_ X).hom ≫
          TensorCat.toRightCoendLeg i X ≫ (ρ_ F).inv) ≫ m = 0 := fun {X Z f g} hfg m => by
      have hi' := TensorCat.dinatural_toRightCoendLeg hi f
      rw [tensorHom_def', tensorHom_id, Category.assoc, Category.assoc, ← whisker_exchange_assoc,
        Category.assoc, reassoc_of% hi', ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, rightUnitor_naturality, Category.assoc, hfg]
      simp
    exact (congrArg (fun m => _ ≫ m ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).trans
      (key (D.idem_comp_ne hpq (.inr k)) _)
  | endLeg k =>
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 (length_of_mem_patterns hN)
    have hpq : q ≠ p := fun e => h ⟨p, Canon.Skein.eq_constPattern hM fun m hm e' => by
        have := (List.of_mem_zip hm).1
        simp_all,
      Canon.Skein.eq_constPattern hN (by simp [e])⟩
    have key : ∀ {X Z : C} {f g : X ⟶ X} (_ : g ≫ f = 0) (m : Z ⟶ (Fᘁ : C) ⊗ 𝟙_ C),
        m ≫ ((ρ_ (Fᘁ : C)).hom ≫ endLeg i X ≫ X ◁ (ρ_ (Xᘁ : C)).inv) ≫
          (f ⊗ₘ (gᘁ ⊗ₘ 𝟙 (𝟙_ C))) = 0 := fun {X Z f g} hfg m => by
      have hi' := endLeg_comp_whiskerRight hi g
      rw [tensorHom_def', tensorHom_id, Category.assoc, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← rightUnitor_inv_naturality,
        MonoidalCategory.whiskerLeft_comp_assoc, ← reassoc_of% hi', whisker_exchange,
        ← comp_whiskerRight_assoc, hfg]
      simp
    exact (congrArg (fun m => _ ≫ m ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).trans
      (key (D.idem_comp_ne hpq (.inr k)) _)

end Split

end DGGPR

end
