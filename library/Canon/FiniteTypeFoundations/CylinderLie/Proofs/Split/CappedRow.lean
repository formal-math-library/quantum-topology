/-
Rows of capped arcs, doubled.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.CappedLegs
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Plat

/-!
# Rows of capped arcs

A family over the list of both legs of a row of arcs, an event family in each band, is followed
by the caps of the arcs.  Then bands with caps of their own, passed by gadgets onto the arcs and
clasped, take the places of both legs.

## Main results

* `FiniteTypeFoundations.LinkedRings.IsEventFamilyEach.cappedRow`.
* `FiniteTypeFoundations.LinkedRings.IsEventFamilyEach.doubleCappedRow`: arcs which carry the
  product of two words, with the family and the caps, are two rows of arcs on the doubled legs.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [BraidedCategory C] {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}

/-- A family with its first two bands fixed. -/
theorem IsEventFamilyEach.fixTwo {X Y : C} {m : ℕ}
    {F : ∀ P : List C, X ⊗ prodList P ⟶ Y ⊗ prodList P} (b b' : C)
    (hF : IsEventFamilyEach Ψ (m + 2) F) :
    IsEventFamilyEach Ψ m fun P : List C =>
      (α_ X (b ⊗ b') (prodList P)).hom ≫ X ◁ (α_ b b' (prodList P)).hom ≫ F (b :: b' :: P) ≫
        Y ◁ (α_ b b' (prodList P)).inv ≫ (α_ Y (b ⊗ b') (prodList P)).inv := fun l r hm => by
  refine (((isEventFamily_whiskerRight (Ψ := Ψ)
      ((α_ X (b ⊗ b') (prodList (l ++ r))).hom ≫ X ◁ (α_ b b' (prodList (l ++ r))).hom)).comp
    (hF (b :: b' :: l) r (by simp only [List.length_cons]; omega))).comp
      (isEventFamily_whiskerRight (Ψ := Ψ) (Y ◁ (α_ b b' (prodList (l ++ r))).inv ≫
        (α_ Y (b ⊗ b') (prodList (l ++ r))).inv))).congr fun x => ?_
  obtain ⟨f, hf⟩ : ∃ f : X ⊗ (b ⊗ (b' ⊗ prodList (l ++ x :: r))) ⟶
      Y ⊗ (b ⊗ (b' ⊗ prodList (l ++ x :: r))), f = F (b :: b' :: (l ++ x :: r)) := ⟨_, rfl⟩
  show (((α_ X (b ⊗ b') (prodList (l ++ r))).hom ≫
      X ◁ (α_ b b' (prodList (l ++ r))).hom) ▷ x ≫
    ((α_ X (b ⊗ (b' ⊗ prodList (l ++ r))) x).hom ≫
      X ◁ ((α_ b _ x).hom ≫ b ◁ ((α_ b' _ x).hom ≫ b' ◁ (bandAt l r x).hom)) ≫
      F (b :: b' :: (l ++ x :: r)) ≫
      Y ◁ (b ◁ (b' ◁ (bandAt l r x).inv ≫ (α_ b' _ x).inv) ≫ (α_ b _ x).inv) ≫
      (α_ Y (b ⊗ (b' ⊗ prodList (l ++ r))) x).inv)) ≫
    (Y ◁ (α_ b b' (prodList (l ++ r))).inv ≫ (α_ Y (b ⊗ b') (prodList (l ++ r))).inv) ▷ x =
    (α_ (X ⊗ (b ⊗ b')) (prodList (l ++ r)) x).hom ≫ (X ⊗ (b ⊗ b')) ◁ (bandAt l r x).hom ≫
      ((α_ X (b ⊗ b') (prodList (l ++ x :: r))).hom ≫
        X ◁ (α_ b b' (prodList (l ++ x :: r))).hom ≫ F (b :: b' :: (l ++ x :: r)) ≫
        Y ◁ (α_ b b' (prodList (l ++ x :: r))).inv ≫
          (α_ Y (b ⊗ b') (prodList (l ++ x :: r))).inv) ≫
      (Y ⊗ (b ⊗ b')) ◁ (bandAt l r x).inv ≫ (α_ (Y ⊗ (b ⊗ b')) (prodList (l ++ r)) x).inv
  erw [← hf]
  monoidal

variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- The first arc, with the others capped. -/
theorem IsEventFamilyEach.cappedFirst {X Y : C} {m : ℕ} {r : List C} (hr : r.length = m)
    {F : ∀ P : List C, X ⊗ prodList P ⟶ Y ⊗ prodList P} (hF : IsEventFamilyEach Ψ (m + 2) F)
    (k : prodList r ⟶ 𝟙_ C) {a a' : C} (c : a ⊗ a' ⟶ 𝟙_ C) :
    SlotEq Ψ
      (X ◁ ((bandGadget η c ≫ claspArcs η ev) ▷ prodList r ≫ (α_ s s' (prodList r)).hom) ≫
        F (s :: s' :: r) ≫
        Y ◁ ((α_ s s' (prodList r)).inv ≫ (ev ⊗ₘ k) ≫ (λ_ (𝟙_ C)).hom) ≫ (ρ_ Y).hom)
      (X ◁ (α_ a a' (prodList r)).hom ≫ F (a :: a' :: r) ≫
        Y ◁ ((α_ a a' (prodList r)).inv ≫ (c ⊗ₘ k) ≫ (λ_ (𝟙_ C)).hom) ≫ (ρ_ Y).hom) := by
  obtain ⟨R, hR⟩ : ∃ R, R = prodList r := ⟨_, rfl⟩
  subst hR
  let G : ∀ b b', (X ⊗ prodList r) ⊗ (b ⊗ b') ⟶ Y ⊗ (b ⊗ b') := fun b b' =>
    (α_ X (prodList r) (b ⊗ b')).hom ≫ X ◁ ((β_ (prodList r) (b ⊗ b')).hom ≫
      (α_ b b' (prodList r)).hom) ≫ F (b :: b' :: r) ≫
      Y ◁ (b ◁ (b' ◁ k ≫ (ρ_ b').hom))
  have h₂ : ∀ b, IsEventFamily Ψ fun x =>
      (α_ (X ⊗ prodList r) b x).hom ≫ G b x ≫ (α_ Y b x).inv := fun b => by
    refine (((isEventFamily_whiskerRight (Ψ := Ψ) ((α_ X (prodList r) b).hom ≫
      X ◁ (β_ (prodList r) b).hom)).comp (hF [b] r (by simp; omega))).comp
        (isEventFamily_whiskerRight (Ψ := Ψ) (Y ◁ (b ◁ k ≫ (ρ_ b).hom)))).congr fun x => ?_
    have hk : (β_ (prodList r) x).inv ≫ k ▷ x ≫ (λ_ x).hom = x ◁ k ≫ (ρ_ x).hom := by
      rw [← BraidedCategory.braiding_inv_naturality_right_assoc]
      simp
    obtain ⟨f, hf⟩ : ∃ f : X ⊗ (b ⊗ (x ⊗ prodList r)) ⟶ Y ⊗ (b ⊗ (x ⊗ prodList r)),
        f = F (b :: x :: r) := ⟨_, rfl⟩
    show (((α_ X (prodList r) b).hom ≫ X ◁ (β_ (prodList r) b).hom) ▷ x ≫
      ((α_ X (b ⊗ prodList r) x).hom ≫
        X ◁ ((α_ b (prodList r) x).hom ≫ b ◁ (β_ (prodList r) x).hom) ≫ F (b :: x :: r) ≫
        Y ◁ (b ◁ (β_ (prodList r) x).inv ≫ (α_ b (prodList r) x).inv) ≫
        (α_ Y (b ⊗ prodList r) x).inv)) ≫ (Y ◁ (b ◁ k ≫ (ρ_ b).hom)) ▷ x =
      (α_ (X ⊗ prodList r) b x).hom ≫ ((α_ X (prodList r) (b ⊗ x)).hom ≫
        X ◁ ((β_ (prodList r) (b ⊗ x)).hom ≫ (α_ b x (prodList r)).hom) ≫ F (b :: x :: r) ≫
        Y ◁ (b ◁ (x ◁ k ≫ (ρ_ x).hom))) ≫ (α_ Y b x).inv
    erw [← hf]
    symm
    calc _ = 𝟙 _ ⊗≫ X ◁ ((β_ (prodList r) b).hom ▷ x) ⊗≫
          X ◁ b ◁ (β_ (prodList r) x).hom ⊗≫ f ⊗≫
          Y ◁ b ◁ (x ◁ k ≫ (ρ_ x).hom) ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
      _ = _ := by rw [← hk]; monoidal
  have h₁ : IsEventFamily Ψ fun b => (α_ (X ⊗ prodList r) s b).hom ≫
      (X ⊗ prodList r) ◁ (β_ b s).inv ≫ G b s ≫ Y ◁ (β_ b s).hom ≫ (α_ Y s b).inv := by
    refine ((((((isEventFamily_clasp η ev hpair false s).whiskerLeft (X ⊗ prodList r)).comp
      (isEventFamily_whiskerRight (Ψ := Ψ) ((α_ X (prodList r) s).hom ≫
        X ◁ (β_ (prodList r) s).hom))).comp (hF [] (s :: r) (by simp; omega))).comp
          (isEventFamily_whiskerRight (Ψ := Ψ) (Y ◁ (s ◁ k ≫ (ρ_ s).hom)))).comp
            ((isEventFamily_clasp η ev hpair true s).whiskerLeft Y)).congr fun b => ?_
    have hk : (β_ (s ⊗ prodList r) b).inv ≫ (s ◁ k ≫ (ρ_ s).hom) ▷ b =
        b ◁ (s ◁ k ≫ (ρ_ s).hom) ≫ (β_ s b).inv := by
      rw [BraidedCategory.braiding_inv_naturality_right]
    have hyb : (β_ b s).hom = (β_ s b).inv ≫ Pivotal.monodromy s b := by
      simp [Pivotal.monodromy]
    have hin : (prodList r) ◁ (β_ b s).inv ≫ (β_ (prodList r) (b ⊗ s)).hom ≫
        (α_ b s (prodList r)).hom = (prodList r) ◁ clasp false s b ≫ (α_ _ _ _).inv ≫
          (β_ (prodList r) s).hom ▷ b ≫ (β_ (s ⊗ prodList r) b).hom := by
      have e : (β_ b s).inv = clasp false s b ≫ (β_ s b).hom := by simp [clasp]
      rw [e, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        BraidedCategory.braiding_naturality_right_assoc]
      simp only [BraidedCategory.braiding_tensor_right_hom,
        BraidedCategory.braiding_tensor_left_hom]
      monoidal
    obtain ⟨f, hf⟩ : ∃ f : X ⊗ (b ⊗ (s ⊗ prodList r)) ⟶ Y ⊗ (b ⊗ (s ⊗ prodList r)),
        f = F (b :: s :: r) := ⟨_, rfl⟩
    show (((((α_ (X ⊗ prodList r) s b).hom ≫ (X ⊗ prodList r) ◁ clasp false s b ≫
        (α_ (X ⊗ prodList r) s b).inv) ≫
      ((α_ X (prodList r) s).hom ≫ X ◁ (β_ (prodList r) s).hom) ▷ b) ≫
      ((α_ X (s ⊗ prodList r) b).hom ≫ X ◁ (β_ (s ⊗ prodList r) b).hom ≫ F (b :: s :: r) ≫
        Y ◁ (β_ (s ⊗ prodList r) b).inv ≫ (α_ Y (s ⊗ prodList r) b).inv)) ≫
      (Y ◁ (s ◁ k ≫ (ρ_ s).hom)) ▷ b) ≫
      ((α_ Y s b).hom ≫ Y ◁ clasp true s b ≫ (α_ Y s b).inv) =
      (α_ (X ⊗ prodList r) s b).hom ≫ (X ⊗ prodList r) ◁ (β_ b s).inv ≫
        ((α_ X (prodList r) (b ⊗ s)).hom ≫
          X ◁ ((β_ (prodList r) (b ⊗ s)).hom ≫ (α_ b s (prodList r)).hom) ≫ F (b :: s :: r) ≫
          Y ◁ (b ◁ (s ◁ k ≫ (ρ_ s).hom))) ≫ Y ◁ (β_ b s).hom ≫ (α_ Y s b).inv
    erw [← hf]
    symm
    calc _ = 𝟙 _ ⊗≫ X ◁ ((prodList r) ◁ (β_ b s).inv ≫ (β_ (prodList r) (b ⊗ s)).hom ≫
          (α_ b s (prodList r)).hom) ⊗≫ f ⊗≫
          Y ◁ ((b ◁ (s ◁ k ≫ (ρ_ s).hom) ≫ (β_ s b).inv) ≫ Pivotal.monodromy s b) ⊗≫ 𝟙 _ := by
          rw [hyb]; monoidal
      _ = _ := by
        rw [hin, ← hk]
        simp only [clasp]
        monoidal
  have key : ∀ {b b' : C} (j : b ⊗ b' ⟶ 𝟙_ C),
      X ◁ (α_ b b' (prodList r)).hom ≫ F (b :: b' :: r) ≫
        Y ◁ ((α_ b b' (prodList r)).inv ≫ (j ⊗ₘ k) ≫ (λ_ (𝟙_ C)).hom) ≫ (ρ_ Y).hom =
      (X ◁ (β_ (prodList r) (b ⊗ b')).inv ≫ (α_ X (prodList r) (b ⊗ b')).inv) ≫
        (G b b' ≫ Y ◁ j) ≫ (ρ_ Y).hom := fun {b b'} j => by
    simp only [G, MonoidalCategory.tensorHom_def', Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    monoidal
  refine (SlotEq.of_eq ?_).trans ((((IsEventFamily.cappedLegs η ev hpair h₁ h₂ c).comp_right
    (ρ_ Y).hom).comp_left (X ◁ (β_ (prodList r) (a ⊗ a')).inv ≫
      (α_ X (prodList r) (a ⊗ a')).inv)).trans (.of_eq (key c).symm))
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, key ev]
  generalize bandGadget η c ≫ claspArcs η ev = g
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc,
    BraidedCategory.braiding_inv_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc]

include hpair in
/-- **Capped bands which pass gadgets onto a row of arcs, clasped, take the places of both
legs of each arc.** -/
theorem IsEventFamilyEach.cappedRow {a a' : C} (c : a ⊗ a' ⟶ 𝟙_ C) : ∀ (m : ℕ) {X Y : C}
    {F : ∀ P : List C, X ⊗ prodList P ⟶ Y ⊗ prodList P}, IsEventFamilyEach Ψ (2 * m) F →
    SlotEq Ψ
      (X ◁ (tensorMany (bandGadget η c ≫ claspArcs η ev) m ≫ (legsIso s s' m).inv) ≫
        F (legsList s s' m) ≫ Y ◁ ((legsIso s s' m).hom ≫ capsMany ev m) ≫ (ρ_ Y).hom)
      (X ◁ (legsIso a a' m).inv ≫ F (legsList a a' m) ≫
        Y ◁ ((legsIso a a' m).hom ≫ capsMany c m) ≫ (ρ_ Y).hom)
  | 0, X, Y, F, _ => .of_eq (by
      have e : X ◁ (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)) = X ◁ 𝟙 (𝟙_ C) := by simp
      exact congrArg (· ≫ F [] ≫ Y ◁ (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)) ≫ (ρ_ Y).hom) e)
  | m + 1, X, Y, F, hF => by
    have hF' : IsEventFamilyEach Ψ (2 * m + 2) F := by rwa [Nat.mul_succ] at hF
    have ih := IsEventFamilyEach.cappedRow c m (hF'.fixTwo s s')
    obtain ⟨g, hg⟩ : ∃ g : a ⊗ a' ⟶ s ⊗ s', g = bandGadget η c ≫ claspArcs η ev := ⟨_, rfl⟩
    rw [← hg] at ih
    -- the other arcs
    refine SlotEq.trans ?_ ((((hF'.cappedFirst η ev hpair (r := legsList a a' m)
      (length_legsList a a' m) ((legsIso a a' m).hom ≫ capsMany c m) c).comp_left
        (X ◁ (a ⊗ a') ◁ (legsIso a a' m).inv))).trans (.of_eq ?_))
    · rw [← hg]
      refine (SlotEq.of_eq ?_).trans (((((ih.comp_right (Y ◁ ev ≫ (ρ_ Y).hom)).comp_left
        (α_ X (s ⊗ s') (arcsObj a a' m)).inv).comp_left
          (X ◁ g ▷ arcsObj a a' m))).trans (.of_eq ?_))
      · obtain ⟨f, hf⟩ : ∃ f : X ⊗ (s ⊗ (s' ⊗ prodList (legsList s s' m))) ⟶
            Y ⊗ (s ⊗ (s' ⊗ prodList (legsList s s' m))), f = F (s :: s' :: legsList s s' m) :=
          ⟨_, rfl⟩
        show X ◁ ((g ⊗ₘ tensorMany g m) ≫ ((α_ s s' (arcsObj s s' m)).hom ≫
            s ◁ s' ◁ (legsIso s s' m).inv)) ≫ F (s :: s' :: legsList s s' m) ≫
          Y ◁ ((s ◁ s' ◁ (legsIso s s' m).hom ≫ (α_ s s' (arcsObj s s' m)).inv) ≫
            (ev ⊗ₘ capsMany ev m) ≫ (λ_ (𝟙_ C)).hom) ≫ (ρ_ Y).hom = _
        erw [← hf]
        rw [MonoidalCategory.tensorHom_def' ev, MonoidalCategory.tensorHom_def]
        monoidal
      · show _ = X ◁ (a ⊗ a') ◁ (legsIso a a' m).inv ≫
          X ◁ (g ▷ prodList (legsList a a' m) ≫ (α_ s s' (prodList (legsList a a' m))).hom) ≫
            F (s :: s' :: legsList a a' m) ≫
              Y ◁ ((α_ s s' (prodList (legsList a a' m))).inv ≫
                (ev ⊗ₘ (legsIso a a' m).hom ≫ capsMany c m) ≫ (λ_ (𝟙_ C)).hom) ≫ (ρ_ Y).hom
        obtain ⟨f, hf⟩ : ∃ f : X ⊗ (s ⊗ (s' ⊗ prodList (legsList a a' m))) ⟶
            Y ⊗ (s ⊗ (s' ⊗ prodList (legsList a a' m))), f = F (s :: s' :: legsList a a' m) :=
          ⟨_, rfl⟩
        erw [← hf]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc X ((a ⊗ a') ◁ _),
          whisker_exchange_assoc]
        simp only [MonoidalCategory.tensorHom_def']
        monoidal
    · show _ = X ◁ ((α_ a a' (arcsObj a a' m)).hom ≫ a ◁ a' ◁ (legsIso a a' m).inv) ≫
        F (a :: a' :: legsList a a' m) ≫
        Y ◁ ((a ◁ a' ◁ (legsIso a a' m).hom ≫ (α_ a a' (arcsObj a a' m)).inv) ≫
          (c ⊗ₘ capsMany c m) ≫ (λ_ (𝟙_ C)).hom) ≫ (ρ_ Y).hom
      obtain ⟨f, hf⟩ : ∃ f : X ⊗ (a ⊗ (a' ⊗ prodList (legsList a a' m))) ⟶
          Y ⊗ (a ⊗ (a' ⊗ prodList (legsList a a' m))), f = F (a :: a' :: legsList a a' m) :=
        ⟨_, rfl⟩
      erw [← hf]
      simp only [MonoidalCategory.tensorHom_def']
      monoidal

/-- A row of clasps acts arc by arc. -/
theorem claspMany_eq_tensorMany : ∀ m, claspMany η ev m = tensorMany (claspArcs η ev) m
  | 0 => rfl
  | m + 1 => congrArg (MonoidalCategoryStruct.tensorHom _) (claspMany_eq_tensorMany m)

include hpair in
/-- **Arcs which carry the product of two words become two rows of arcs on doubled legs.** -/
theorem IsEventFamilyEach.doubleCappedRow {m : ℕ} {ws₁ ws₂ : List (ℕ × Bool)}
    (h₁ : permuteBy ws₁ (List.range m) = List.range m)
    (h₂ : permuteBy ws₂ (List.range m) = List.range m) {X Y : C}
    {F : ∀ P : List C, X ⊗ prodList P ⟶ Y ⊗ prodList P}
    (hF : IsEventFamilyEach Ψ (2 * m) F) :
    SlotEq Ψ
      ((ρ_ X).inv ≫ X ◁ (clasped η ev m
          (wordMap ws₂ (List.replicate m s) ≫ wordMap ws₁ (List.replicate m s)) ≫
          (legsIso s s' m).inv) ≫ F (legsList s s' m) ≫
        Y ◁ ((legsIso s s' m).hom ≫ capsMany ev m) ≫ (ρ_ Y).hom)
      ((ρ_ X).inv ≫ X ◁ ((λ_ (𝟙_ C)).inv ≫
          (clasped η ev m (wordMap ws₁ (List.replicate m s)) ⊗ₘ
            clasped η ev m (wordMap ws₂ (List.replicate m s))) ≫ shuffleArcs s s' m ≫
          (legsIso (s ⊗ s) (s' ⊗ s') m).inv) ≫ F (legsList (s ⊗ s) (s' ⊗ s') m) ≫
        Y ◁ ((legsIso (s ⊗ s) (s' ⊗ s') m).hom ≫ capsMany (pairCap ev) m) ≫ (ρ_ Y).hom) := by
  have hw := (slotEq_clasped_hookStrands η ev hpair h₂).comp
    (slotEq_clasped_hookStrands η ev hpair h₁)
  refine (((((((hw.whiskerLeft (𝟙_ C)).legsMap.comp_right
    ((λ_ (arcsObj s s' m)).hom ≫ claspMany η ev m ≫ (legsIso s s' m).inv)).comp_left
      (λ_ (arcsObj s s' m)).inv).comp_left (cupsMany η m)).whiskerLeft X).comp_left
        (ρ_ X).inv).comp_right (F (legsList s s' m) ≫
          Y ◁ ((legsIso s s' m).hom ≫ capsMany ev m) ≫ (ρ_ Y).hom)).symm |> fun h =>
    ((SlotEq.of_eq (by simp [clasped])).trans h).trans ?_
  refine (SlotEq.of_eq ?_).trans ((((hF.cappedRow η ev hpair (pairCap ev) m).comp_left
    (X ◁ ((λ_ (𝟙_ C)).inv ≫ (clasped η ev m (wordMap ws₁ (List.replicate m s)) ⊗ₘ
      clasped η ev m (wordMap ws₂ (List.replicate m s))) ≫ shuffleArcs s s' m))).comp_left
        (ρ_ X).inv).trans (.of_eq (by simp)))
  simp only [Category.assoc]
  rw [← tensorMany_comp, ← claspMany_eq_tensorMany, reassoc_of% (cupsMany_hook_hook η ev m
    (clasped η ev m (wordMap ws₁ (List.replicate m s)))
    (clasped η ev m (wordMap ws₂ (List.replicate m s))))]
  simp

end FiniteTypeFoundations.LinkedRings

end
