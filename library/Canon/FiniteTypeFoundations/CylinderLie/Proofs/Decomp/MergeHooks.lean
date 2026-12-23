/-
Hooks of the two parts of a split arc.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Plat

/-!
# Hooks of a split arc

An arc which is split by a middle cup into two arcs, each of which hooks a band, is an arc which
hooks the product of the two bands.  So in a row of hooks a split arc hooks a block of two.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.mergeIso`: two neighbouring bands as one.
* `FiniteTypeFoundations.LinkedRings.splitAmong`: the split of the arc at their place.

## Main results

* `FiniteTypeFoundations.LinkedRings.hookBand_split`: one arc.
* `FiniteTypeFoundations.LinkedRings.splitAmong_hookMany`: a row of arcs.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two neighbouring bands as the product of both. -/
def mergeIso (a b : C) : ∀ A B : List C,
    prodList (A ++ (a ⊗ b) :: B) ≅ prodList (A ++ a :: b :: B)
  | [], B => α_ a b (prodList B)
  | c :: A, B => whiskerLeftIso c (mergeIso a b A B)

variable {s s' : C}

/-- The split of the arc of a block in a row. -/
def splitAmong (η' : 𝟙_ C ⟶ s' ⊗ s) (a b : C) : ∀ A B : List C,
    arcsObj s s' (A ++ (a ⊗ b) :: B).length ⟶ arcsObj s s' (A ++ a :: b :: B).length
  | [], B => splitArc η' (⟨0, Nat.succ_pos _⟩ : Fin (B.length + 1))
  | _ :: A, B => (s ⊗ s') ◁ splitAmong η' a b A B

variable [BraidedCategory C] (ev : s ⊗ s' ⟶ 𝟙_ C) (η' : 𝟙_ C ⟶ s' ⊗ s)
variable (hsnake : (ρ_ s).inv ≫ s ◁ η' ⊗≫ ev ▷ s ≫ (λ_ s).hom = 𝟙 s)

include hsnake in
/-- **A split arc which hooks two bands hooks their product.** -/
theorem hookBand_split (a b : C) :
    (s ◁ ((λ_ s').inv ≫ η' ▷ s')) ▷ (a ⊗ b) ⊗≫ (s ⊗ s') ◁ (β_ a (s ⊗ s')).inv ▷ b ⊗≫
      (hookBand ev a ⊗ₘ hookBand ev b) = hookBand ev (a ⊗ b) := by
  -- the cup slides over the first band, and the hook is then a braiding
  have hcup : η' ▷ a ⊗≫ s' ◁ (β_ a s).inv ⊗≫ (β_ a s').inv ▷ s =
      (λ_ a).hom ≫ (ρ_ a).inv ≫ a ◁ η' ≫ (α_ a s' s).inv := by
    have h : η' ▷ a ≫ (β_ a (s' ⊗ s)).inv = (β_ a (𝟙_ C)).inv ≫ a ◁ η' :=
      BraidedCategory.braiding_inv_naturality_left η' a
    rw [BraidedCategory.braiding_tensor_right_inv, braiding_inv_tensorUnit_right] at h
    rw [← cancel_mono (α_ a s' s).hom]
    simpa [monoidalComp] using h
  have hH : s ◁ ((λ_ a).inv ≫ η' ▷ a) ⊗≫ (s ⊗ s') ◁ (β_ a s).inv ⊗≫
      s ◁ clasp false s' a ▷ s ⊗≫ ev ▷ (a ⊗ s) ≫ (λ_ (a ⊗ s)).hom = (β_ s a).hom := by
    calc _ = s ◁ ((λ_ a).inv ≫ (η' ▷ a ⊗≫ s' ◁ (β_ a s).inv ⊗≫ (β_ a s').inv ▷ s)) ⊗≫
          (𝟙 ((s ⊗ a) ⊗ s') ⊗≫ s ◁ (β_ s' a).inv ⊗≫ ev ▷ a ≫ (λ_ a).hom) ▷ s ⊗≫
            𝟙 (a ⊗ s) := by
          simp only [clasp]; monoidal
      _ = 𝟙 _ ⊗≫ ((s ⊗ a) ◁ η' ≫ (β_ s a).hom ▷ (s' ⊗ s)) ⊗≫
            a ◁ (ev ▷ s ≫ (λ_ s).hom) ⊗≫ 𝟙 (a ⊗ s) := by
          rw [hcup, ← cap_pass]; monoidal
      _ = (β_ s a).hom ⊗≫ a ◁ ((ρ_ s).inv ≫ s ◁ η' ⊗≫ ev ▷ s ≫ (λ_ s).hom) := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [hsnake]; monoidal
  calc _ = 𝟙 _ ⊗≫ s ◁ ((λ_ (s' ⊗ a)).inv ≫ (η' ▷ (s' ⊗ a) ≫
          (s' ⊗ s) ◁ (β_ a s').inv)) ▷ b ⊗≫
          (s ⊗ s') ◁ (β_ a s).inv ▷ (s' ⊗ b) ⊗≫
          s ◁ clasp false s' a ▷ (s ⊗ (s' ⊗ b)) ⊗≫ ev ▷ (a ⊗ (s ⊗ (s' ⊗ b))) ⊗≫
            a ◁ hookBand ev b := by
        simp only [hookBand, MonoidalCategory.tensorHom_def,
          BraidedCategory.braiding_tensor_right_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ s ◁ (β_ a s').inv ▷ b ⊗≫
          (s ◁ ((λ_ a).inv ≫ η' ▷ a) ⊗≫ (s ⊗ s') ◁ (β_ a s).inv ⊗≫
            s ◁ clasp false s' a ▷ s ⊗≫ ev ▷ (a ⊗ s) ≫ (λ_ (a ⊗ s)).hom) ▷ (s' ⊗ b) ⊗≫
            a ◁ hookBand ev b := by
        rw [← whisker_exchange η']; monoidal
    _ = 𝟙 _ ⊗≫ s ◁ (β_ a s').inv ▷ b ⊗≫ ((β_ s a).hom ▷ (s' ⊗ b) ≫
          (a ⊗ s) ◁ clasp false s' b) ⊗≫ a ◁ (ev ▷ b ≫ (λ_ b).hom) := by
        rw [hH]; simp only [hookBand]; monoidal
    _ = 𝟙 _ ⊗≫ s ◁ (β_ a s').inv ▷ b ⊗≫ (s ⊗ a) ◁ clasp false s' b ⊗≫
          ((β_ s a).hom ▷ s' ⊗≫ a ◁ ev ≫ (ρ_ a).hom) ▷ b ⊗≫ 𝟙 (a ⊗ b) := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ s ◁ (clasp false s' a ▷ b ⊗≫ (β_ s' a).hom ▷ b ⊗≫
          a ◁ clasp false s' b ⊗≫ (β_ s' a).inv ▷ b) ⊗≫ ev ▷ (a ⊗ b) ≫
            (λ_ (a ⊗ b)).hom := by
        rw [cap_pass]
        have e : (β_ a s').inv = clasp false s' a ≫ (β_ s' a).hom := by simp [clasp]
        rw [e]; monoidal
    _ = _ := by
        rw [hookBand, show clasp false s' (a ⊗ b) = (α_ s' a b).inv ≫ (clasp false s' a ▷ b ⊗≫
          (β_ s' a).hom ▷ b ⊗≫ a ◁ clasp false s' b ⊗≫ (β_ s' a).inv ▷ b) ⊗≫ 𝟙 (s' ⊗ (a ⊗ b))
          from ?_]
        · monoidal
        · symm
          calc _ = 𝟙 _ ⊗≫ (β_ a s').inv ▷ b ⊗≫ ((β_ s' a).inv ≫ (β_ s' a).hom) ▷ b ⊗≫
                a ◁ (β_ b s').inv ⊗≫ a ◁ (β_ s' b).inv ⊗≫ (β_ s' a).inv ▷ b ⊗≫ 𝟙 _ := by
                simp only [clasp]; monoidal
            _ = _ := by
                rw [Iso.inv_hom_id]
                simp only [clasp, BraidedCategory.braiding_tensor_left_inv,
                  BraidedCategory.braiding_tensor_right_inv]
                monoidal

/-- One more hook in front of a row. -/
def hookStep (a : C) {A T : C} (h : A ⊗ T ⟶ T) : ((s ⊗ s') ⊗ A) ⊗ (a ⊗ T) ⟶ a ⊗ T :=
  𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ a A).inv ▷ T ⊗≫ (hookBand ev a ⊗ₘ h)

include hsnake in
/-- A split arc in front of a row. -/
theorem splitFirst_hookStep (a b : C) {A T : C} (h : A ⊗ T ⟶ T) :
    ((s ◁ ((λ_ s').inv ≫ η' ▷ s')) ▷ A ⊗≫ 𝟙 ((s ⊗ s') ⊗ ((s ⊗ s') ⊗ A))) ▷ (a ⊗ (b ⊗ T)) ≫
        hookStep ev a (hookStep ev b h) =
      ((s ⊗ s') ⊗ A) ◁ (α_ a b T).inv ≫ hookStep ev (a ⊗ b) h ≫ (α_ a b T).hom := by
  simp only [hookStep]
  rw [← hookBand_split ev η' hsnake a b]
  obtain ⟨J, hJ⟩ : ∃ J : s ⊗ s' ⟶ (s ⊗ s') ⊗ (s ⊗ s'),
      J = s ◁ ((λ_ s').inv ≫ η' ▷ s') ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  calc _ = 𝟙 _ ⊗≫ (J ▷ (A ⊗ a) ≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁ (β_ a A).inv) ▷ (b ⊗ T) ⊗≫
        (s ⊗ s') ◁ (β_ a (s ⊗ s')).inv ▷ (A ⊗ (b ⊗ T)) ⊗≫
        (hookBand ev a ▷ (((s ⊗ s') ⊗ A) ⊗ b) ≫ a ◁ (𝟙 (((s ⊗ s') ⊗ A) ⊗ b) ⊗≫
          (s ⊗ s') ◁ (β_ b A).inv ⊗≫ 𝟙 (((s ⊗ s') ⊗ b) ⊗ A))) ▷ T ⊗≫
        a ◁ (hookBand ev b ▷ (A ⊗ T)) ⊗≫ (a ⊗ b) ◁ h ⊗≫ 𝟙 (a ⊗ (b ⊗ T)) := by
        rw [hJ]
        simp only [MonoidalCategory.tensorHom_def, BraidedCategory.braiding_tensor_right_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ ((s ⊗ s') ◁ (β_ a A).inv ≫ J ▷ (a ⊗ A)) ▷ (b ⊗ T) ⊗≫
        (s ⊗ s') ◁ ((β_ a (s ⊗ s')).inv ▷ (A ⊗ b) ≫ (a ⊗ (s ⊗ s')) ◁ (β_ b A).inv) ▷ T ⊗≫
        hookBand ev a ▷ (((s ⊗ s') ⊗ b) ⊗ (A ⊗ T)) ⊗≫
        a ◁ (hookBand ev b ▷ (A ⊗ T)) ⊗≫ (a ⊗ b) ◁ h ⊗≫ 𝟙 (a ⊗ (b ⊗ T)) := by
        rw [whisker_exchange, ← whisker_exchange (hookBand ev a)]; monoidal
    _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ a A).inv ▷ (b ⊗ T) ⊗≫
        (J ▷ ((a ⊗ A) ⊗ b) ≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁ (𝟙 ((a ⊗ A) ⊗ b) ⊗≫
          a ◁ (β_ b A).inv ⊗≫ 𝟙 ((a ⊗ b) ⊗ A))) ▷ T ⊗≫
        (s ⊗ s') ◁ (β_ a (s ⊗ s')).inv ▷ b ▷ (A ⊗ T) ⊗≫
        hookBand ev a ▷ (((s ⊗ s') ⊗ b) ⊗ (A ⊗ T)) ⊗≫
        a ◁ (hookBand ev b ▷ (A ⊗ T)) ⊗≫ (a ⊗ b) ◁ h ⊗≫ 𝟙 (a ⊗ (b ⊗ T)) := by
        rw [← whisker_exchange (β_ a (s ⊗ s')).inv]; monoidal
    _ = _ := by
        rw [← whisker_exchange J, hJ]
        simp only [MonoidalCategory.tensorHom_def, BraidedCategory.braiding_tensor_left_inv]
        monoidal

/-- A morphism of the further arcs under a hook. -/
theorem whiskerLeft_hookStep (c : C) {A A' F G : C} (e : A ⟶ A') (h : A' ⊗ F ⟶ F)
    (h' : A ⊗ G ⟶ G) (μ : G ≅ F) (ih : e ▷ F ≫ h = A ◁ μ.inv ≫ h' ≫ μ.hom) :
    ((s ⊗ s') ◁ e) ▷ (c ⊗ F) ≫ hookStep ev c h =
      ((s ⊗ s') ⊗ A) ◁ (c ◁ μ.inv) ≫ hookStep ev c h' ≫ c ◁ μ.hom := by
  simp only [hookStep]
  calc _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (e ▷ c ≫ (β_ c A').inv) ▷ F ⊗≫ (hookBand ev c ⊗ₘ h) := by monoidal
    _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ c A).inv ▷ F ⊗≫ (hookBand ev c ⊗ₘ (e ▷ F ≫ h)) := by
        rw [BraidedCategory.braiding_inv_naturality_left,
          MonoidalCategory.tensorHom_def' (hookBand ev c) (_ ≫ _),
          MonoidalCategory.tensorHom_def' (hookBand ev c) h]
        monoidal
    _ = 𝟙 _ ⊗≫ ((s ⊗ s') ◁ (β_ c A).inv ▷ F ≫ ((s ⊗ s') ◁ ((c ⊗ A) ◁ μ.inv))) ⊗≫
        ((s ⊗ s') ⊗ c) ◁ h' ⊗≫ (hookBand ev c ▷ G ≫ c ◁ μ.hom) := by
        rw [ih, MonoidalCategory.tensorHom_def']
        calc _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ c A).inv ▷ F ⊗≫ ((s ⊗ s') ⊗ c) ◁ (A ◁ μ.inv) ⊗≫
              ((s ⊗ s') ⊗ c) ◁ h' ⊗≫
              (((s ⊗ s') ⊗ c) ◁ μ.hom ≫ hookBand ev c ▷ F) := by monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange,
          MonoidalCategory.tensorHom_def']
        monoidal

include hsnake in
/-- **A split arc in a row of hooks hooks a block of two.** -/
theorem splitAmong_hookMany (a b : C) : ∀ A B : List C,
    splitAmong η' a b A B ▷ prodList (A ++ a :: b :: B) ≫ hookMany ev (A ++ a :: b :: B) =
      arcsObj s s' (A ++ (a ⊗ b) :: B).length ◁ (mergeIso a b A B).inv ≫
        hookMany ev (A ++ (a ⊗ b) :: B) ≫ (mergeIso a b A B).hom
  | [], B => splitFirst_hookStep ev η' hsnake a b (hookMany ev B)
  | c :: A, B => whiskerLeft_hookStep ev c (splitAmong η' a b A B) _ _ (mergeIso a b A B)
      (splitAmong_hookMany a b A B)

end FiniteTypeFoundations.LinkedRings

end
