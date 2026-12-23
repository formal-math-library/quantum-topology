/-
A leg of a loop in a slot is replaced by what is linked with the other leg.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.Substitution

/-!
# A ring with one leg in a slot

A loop whose first leg is linked with a second loop, the other leg of which runs in a slot, puts
what the first loop surrounds into the slot.

## Main results

* `FiniteTypeFoundations.LinkedRings.chain_slot`: a chain passes a slot behind other objects.
* `FiniteTypeFoundations.LinkedRings.ringLeg_slotEq`: the object takes the place of the leg.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- An endomorphism behind `Z` with a variable on the left. -/
def slotBehind {Y Z B : C} (a : C) (u : Y ⟶ Z ⊗ B) (g : a ⊗ B ⟶ a ⊗ B) (v : Z ⊗ B ⟶ Y) :
    a ⊗ Y ⟶ a ⊗ Y :=
  a ◁ u ⊗≫ (β_ Z a).inv ▷ B ⊗≫ Z ◁ g ⊗≫ (β_ Z a).hom ▷ B ⊗≫ a ◁ v

/-- A chain passes a slot behind other objects. -/
theorem chain_slot {A Y Z B : C} (f : A ⊗ s ⟶ A ⊗ s) (u : Y ⟶ Z ⊗ B) (g : s' ⊗ B ⟶ s' ⊗ B)
    (v : Z ⊗ B ⟶ Y) :
    chain η ev f (slotBehind s' u g v) = slotBehind A u (chain η ev f g) v := by
  have hu : A ◁ ((λ_ Y).inv ≫ η ▷ Y) ⊗≫ (A ⊗ s) ◁ (s' ◁ u) ⊗≫ 𝟙 (((A ⊗ s) ⊗ s') ⊗ Z ⊗ B) =
      A ◁ u ⊗≫ A ◁ ((λ_ (Z ⊗ B)).inv ≫ η ▷ (Z ⊗ B)) ⊗≫ 𝟙 _ := by
    calc _ = A ◁ ((λ_ Y).inv ≫ (η ▷ Y ≫ (s ⊗ s') ◁ u)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have hv : 𝟙 ((A ⊗ s) ⊗ s' ⊗ Z ⊗ B) ⊗≫ (A ⊗ s) ◁ (s' ◁ v) ⊗≫ A ◁ (ev ▷ Y ≫ (λ_ Y).hom) =
      𝟙 ((A ⊗ s) ⊗ s' ⊗ Z ⊗ B) ⊗≫ A ◁ (ev ▷ (Z ⊗ B) ≫ (λ_ (Z ⊗ B)).hom) ⊗≫ A ◁ v := by
    calc _ = 𝟙 _ ⊗≫ A ◁ (((s ⊗ s') ◁ v ≫ ev ▷ Y) ≫ (λ_ Y).hom) := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have hcup : (A ◁ η) ▷ Z ≫ (β_ Z (A ⊗ (s ⊗ s'))).inv =
      (β_ Z (A ⊗ 𝟙_ C)).inv ≫ Z ◁ (A ◁ η) :=
    BraidedCategory.braiding_inv_naturality_left _ _
  have hcap : Z ◁ (A ◁ ev) ≫ (β_ Z (A ⊗ 𝟙_ C)).hom =
      (β_ Z (A ⊗ (s ⊗ s'))).hom ≫ (A ◁ ev) ▷ Z :=
    BraidedCategory.braiding_naturality_right Z _
  have hf : f ▷ Z = (β_ Z (A ⊗ s)).inv ≫ Z ◁ f ≫ (β_ Z (A ⊗ s)).hom := by
    rw [BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc]
  have hg : (β_ Z (A ⊗ s)).hom ▷ (s' ⊗ B) ⊗≫ (A ⊗ s) ◁ Z ◁ g =
      𝟙 _ ⊗≫ Z ◁ (A ⊗ s) ◁ g ⊗≫ (β_ Z (A ⊗ s)).hom ▷ (s' ⊗ B) ⊗≫
        𝟙 ((A ⊗ s) ⊗ Z ⊗ s' ⊗ B) := by
    calc _ = 𝟙 _ ⊗≫ ((β_ Z (A ⊗ s)).hom ▷ (s' ⊗ B) ≫ ((A ⊗ s) ⊗ Z) ◁ g) ⊗≫
          𝟙 ((A ⊗ s) ⊗ Z ⊗ s' ⊗ B) := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  calc chain η ev f (slotBehind s' u g v)
      = (A ◁ ((λ_ Y).inv ≫ η ▷ Y) ⊗≫ f ▷ (s' ⊗ Y) ⊗≫ (A ⊗ s) ◁ (s' ◁ u)) ⊗≫
          (A ⊗ s) ◁ ((β_ Z s').inv ▷ B ⊗≫ Z ◁ g ⊗≫ (β_ Z s').hom ▷ B) ⊗≫
          (𝟙 ((A ⊗ s) ⊗ s' ⊗ Z ⊗ B) ⊗≫ (A ⊗ s) ◁ (s' ◁ v) ⊗≫
            A ◁ (ev ▷ Y ≫ (λ_ Y).hom)) := by
        simp only [chain, slotBehind, MonoidalCategory.tensorHom_def]; monoidal
    _ = (A ◁ ((λ_ Y).inv ≫ η ▷ Y) ⊗≫ (A ⊗ s) ◁ (s' ◁ u) ⊗≫ 𝟙 (((A ⊗ s) ⊗ s') ⊗ Z ⊗ B)) ⊗≫
          f ▷ (s' ⊗ (Z ⊗ B)) ⊗≫
          (A ⊗ s) ◁ ((β_ Z s').inv ▷ B ⊗≫ Z ◁ g ⊗≫ (β_ Z s').hom ▷ B) ⊗≫
          (𝟙 ((A ⊗ s) ⊗ s' ⊗ Z ⊗ B) ⊗≫ (A ⊗ s) ◁ (s' ◁ v) ⊗≫
            A ◁ (ev ▷ Y ≫ (λ_ Y).hom)) := by
        have e : f ▷ (s' ⊗ Y) ≫ (A ⊗ s) ◁ (s' ◁ u) = (A ⊗ s) ◁ (s' ◁ u) ≫ f ▷ (s' ⊗ Z ⊗ B) :=
          (whisker_exchange _ _).symm
        calc _ = A ◁ ((λ_ Y).inv ≫ η ▷ Y) ⊗≫ (f ▷ (s' ⊗ Y) ≫ (A ⊗ s) ◁ (s' ◁ u)) ⊗≫
              (A ⊗ s) ◁ ((β_ Z s').inv ▷ B ⊗≫ Z ◁ g ⊗≫ (β_ Z s').hom ▷ B) ⊗≫
              (𝟙 ((A ⊗ s) ⊗ s' ⊗ Z ⊗ B) ⊗≫ (A ⊗ s) ◁ (s' ◁ v) ⊗≫
            A ◁ (ev ▷ Y ≫ (λ_ Y).hom)) := by monoidal
          _ = _ := by rw [e]; monoidal
    _ = A ◁ u ⊗≫ A ◁ η ▷ (Z ⊗ B) ⊗≫
          ((f ▷ (s' ⊗ (Z ⊗ B))) ≫ (A ⊗ s) ◁ ((α_ s' Z B).inv ≫ (β_ Z s').inv ▷ B)) ⊗≫
          (A ⊗ s) ◁ (Z ◁ g ⊗≫ (β_ Z s').hom ▷ B) ⊗≫
          A ◁ ev ▷ (Z ⊗ B) ⊗≫ A ◁ v := by
        rw [hu, hv]; monoidal
    _ = A ◁ u ⊗≫ A ◁ η ▷ (Z ⊗ B) ⊗≫ (A ⊗ s) ◁ (β_ Z s').inv ▷ B ⊗≫
          f ▷ Z ▷ (s' ⊗ B) ⊗≫ (A ⊗ s) ◁ Z ◁ g ⊗≫ (A ⊗ s) ◁ (β_ Z s').hom ▷ B ⊗≫
          A ◁ ev ▷ (Z ⊗ B) ⊗≫ A ◁ v := by
        rw [← whisker_exchange]; monoidal
    _ = A ◁ u ⊗≫ A ◁ η ▷ (Z ⊗ B) ⊗≫ (A ⊗ s) ◁ (β_ Z s').inv ▷ B ⊗≫
          (β_ Z (A ⊗ s)).inv ▷ (s' ⊗ B) ⊗≫ Z ◁ f ▷ (s' ⊗ B) ⊗≫
          ((β_ Z (A ⊗ s)).hom ▷ (s' ⊗ B) ⊗≫ (A ⊗ s) ◁ Z ◁ g) ⊗≫
          (A ⊗ s) ◁ (β_ Z s').hom ▷ B ⊗≫
          A ◁ ev ▷ (Z ⊗ B) ⊗≫ A ◁ v := by
        rw [hf]; monoidal
    _ = A ◁ u ⊗≫ ((A ◁ η) ▷ Z ≫ (β_ Z (A ⊗ (s ⊗ s'))).inv) ▷ B ⊗≫
          Z ◁ (f ▷ (s' ⊗ B) ≫ (A ⊗ s) ◁ g) ⊗≫
          ((β_ Z (A ⊗ (s ⊗ s'))).hom ≫ (A ◁ ev) ▷ Z) ▷ B ⊗≫ A ◁ v := by
        rw [hg]
        simp only [BraidedCategory.braiding_tensor_right_hom,
          BraidedCategory.braiding_tensor_right_inv]
        monoidal
    _ = _ := by
        rw [hcup, ← hcap]
        simp only [BraidedCategory.braiding_tensor_right_hom,
          BraidedCategory.braiding_tensor_right_inv, braiding_tensorUnit_right,
          slotBehind, chain, MonoidalCategory.tensorHom_def]
        simp only [braiding_inv_tensorUnit_right]
        monoidal

/-- An event read with the variable on the left. -/
theorem event_slotBehind {Y Q' R : C} (σ : Bool) (U : Y ⟶ Y ⊗ (Q' ⊗ R)) (c : Q' ⊗ R ⟶ 𝟙_ C)
    (a : C) :
    (β_ Y a).inv ≫ (U ▷ a ⊗≫ Y ◁ (Q' ◁ clasp σ R a) ⊗≫ Y ◁ (c ▷ a) ⊗≫ 𝟙 (Y ⊗ a)) ≫
        (β_ Y a).hom =
      slotBehind a (U ≫ (α_ Y Q' R).inv) (clasp σ a R)
        ((α_ Y Q' R).hom ≫ Y ◁ c ≫ (ρ_ Y).hom) := by
  have hm : clasp σ R a = (β_ R a).hom ≫ clasp σ a R ≫ (β_ R a).inv := by
    cases σ <;> simp [clasp, Pivotal.monodromy]
  have hin : (β_ Y a).inv ≫ U ▷ a = a ◁ U ≫ (β_ (Y ⊗ Q' ⊗ R) a).inv :=
    (BraidedCategory.braiding_inv_naturality_right a U).symm
  have hout : (Y ◁ c) ▷ a ≫ (β_ (Y ⊗ 𝟙_ C) a).hom =
      (β_ (Y ⊗ Q' ⊗ R) a).hom ≫ a ◁ (Y ◁ c) := BraidedCategory.braiding_naturality_left _ _
  calc _ = ((β_ Y a).inv ≫ U ▷ a) ⊗≫ Y ◁ (Q' ◁ clasp σ R a) ⊗≫
        ((Y ◁ c) ▷ a ≫ (β_ (Y ⊗ 𝟙_ C) a).hom) ⊗≫ 𝟙 (a ⊗ Y) := by
        simp only [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left]
        monoidal
    _ = _ := by
      rw [hin, hout, hm]
      simp only [slotBehind, BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_left_inv]
      calc _ = a ◁ U ⊗≫ (β_ Y a).inv ▷ (Q' ⊗ R) ⊗≫ Y ◁ (β_ Q' a).inv ▷ R ⊗≫
            Y ◁ Q' ◁ ((β_ R a).inv ≫ (β_ R a).hom) ⊗≫
            Y ◁ Q' ◁ clasp σ a R ⊗≫
            Y ◁ Q' ◁ ((β_ R a).inv ≫ (β_ R a).hom) ⊗≫
            Y ◁ (β_ Q' a).hom ▷ R ⊗≫ (β_ Y a).hom ▷ (Q' ⊗ R) ⊗≫ a ◁ (Y ◁ c) ⊗≫
              𝟙 (a ⊗ Y) := by monoidal
        _ = _ := by simp only [Iso.inv_hom_id]; monoidal

variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- **An object takes the place of a leg of the loop that it is linked with.** -/
theorem ringLeg_slotEq {Y : C} (W : ∀ a, a ⊗ Y ⟶ a ⊗ Y)
    (hW : IsEventFamily Ψ fun a => (β_ Y a).hom ≫ W a ≫ (β_ Y a).inv) (Q : C) :
    SlotEq Ψ (chain η ev (Pivotal.monodromy Q s) (chain η ev (clasp false s' s) (W s')))
      (W Q) := by
  obtain ⟨Q', R, U, c, hU⟩ := hW
  let u : Y ⟶ (Y ⊗ Q') ⊗ R := U ≫ (α_ Y Q' R).inv
  let v : (Y ⊗ Q') ⊗ R ⟶ Y := (α_ Y Q' R).hom ≫ Y ◁ c ≫ (ρ_ Y).hom
  have hform : ∀ a, SlotEq Ψ (W a) (slotBehind a u (Pivotal.monodromy a R) v) := fun a => by
    have e : (β_ Y a).inv ≫ ((β_ Y a).hom ≫ W a ≫ (β_ Y a).inv) ≫ (β_ Y a).hom = W a := by simp
    exact (SlotEq.of_eq e.symm).trans ((((hU a).comp_right _).comp_left _).trans
      (.of_eq (event_slotBehind true U c a)))
  refine (SlotEq.chain_right η ev _ (SlotEq.chain_right η ev _ (hform s'))).trans ?_
  rw [chain_slot, chain_slot]
  refine SlotEq.trans ?_ (hform Q).symm
  have key : ∀ m : Q ⊗ R ⟶ Q ⊗ R, slotBehind Q u m v =
      (Q ◁ u ⊗≫ (β_ (Y ⊗ Q') Q).inv ▷ R ⊗≫ 𝟙 (((Y ⊗ Q') ⊗ (Q ⊗ R)) ⊗ 𝟙_ C)) ≫
        ((Y ⊗ Q') ◁ m) ▷ 𝟙_ C ≫
          (𝟙 (((Y ⊗ Q') ⊗ (Q ⊗ R)) ⊗ 𝟙_ C) ⊗≫ (β_ (Y ⊗ Q') Q).hom ▷ R ⊗≫ Q ◁ v) := fun m => by
    simp only [slotBehind]; monoidal
  rw [key, key]
  exact (hpair true Q R).frame _ _ _ _

end FiniteTypeFoundations.LinkedRings

end
