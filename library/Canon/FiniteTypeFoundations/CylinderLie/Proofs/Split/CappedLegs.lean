/-
Both legs of a capped arc.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.PairGadgets
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.Removable

/-!
# Both legs of a capped arc

A family in two variables, an event family in each of them, which is followed by a cap of the
two is a family in the first variable alone: what the second one meets slides along the cap.  So
two capped bands which pass a gadget onto an arc, clasped, pass the family.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.straightLeg`: the family in the first variable.

## Main results

* `FiniteTypeFoundations.LinkedRings.straightLeg_slotEq`,
  `FiniteTypeFoundations.LinkedRings.IsEventFamily.cappedLegs`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- A double braiding with the second of two capped bands slides to a crossing of the first. -/
theorem braiding_cap_slide {b b' : C} (P : C) (c : b ⊗ b' ⟶ 𝟙_ C) :
    b ◁ clasp false P b' ≫ (α_ b P b').inv ≫ (β_ P b).inv ▷ b' ≫ (α_ P b b').hom ≫ P ◁ c =
      (α_ b P b').inv ≫ (β_ b P).hom ▷ b' ≫ (α_ P b b').hom ≫ P ◁ c := by
  have h : Pivotal.monodromy P (b ⊗ b') ≫ P ◁ c = P ◁ c := by
    rw [← Pivotal.monodromy_naturality_right]
    simp [Pivotal.monodromy]
  conv_lhs => rw [← h]
  simp [Pivotal.monodromy, clasp]

/-- A hook on the second band, read on the first. -/
def crossHook (b : C) : b ⊗ (s ⊗ s') ⟶ b :=
  (α_ b s s').inv ≫ (β_ s b).inv ▷ s' ≫ (α_ s b s').hom ≫ s ◁ (β_ b s').hom ≫
    (α_ s s' b).inv ≫ ev ▷ b ≫ (λ_ b).hom

/-- A hook on the second of two capped bands is one on the first. -/
theorem hookBand_cap {b b' : C} (c : b ⊗ b' ⟶ 𝟙_ C) :
    b ◁ hookBand ev b' ≫ c = (α_ b (s ⊗ s') b').inv ≫ crossHook ev b ▷ b' ≫ c := by
  have hev : b ◁ ev ≫ (ρ_ b).hom =
      (β_ (s ⊗ s') b).inv ≫ ev ▷ b ≫ (λ_ b).hom := by
    have h := BraidedCategory.braiding_naturality_left ev b
    rw [← Iso.inv_comp_eq] at h
    rw [← h]
    simp
  calc _ = 𝟙 _ ⊗≫ b ◁ s ◁ clasp false s' b' ⊗≫ (b ◁ ev ≫ (ρ_ b).hom) ▷ b' ⊗≫ c := by
        simp only [hookBand]; monoidal
    _ = 𝟙 _ ⊗≫ ((b ⊗ s) ◁ clasp false s' b' ≫ (β_ s b).inv ▷ (s' ⊗ b')) ⊗≫
          s ◁ (β_ s' b).inv ▷ b' ⊗≫ ((ev ▷ (b ⊗ b')) ≫ 𝟙_ C ◁ c) ⊗≫ 𝟙 _ := by
        rw [hev, BraidedCategory.braiding_tensor_left_inv]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ s b).inv ▷ (s' ⊗ b') ⊗≫
          s ◁ (b ◁ clasp false s' b' ≫ (α_ b s' b').inv ≫ (β_ s' b).inv ▷ b' ≫
            (α_ s' b b').hom ≫ s' ◁ c) ⊗≫ ev := by
        rw [whisker_exchange, ← whisker_exchange ev]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ s b).inv ▷ (s' ⊗ b') ⊗≫ s ◁ (β_ b s').hom ▷ b' ⊗≫
          ((s ⊗ s') ◁ c ≫ ev ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [braiding_cap_slide]; monoidal
    _ = _ := by rw [whisker_exchange ev]; simp only [crossHook]; monoidal

/-- A family in two variables read on the first: the second runs on an arc which is clasped and
hooks the first. -/
def straightLeg {X Y : C} (G : ∀ b b', X ⊗ (b ⊗ b') ⟶ Y ⊗ (b ⊗ b')) (b : C) : X ⊗ b ⟶ Y ⊗ b :=
  X ◁ ((ρ_ b).inv ≫ b ◁ η) ⊗≫ G b s ▷ s' ⊗≫ Y ◁ (b ◁ claspArcs η ev ≫ crossHook ev b)

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- A hook from below takes the place of the leg of an arc clasped with it. -/
theorem IsEventFamily.cohookClasp {X Y : C} {F : ∀ a, X ⊗ a ⟶ Y ⊗ a} (hF : IsEventFamily Ψ F)
    (a : C) :
    SlotEq Ψ (X ◁ (cohookBand η a ≫ claspArcs η ev ▷ a) ⊗≫ F s ▷ (s' ⊗ a) ⊗≫
      Y ◁ (ev ▷ a ≫ (λ_ a).hom)) (F a) := by
  refine (SlotEq.of_eq ?_).trans (hF.claspHook η ev hpair a)
  rw [cohookBand_claspArcs, claspArcs_hookBand]
  generalize chain η ev (Pivotal.monodromy s' s) (clasp false s' a) = k
  calc _ = X ◁ ((λ_ a).inv ≫ η ▷ a) ⊗≫ ((X ⊗ s) ◁ k ≫ F s ▷ (s' ⊗ a)) ⊗≫
        Y ◁ (ev ▷ a ≫ (λ_ a).hom) := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

include hpair in
/-- The first variable alone is a family. -/
theorem isEventFamily_straightLeg {X Y : C} {G : ∀ b b', X ⊗ (b ⊗ b') ⟶ Y ⊗ (b ⊗ b')}
    (h₁ : IsEventFamily Ψ fun b => (α_ X s b).hom ≫ X ◁ (β_ b s).inv ≫ G b s ≫
      Y ◁ (β_ b s).hom ≫ (α_ Y s b).inv) :
    IsEventFamily Ψ (straightLeg η ev G) := by
  refine ((((isEventFamily_whiskerRight (Ψ := Ψ)
    ((ρ_ X).inv ≫ X ◁ η ≫ (α_ X s s').inv)).comp (h₁.passRight s')).comp
    (isEventFamily_whiskerRight (Ψ := Ψ)
      ((α_ Y s s').hom ≫ Y ◁ claspArcs η ev))).comp
    (((((isEventFamily_clasp η ev hpair false s).passRight s').whiskerLeft Y).comp
      (isEventFamily_whiskerRight (Ψ := Ψ) (Y ◁ ev ≫ (ρ_ Y).hom))))).congr fun b => ?_
  have hη : η ▷ b ≫ (β_ b (s ⊗ s')).inv = (λ_ b).hom ≫ (ρ_ b).inv ≫ b ◁ η := by
    rw [BraidedCategory.braiding_inv_naturality_left]
    simp
  have hK : (β_ b (s ⊗ s')).inv ≫ crossHook ev b =
      𝟙 _ ⊗≫ s ◁ (β_ b s').inv ⊗≫ clasp false s b ▷ s' ⊗≫ s ◁ (β_ b s').hom ⊗≫
        ev ▷ b ≫ (λ_ b).hom := by
    simp only [BraidedCategory.braiding_tensor_right_inv, crossHook, clasp]; monoidal
  show _ = X ◁ ((ρ_ b).inv ≫ b ◁ η) ⊗≫ G b s ▷ s' ⊗≫
    Y ◁ (b ◁ claspArcs η ev ≫ crossHook ev b)
  symm
  calc _ = X ◁ ((λ_ b).inv ≫ (η ▷ b ≫ (β_ b (s ⊗ s')).inv)) ⊗≫ G b s ▷ s' ⊗≫
        Y ◁ ((β_ b (s ⊗ s')).hom ≫ claspArcs η ev ▷ b ≫
          ((β_ b (s ⊗ s')).inv ≫ crossHook ev b)) := by
        rw [hη, BraidedCategory.braiding_inv_naturality_left_assoc, Iso.hom_inv_id_assoc]
        monoidal
    _ = _ := by
        rw [hK, BraidedCategory.braiding_tensor_right_hom,
          BraidedCategory.braiding_tensor_right_inv]
        simp only [LinkedRings.passRight, clasp]
        monoidal

include hpair in
/-- **A family in two variables under a cap is one in the first alone.** -/
theorem straightLeg_slotEq {X Y : C} {G : ∀ b b', X ⊗ (b ⊗ b') ⟶ Y ⊗ (b ⊗ b')}
    (h₂ : ∀ b, IsEventFamily Ψ fun x => (α_ X b x).hom ≫ G b x ≫ (α_ Y b x).inv)
    (b b' : C) (k : b ⊗ b' ⟶ 𝟙_ C) :
    SlotEq Ψ (G b b' ≫ Y ◁ k)
      ((α_ X b b').inv ≫ straightLeg η ev G b ▷ b' ≫ (α_ Y b b').hom ≫ Y ◁ k) := by
  refine (SlotEq.of_eq (by monoidal)).trans
    (((((h₂ b).claspHook η ev hpair b').symm).comp_left (α_ X b b').inv).comp_right
      ((α_ Y b b').hom ≫ Y ◁ k) |>.trans (.of_eq ?_))
  calc _ = (α_ X b b').inv ⊗≫ X ◁ b ◁ ((λ_ b').inv ≫ η ▷ b') ⊗≫ G b s ▷ (s' ⊗ b') ⊗≫
        Y ◁ b ◁ (claspArcs η ev ▷ b') ⊗≫ Y ◁ (b ◁ hookBand ev b' ≫ k) := by monoidal
    _ = _ := by rw [hookBand_cap]; simp only [straightLeg]; monoidal

include hpair in
/-- **Two capped bands which pass a gadget onto an arc, clasped, pass a family in both.** -/
theorem IsEventFamily.cappedLegs {X Y : C} {G : ∀ b b', X ⊗ (b ⊗ b') ⟶ Y ⊗ (b ⊗ b')}
    (h₁ : IsEventFamily Ψ fun b => (α_ X s b).hom ≫ X ◁ (β_ b s).inv ≫ G b s ≫
      Y ◁ (β_ b s).hom ≫ (α_ Y s b).inv)
    (h₂ : ∀ b, IsEventFamily Ψ fun x => (α_ X b x).hom ≫ G b x ≫ (α_ Y b x).inv)
    {a a' : C} (c : a ⊗ a' ⟶ 𝟙_ C) :
    SlotEq Ψ (X ◁ (bandGadget η c ≫ claspArcs η ev) ≫ G s s' ≫ Y ◁ ev)
      (G a a' ≫ Y ◁ c) := by
  have hF := isEventFamily_straightLeg η ev hpair h₁
  refine (((straightLeg_slotEq η ev hpair h₂ s s' ev).comp_left _)).trans ((SlotEq.of_eq ?_).trans
    (((((hF.cohookClasp η ev hpair a).whiskerRight a').comp_left (α_ X a a').inv).comp_right
      ((α_ Y a a').hom ≫ Y ◁ c)).trans ((SlotEq.of_eq (by simp)).trans
        (straightLeg_slotEq η ev hpair h₂ a a' c).symm)))
  generalize straightLeg η ev G s = f
  calc _ = X ◁ (cohookBand η a ▷ a') ⊗≫ (X ⊗ (s ⊗ s')) ◁ c ⊗≫ X ◁ claspArcs η ev ⊗≫
        f ▷ s' ⊗≫ Y ◁ ev ⊗≫ 𝟙 _ := by
        simp only [bandGadget]; monoidal
    _ = X ◁ (cohookBand η a ▷ a') ⊗≫ ((X ⊗ (s ⊗ s')) ◁ c ≫
        ((X ◁ claspArcs η ev) ⊗≫ f ▷ s' ⊗≫ Y ◁ ev ⊗≫ 𝟙 Y) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end FiniteTypeFoundations.LinkedRings

end
