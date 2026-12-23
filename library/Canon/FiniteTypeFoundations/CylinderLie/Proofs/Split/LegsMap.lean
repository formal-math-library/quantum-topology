/-
Reading morphisms of gathered legs is functorial.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.InsertionMany

/-!
# Morphisms of gathered legs

Morphisms of gathered first legs, read on arcs, compose, and a morphism beside the legs stays
beside the arcs.

## Main results

* `FiniteTypeFoundations.LinkedRings.legsMap_comp`, `legsMap_whiskerRight`,
  `legsMap_whiskerRight_comp`, `legsMap_comp_whiskerRight`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {s s' : C}

/-- The arcs of a row with one more in front. -/
theorem legsMap_succ (m : ℕ) {X Y : C}
    (f : X ⊗ prodList (List.replicate (m + 1) s) ⟶ Y ⊗ prodList (List.replicate (m + 1) s)) :
    legsMap s s' (m + 1) f =
      X ◁ ((α_ s s' (arcsObj s s' m)).hom ≫ s ◁ (β_ s' (arcsObj s s' m)).hom) ≫
        ((α_ X s (arcsObj s s' m ⊗ s')).inv ≫ (α_ (X ⊗ s) (arcsObj s s' m) s').inv) ≫
        legsMap s s' m ((α_ X s (prodList (List.replicate m s))).hom ≫ f ≫
          (α_ Y s (prodList (List.replicate m s))).inv) ▷ s' ≫
        ((α_ (Y ⊗ s) (arcsObj s s' m) s').hom ≫ (α_ Y s (arcsObj s s' m ⊗ s')).hom) ≫
        Y ◁ (s ◁ (β_ s' (arcsObj s s' m)).inv ≫ (α_ s s' (arcsObj s s' m)).inv) := by
  show X ◁ ((α_ s s' (arcsObj s s' m)).hom ≫ s ◁ (β_ s' (arcsObj s s' m)).hom) ⊗≫
    legsMap s s' m ((α_ X s (prodList (List.replicate m s))).hom ≫ f ≫
      (α_ Y s (prodList (List.replicate m s))).inv) ▷ s' ⊗≫
    Y ◁ (s ◁ (β_ s' (arcsObj s s' m)).inv ≫ (α_ s s' (arcsObj s s' m)).inv) = _
  monoidal

/-- Morphisms of the legs compose on the arcs. -/
theorem legsMap_comp : ∀ (m : ℕ) {X Y Z : C}
    (f : X ⊗ prodList (List.replicate m s) ⟶ Y ⊗ prodList (List.replicate m s))
    (g : Y ⊗ prodList (List.replicate m s) ⟶ Z ⊗ prodList (List.replicate m s)),
    legsMap s s' m (f ≫ g) = legsMap s s' m f ≫ legsMap s s' m g
  | 0, _, _, _, _, _ => rfl
  | m + 1, X, Y, Z, f, g => by
    obtain ⟨f', hf⟩ : ∃ f' : (X ⊗ s) ⊗ prodList (List.replicate m s) ⟶
        (Y ⊗ s) ⊗ prodList (List.replicate m s), f' = (α_ X s _).hom ≫ f ≫ (α_ Y s _).inv :=
      ⟨_, rfl⟩
    obtain ⟨g', hg⟩ : ∃ g' : (Y ⊗ s) ⊗ prodList (List.replicate m s) ⟶
        (Z ⊗ s) ⊗ prodList (List.replicate m s), g' = (α_ Y s _).hom ≫ g ≫ (α_ Z s _).inv :=
      ⟨_, rfl⟩
    have hfg : (α_ X s (prodList (List.replicate m s))).hom ≫ (f ≫ g) ≫
        (α_ Z s (prodList (List.replicate m s))).inv = f' ≫ g' := by
      have key : ∀ {A B B' D E E' : C} (a : A ⟶ B) (f : B ⟶ D) (e : B' ≅ D) (g : D ⟶ E)
          (b : E ⟶ E'), a ≫ (f ≫ g) ≫ b = (a ≫ f ≫ e.inv) ≫ (e.hom ≫ g ≫ b) := by
        intros
        simp
      subst hf hg
      exact key _ f (α_ Y s _) g _
    show X ◁ ((α_ s s' (arcsObj s s' m)).hom ≫ s ◁ (β_ s' (arcsObj s s' m)).hom) ⊗≫
      legsMap s s' m ((α_ X s (prodList (List.replicate m s))).hom ≫ (f ≫ g) ≫
        (α_ Z s (prodList (List.replicate m s))).inv) ▷ s' ⊗≫
      Z ◁ (s ◁ (β_ s' (arcsObj s s' m)).inv ≫ (α_ s s' (arcsObj s s' m)).inv) =
      (X ◁ ((α_ s s' (arcsObj s s' m)).hom ≫ s ◁ (β_ s' (arcsObj s s' m)).hom) ⊗≫
        legsMap s s' m ((α_ X s (prodList (List.replicate m s))).hom ≫ f ≫
          (α_ Y s (prodList (List.replicate m s))).inv) ▷ s' ⊗≫
        Y ◁ (s ◁ (β_ s' (arcsObj s s' m)).inv ≫ (α_ s s' (arcsObj s s' m)).inv)) ≫
      (Y ◁ ((α_ s s' (arcsObj s s' m)).hom ≫ s ◁ (β_ s' (arcsObj s s' m)).hom) ⊗≫
        legsMap s s' m ((α_ Y s (prodList (List.replicate m s))).hom ≫ g ≫
          (α_ Z s (prodList (List.replicate m s))).inv) ▷ s' ⊗≫
        Z ◁ (s ◁ (β_ s' (arcsObj s s' m)).inv ≫ (α_ s s' (arcsObj s s' m)).inv))
    rw [hfg, legsMap_comp m f' g', ← hf, ← hg]
    symm
    calc _ = X ◁ ((α_ s s' (arcsObj s s' m)).hom ≫ s ◁ (β_ s' (arcsObj s s' m)).hom) ⊗≫
          legsMap s s' m f' ▷ s' ⊗≫
          Y ◁ s ◁ ((β_ s' (arcsObj s s' m)).inv ≫ (β_ s' (arcsObj s s' m)).hom) ⊗≫
          legsMap s s' m g' ▷ s' ⊗≫
          Z ◁ (s ◁ (β_ s' (arcsObj s s' m)).inv ≫ (α_ s s' (arcsObj s s' m)).inv) := by monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal

/-- A morphism beside the legs stays beside the arcs. -/
theorem legsMap_whiskerRight : ∀ (m : ℕ) {X Y : C} (h : X ⟶ Y),
    legsMap s s' m (h ▷ prodList (List.replicate m s)) = h ▷ arcsObj s s' m
  | 0, _, _, _ => rfl
  | m + 1, X, Y, h => by
    have e : (α_ X s (prodList (List.replicate m s))).hom ≫
        h ▷ (s ⊗ prodList (List.replicate m s)) ≫
        (α_ Y s (prodList (List.replicate m s))).inv = h ▷ s ▷ prodList (List.replicate m s) := by
      monoidal
    show X ◁ ((α_ s s' (arcsObj s s' m)).hom ≫ s ◁ (β_ s' (arcsObj s s' m)).hom) ⊗≫
      legsMap s s' m ((α_ X s (prodList (List.replicate m s))).hom ≫
        h ▷ (s ⊗ prodList (List.replicate m s)) ≫
        (α_ Y s (prodList (List.replicate m s))).inv) ▷ s' ⊗≫
      Y ◁ (s ◁ (β_ s' (arcsObj s s' m)).inv ≫ (α_ s s' (arcsObj s s' m)).inv) =
      h ▷ ((s ⊗ s') ⊗ arcsObj s s' m)
    rw [e, legsMap_whiskerRight m (h ▷ s)]
    calc _ = (X ◁ ((α_ s s' (arcsObj s s' m)).hom ≫ s ◁ (β_ s' (arcsObj s s' m)).hom) ≫
          h ▷ (s ⊗ (arcsObj s s' m ⊗ s'))) ⊗≫
          Y ◁ (s ◁ (β_ s' (arcsObj s s' m)).inv ≫ (α_ s s' (arcsObj s s' m)).inv) := by monoidal
      _ = h ▷ ((s ⊗ s') ⊗ arcsObj s s' m) ⊗≫
          Y ◁ s ◁ ((β_ s' (arcsObj s s' m)).hom ≫ (β_ s' (arcsObj s s' m)).inv) ⊗≫
            Y ◁ (α_ s s' (arcsObj s s' m)).inv := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- The identity of the legs is that of the arcs. -/
theorem legsMap_id (m : ℕ) (X : C) :
    legsMap s s' m (𝟙 (X ⊗ prodList (List.replicate m s))) = 𝟙 (X ⊗ arcsObj s s' m) := by
  rw [← id_whiskerRight, legsMap_whiskerRight, id_whiskerRight]

/-- A morphism beside the legs, below. -/
theorem legsMap_whiskerRight_comp (m : ℕ) {X Y Z : C} (h : X ⟶ Y)
    (g : Y ⊗ prodList (List.replicate m s) ⟶ Z ⊗ prodList (List.replicate m s)) :
    legsMap s s' m (h ▷ prodList (List.replicate m s) ≫ g) =
      h ▷ arcsObj s s' m ≫ legsMap s s' m g := by
  rw [legsMap_comp, legsMap_whiskerRight]

/-- A morphism beside the legs, above. -/
theorem legsMap_comp_whiskerRight (m : ℕ) {X Y Z : C}
    (f : X ⊗ prodList (List.replicate m s) ⟶ Y ⊗ prodList (List.replicate m s)) (h : Y ⟶ Z) :
    legsMap s s' m (f ≫ h ▷ prodList (List.replicate m s)) =
      legsMap s s' m f ≫ h ▷ arcsObj s s' m := by
  rw [legsMap_comp, legsMap_whiskerRight]

end FiniteTypeFoundations.LinkedRings

end
