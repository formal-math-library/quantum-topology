/-
Doubling the leaves of a product of braids.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.PairGadgets
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.StrandsToBands

/-!
# Doubled leaves

A pure word carried on the first legs of a row of arcs goes to copies of a band which the arcs
hook, and two such rows hooked onto new arcs are hooks from below on pairs of parallel arcs.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.clasped`, `shuffleArcs`.

## Main results

* `FiniteTypeFoundations.LinkedRings.cupsMany_hook_hook`: two rows of hooks.
* `FiniteTypeFoundations.LinkedRings.slotEq_clasped_hookStrands`: a word on first legs.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The identity on each arc is the identity. -/
theorem tensorMany_id (a a' : C) : ∀ m, tensorMany (𝟙 (a ⊗ a')) m = 𝟙 (arcsObj a a' m)
  | 0 => rfl
  | m + 1 => (congrArg (MonoidalCategoryStruct.tensorHom _) (tensorMany_id a a' m)).trans
      (id_tensorHom_id _ _)

variable [BraidedCategory C] {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- A row of arcs with a morphism on the first legs, clasped. -/
def clasped (m : ℕ) (h : prodList (List.replicate m s) ⟶ prodList (List.replicate m s)) :
    𝟙_ C ⟶ arcsObj s s' m :=
  cupsMany η m ≫ (λ_ _).inv ≫ legsMap s s' m (𝟙_ C ◁ h) ≫ (λ_ _).hom ≫ claspMany η ev m

/-- Two rows of arcs as one row of pairs of parallel arcs. -/
def shuffleArcs (s s' : C) (m : ℕ) :
    arcsObj s s' m ⊗ arcsObj s s' m ⟶ arcsObj (s ⊗ s) (s' ⊗ s') m :=
  pairArcs s s' s s' m ≫ tensorMany (shufflePair s s') m

/-- A row of arcs beside new arcs, paired with them. -/
theorem whiskerLeft_cupsMany_pairArcs : ∀ m,
    (ρ_ (arcsObj s s' m)).inv ≫ arcsObj s s' m ◁ cupsMany η m ≫ pairArcs s s' s s' m =
      tensorMany ((ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η) m
  | 0 => by
    show (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = 𝟙 _
    monoidal
  | m + 1 => by
    have step : ∀ {P Q A B M : C} (e : 𝟙_ C ⟶ Q) (b : 𝟙_ C ⟶ B) (π : A ⊗ B ⟶ M),
        (ρ_ (P ⊗ A)).inv ≫ (P ⊗ A) ◁ ((λ_ (𝟙_ C)).inv ≫ (e ⊗ₘ b)) ≫
          ((α_ P A (Q ⊗ B)).hom ≫ P ◁ ((α_ A Q B).inv ≫ (β_ Q A).inv ▷ B ≫ (α_ Q A B).hom) ≫
            (α_ P Q (A ⊗ B)).inv ≫ (P ⊗ Q) ◁ π) =
        (((ρ_ P).inv ≫ P ◁ e) ⊗ₘ ((ρ_ A).inv ≫ A ◁ b ≫ π)) := by
      intro P Q A B M e b π
      calc _ = 𝟙 _ ⊗≫ P ◁ (A ◁ e) ▷ 𝟙_ C ⊗≫ P ◁ ((A ⊗ Q) ◁ b ≫ (β_ Q A).inv ▷ B) ⊗≫
            (P ⊗ Q) ◁ π := by
            simp only [MonoidalCategory.tensorHom_def]; monoidal
        _ = 𝟙 _ ⊗≫ P ◁ (A ◁ e ≫ (β_ Q A).inv) ▷ 𝟙_ C ⊗≫ P ◁ (Q ⊗ A) ◁ b ⊗≫
            (P ⊗ Q) ◁ π := by
            rw [whisker_exchange]; monoidal
        _ = _ := by
            rw [BraidedCategory.braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
            simp only [MonoidalCategory.tensorHom_def]
            monoidal
    exact (step η (cupsMany η m) (pairArcs s s' s s' m)).trans
      (congrArg (MonoidalCategoryStruct.tensorHom _) (whiskerLeft_cupsMany_pairArcs m))

/-- Arcs which carry what they hook onto the legs of new arcs. -/
theorem legsMap_hook (m : ℕ) (χ : 𝟙_ C ⟶ arcsObj s s' m) :
    legsMap s s' m (𝟙_ C ◁ ((λ_ _).inv ≫ χ ▷ _ ≫ hookStrands ev s m)) =
      χ ▷ arcsObj s s' m ≫ (pairArcs s s' s s' m ≫ tensorMany (hookArcs ev) m) ≫ (λ_ _).inv := by
  rw [← legsMap_hookStrands ev m, ← legsMap_whiskerRight_comp]
  congr 1
  simp

/-- Two levels of hooks on new arcs are hooks from below on pairs. -/
theorem cupsMany_hook_hook (m : ℕ) (χ₁ χ₂ : 𝟙_ C ⟶ arcsObj s s' m) :
    cupsMany η m ≫ (λ_ _).inv ≫
        legsMap s s' m (𝟙_ C ◁ (((λ_ _).inv ≫ χ₂ ▷ _ ≫ hookStrands ev s m) ≫
          ((λ_ _).inv ≫ χ₁ ▷ _ ≫ hookStrands ev s m))) ≫ (λ_ _).hom =
      (λ_ (𝟙_ C)).inv ≫ (χ₁ ⊗ₘ χ₂) ≫ shuffleArcs s s' m ≫
        tensorMany (bandGadget η (pairCap ev)) m := by
  rw [MonoidalCategory.whiskerLeft_comp, legsMap_comp, legsMap_hook, legsMap_hook]
  obtain ⟨T, hT⟩ : ∃ T : arcsObj s s' m ⊗ arcsObj s s' m ⟶ arcsObj s s' m,
      T = pairArcs s s' s s' m ≫ tensorMany (hookArcs ev) m := ⟨_, rfl⟩
  have hI : (ρ_ (arcsObj s s' m)).inv ≫ arcsObj s s' m ◁ cupsMany η m ≫ T =
      tensorMany ((ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ≫ hookArcs ev) m := by
    rw [hT, reassoc_of% (whiskerLeft_cupsMany_pairArcs η m), tensorMany_comp, Category.assoc]
  have hπ : arcsObj s s' m ◁ tensorMany ((ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ≫ hookArcs ev) m ≫ T =
      shuffleArcs s s' m ≫ tensorMany (bandGadget η (pairCap ev)) m := by
    rw [hT, ← id_tensorHom, ← tensorMany_id s s' m, reassoc_of% (tensorHom_pairArcs (𝟙 (s ⊗ s'))
      ((ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ≫ hookArcs ev) m), tensorMany_comp, id_tensorHom,
      hookArcs_hookArcs, shuffleArcs, Category.assoc, tensorMany_comp]
  rw [← hπ, ← hT, ← hI]
  calc _ = ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ cupsMany η m ≫ χ₂ ▷ arcsObj s s' m ≫ T) ≫
        (λ_ _).inv ≫ χ₁ ▷ arcsObj s s' m ≫ T := by
        simp
    _ = (χ₂ ≫ (ρ_ _).inv ≫ arcsObj s s' m ◁ cupsMany η m ≫ T) ≫
        (λ_ _).inv ≫ χ₁ ▷ arcsObj s s' m ≫ T := by
        rw [whisker_exchange_assoc]; simp [unitors_inv_equal]
    _ = _ := by
        generalize (ρ_ (arcsObj s s' m)).inv ≫ arcsObj s s' m ◁ cupsMany η m ≫ T = J
        calc _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (χ₂ ≫ J) ≫ χ₁ ▷ arcsObj s s' m) ≫ T := by simp
          _ = (λ_ (𝟙_ C)).inv ≫ (χ₁ ▷ 𝟙_ C ≫ arcsObj s s' m ◁ (χ₂ ≫ J)) ≫ T := by
            rw [whisker_exchange]
          _ = _ := by rw [MonoidalCategory.tensorHom_def]; simp

/-- The hooks on copies of one band are hooks. -/
theorem hookMany_replicate (a : C) : ∀ m,
    HEq (hookMany ev (List.replicate m a)) (hookStrands ev a m)
  | 0 => HEq.rfl
  | m + 1 => by
    have key : ∀ n (h : arcsObj s s' n ⊗ prodList (List.replicate m a) ⟶
        prodList (List.replicate m a)), n = m → HEq h (hookStrands ev a m) →
        HEq (show ((s ⊗ s') ⊗ arcsObj s s' n) ⊗ (a ⊗ prodList (List.replicate m a)) ⟶
            a ⊗ prodList (List.replicate m a) from
          𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ a (arcsObj s s' n)).inv ▷ prodList (List.replicate m a) ⊗≫
            (hookBand ev a ⊗ₘ h)) (hookStrands ev a (m + 1)) := by
      rintro n h rfl he
      cases eq_of_heq he
      refine heq_of_eq ?_
      show _ = (α_ _ _ _).hom ≫ (s ⊗ s') ◁ ((α_ _ _ _).inv ≫
          (β_ a (arcsObj s s' n)).inv ▷ prodList (List.replicate n a) ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (hookBand ev a ⊗ₘ hookStrands ev a n)
      monoidal
    exact key _ _ List.length_replicate (hookMany_replicate a m)

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- A pure word on first legs goes to parallel bands. -/
theorem slotEq_clasped_hookStrands {m : ℕ} {ws : List (ℕ × Bool)}
    (hw : permuteBy ws (List.range m) = List.range m) :
    SlotEq Ψ ((λ_ _).inv ≫ clasped η ev m (wordMap ws (List.replicate m s)) ▷ _ ≫
      hookStrands ev s m) (wordMap ws (List.replicate m s)) := by
  have key : ∀ n (h : arcsObj s s' n ⊗ prodList (List.replicate m s) ⟶
      prodList (List.replicate m s)), n = m → HEq h (hookStrands ev s m) →
      SlotEq Ψ ((λ_ _).inv ≫ clasped η ev n (wordMap ws (List.replicate n s)) ▷ _ ≫ h)
        (wordMap ws (List.replicate m s)) →
      SlotEq Ψ ((λ_ _).inv ≫ clasped η ev m (wordMap ws (List.replicate m s)) ▷ _ ≫
        hookStrands ev s m) (wordMap ws (List.replicate m s)) := by
    rintro n h rfl he hh
    cases eq_of_heq he
    exact hh
  exact key _ _ List.length_replicate (hookMany_replicate ev s m)
    (wordArcs_claspHookMany η ev hpair (List.replicate m s) (by rwa [List.length_replicate]))

end FiniteTypeFoundations.LinkedRings

end
