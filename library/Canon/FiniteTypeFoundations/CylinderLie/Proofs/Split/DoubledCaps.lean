/-
Twisted caps of pairs of parallel arcs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.TwistPowers
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.BesideRows
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.Shuffle

/-!
# Twisted caps of parallel arcs

A power of the twist of two parallels is that of their double braiding and of both their twists,
and capped parallel arcs with their twists are two capped arcs, one inside the other.

## Main results

* `FiniteTypeFoundations.twistPowApp_pair`: the twist of two parallels.
* `FiniteTypeFoundations.shuffleArcs_capsList`: capped pairs as two rows.
* `FiniteTypeFoundations.capsList_addCases`: caps of two rows as one.
-/

open CategoryTheory MonoidalCategory Braid
open TangleB TangleB.RibbonCat
open FiniteTypeFoundations.LinkedRings

universe u₁ u₂

noncomputable section

namespace FiniteTypeFoundations

/-- The same automorphism of two parallels. -/
def onParallels (a : RibbonCat) : Aut a →* Aut (a ⊗ a) where
  toFun f := MonoidalCategory.tensorIso f f
  map_one' := Iso.ext (id_tensorHom_id a a)
  map_mul' _ _ := Iso.ext (tensorHom_comp_tensorHom _ _ _ _).symm

/-- **A power of the twist of two parallels.** -/
theorem twistPowApp_pair (t : ℤ) (a : RibbonCat) :
    twistPowApp t (a ⊗ a) =
      (pairMonodromy a ^ t).hom ≫ (twistPowApp t a ⊗ₘ twistPowApp t a) := by
  set T : Aut a := twist.app a
  have h : (show Aut (a ⊗ a) from twist.app (a ⊗ a)) = onParallels a T * pairMonodromy a :=
    Iso.ext ((twistApp_tensor a a).trans (by rfl))
  have hc : Commute (onParallels a T) (pairMonodromy a) := Iso.ext (by
    show ((β_ a a).hom ≫ (β_ a a).hom) ≫ (T.hom ⊗ₘ T.hom) =
      (T.hom ⊗ₘ T.hom) ≫ (β_ a a).hom ≫ (β_ a a).hom
    rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality,
      Category.assoc])
  rw [twistPowApp, h, hc.mul_zpow, ← map_zpow]
  rfl

section Bands

variable {C : Type u₁} [Category.{u₂} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- A capped pair of arcs with morphisms on the first legs. -/
theorem shufflePair_cap (f₁ f₂ : s ⟶ s) :
    shufflePair s s' ≫ (f₁ ⊗ₘ f₂) ▷ (s' ⊗ s') ≫ pairCap ev =
      ((f₁ ▷ s' ≫ ev) ⊗ₘ (f₂ ▷ s' ≫ ev)) ≫ (λ_ (𝟙_ C)).hom := by
  have h : (β_ (s ⊗ s') s').inv ≫ (f₂ ▷ s' ≫ ev) ▷ s' =
      s' ◁ (f₂ ▷ s' ≫ ev) ≫ (ρ_ s').hom ≫ (λ_ s').inv := by
    rw [← BraidedCategory.braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
  calc _ = 𝟙 _ ⊗≫ (s ◁ (β_ (s ⊗ s') s').inv ≫ f₁ ▷ ((s ⊗ s') ⊗ s')) ⊗≫
        s ◁ ((f₂ ▷ s' ≫ ev) ▷ s') ⊗≫ ev := by
        simp only [shufflePair, pairCap, MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ f₁ ▷ (s' ⊗ (s ⊗ s')) ⊗≫
        s ◁ ((β_ (s ⊗ s') s').inv ≫ (f₂ ▷ s' ≫ ev) ▷ s') ⊗≫ ev := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((s ⊗ s') ◁ (f₂ ▷ s' ≫ ev)) ⊗≫ (f₁ ▷ s' ≫ ev) ⊗≫ 𝟙 _ := by
        rw [h]
        calc _ = 𝟙 _ ⊗≫ (f₁ ▷ s' ▷ (s ⊗ s') ≫ (s ⊗ s') ◁ (f₂ ▷ s' ≫ ev)) ⊗≫ ev ⊗≫ 𝟙 _ := by
              monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [MonoidalCategory.tensorHom_def']; monoidal

private theorem caps_step {P A B : C} (κ : P ⟶ 𝟙_ C) (k : A ⟶ 𝟙_ C) (k' : B ⟶ 𝟙_ C) :
    ((α_ P A (P ⊗ B)).hom ≫ P ◁ ((α_ A P B).inv ≫ (β_ P A).inv ▷ B ≫ (α_ P A B).hom) ≫
        (α_ P P (A ⊗ B)).inv) ≫
      (((κ ⊗ₘ κ) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ ((k ⊗ₘ k') ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom =
    ((κ ⊗ₘ k) ≫ (λ_ (𝟙_ C)).hom ⊗ₘ (κ ⊗ₘ k') ≫ (λ_ (𝟙_ C)).hom) ≫ (λ_ (𝟙_ C)).hom := by
  have h : (β_ P A).inv ≫ (κ ⊗ₘ k) = (k ⊗ₘ κ) := by
    rw [← BraidedCategory.braiding_inv_naturality, braiding_inv_tensorUnit_left]
    rw [← unitors_equal, Iso.hom_inv_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ (P ◁ ((β_ P A).inv ▷ B) ≫ (κ ⊗ₘ ((κ ⊗ₘ k) ⊗ₘ k'))) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.id_comp, h]
      monoidal

/-- **Capped pairs of parallel arcs are two rows of capped arcs.** -/
theorem shuffleArcs_capsList : ∀ {m : ℕ} (f : Fin m → (s ⟶ s)),
    shuffleArcs s s' m ≫ capsList (fun i => (f i ⊗ₘ f i) ▷ (s' ⊗ s') ≫ pairCap ev) =
      (capsList (fun i => f i ▷ s' ≫ ev) ⊗ₘ capsList fun i => f i ▷ s' ≫ ev) ≫
        (λ_ (𝟙_ C)).hom
  | 0, f => by
    show ((λ_ (𝟙_ C)).hom ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ C)).hom
    simp
  | m + 1, f => by
    rw [shuffleArcs_succ]
    show _ = (((f 0 ▷ s' ≫ ev) ⊗ₘ capsList fun i => f i.succ ▷ s' ≫ ev) ≫ (λ_ (𝟙_ C)).hom ⊗ₘ
      ((f 0 ▷ s' ≫ ev) ⊗ₘ capsList fun i => f i.succ ▷ s' ≫ ev) ≫ (λ_ (𝟙_ C)).hom) ≫
        (λ_ (𝟙_ C)).hom
    rw [← caps_step, ← shuffleArcs_capsList fun i => f i.succ, ← shufflePair_cap]
    show _ ≫ ((f 0 ⊗ₘ f 0) ▷ (s' ⊗ s') ≫ pairCap ev ⊗ₘ
      capsList fun i => (f i.succ ⊗ₘ f i.succ) ▷ (s' ⊗ s') ≫ pairCap ev) ≫ _ = _
    rw [← tensorHom_comp_tensorHom (shufflePair s s')]
    rw [MonoidalCategory.tensorHom_def (shufflePair s s')]
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    simp only [Category.assoc]
    rfl

end Bands

/-- **Caps of two rows as those of one.** -/
theorem capsList_addCases {s s' : RibbonCat} : ∀ {m n N : ℕ} (h : m + n = N)
    (κ₁ : Fin m → (s ⊗ s' ⟶ 𝟙_ RibbonCat)) (κ₂ : Fin n → (s ⊗ s' ⟶ 𝟙_ RibbonCat))
    (κ : Fin N → (s ⊗ s' ⟶ 𝟙_ RibbonCat)), (∀ i, κ ((Fin.castAdd n i).cast h) = κ₁ i) →
      (∀ j, κ ((Fin.natAdd m j).cast h) = κ₂ j) →
    eqToHom ((arcsObj_add (s := s) (s' := s') m n).trans (congrArg (arcsObj s s') h)) ≫
        capsList κ = (capsList κ₁ ⊗ₘ capsList κ₂) ≫ (λ_ (𝟙_ RibbonCat)).hom
  | 0, n, N, h, κ₁, κ₂, κ, _, h₂ => by
    obtain rfl : n = N := by omega
    have e : κ = κ₂ := funext fun j => by
      rw [← h₂ j]
      exact congrArg κ (Fin.ext (by simp))
    subst e
    show _ = (𝟙 (𝟙_ RibbonCat) ⊗ₘ capsList κ) ≫ (λ_ (𝟙_ RibbonCat)).hom
    rw [id_tensorHom, leftUnitor_naturality, leftUnitor_hom_eq]
    rfl
  | m + 1, n, N, h, κ₁, κ₂, κ, h₁, h₂ => by
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨m + n, by omega⟩
    have ih := capsList_addCases (s := s) (s' := s') (by omega : m + n = N)
      (fun i => κ₁ i.succ) κ₂ (fun i => κ i.succ)
      (fun i => (congrArg κ (Fin.ext (by simp))).trans (h₁ i.succ))
      fun j => (congrArg κ (Fin.ext (by simp; omega))).trans (h₂ j)
    show eqToHom _ ≫ (κ 0 ⊗ₘ capsList fun i => κ i.succ) ≫ _ =
      ((κ₁ 0 ⊗ₘ capsList fun i => κ₁ i.succ) ≫ _ ⊗ₘ capsList κ₂) ≫ _
    rw [← h₁ 0, show (Fin.castAdd n (0 : Fin (m + 1))).cast h = 0 from Fin.ext rfl]
    generalize κ 0 = k
    obtain ⟨E, hE⟩ : ∃ E, E = (arcsObj_add (s := s) (s' := s') m n).trans
      (congrArg (arcsObj s s') (by omega : m + n = N)) := ⟨_, rfl⟩
    have e : eqToHom ((arcsObj_add (s := s) (s' := s') (m + 1) n).trans
        (congrArg (arcsObj s s') h)) =
      (α_ (s ⊗ s') (arcsObj s s' m) (arcsObj s s' n)).hom ≫ (s ⊗ s') ◁ eqToHom E := by
      simp [associator_hom_eq, whiskerLeft_eqToHom]; rfl
    refine (congrArg (· ≫ (k ⊗ₘ capsList fun i => κ i.succ) ≫ _) e).trans ?_
    calc _ = (α_ _ _ _).hom ≫
          (k ⊗ₘ eqToHom E ≫ capsList fun i => κ i.succ) ≫ (λ_ (𝟙_ RibbonCat)).hom := by
          refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
          rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      _ = _ := by rw [ih]; monoidal

end FiniteTypeFoundations

end
