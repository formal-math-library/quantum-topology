import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Anyon
import Canon.Topology.Knot.Braid.Burau.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic


universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem braidAt_hom_top {X : C} (c : X ⊗ X ≅ X ⊗ X) (n : ℕ) :
    (braidAt c (n + 2) n).hom = (α_ (tensorPow X n) X X).hom ≫
      tensorPow X n ◁ c.hom ≫ (α_ (tensorPow X n) X X).inv := by
  rw [braidAt]
  exact congrArg Iso.hom (if_pos rfl)

theorem braidAt_hom_of_ne {X : C} (c : X ⊗ X ≅ X ⊗ X) (n i : ℕ) (h : i ≠ n) :
    (braidAt c (n + 2) i).hom = (braidAt c (n + 1) i).hom ▷ X := by
  rw [braidAt]
  exact congrArg Iso.hom (if_neg h)

theorem whiskerRight_whiskerRight_comm_crossing (X Y : C) (f : Y ⟶ Y)
    (c : X ⊗ X ⟶ X ⊗ X) :
    f ▷ X ▷ X ≫ (α_ Y X X).hom ≫ Y ◁ c ≫ (α_ Y X X).inv =
      ((α_ Y X X).hom ≫ Y ◁ c ≫ (α_ Y X X).inv) ≫ f ▷ X ▷ X := by
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]
  simp only [Category.assoc]

theorem braidAt_far_comm {X : C} (c : X ⊗ X ≅ X ⊗ X) :
    ∀ (n i j : ℕ), i + 2 ≤ j → j + 2 ≤ n →
      (braidAt c n i).hom ≫ (braidAt c n j).hom = (braidAt c n j).hom ≫ (braidAt c n i).hom
  | 0, _, _, _, h => by omega
  | 1, _, _, _, h => by omega
  | n + 2, i, j, hij, hj => by
    by_cases hjn : j = n
    · subst hjn
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [braidAt_hom_of_ne c (m + 1) i (by omega), braidAt_hom_top c (m + 1)]
      rw [braidAt_hom_of_ne c m i (by omega)]
      exact whiskerRight_whiskerRight_comm_crossing X (tensorPow X (m + 1)) _ c.hom
    · rw [braidAt_hom_of_ne c n i (by omega), braidAt_hom_of_ne c n j hjn]
      exact (comp_whiskerRight _ _ _).symm.trans
        ((congrArg (· ▷ X) (braidAt_far_comm c (n + 1) i j hij (by omega))).trans
          (comp_whiskerRight _ _ _))

theorem crossing_braid_of_yangBaxter {X : C} (c : X ⊗ X ≅ X ⊗ X)
    (hc : (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom ≫ (α_ X X X).inv ≫
      c.hom ▷ X ≫ (α_ X X X).hom =
        X ◁ c.hom ≫ (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom) (Y : C) :
    ((α_ Y X X).hom ≫ Y ◁ c.hom ≫ (α_ Y X X).inv) ▷ X ≫
      ((α_ (Y ⊗ X) X X).hom ≫ (Y ⊗ X) ◁ c.hom ≫ (α_ (Y ⊗ X) X X).inv) ≫
      ((α_ Y X X).hom ≫ Y ◁ c.hom ≫ (α_ Y X X).inv) ▷ X =
    ((α_ (Y ⊗ X) X X).hom ≫ (Y ⊗ X) ◁ c.hom ≫ (α_ (Y ⊗ X) X X).inv) ≫
      ((α_ Y X X).hom ≫ Y ◁ c.hom ≫ (α_ Y X X).inv) ▷ X ≫
      ((α_ (Y ⊗ X) X X).hom ≫ (Y ⊗ X) ◁ c.hom ≫ (α_ (Y ⊗ X) X X).inv) := by
  calc _ = (α_ (Y ⊗ X) X X).hom ≫ (α_ Y X (X ⊗ X)).hom ≫
        Y ◁ ((α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom ≫
          (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom) ≫
        (α_ Y X (X ⊗ X)).inv ≫ (α_ (Y ⊗ X) X X).inv := by monoidal
    _ = (α_ (Y ⊗ X) X X).hom ≫ (α_ Y X (X ⊗ X)).hom ≫
        Y ◁ (X ◁ c.hom ≫ (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom) ≫
        (α_ Y X (X ⊗ X)).inv ≫ (α_ (Y ⊗ X) X X).inv := by
      rw [hc]
    _ = _ := by monoidal

theorem braidAt_braid_of_yangBaxter {X : C} (c : X ⊗ X ≅ X ⊗ X)
    (hc : (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom ≫ (α_ X X X).inv ≫
      c.hom ▷ X ≫ (α_ X X X).hom =
        X ◁ c.hom ≫ (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom) :
    ∀ (n i : ℕ), i + 3 ≤ n →
      (braidAt c n i).hom ≫ (braidAt c n (i + 1)).hom ≫ (braidAt c n i).hom =
        (braidAt c n (i + 1)).hom ≫ (braidAt c n i).hom ≫ (braidAt c n (i + 1)).hom
  | 0, _, h => by omega
  | 1, _, h => by omega
  | n + 2, i, h => by
    by_cases hin : i + 1 = n
    · subst hin
      rw [braidAt_hom_of_ne c (i + 1) i (by omega), braidAt_hom_top c (i + 1),
        braidAt_hom_top c i]
      exact crossing_braid_of_yangBaxter c hc (tensorPow X i)
    · rw [braidAt_hom_of_ne c n i (by omega), braidAt_hom_of_ne c n (i + 1) hin]
      have ih := braidAt_braid_of_yangBaxter c hc (n + 1) i (by omega)
      have h := congrArg (· ▷ X) ih
      simp only [comp_whiskerRight] at h
      exact h

variable [Preadditive C] [Linear ℂ C]

def braidGroupRep {X : C} (c : X ⊗ X ≅ X ⊗ X)
    (hc : (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom ≫ (α_ X X X).inv ≫
      c.hom ▷ X ≫ (α_ X X X).hom =
        X ◁ c.hom ≫ (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom)
    (t : C) (n : ℕ) : BraidGroup n →* (anyonSpace X t n ≃ₗ[ℂ] anyonSpace X t n) :=
  BraidGroup.lift (fun i => braidRep c t n (FreeGroup.of i))
    (fun i j hij => by
      rw [← map_mul, ← map_mul]
      ext f
      simp only [braidRep, map_mul, FreeGroup.lift_apply_of, LinearEquiv.mul_apply,
        Linear.homCongr_apply, Iso.refl_inv, Category.id_comp, Category.assoc]
      rw [braidAt_far_comm c n i j (by omega) (by omega)])
    (fun i j hij => by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      ext f
      simp only [braidRep, map_mul, FreeGroup.lift_apply_of, LinearEquiv.mul_apply,
        Linear.homCongr_apply, Iso.refl_inv, Category.id_comp, Category.assoc]
      rw [← hij, braidAt_braid_of_yangBaxter c hc n i (by omega)])

theorem braidGroupRep_sigma {X : C} (c : X ⊗ X ≅ X ⊗ X)
    (hc : (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom ≫ (α_ X X X).inv ≫
      c.hom ▷ X ≫ (α_ X X X).hom =
        X ◁ c.hom ≫ (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom)
    (t : C) (n : ℕ) (i : Fin (n - 1)) :
    braidGroupRep c hc t n (BraidGroup.sigma i) = braidRep c t n (FreeGroup.of i) := by
  unfold braidGroupRep BraidGroup.lift BraidGroup.sigma
  exact PresentedGroup.toGroup.of _

theorem braidGroupRep_comp_lift_sigma {X : C} (c : X ⊗ X ≅ X ⊗ X)
    (hc : (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom ≫ (α_ X X X).inv ≫
      c.hom ▷ X ≫ (α_ X X X).hom =
        X ◁ c.hom ≫ (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom)
    (t : C) (n : ℕ) :
    (braidGroupRep c hc t n).comp (FreeGroup.lift BraidGroup.sigma) = braidRep c t n :=
  FreeGroup.ext_hom _ _ fun i => by
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, braidGroupRep_sigma]

variable [BraidedCategory C]

def braidGroupStatistics (X t : C) (n : ℕ) :
    BraidGroup n →* (anyonSpace X t n ≃ₗ[ℂ] anyonSpace X t n) :=
  braidGroupRep (β_ X X) (BraidedCategory.yang_baxter X X X) t n

theorem braidGroupStatistics_comp_lift_sigma (X t : C) (n : ℕ) :
    (braidGroupStatistics X t n).comp (FreeGroup.lift BraidGroup.sigma) =
      braidStatistics X t n :=
  braidGroupRep_comp_lift_sigma _ _ t n

theorem braidGroupStatistics_sigma (X t : C) (n : ℕ) (i : Fin (n - 1)) :
    braidGroupStatistics X t n (BraidGroup.sigma i) = braidStatistics X t n (FreeGroup.of i) :=
  braidGroupRep_sigma _ _ t n i

end MonoidalCategory

end CategoryTheory
