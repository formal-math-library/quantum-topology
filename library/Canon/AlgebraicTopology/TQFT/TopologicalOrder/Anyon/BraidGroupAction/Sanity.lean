import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Anyon.BraidGroupAction
import Canon.Topology.Knot.Braid.SigmaRelations
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

namespace BraidGroupStatisticsTests

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- For a general `c` with the Yang–Baxter equation, the top generator `σ_2` of `B_3` (index `1`)
crosses the last two factors of `(𝟙 ⊗ X) ⊗ X ⊗ X`, not the first two. -/
theorem braidGroupRep_three_sigma_one {X : C} (c : X ⊗ X ≅ X ⊗ X)
    (hc : (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom ≫ (α_ X X X).inv ≫
      c.hom ▷ X ≫ (α_ X X X).hom =
        X ◁ c.hom ≫ (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom)
    (t : C) (f : anyonSpace X t 3) :
    braidGroupRep c hc t 3 (BraidGroup.sigma ⟨1, by decide⟩) f =
      f ≫ (α_ (tensorPow X 1) X X).hom ≫ tensorPow X 1 ◁ c.hom ≫
        (α_ (tensorPow X 1) X X).inv := by
  rw [braidGroupRep_sigma]
  simp only [braidRep, FreeGroup.lift_apply_of, Linear.homCongr_apply, Iso.refl_inv,
    Category.id_comp]
  rw [braidAt_hom_top c 1]
  rfl

/-- For a general `c` with the Yang–Baxter equation, the first generator `σ_1` of `B_3` (index
`0`) crosses the first two factors and is whiskered by `X` on the third. -/
theorem braidGroupRep_three_sigma_zero {X : C} (c : X ⊗ X ≅ X ⊗ X)
    (hc : (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom ≫ (α_ X X X).inv ≫
      c.hom ▷ X ≫ (α_ X X X).hom =
        X ◁ c.hom ≫ (α_ X X X).inv ≫ c.hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ c.hom)
    (t : C) (f : anyonSpace X t 3) :
    braidGroupRep c hc t 3 (BraidGroup.sigma ⟨0, by decide⟩) f =
      f ≫ ((α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ c.hom ≫ (α_ (𝟙_ C) X X).inv) ▷ X := by
  rw [braidGroupRep_sigma]
  simp only [braidRep, FreeGroup.lift_apply_of, Linear.homCongr_apply, Iso.refl_inv,
    Category.id_comp]
  rw [braidAt_hom_of_ne c 1 0 (by decide), braidAt_hom_top c 0]
  rfl

variable [BraidedCategory C]

/-- On two anyons, `σ_1 ∈ B_2` postcomposes with the braiding `c_{X,X}` (not its inverse). -/
theorem braidGroupStatistics_two_sigma (X t : C) (f : anyonSpace X t 2) :
    braidGroupStatistics X t 2 (BraidGroup.sigma ⟨0, by decide⟩) f =
      f ≫ (α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ (β_ X X).hom ≫ (α_ (𝟙_ C) X X).inv := by
  rw [braidGroupStatistics_sigma]
  simp only [braidStatistics, braidRep, FreeGroup.lift_apply_of, Linear.homCongr_apply,
    Iso.refl_inv, Category.id_comp]
  rw [braidAt_hom_top (β_ X X) 0]
  rfl

/-- On two anyons, `σ_1⁻¹ ∈ B_2` postcomposes with the inverse braiding `c_{X,X}⁻¹`. -/
theorem braidGroupStatistics_two_sigma_inv (X t : C) (f : anyonSpace X t 2) :
    braidGroupStatistics X t 2 (BraidGroup.sigma ⟨0, by decide⟩)⁻¹ f =
      f ≫ (α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ (β_ X X).inv ≫ (α_ (𝟙_ C) X X).inv := by
  apply (braidGroupStatistics X t 2 (BraidGroup.sigma ⟨0, by decide⟩)).injective
  have key : ∀ g : t ⟶ (𝟙_ C ⊗ X) ⊗ X,
      g = (g ≫ (α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ (β_ X X).inv ≫ (α_ (𝟙_ C) X X).inv) ≫
        (α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ (β_ X X).hom ≫ (α_ (𝟙_ C) X X).inv := fun g => by
    simp
  rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  refine Eq.trans ?_ (braidGroupStatistics_two_sigma X t _).symm
  exact key f

/-- The full twist `Δ² = σ_1²` of `B_2` acts by the monodromy `c_{X,X}²`, which need not
be the identity. -/
theorem braidGroupStatistics_two_fullTwist (X t : C) (f : anyonSpace X t 2) :
    braidGroupStatistics X t 2 (BraidGroup.fullTwist 2) f =
      f ≫ (α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ ((β_ X X).hom ≫ (β_ X X).hom) ≫
        (α_ (𝟙_ C) X X).inv := by
  have hΔ : BraidGroup.fullTwist 2 = BraidGroup.sigma ⟨0, by decide⟩ ^ 2 := by
    simp [BraidGroup.fullTwist, BraidGroup.halfTwist, List.finRange_succ]
  have key : ∀ g : t ⟶ (𝟙_ C ⊗ X) ⊗ X,
      (g ≫ (α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ (β_ X X).hom ≫ (α_ (𝟙_ C) X X).inv) ≫
        (α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ (β_ X X).hom ≫ (α_ (𝟙_ C) X X).inv =
      g ≫ (α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ ((β_ X X).hom ≫ (β_ X X).hom) ≫
        (α_ (𝟙_ C) X X).inv := fun g => by
    simp
  rw [hΔ, pow_two, map_mul, LinearEquiv.mul_apply, braidGroupStatistics_two_sigma,
    braidGroupStatistics_two_sigma]
  exact key f

/-- Separating fact between the standing domain and the printed one: in the free group on
`σ_1, σ_2` the words `σ_1 σ_2 σ_1` and `σ_2 σ_1 σ_2` differ (the action `σ_1 ↦ 1 ∈ ℤ`,
`σ_2 ↦ 0`, which kills no braid relator, sends them to `2` and `1`), while in `B_3` they are
equal. -/
theorem freeGroup_braid_word_ne_and_braidGroup_eq :
    (FreeGroup.of (0 : Fin (3 - 1)) * FreeGroup.of 1 * FreeGroup.of 0 ≠
      FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1) ∧
    (BraidGroup.sigma (0 : Fin (3 - 1)) * BraidGroup.sigma 1 * BraidGroup.sigma 0 =
      BraidGroup.sigma 1 * BraidGroup.sigma 0 * BraidGroup.sigma 1) := by
  refine ⟨fun h => ?_, BraidGroup.sigma_braid_of_succ 0 1 (by decide)⟩
  have := congrArg (FreeGroup.lift fun i : Fin (3 - 1) =>
    if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1) h
  simp only [map_mul, FreeGroup.lift_apply_of] at this
  revert this
  decide

/-- Through the descent, the standing free-group action takes one value on the two distinct
words `σ_1 σ_2 σ_1` and `σ_2 σ_1 σ_2` of the free group. -/
theorem braidStatistics_three_braid_words_eq (X t : C) :
    braidStatistics X t 3 (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0) =
      braidStatistics X t 3 (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1) := by
  rw [← braidGroupStatistics_comp_lift_sigma]
  simp only [MonoidHom.comp_apply, map_mul, FreeGroup.lift_apply_of]
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul,
    BraidGroup.sigma_braid_of_succ 0 1 (by decide)]

/-- Non-example for the Yang–Baxter hypothesis of `braidGroupRep`: in the cartesian monoidal
category of types, for `X = Fin 2` and the crossing `c(a, b) = (a, a + b)` (an involution that
fails the Yang–Baxter equation), the crossings of `X^{⊗3}` break the braid relation at the word
`((*, 1), 0), 0)`: such a `c` breaks the braid relation of `B_3`. -/
theorem braidAt_braid_fails_of_cnot :
    (braidAt (C := Type) (X := Fin 2)
        (Function.Involutive.toPerm (fun p : Fin 2 × Fin 2 => (p.1, p.1 + p.2))
          (by unfold Function.Involutive; decide)).toIso 3 0).hom ≫
      (braidAt (C := Type) (X := Fin 2)
        (Function.Involutive.toPerm (fun p : Fin 2 × Fin 2 => (p.1, p.1 + p.2))
          (by unfold Function.Involutive; decide)).toIso 3 1).hom ≫
      (braidAt (C := Type) (X := Fin 2)
        (Function.Involutive.toPerm (fun p : Fin 2 × Fin 2 => (p.1, p.1 + p.2))
          (by unfold Function.Involutive; decide)).toIso 3 0).hom ≠
    (braidAt (C := Type) (X := Fin 2)
        (Function.Involutive.toPerm (fun p : Fin 2 × Fin 2 => (p.1, p.1 + p.2))
          (by unfold Function.Involutive; decide)).toIso 3 1).hom ≫
      (braidAt (C := Type) (X := Fin 2)
        (Function.Involutive.toPerm (fun p : Fin 2 × Fin 2 => (p.1, p.1 + p.2))
          (by unfold Function.Involutive; decide)).toIso 3 0).hom ≫
      (braidAt (C := Type) (X := Fin 2)
        (Function.Involutive.toPerm (fun p : Fin 2 × Fin 2 => (p.1, p.1 + p.2))
          (by unfold Function.Involutive; decide)).toIso 3 1).hom := by
  intro h
  have := congrArg
    (fun φ : tensorPow (Fin 2 : Type) 3 ⟶ tensorPow (Fin 2 : Type) 3 =>
      @id (((PUnit × Fin 2) × Fin 2) × Fin 2)
        (φ ((((PUnit.unit, 1), 0), 0) : ((PUnit × Fin 2) × Fin 2) × Fin 2))) h
  revert this
  decide

end BraidGroupStatisticsTests

end MonoidalCategory

end CategoryTheory
