import Canon.BraidRep.AtFactor
import Canon.BraidRep.AtPair
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for `BraidRep.atPair`

For the braiding it is the generator of the braid representation, for a tensor product of two
automorphisms it is the composite of the two automorphisms in one factor, it is multiplicative,
and in the category of types it changes the two components in positions `j` and `j + 1` only.
-/

namespace BraidRep.AtPairTest

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- With the braiding it is the generator of the braid group representation. -/
theorem atPair_braiding [BraidedCategory C] : ∀ (n : ℕ) (j : Fin n),
    atPair (β_ X X) n j = gen X n j
  | 0, j => j.elim0
  | n + 1, j => by
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg (whiskerLeftIso X) (atPair_braiding n j)

/-- The identity gives the identity in every position. -/
theorem atPair_refl : ∀ (n : ℕ) (j : Fin n), atPair (Iso.refl (X ⊗ X)) n j = Iso.refl _
  | 0, j => j.elim0
  | n + 1, j => by
    induction j using Fin.cases with
    | zero => ext; simp [atPair, tensorPow]
    | succ j => ext; simp [atPair, atPair_refl n j, tensorPow]

/-- It is multiplicative. -/
theorem atPair_trans (J K : X ⊗ X ≅ X ⊗ X) : ∀ (n : ℕ) (j : Fin n),
    atPair (J ≪≫ K) n j = atPair J n j ≪≫ atPair K n j
  | 0, j => j.elim0
  | n + 1, j => by
    induction j using Fin.cases with
    | zero => ext; simp [atPair, tensorPow]
    | succ j =>
      ext
      change X ◁ (atPair (J ≪≫ K) n j).hom =
        X ◁ (atPair J n j).hom ≫ X ◁ (atPair K n j).hom
      rw [atPair_trans J K n j, Iso.trans_hom, MonoidalCategory.whiskerLeft_comp]

/-- A tensor product `M ⊗ N` is `M` in position `j` and `N` in position `j + 1`. -/
theorem atPair_tensorIso (M N : X ≅ X) : ∀ (n : ℕ) (j : Fin n),
    atPair (M ⊗ᵢ N) n j = atFactor M (n + 1) j.castSucc ≪≫ atFactor N (n + 1) j.succ
  | 0, j => j.elim0
  | n + 1, j => by
    induction j using Fin.cases with
    | zero =>
      ext
      change (α_ X X (tensorPow X n)).inv ≫ (M.hom ⊗ₘ N.hom) ▷ tensorPow X n ≫
          (α_ X X (tensorPow X n)).hom =
        M.hom ▷ (X ⊗ tensorPow X n) ≫ X ◁ (N.hom ▷ tensorPow X n)
      rw [tensorHom_def, comp_whiskerRight]
      simp
    | succ j =>
      ext
      change X ◁ (atPair (M ⊗ᵢ N) n j).hom =
        X ◁ (atFactor M (n + 1) j.castSucc).hom ≫ X ◁ (atFactor N (n + 1) j.succ).hom
      rw [atPair_tensorIso M N n j, Iso.trans_hom, MonoidalCategory.whiskerLeft_comp]

/-- The three-cycle in the first of two factors. -/
def cycleFirst : Fin 3 ⊗ Fin 3 ≅ Fin 3 ⊗ Fin 3 :=
  whiskerRightIso (finRotate 3).toIso (Fin 3)

/-- In the category of types, position `0` is the first two of three components. -/
theorem atPair_type_zero (p q r : Fin 3) :
    (atPair cycleFirst 2 0).hom (p, (q, (r, PUnit.unit))) = (finRotate 3 p, (q, (r, PUnit.unit))) :=
  rfl

/-- In the category of types, position `1` is the last two of three components. -/
theorem atPair_type_one (p q r : Fin 3) :
    (atPair cycleFirst 2 1).hom (p, (q, (r, PUnit.unit))) = (p, (finRotate 3 q, (r, PUnit.unit))) :=
  rfl

/-- In different positions the automorphisms differ. -/
theorem atPair_type_ne : atPair cycleFirst 2 0 ≠ atPair cycleFirst 2 1 := by
  intro h
  have h0 := atPair_type_zero 0 0 0
  rw [h, atPair_type_one] at h0
  exact absurd (congrArg Prod.fst h0) (by decide)

end BraidRep.AtPairTest
