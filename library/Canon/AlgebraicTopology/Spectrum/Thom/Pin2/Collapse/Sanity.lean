import Canon.AlgebraicTopology.Spectrum.Thom.Pin2.Collapse
import Mathlib.CategoryTheory.Monoidal.Preadditive

universe w v u

open CategoryTheory Limits Pretriangulated MonoidalCategory

noncomputable section

namespace Quaternion

/-- A point of `BPin(2)`, the orbit of `(1) ∈ S(H¹) ⊆ S(∞H)`. -/
def sanityBasePoint : TopCat.of PUnit.{1} ⟶ pin2ClassifyingSpace :=
  TopCat.ofHom (ContinuousMap.const _ (pin2UniversalProj
    ((colimit.ι (Functor.ofSequence unitSphereHIncl) 1).hom
      (⟨fun _ => 1, by simp⟩ : {x : Fin 1 → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1}))))

/-- In `WithTop (WithBot ℤ)`, `j` lies below the supremum of a downward-closed `N ⊆ ℤ`
exactly when `j ∈ N`. -/
theorem sanity_le_sSup_iff (N : Set ℤ) (hN : ∀ i j, i ≤ j → j ∈ N → i ∈ N) (j : ℤ) :
    ((j : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
      sSup ((fun i : ℤ => ((i : WithBot ℤ) : WithTop (WithBot ℤ))) '' N) ↔ j ∈ N := by
  constructor
  · intro h
    by_contra hj
    have hle : sSup ((fun i : ℤ => ((i : WithBot ℤ) : WithTop (WithBot ℤ))) '' N) ≤
        (((j - 1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
      refine sSup_le ?_
      rintro _ ⟨i, hi, rfl⟩
      have hij : i ≤ j - 1 := by
        by_contra h'
        exact hj (hN j i (by omega) hi)
      exact WithTop.coe_le_coe.2 (WithBot.coe_le_coe.2 hij)
    have := WithBot.coe_le_coe.1 (WithTop.coe_le_coe.1 (h.trans hle))
    omega
  · intro hj
    exact le_sSup ⟨j, hj, rfl⟩

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {H : ℤ → D ⥤ AddCommGrpCat.{w}} {S : TopCat.{0} ⥤ D}

/-- `h0(4) = 1`, `h0(6) = 2`, `h0(9) = 3`, `h0(19) = 11`.
Catalogue: ht-def-the-function-h0-marking-the-lower-bound-cell-of-x-m. -/
theorem mahowaldLowerBoundCell_values :
    mahowaldLowerBoundCell 0 0 = 1 ∧ mahowaldLowerBoundCell 0 2 = 2 ∧
      mahowaldLowerBoundCell 0 5 = 3 ∧ mahowaldLowerBoundCell 1 7 = 11 := by
  decide

/-- The `h0(4+8k+m)`-cell exists: `h0(4+8k+m)` is a cell dimension of `X(4+8k+m)`.
Catalogue: ht-def-the-function-h0-marking-the-lower-bound-cell-of-x-m. -/
theorem pin2ThomCellDim_mahowaldLowerBoundCell (k : ℕ) (m : Fin 8) :
    pin2ThomCellDim (4 + 8 * (k : ℤ) + ((m : ℕ) : ℤ)) (mahowaldLowerBoundCell k m) := by
  obtain ⟨m, hm⟩ := m
  unfold pin2ThomCellDim mahowaldLowerBoundCell
  dsimp only
  split_ifs <;> exact ⟨by omega, by omega⟩

end Quaternion
