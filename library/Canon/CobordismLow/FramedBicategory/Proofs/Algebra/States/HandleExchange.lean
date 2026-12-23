/-
The exchange of the loops of a handle from two readings of two linked saddles.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Moves

/-!
# The loops of a handle from two readings

If a pair, a rotation of its first circle and a merge in the other order agree with a pair, a
rotation of its second circle and a merge, with degrees as in the two readings of two linked
saddles, then the loops of a handle are exchanged, full rotations being identities.

## Main results

* `CobordismLow.FullyDualData.turn_of_readings`: the exchange of the loops of a handle.
-/

noncomputable section

universe w v u

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalBicategory

namespace FullyDualData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] (D : FullyDualData M)
  (full : ∀ q : ℤ, D.circlePowers.rotate D.adjLeft (q - 1) q = 𝟙 _)

include full in
/-- Rotations differing by a multiple of the degree less one agree. -/
theorem rotate_eq_of_dvd {q k l : ℤ} (h : q - 1 ∣ k - l) :
    D.circlePowers.rotate D.adjLeft k q = D.circlePowers.rotate D.adjLeft l q := by
  obtain ⟨c, hc⟩ := h
  have hf : D.circleRot q ^ (q - 1) = 1 := Iso.ext ((D.circleRot_zpow q (q - 1)).trans (full q))
  rw [← circleRot_zpow, ← circleRot_zpow, show k = l + (q - 1) * c by omega, zpow_add, zpow_mul, hf,
    one_zpow, mul_one]

include full in
/-- A rotation of the second circle merged to degree two is the opposite rotation of the first. -/
theorem whiskerLeft_rotate_mul {p q : ℤ} (h : p + q = 2) (k : ℤ) :
    D.circlePowers.circle D.adjLeft p ◁ D.circlePowers.rotate D.adjLeft k q ≫
        D.circlePowers.mul D.adjLeft h =
      D.circlePowers.rotate D.adjLeft (-k) p ▷ D.circlePowers.circle D.adjLeft q ≫
        D.circlePowers.mul D.adjLeft h := by
  have h₂ : D.circlePowers.rotate D.adjLeft k 2 = 𝟙 _ := by
    rw [D.rotate_eq_of_dvd full (q := 2) (k := k) (l := 0) ⟨k, by omega⟩, SlidPowers.rotate_zero]
  have e := D.circlePowers.rotate_mul D.adjLeft h k
  rw [h₂, Category.comp_id] at e
  conv_rhs => rw [← e, ← comp_whiskerRight_assoc, SlidPowers.rotate_rotate, add_neg_cancel,
    SlidPowers.rotate_zero, id_whiskerRight, Category.id_comp]

include full in
/-- The exchange of the loops of a handle, from the equality of two readings of linked saddles:
the rotations are known modulo the degree less one. -/
theorem turn_of_readings
    (h : ∀ a b : ℤ, ∃ k l : ℤ, a ∣ k + b ∧ b ∣ l + a + 1 ∧
      D.circlePowers.pair D.adjLeft D.adjRight D.circlePowersRight
            (show a + 1 + (1 - a) = 2 by ring) ≫
          D.circlePowers.rotate D.adjLeft k (a + 1) ▷ D.circlePowers.circle D.adjLeft (1 - a) ≫
          (endUnitBraiding (D.circlePowers.circle D.adjLeft (a + 1))
            (D.circlePowers.circle D.adjLeft (1 - a))).hom ≫
          D.circlePowers.mul D.adjLeft (show 1 - a + (a + 1) = 2 by ring) =
        D.circlePowers.pair D.adjLeft D.adjRight D.circlePowersRight
            (show b + 1 + (1 - b) = 2 by ring) ≫
          D.circlePowers.circle D.adjLeft (b + 1) ◁ D.circlePowers.rotate D.adjLeft l (1 - b) ≫
          D.circlePowers.mul D.adjLeft (show b + 1 + (1 - b) = 2 by ring))
    (a b : ℤ) :
    D.circlePowers.pair D.adjLeft D.adjRight D.circlePowersRight
          (show a + 1 + (1 - a) = 2 by ring) ≫
        D.circlePowers.rotate D.adjLeft (b + 1) (a + 1) ▷
          D.circlePowers.circle D.adjLeft (1 - a) ≫
        D.circlePowers.mul D.adjLeft (show a + 1 + (1 - a) = 2 by ring) =
      D.circlePowers.pair D.adjLeft D.adjRight D.circlePowersRight
          (show b + 1 + (1 - b) = 2 by ring) ≫
        D.circlePowers.rotate D.adjLeft (-a + 1) (b + 1) ▷
          D.circlePowers.circle D.adjLeft (1 - b) ≫
        D.circlePowers.mul D.adjLeft (show b + 1 + (1 - b) = 2 by ring) := by
  obtain ⟨k, l, hk, hl, e⟩ := h b a
  rw [D.circlePowers.mul_comm D.adjLeft endUnitBraiding D.circlePowers_exchange
      (show 1 - b + (b + 1) = 2 by ring) (show b + 1 + (1 - b) = 2 by ring),
    endUnitBraiding_symmetry (D.circlePowers.circle D.adjLeft (1 - b))
      (D.circlePowers.circle D.adjLeft (b + 1)), Iso.symm_hom, Iso.hom_inv_id_assoc,
    D.whiskerLeft_rotate_mul full, ← comp_whiskerRight_assoc,
    SlidPowers.rotate_rotate, D.whiskerLeft_rotate_mul full,
    D.rotate_eq_of_dvd full (q := b + 1) (l := -a + 1),
    D.rotate_eq_of_dvd full (q := a + 1) (k := -l) (l := b + 1)] at e
  · exact e.symm
  · obtain ⟨c, hc⟩ := hl
    exact ⟨-c, by linarith⟩
  · obtain ⟨c, hc⟩ := hk
    exact ⟨c + 1, by linarith⟩

end FullyDualData

end CobordismLow
