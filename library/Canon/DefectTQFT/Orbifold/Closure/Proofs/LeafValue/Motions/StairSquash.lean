/-
The stairs from a picture of two layers.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashPicture
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedStairs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StraightPicture

/-!
# The stairs of two layers

For a small room and then small turnings a picture of two layers has, by two motions that keep
the value, a picture of stairs that is deep in the middle: the crossings are straightened, then
the layers are pressed onto their runs and the coupons moved to the middle depth.

## Main results

* `FurtherProofs.Orbifold.eventually_exists_stairPicture`: the stairs.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The stairs from a picture of two layers**, for a small room and then small turnings. -/
theorem eventually_exists_stairPicture (g : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (hθ : TensorCat.IsRibbon θ) {A : Boundary C}
      (hA : A.IsCentred) (E : Diagram A A) {T : C} {sl : Fin g → C} {N : ℕ} {R : ℝ × ℝ → ℝ × ℝ}
      {coupon : RegionIndex g → Bool → Arrow C} (P : LegPicture E.figure T sl R N coupon),
      P.K = K → P.room = w → P.r = r →
    ∃ E' : Diagram A A, E'.presentedVal hθ hA hA = E.presentedVal hθ hA hA ∧
      ∃ S : StairPicture E'.figure T sl coupon, ∃ η, S.IsDeep R N η := by
  filter_upwards [eventually_exists_straightened (C := C) (θ := θ) g hK,
    eventually_exists_squashed (C := C) (θ := θ) g] with w hw₁ hw₂
  obtain ⟨m, hm, hmw, hw₁⟩ := hw₁
  obtain ⟨e, he, he0⟩ := ((hw₂ m hm hmw).and self_mem_nhdsWithin).exists
  filter_upwards [hw₁ e he0] with r hr hθ A hA E T sl N R coupon P hK' hroom hr'
  obtain ⟨E₁, hval₁, P₁, h₁, h₂, h₃⟩ := hr hθ hA E P hK' hroom hr'
  obtain ⟨E', hval, ⟨Q⟩⟩ := he hθ hA E₁ P₁ h₁ h₂ h₃
  exact ⟨E', hval.trans hval₁, Q.exists_stairPicture⟩

end FurtherProofs.Orbifold

end
