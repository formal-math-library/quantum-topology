/-
Waiting squares give way one after the other.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.Contents
import Canon.DefectTQFT.Proofs.RTDefect.Model
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.NearlyFRS

/-!
# Nearly prescribed networks have the vectors of prescribed ones

If a nearly prescribed network with a waiting square has the vectors of one with fewer waiting
squares, it has the vectors of a network of the prescription.

## Main results

* `FieldTheoryResults.RTDefect.exists_isFRS_haveEqualVectors_of_step`.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.FRS DefectTQFT.RTDefect DGGPR

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}

/-- **Iteration of the substitution**: if every carried nearly prescribed network with a waiting
square has the vectors of one with fewer waiting squares, every carried nearly prescribed
network on a sheet of a wall has the vectors of a network of the prescription. -/
theorem exists_isFRS_haveEqualVectors_of_step (Z : RTTheory k θ d) {A : WallAlgebra θ}
    {Y : WorldSheet k A.obj} (hY : IsWallSheet Y) (D : Double Y)
    (hstep : ∀ {H : Network Y}, IsNearlyFRS H → (∃ B, FRS.IsCarried D H B) →
      ∀ c, IsPendingCoupon H c → ∃ H' : Network Y, IsNearlyFRS H' ∧
        Nat.card {c // IsPendingCoupon H' c} < Nat.card {c // IsPendingCoupon H c} ∧
        HaveEqualVectors Z.map Z.unit D H H')
    {H : Network Y} (hH : IsNearlyFRS H) (hB : ∃ B, FRS.IsCarried D H B) :
    ∃ N : Network Y, N.IsFRS D ∧ HaveEqualVectors Z.map Z.unit D H N := by
  induction hn : Nat.card {c // IsPendingCoupon H c} using Nat.strong_induction_on
    generalizing H with
  | _ n ih =>
    by_cases h : ∃ c, IsPendingCoupon H c
    · obtain ⟨c, hc⟩ := h
      obtain ⟨H', hH', hlt, he⟩ := hstep hH hB c hc
      obtain ⟨N, hN, he'⟩ := ih _ (hn ▸ hlt) hH' (he.carried_iff.1 hB) rfl
      exact ⟨N, hN, he.trans he'⟩
    · have := hY.isEmpty_bulk
      exact ⟨H, hH.isFRS (not_exists.1 h) hY.positive D, .refl Z H⟩

end FieldTheoryResults.RTDefect

end
