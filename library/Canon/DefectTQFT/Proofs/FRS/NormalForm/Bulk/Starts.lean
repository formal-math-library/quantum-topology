/-
Prepared networks with standard beginnings.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Reframe
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Restart

/-!
# Standard starts

A carried prepared network has the vectors of one which is prepared in given frames and whose
vertical ribbons begin as the standard ones there.

## Main results

* `DefectTQFT.FRS.exists_standardStarts`.
-/

open CategoryTheory DGGPR

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **A prepared network is moved into given frames**, its vertical ribbons standard near the
double: they are straightened there, the frames are changed by an isotopy below them, and their
beginnings are parametrised anew. -/
theorem exists_standardStarts {N : Network X}
    {M : DecoratedCobordism DecoratedSurface.empty D.surface} {depth : X.carrier → ℝ}
    {proj : X.carrier → X.carrier} {F F₀ : ∀ b, BulkFrame X b} {m a : X.Bulk → ℝ}
    (hN : N.IsPrepared D depth proj F) (hM : IsCarried D N M) (h₀ : IsColumnData D F₀ m a) :
    ∃ (N' : Network X) (depth' : X.carrier → ℝ) (proj' : X.carrier → X.carrier),
      N'.IsPrepared D depth' proj' F₀ ∧ N'.HasStandardStarts D F₀ m a ∧
        HaveEqualVectors Z.map Z.unit D N N' := by
  obtain ⟨N₁, h₁, e₁, hstart₁⟩ := hN.exists_straightened Z hM h₀
  obtain ⟨N₂, depth', proj', h₂, e₂, hstart₂⟩ := h₁.exists_reframed Z h₀ hstart₁
  obtain ⟨N₃, h₃, hstd, e₃⟩ := h₂.exists_restarted Z h₀ hstart₂
  exact ⟨N₃, depth', proj', h₃, hstd, (e₁.trans e₂).trans e₃⟩

end DefectTQFT.FRS

end
