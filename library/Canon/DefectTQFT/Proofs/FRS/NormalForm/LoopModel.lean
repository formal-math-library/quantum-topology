/-
The normal model, once loops can be added in the wide rings.
-/
import Canon.DefectTQFT.Proofs.FRS.Mark.BaseLoops
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Exists
import Canon.DefectTQFT.Proofs.FRS.WellDefined

/-!
# The normal model

The model of the normal form has loops around its fragments once loops can be added in the wide
rings, and then it is normal.

## Main results

* `DefectTQFT.FRS.exists_normalModel_of_wideLoops`: a normal model in each double.
-/

open CategoryTheory MonoidalCategory Set DGGPR

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- **A normal model exists in each double** once loops can be added in the wide rings. -/
theorem exists_normalModel_of_wideLoops (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ) (D : Double X)
    (hwide : ∀ (F : ∀ b, BulkFrame X b) (m a : X.Bulk → ℝ) (h₀ : IsColumnData D F m a)
      (b : X.Bulk), HasWideLoops Z h₀ b) :
    ∃ P : Model D, P.IsNormalModel Z := by
  obtain ⟨F, m, a, h₀, P, hzone, hpush, hdeep, href, hnormal⟩ := exists_model Z hθ hd D
  obtain ⟨M, hM⟩ := exists_isFRSCobordism D
  obtain ⟨N, hN, hNM⟩ := isFRSCobordism_iff.1 hM
  obtain ⟨hreg, hag⟩ := href N M hN hNM
  exact ⟨P, hpush, hasLoops_of_hasWideLoops Z h₀ hzone hdeep hreg hag (hwide F m a h₀), hnormal⟩

end DefectTQFT.FRS

end
