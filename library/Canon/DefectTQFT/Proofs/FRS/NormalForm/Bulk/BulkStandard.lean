/-
Standard bulk insertions of the networks of a prescription.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Clear
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.ColumnData
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.Exists
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.StandardColumns
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Starts
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Settled

/-!
# Standard bulk insertions

The bulk insertions of the networks of a prescription become standard, with one ribbon leaving
each, in discs as small as wished, the same for all networks: the networks are cleared around the
fields, moved into given frames, their vertical ribbons made standard, and the fragments at the
insertions replaced.

## Main results

* `DefectTQFT.FRS.exists_bulkStandard`: standard bulk insertions.

## See more

* J. Fjelstad, J. Fuchs, I. Runkel, C. Schweigert, *TFT construction of RCFT correlators V*,
  Section 4.
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}

include hθ hd in
/-- **The bulk insertions become standard**, with a single exit, in the discs of some frames as
small as wished and with one figure in them, the same for all networks of the prescription. -/
theorem exists_bulkStandard (D : Double X) (O : X.Bulk → Set X.carrier)
    (hO : ∀ b, O b ∈ 𝓝 (X.bulkPt b)) :
    ∃ (F : ∀ b, BulkFrame X b) (m a : X.Bulk → ℝ) (h₀ : IsColumnData D F m a),
      (∀ b, (F b).insertionDisc.carrier ⊆ O b) ∧
      ∀ (N : Network X) (M), N.IsFRS D → IsCarried D N M →
        ∃ (N' : Network X) (depth : X.carrier → ℝ) (proj : X.carrier → X.carrier),
          N'.IsSettled D depth proj (fun b => (F b).insertionDisc) ∧
          N'.HasSingleExit (fun b => (F b).insertionDisc) (fun _ => (29 / 10 : ℝ)) ∧
          HaveEqualVectors Z.map Z.unit D N N' ∧
          Network.AgreeOn D.height N' (fragmentModel isBend_slitBend h₀)
            (⋃ b, (F b).insertionDisc.openPart) := by
  obtain ⟨F₀, m, a, h₀, hF₀⟩ := exists_columnData D O hO
  refine ⟨F₀, m, a, h₀, fun b => ((carrier_insertionDisc_subset_region F₀ b).trans
    inter_subset_right).trans (hF₀ b), fun N M hN hM => ?_⟩
  obtain ⟨N₁, depth, proj, F, h₁, e₁⟩ := exists_prepared Z hN
  obtain ⟨M₁, hM₁⟩ := e₁.carried_iff.1 ⟨M, hM⟩
  obtain ⟨N₂, depth', proj', h₂, hst, e₂⟩ := exists_standardStarts Z h₁ hM₁ h₀
  obtain ⟨M₂, hM₂⟩ := e₂.carried_iff.1 ⟨M₁, hM₁⟩
  obtain ⟨N₃, h₃, hcol, e₃⟩ := exists_standardColumns Z hθ hd h₂ hM₂ h₀ hst
  obtain ⟨M₃, hM₃⟩ := e₃.carried_iff.1 ⟨M₂, hM₂⟩
  obtain ⟨N₄, depth'', proj'', h₄, hx, e₄, hag⟩ := exists_fragments Z hθ hd h₀ h₃ hM₃ hcol
  exact ⟨N₄, depth'', proj'', h₄, hx, ((e₁.trans e₂).trans e₃).trans e₄, hag⟩

end DefectTQFT.FRS
