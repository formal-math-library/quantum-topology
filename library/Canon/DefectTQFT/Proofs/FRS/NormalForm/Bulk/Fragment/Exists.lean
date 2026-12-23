/-
Prepared networks with standard columns give settled fragments.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SettledDiscs
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.Slit
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.Vectors
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Exists

/-!
# The fragments at the bulk insertions

For column data, every prepared network with standard columns has the vectors of a network settled
in the discs of the frames, with one exit from each, which agrees inside them with the model of
the fragments.

## Main results

* `DefectTQFT.FRS.exists_fragments`: the settled network.
-/

open CategoryTheory MonoidalCategory Set DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

include hθ hd in
/-- **The fragments of prepared networks with standard columns become settled**: the splice of
the models along the bend of the chart has equal vectors, and so has the bend pushed down. -/
theorem exists_fragments (h₀ : IsColumnData D F m κ) {N : Network X}
    {M : DecoratedCobordism DecoratedSurface.empty D.surface} {depth : X.carrier → ℝ}
    {proj : X.carrier → X.carrier} (hN : N.IsPrepared D depth proj F) (hM : IsCarried D N M)
    (hcol : N.HasStandardColumns D F m κ) :
    ∃ (N' : Network X) (depth' : X.carrier → ℝ) (proj' : X.carrier → X.carrier),
      N'.IsSettled D depth' proj' (fun b => (F b).insertionDisc) ∧
      N'.HasSingleExit (fun b => (F b).insertionDisc) (fun _ => (29 / 10 : ℝ)) ∧
      HaveEqualVectors Z.map Z.unit D N N' ∧
      Network.AgreeOn D.height N' (fragmentModel isBend_slitBend h₀)
        (⋃ b, (F b).insertionDisc.openPart) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ :=
    hN.isSpliceable_fragments isBend_chartBend h₀ hcol fun _ => chartBend_low
  obtain ⟨b1, b2, b3, b4, b5⟩ :=
    hN.isSpliceable_fragments isBend_slitBend h₀ hcol fun _ hy => slitBend_of_le hy
  obtain ⟨H₀, e₀⟩ := Network.exists_isSplice a1 a2 (isOpen_fragmentRegion F)
    (isOpen_fragmentBand F) a3 a4 a5
  obtain ⟨H₁, e₁⟩ := Network.exists_isSplice b1 b2 (isOpen_fragmentRegion F)
    (isOpen_fragmentBand F) b3 b4 b5
  obtain ⟨s1, s2⟩ := hN.isSettled_splice hcol h₀ e₁
  refine ⟨H₁, depth, proj, s1, s2, (haveEqualVectors_fragments Z hθ hd hN hcol h₀ hM e₀).trans
    (haveEqualVectors_slit Z hN h₀ e₀ e₁), ?_⟩
  refine (e₁.agreeOn_in fun c => b1.coupon c).mono fun x hx => ?_
  obtain ⟨b, hb⟩ := mem_iUnion.1 hx
  exact (carrier_insertionDisc_subset_region F b ((F b).insertionDisc.openPart_subset_carrier hb)).1

end DefectTQFT.FRS

end
