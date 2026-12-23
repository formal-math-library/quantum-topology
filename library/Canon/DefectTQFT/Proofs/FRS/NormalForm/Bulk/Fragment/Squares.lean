/-
The squares of the model fragments and of a prepared network at the region of the fragments.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.Model
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.Region

/-!
# Squares and the region of the fragments

The squares of the model lie in the region of the fragments; those of a prepared network are the
fields, which do, or are disjoint from the closure of the region.

## Main results

* `DefectTQFT.FRS.fragmentModel_plaque_subset`: the model.
* `DefectTQFT.FRS.Network.IsPrepared.plaque_unpaired_subset_or_disjoint`: the prepared network.
-/

open CategoryTheory Set
open RibbonGraphB (unitSquare)

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

omit [RightRigidCategory C] in
/-- The closed rectangles around the region of the fragments contain its closure. -/
theorem closure_fragmentRegion_subset (F : ∀ b, BulkFrame X b) :
    closure (fragmentRegion F) ⊆ ⋃ b, F b '' frameRect := by
  refine closure_minimal (iUnion_mono fun b => image_mono (prod_mono ?_ ?_))
    (isClosed_iUnion_of_finite fun b => ?_)
  · exact Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))
  · exact Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))
  · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((F b).contMDiffOn.continuousOn.mono (F b).rect_subset)).isClosed

/-- The squares of the model lie in the region. -/
theorem fragmentModel_plaque_subset {a : ℝ → ℝ} (ha : IsBend a) (h₀ : IsColumnData D F m κ)
    (c : Fin (fragmentModel ha h₀).graph.coupons) :
    (fragmentModel ha h₀).plaque c '' unitSquare ⊆ fragmentRegion F := by
  obtain ⟨b, d, rfl⟩ := exists_fragmentCoupon ha h₀ c
  rintro _ ⟨q, hq, rfl⟩
  rw [(fragmentModel_plaque ha h₀ b d).1]
  refine mem_iUnion.2 ⟨b, mem_image_of_mem _ ?_⟩
  obtain ⟨hx, hy⟩ := d.modelSquare_mem hq
  have := chartEps_le
  have := chartEps_pos
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> cases d <;> simp only [ExitCoupon.rect, mem_Icc] at hx hy <;>
    linarith [hx.1, hx.2, hy.1, hy.2]

/-- The squares of a prepared network are in the region, the fields, or off its closure. -/
theorem Network.IsPrepared.plaque_unpaired_subset_or_disjoint {N : Network X}
    {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier} (hN : N.IsPrepared D depth proj F)
    (c : Fin N.unpaired.graph.coupons) :
    N.unpaired.plaque c '' unitSquare ⊆ fragmentRegion F ∨
      Disjoint (N.unpaired.plaque c '' unitSquare) (closure (fragmentRegion F)) := by
  by_cases h : ∃ b, N.kind c = .bulkField b
  · obtain ⟨b, hb⟩ := h
    refine Or.inl ?_
    rintro _ ⟨q, hq, rfl⟩
    refine mem_iUnion.2 ⟨b, ?_⟩
    rw [show N.unpaired.plaque c q = _ from (hN.clear b).field c hb q hq]
    refine mem_image_of_mem _ ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  · refine Or.inr (Disjoint.mono_right (closure_fragmentRegion_subset F) ?_)
    rw [disjoint_iUnion_right]
    exact fun b => (hN.clear b).coupon c fun hb => h ⟨b, hb⟩

end DefectTQFT.FRS

end
