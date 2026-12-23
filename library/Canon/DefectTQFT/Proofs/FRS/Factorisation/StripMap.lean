/-
The column over a column chart as an embedded column of the connecting manifold.
-/
import Canon.DefectTQFT.Proofs.FRS.Half.Strips
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SpaceMap

/-!
# The embedded column over a column chart

Thin enough, the column over a column chart lies inside the connecting manifold.

## Main results

* `DefectTQFT.FRS.exists_isSpaceMap_columnMap`: it is an embedded column for every small depth.
-/

open CategoryTheory Set
open RibbonGraphB (spaceOrientation)
open DGGPR.Spanning (column)
open scoped ContDiff Manifold

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RigidCategory C] in
/-- **The column over a column chart is an embedded column of the connecting manifold.** -/
theorem exists_isSpaceMap_columnMap (D : Double X) (Γ : ColumnChart X) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ U, (∀ p ∈ U, p.2 ∈ Γ.dom) ∧
      IsSpaceMap D (columnMap Γ δ) U := by
  obtain ⟨m, hm, hmin⟩ := Γ.isCompact_image_rect.exists_forall_le' (f := D.height)
    D.isBoundaryDefining.contMDiff.continuous.continuousOn (a := 0) (by
      rintro _ ⟨q, hq, rfl⟩
      refine lt_of_le_of_ne (D.isBoundaryDefining.nonneg _) fun e0 => ?_
      exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
        (Γ.mapsTo_interior (Γ.rect_subset hq)) ((D.isBoundaryDefining.eq_zero_iff _).1 e0.symm))
  refine ⟨√m / 2, by positivity, fun δ hδ => ?_⟩
  set U : Set (ℝ × ℝ × ℝ) :=
    {p | p.2 ∈ Γ.dom} ∩ {p | (δ * (2 * p.1 - 1)) ^ 2 < D.height (Γ p.2)}
  have hdo : IsOpen {p : ℝ × ℝ × ℝ | p.2 ∈ Γ.dom} := Γ.isOpen_dom.preimage continuous_snd
  have hUo : IsOpen U := by
    have hΓ : ContinuousOn (fun p : ℝ × ℝ × ℝ => D.height (Γ p.2)) {p | p.2 ∈ Γ.dom} :=
      D.isBoundaryDefining.contMDiff.continuous.comp_continuousOn
        (Γ.contMDiffOn.continuousOn.comp continuous_snd.continuousOn fun p hp => hp)
    convert (hΓ.sub (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
      (δ * (2 * p.1 - 1)) ^ 2).continuousOn).isOpen_inter_preimage hdo (isOpen_Ioi (a := (0 : ℝ)))
      using 1
    ext p
    simp [U]
  have hcol : column ⊆ U := fun p hp => by
    have hR : p.2 ∈ columnRect := ⟨hp.1.2, hp.2⟩
    refine ⟨Γ.rect_subset hR, lt_of_le_of_lt (b := (√m / 2) ^ 2) ?_
      (lt_of_lt_of_le ?_ (hmin _ (mem_image_of_mem _ hR)))⟩
    · have h1 : |δ * (2 * p.1 - 1)| ≤ δ := by
        rw [abs_mul, abs_of_pos hδ.1]
        exact mul_le_of_le_one_right hδ.1.le
          (abs_le.2 ⟨by linarith [hp.1.1.1], by linarith [hp.1.1.2]⟩)
      exact sq_le_sq.2 ((h1.trans hδ.2).trans (le_abs_self _))
    · rw [div_pow, Real.sq_sqrt hm.le]
      linarith
  refine ⟨U, fun p hp => hp.1, hUo, hcol, fun p hp => ?_, fun p hp q hq h => ?_,
    fun p hp => preservesAt_columnMap Γ hδ.1 hp.1, fun p hp => ⟨Γ.mapsTo_interior hp.1, hp.2⟩⟩
  · exact (((Γ.contMDiffOn.contMDiffAt (Γ.isOpen_dom.mem_nhds hp.1)).comp p
      contDiff_snd.contMDiff.contMDiffAt).prodMk
        ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
          δ * (2 * p.1 - 1)).contMDiff.contMDiffAt)).contMDiffWithinAt
  · exact Prod.ext (by linarith [mul_left_cancel₀ hδ.1.ne' (congrArg Prod.snd h)])
      (Γ.injOn hp.1 hq.1 (congrArg Prod.fst h))

end DefectTQFT.FRS

end
