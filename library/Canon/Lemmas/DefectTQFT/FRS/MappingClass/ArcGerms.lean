/-
Smooth arcs with the arc germs of the insertions of a world sheet.
-/
import Canon.DefectTQFT.FRS.WorldSheet
import Canon.Lemmas.DiscEmbedding.BoundaryPush
import Canon.Lemmas.Manifold.SmoothCurve

/-!
# The arc germs of a world sheet

Every insertion of a world sheet lies on a smooth arc with the direction of the insertion; the arc
of a boundary insertion lies in the boundary.

## Main results

* `DefectTQFT.FRS.WorldSheet.exists_arcs`.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter DiscEmbedding
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.WorldSheet

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- **Arcs through the insertions** with their directions. -/
theorem exists_arcs (X : WorldSheet k A) : ∃ α : X.Bulk ⊕ X.Bdry → ℝ → X.carrier,
    (∀ b, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α b)) ∧
    (∀ b, α b 0 = Sum.elim X.bulkPt X.bdryPt b) ∧
    (∀ b, (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (α b) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      Sum.elim (fun b => tangentCoord (X.bulkVec b)) (fun b => tangentCoord (X.bdryVec b)) b) ∧
    ∀ b s, α (.inr b) s ∈ (𝓡∂ 2).boundary X.carrier := by
  have hline : ∀ (p : X.carrier) (v : EuclideanSpace ℝ (Fin 2)),
      Tendsto (fun t : ℝ => extChartAt (𝓡∂ 2) p p + t • v) (𝓝 0) (𝓝 (extChartAt (𝓡∂ 2) p p)) :=
    fun p v => (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 _ (by simp)
  have hbulk : ∀ b, ∃ a : ℝ → X.carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ a ∧ a 0 = X.bulkPt b ∧
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) a 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
        tangentCoord (X.bulkVec b) := fun b => by
    have h1 : (extChartAt (𝓡∂ 2) (X.bulkPt b)).target ∈
        𝓝 (extChartAt (𝓡∂ 2) (X.bulkPt b) (X.bulkPt b)) := by
      have h2 := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) (X.bulkPt b)
      rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 (X.bulkPt_interior b))] at h2
    obtain ⟨a, ha, ha0, hd, -⟩ := Manifold.exists_contMDiff_curve_of_segment (I := 𝓡∂ 2)
      ((hline (X.bulkPt b) (tangentCoord (X.bulkVec b))).eventually_mem h1)
    exact ⟨a, ha, ha0, by rw [hd.mfderiv]; exact one_smul ℝ _⟩
  have hbdry : ∀ b, ∃ a : ℝ → X.carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ a ∧ a 0 = X.bdryPt b ∧
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) a 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
        tangentCoord (X.bdryVec b) ∧ ∀ s, a s ∈ (𝓡∂ 2).boundary X.carrier := fun b => by
    set e := extChartAt (𝓡∂ 2) (X.bdryPt b) with he
    have h0 : e (X.bdryPt b) 0 = 0 :=
      (mem_boundary_iff_extChartAt_eq_zero (mem_extChartAt_source _)).1 (X.bdryPt_boundary b)
    have hz : ∀ t : ℝ, (e (X.bdryPt b) + t • tangentCoord (X.bdryVec b)) 0 = 0 := fun t => by
      simp [h0, X.bdryVec_tangent b]
    obtain ⟨a, ha, ha0, hd, hs⟩ := Manifold.exists_contMDiff_curve_of_segment (I := 𝓡∂ 2)
      (y := X.bdryPt b) (v := tangentCoord (X.bdryVec b))
      ((tendsto_nhdsWithin_iff.2 ⟨hline _ _, .of_forall fun t => by
        rw [range_modelWithCornersEuclideanHalfSpace]
        exact (hz t).ge⟩).eventually_mem (extChartAt_target_mem_nhdsWithin (X.bdryPt b)))
    refine ⟨a, ha, ha0, by rw [hd.mfderiv]; exact one_smul ℝ _, fun s => ?_⟩
    obtain ⟨h1, t, h2⟩ := hs s
    rw [mem_boundary_iff_extChartAt_eq_zero h1, h2]
    exact hz t
  choose a ha ha0 hav using hbulk
  choose d hd hd0 hdv hdb using hbdry
  exact ⟨Sum.elim a d, Sum.forall.2 ⟨ha, hd⟩, Sum.forall.2 ⟨ha0, hd0⟩, Sum.forall.2 ⟨hav, hdv⟩, hdb⟩

end DefectTQFT.FRS.WorldSheet

end
