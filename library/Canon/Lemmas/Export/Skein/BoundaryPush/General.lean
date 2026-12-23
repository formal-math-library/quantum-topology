/-
Simple multicurves are homotopic to multicurves in general position.
-/
import Canon.Lemmas.Export.Skein.BoundaryPush.Simple
import Canon.Lemmas.Export.Skein.DiagramCurves

/-!
# General position of simple multicurves

On a compact surface with finitely many marked points on the boundary a push off the boundary
carries a simple multicurve to one in general position.

## Main results

* `Export.exists_isDiagramCurves_homotopic`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Export

open _root_.Skein _root_.Skein.HomotopicMulticurves BoundaryPush

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S}
  {n : ℕ} {c : Fin n → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ}

/-- **Every simple multicurve is homotopic to one in general position.** -/
theorem exists_isDiagramCurves_homotopic (hfin : (U : Set S)ᶜ.Finite)
    (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) (h : IsSimpleMulticurve (Finset.univ.val.map c)) :
    ∃ c' : Fin n → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ, IsDiagramCurves c' ∧
      ∀ i, (c i).Homotopic (c' i) := by
  obtain ⟨P, hP⟩ := exists_isPush hfin
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  choose f hl hf using hP.exists_curve h1
  have hs := hP.isSimpleMulticurve h1 h hl hf
  rw [Multiset.map_map] at hs
  refine ⟨fun i => f (c i), ⟨hs, fun i hi t ht => ?_, fun i t ht => ?_⟩,
    fun i => hP.homotopic (hl _) (hf _)⟩
  · have hi' : (c i).loop = false := (hl _).symm.trans hi
    have hM : (c i).toFun t ∈ (U : Set S)ᶜ := by
      rcases ht with rfl | rfl
      exacts [((c i).2.2.2.2.2.1 hi').1, ((c i).2.2.2.2.2.1 hi').2]
    obtain ⟨N, -, -, hN, hout⟩ := hP.outward 1 h1 _ hM
    rw [hout _ _ hi' hi (hf _) t ht rfl]
    refine (hN one_pos (hb hM) _ (outward_ne_zero ?_)
      (zero_le_outward_apply_zero hi' ht (hb hM))).ne'
    rw [hi']
    rcases ht with rfl | rfl
    exacts [left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one]
  · have hM : (c i).toFun t ∉ (U : Set S)ᶜ := (c i).2.2.2.2.2.2 t (ht.imp_left (hl _).symm.trans)
    rw [hf]
    by_cases hx : (𝓡∂ 2).IsInteriorPoint ((c i).toFun t)
    · rcases hP.eq_or_isInteriorPoint 1 h1 ((c i).toFun t) with e | e
      · rwa [e]
      · exact e
    · refine hP.isInteriorPoint 1 (right_mem_Ioc.2 one_pos) _ ?_ hM
      rwa [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hx

end Export

end
