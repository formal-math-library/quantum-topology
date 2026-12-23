import Canon.AlgebraicTopology.Quasicategory.Shape
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.EMetricSpace.Paracompact

namespace ShapeWideningProbe.ShapeProObject

open CategoryTheory MonoidalCategory Set Topology Simplicial Opposite

/-- `Sh(X)(Δ⁰)` has a vertex at `X = ℕ` with the lower-set topology: the constant map
`X × |Δ⁰| → |Δ⁰|`. -/
theorem shapeProObject_lowerSet_nat_vertex :
    Nonempty (((TopCat.shapeProObject (TopCat.of (WithLowerSet ℕ))).obj Δ[0]).obj (op ⦋0⦌)) := by
  refine ⟨?_⟩
  change (TopCat.of (WithLowerSet ℕ) ⊗ SimplexCategory.toTop.obj ⦋0⦌ ⟶ SSet.toTop.obj Δ[0])
  exact TopCat.ofHom (ContinuousMap.const _ default)

/-- `Sh(|Sing X|)(Δ⁰)` has a vertex at `X = ℕ` with the lower-set topology. The statement does not
name `TopCat.shapeComparison`; the proof applies it at `Δ⁰` to a vertex of `Sh(X)(Δ⁰)`. -/
theorem shapeComparison_lowerSet_nat_vertex :
    Nonempty ((((TopCat.shapeProObject
      (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of (WithLowerSet ℕ))))).obj Δ[0]).obj
        (op ⦋0⦌))) := by
  obtain ⟨v⟩ := shapeProObject_lowerSet_nat_vertex
  exact ⟨(((TopCat.shapeComparison (TopCat.of (WithLowerSet ℕ))).app Δ[0]).app (op ⦋0⦌)) v⟩

/-- `ℕ` with the lower-set topology is not paracompact. -/
theorem not_paracompactSpace_lowerSet_nat : ¬ ParacompactSpace (WithLowerSet ℕ) := by
  intro h
  have hopen : ∀ n : ℕ,
      IsOpen (WithLowerSet.ofLowerSet ⁻¹' Iio n : Set (WithLowerSet ℕ)) := by
    intro n
    rw [Topology.IsLowerSet.isOpen_iff_isLowerSet]
    intro a b hba ha
    exact lt_of_le_of_lt (α := ℕ) hba ha
  have hcover :
      ⋃ n : ℕ, (WithLowerSet.ofLowerSet ⁻¹' Iio n : Set (WithLowerSet ℕ)) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨WithLowerSet.ofLowerSet x + 1, ?_⟩
    exact Nat.lt_succ_self _
  obtain ⟨β, t, hto, htc, hlf, hsub⟩ := h.locallyFinite_refinement ℕ _ hopen hcover
  have hfin := hlf.finite_nonempty_inter_compact
    (isCompact_singleton (x := WithLowerSet.toLowerSet (0 : ℕ)))
  choose a ha using hsub
  obtain ⟨N, hN⟩ := (hfin.image a).bddAbove
  have hNmem : WithLowerSet.toLowerSet N ∈ ⋃ b, t b := by
    rw [htc]
    exact mem_univ _
  obtain ⟨b, hb⟩ := mem_iUnion.1 hNmem
  have h0 : WithLowerSet.toLowerSet (0 : ℕ) ∈ t b :=
    (Topology.IsLowerSet.isOpen_iff_isLowerSet.1 (hto b))
      (WithLowerSet.toLowerSet_le_iff.2 (Nat.zero_le N)) hb
  have hbmem : b ∈ {i | (t i ∩ {WithLowerSet.toLowerSet (0 : ℕ)}).Nonempty} := ⟨_, h0, rfl⟩
  have hle : a b ≤ N := hN ⟨b, hbmem, rfl⟩
  have hlt : N < a b := ha b hb
  omega

/-- The printed case: `ℝ` is paracompact, and `Sh(ℝ)(Δ⁰)` has a vertex. -/
theorem paracompactSpace_real_and_vertex :
    ParacompactSpace ℝ ∧
      Nonempty (((TopCat.shapeProObject (TopCat.of ℝ)).obj Δ[0]).obj (op ⦋0⦌)) := by
  refine ⟨inferInstance, ⟨?_⟩⟩
  change (TopCat.of ℝ ⊗ SimplexCategory.toTop.obj ⦋0⦌ ⟶ SSet.toTop.obj Δ[0])
  exact TopCat.ofHom (ContinuousMap.const _ default)

end ShapeWideningProbe.ShapeProObject
