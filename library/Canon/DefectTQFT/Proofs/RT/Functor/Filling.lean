/-
Every decorated cobordism is locally equivalent to an admissible one.
-/
import Canon.DefectTQFT.Proofs.RT.Functor.UnitLoop
import Canon.Lemmas.Manifold.InteriorInfinite
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Admissible cobordisms in every local equivalence class

When the unit object is projective, small loops coloured by it in the components without an edge
make any decorated cobordism admissible.

## Main results

* `DefectTQFT.exists_interior_notMem_support`: a graph covers no component.
* `DefectTQFT.exists_isAdmissible_locallyEquivalent`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR

noncomputable section

universe v u

/-- The points outside a ribbon diagram are dense. -/
private theorem RibbonGraphB.Diagram.dense_compl_support {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C} (D : Diagram A B) :
    Dense D.supportᶜ := by
  have key : ∀ {ι : Type} (_ : Countable ι) (s : ι → Set (ℝ × ℝ × ℝ)),
      (∀ i, dimH (s i) ≤ 2) → dimH (⋃ i, s i) ≤ 2 :=
    fun _ s h => (dimH_iUnion s).trans_le (iSup_le h)
  refine dense_compl_of_dimH_lt_finrank (lt_of_le_of_lt (b := 2) ?_ (by norm_num))
  refine (dimH_union _ _).trans_le (max_le ?_ ?_)
  · refine key ?_ _ fun ρ => ?_
    · infer_instance
    · refine (ContDiffOn.dimH_image_le (ContDiffOn.of_le (n := ∞) ?_ (mod_cast le_top)) ?_
        subset_rfl).trans ((dimH_mono (subset_univ _)).trans ?_)
      · exact (D.strand_contDiff ρ).contDiffOn
      · exact convex_Icc _ _
      · rw [Real.dimH_univ_eq_finrank]
        norm_num
  · refine key ?_ _ fun κ => ?_
    · infer_instance
    · refine (ContDiffOn.dimH_image_le (ContDiffOn.of_le (n := ∞) ?_ (mod_cast le_top)) ?_
        subset_rfl).trans ((dimH_mono (subset_univ _)).trans ?_)
      · exact (D.plaque_contDiff κ).contDiffOn
      · exact (convex_Icc _ _).prod (convex_Icc _ _)
      · rw [Real.dimH_univ_eq_finrank]
        norm_num

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C}

/-- An open set with a point contains an inner point outside a given ribbon graph. -/
theorem exists_interior_notMem_support {W : BordismB S.surface T.surface}
    (G : CobordismGraph (S := S) (S' := T) W) {V : Set W.carrier} (hV : IsOpen V)
    (hne : V.Nonempty) :
    ∃ y ∈ V, (𝓡∂ (2 + 1)).IsInteriorPoint y ∧ y ∉ G.support := by
  by_cases hmeet : ∃ h, ∃ q ∈ G.nhd, G.chart h q ∈ V
  · obtain ⟨h, q, hq, hqV⟩ := hmeet
    have hO : IsOpen (G.nhd ∩ G.chart h ⁻¹' V) :=
      (G.contMDiffOn_chart h).continuousOn.isOpen_inter_preimage G.isOpen_nhd hV
    obtain ⟨p, ⟨hpN, hpV⟩, hpD⟩ :=
      G.diagram.dense_compl_support.inter_open_nonempty _ hO ⟨q, hq, hqV⟩
    refine ⟨G.chart h p, hpV, MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
      (G.mdifferentiableAt_chart h hpN) (G.bijective_mfderiv_chart h hpN).surjective
      BoundarylessManifold.isInteriorPoint, ?_⟩
    rintro ((hs | ⟨y, -, e⟩) | ⟨y, -, e⟩)
    · obtain ⟨h', p', ⟨hp', hp'c⟩, e⟩ := mem_iUnion.1 hs
      exact hpD (G.injOn_chart h (G.support_subset_nhd ⟨hp', hp'c⟩) hpN e ▸ hp')
    · exact G.chart_ne_inEnd h hpN y e.symm
    · exact G.chart_ne_outEnd h hpN y e.symm
  · obtain ⟨y, hyV, hy⟩ :=
      ((𝓡∂ (2 + 1)).dense_interior (M := W.carrier)).inter_open_nonempty V hV hne
    have hb : y ∉ (𝓡∂ (2 + 1)).boundary W.carrier :=
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hy
    refine ⟨y, hyV, hy, ?_⟩
    rintro ((hs | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩)
    · obtain ⟨h, p, hp, rfl⟩ := mem_iUnion.1 hs
      exact hmeet ⟨h, p, G.support_subset_nhd hp, hyV⟩
    · refine hb ?_
      rw [W.boundary_eq]
      exact Or.inl ⟨(Manifold.halfLineMk 0, x), (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
    · refine hb ?_
      rw [W.boundary_eq]
      exact Or.inr ⟨(Manifold.halfLineMk 0, x), (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Every decorated cobordism is locally equivalent to an admissible one**, when the unit object
is projective. -/
theorem exists_isAdmissible_locallyEquivalent (hθ : TensorCat.IsRibbon θ)
    (hP : Projective (𝟙_ C)) (M : DecoratedCobordism S T) :
    ∃ M' : DecoratedCobordism S T, M'.IsAdmissible ∧ LocallyEquivalent θ M M' := by
  classical
  let B := M.toBordismB
  have : LocallyConnectedSpace B.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) B.carrier
  have : Finite (ConnectedComponents B.carrier) := finite_of_compact_of_discrete
  suffices h : ∀ s : Set (ConnectedComponents B.carrier), ∀ G : CobordismGraph (S := S) (S' := T) B,
      (∀ x : B.carrier, (x : ConnectedComponents B.carrier) ∉ s →
        (∃ z ∈ G.figure.1, z.1 ∈ connectedComponent x ∧ Projective z.2.2.2) ∨
          ¬ Disjoint (connectedComponent x) (range B.inEnd)) →
      ∃ G' : CobordismGraph (S := S) (S' := T) B,
        (⟨B, G', M.weight⟩ : DecoratedCobordism S T).IsAdmissible ∧
          LocallyEquivalent θ ⟨B, G, M.weight⟩ ⟨B, G', M.weight⟩ by
    obtain ⟨G', hA, he⟩ := h univ M.graph fun x hx => absurd (mem_univ _) hx
    exact ⟨_, hA, he⟩
  intro s
  induction s, Set.toFinite s using Set.Finite.induction_on with
  | empty =>
    intro G hG
    refine ⟨G, (DecoratedCobordism.isAdmissible_iff _).2 fun x hx => ?_, .refl _⟩
    exact (hG x (notMem_empty _)).resolve_right (not_not_intro hx)
  | @insert c s _ _ ih =>
    intro G hG
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, hyx, hy, hyG⟩ := exists_interior_notMem_support G isOpen_connectedComponent
      ⟨x, mem_connectedComponent⟩
    obtain ⟨G₁, he, hsub, z, hz, hzy, hcol⟩ := exists_unitLoop hθ ⟨B, G, M.weight⟩ hy hyG
    obtain ⟨G', hA, he'⟩ := ih G₁ fun x' hx' => by
      by_cases hc : (x' : ConnectedComponents B.carrier) = x
      · refine Or.inl ⟨z, hz, ?_, hcol ▸ hP⟩
        rw [ConnectedComponents.coe_eq_coe] at hc
        rw [hc, connectedComponent_eq hyx]
        exact hzy
      · exact (hG x' fun h => h.elim hc hx').imp_left fun ⟨w, hw, h⟩ => ⟨w, hsub hw, h⟩
    exact ⟨G', hA, he.trans he'⟩

end DefectTQFT

end
