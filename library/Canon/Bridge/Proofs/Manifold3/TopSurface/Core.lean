/-
The core of a cut frame as a manifold.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.CutSplitting
import Canon.Bridge.Proofs.Manifold3.TopSurface.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Torus
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.Double

/-!
# The core of a cut frame

Off the closed slab the core of a cut frame is open in the manifold, and along each of the two
copies of the surface it is the surface times a half-open interval, so it is a manifold with
boundary whose interior is open in the manifold: it is orientable with the manifold, and connected
when the surface does not separate.

## Main results

* `Manifold3.isTopologicalManifold_cutCore`, `Manifold3.isOrientableManifold_cutCore`
* `Manifold3.IsSplitting.preconnectedSpace_of_compl`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {S : Set M}

/-- A point of the core is inside it or lies on a copy of the surface, where it is a boundary
point with a chart of a product. -/
private theorem exists_chart_core (hS : Canon.IsSmoothTwoSidedSurface S) (D : Canon.CutFrame S)
    (z : D.cutCore) :
    (z : M) ∈ interior D.cutCore ∨
      z ∈ TopManifold.boundary 3 D.cutCore ∧
        ∃ Φ : OpenPartialHomeomorph D.cutCore (EuclideanHalfSpace 3), z ∈ Φ.source := by
  by_cases hz : (z : M) ∈ D.slab '' {p | |(p.2 : ℝ)| ≤ 1}
  swap
  · have hsub : (D.slab '' {p | |(p.2 : ℝ)| ≤ 1})ᶜ ⊆ D.cutCore :=
      compl_subset_compl.2 (image_mono (ofPred_subset_ofPred.2 fun _ => le_of_lt))
    exact .inl (interior_maximal hsub
      (D.isClosed_slab_image_le hS.1 (b := 1) (by norm_num)).isOpen_compl hz)
  obtain ⟨⟨s, t⟩, ht' : |(t : ℝ)| ≤ 1, hst⟩ := hz
  have ht : |(t : ℝ)| = 1 := le_antisymm ht' (not_lt.1 fun h => z.2 ⟨(s, t), h, hst⟩)
  refine .inr ?_
  have := (𝓡∂ 3).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.1.isCompact
  set σ : ℝ := (t : ℝ) with hσ
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self σ, ht, one_mul]
  let lev : unitInterval → Ioo (-3 : ℝ) 3 := fun u => ⟨σ * (1 + u), abs_lt.1 (by
    rw [abs_mul, ht, one_mul, abs_of_nonneg (by linarith [u.2.1])]
    linarith [u.2.2])⟩
  have habs : ∀ u : unitInterval, |(lev u : ℝ)| = 1 + u := fun u => by
    show |σ * (1 + (u : ℝ))| = _
    rw [abs_mul, ht, one_mul, abs_of_nonneg (by linarith [u.2.1])]
  have hlev : Continuous lev := by fun_prop
  have hlevi : Injective lev := fun u v h => Subtype.ext (by
    have h' : σ * (1 + (u : ℝ)) = σ * (1 + v) := congrArg Subtype.val h
    have := mul_left_cancel₀ (fun h0 : σ = 0 => by simp [h0] at ht) h'
    linarith)
  let O : Set (S × unitInterval) := {q | (q.2 : ℝ) < 1}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  let g : S × unitInterval → D.cutCore := fun q => ⟨D.slab (q.1, lev q.2), fun h => by
    have h' : |(lev q.2 : ℝ)| < 1 := (D.isOpenEmbedding.injective.mem_set_image).1 h
    rw [habs] at h'
    linarith [q.2.2.1]⟩
  have hg : IsEmbedding g := .of_comp (by
      have := D.isOpenEmbedding.continuous
      fun_prop) continuous_subtype_val
    (D.isOpenEmbedding.isEmbedding.comp
      (IsEmbedding.id.prodMap (hlev.isClosedEmbedding hlevi).isEmbedding))
  have hgO : IsOpenEmbedding (fun q : O => g q) := by
    refine ⟨hg.comp IsEmbedding.subtypeVal, ?_⟩
    have hrange : range (fun q : O => g q) =
        Subtype.val ⁻¹' (D.slab '' {q | σ * (q.2 : ℝ) ∈ Ioo (0 : ℝ) 2}) := by
      ext x
      constructor
      · rintro ⟨⟨q, hq : (q.2 : ℝ) < 1⟩, rfl⟩
        refine ⟨(q.1, lev q.2), ?_, rfl⟩
        show σ * (σ * (1 + (q.2 : ℝ))) ∈ Ioo (0 : ℝ) 2
        rw [← mul_assoc, hσ2, one_mul]
        constructor <;> linarith [q.2.2.1]
      · rintro ⟨⟨s', t'⟩, ht' : σ * (t' : ℝ) ∈ Ioo (0 : ℝ) 2, hx⟩
        have h1 : 1 ≤ σ * (t' : ℝ) := by
          rw [← abs_of_pos ht'.1, abs_mul, ht, one_mul]
          exact not_lt.1 fun h => x.2 ⟨(s', t'), h, hx⟩
        refine ⟨⟨(s', ⟨σ * t' - 1, by linarith, by linarith [ht'.2]⟩),
          show σ * (t' : ℝ) - 1 < 1 by linarith [ht'.2]⟩, Subtype.ext ?_⟩
        refine Eq.trans ?_ hx
        exact congrArg D.slab (Prod.ext rfl (Subtype.ext
          (show σ * (1 + (σ * (t' : ℝ) - 1)) = t' by
            rw [add_sub_cancel, ← mul_assoc, hσ2, one_mul])))
    rw [hrange]
    exact (D.isOpenEmbedding.isOpenMap _ (isOpen_Ioo.preimage (by fun_prop))).preimage
      continuous_subtype_val
  let a : O := ⟨(s, 0), show ((0 : unitInterval) : ℝ) < 1 by norm_num⟩
  have hga : g a = z := Subtype.ext ((show D.slab (s, lev 0) = D.slab (s, t) from
    congrArg D.slab (Prod.ext rfl (Subtype.ext
      (show σ * (1 + ((0 : unitInterval) : ℝ)) = σ by simp)))).trans hst)
  obtain ⟨ψ, hψ⟩ := (TopManifold.IsTopologicalManifold.ofOther
    hS.isTopologicalManifoldWithBoundary).exists_halfSpace_chart s
  obtain ⟨φ, hφ⟩ := TopManifold.exists_halfSpaceChart_unitInterval 0
  refine ⟨?_, ?_⟩
  · rw [← hga]
    refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding hgO a).2 ?_
    refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding hO.isOpenEmbedding_subtypeVal a).1 ?_
    refine (TopManifold.mem_boundary_prod_iff_of_halfSpace_charts (k := 2) ⟨ψ, hψ⟩ ⟨φ, hφ⟩).2 ?_
    exact .inr (by rw [TopManifold.boundary_unitInterval]; exact Or.inl rfl)
  · obtain ⟨Θ, hΘ, -⟩ := TopManifold.exists_chart_prod_of_halfSpace_charts ψ hψ φ hφ
    have : Nonempty O := ⟨a⟩
    refine ⟨((hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Θ).lift_openEmbedding
      hgO, a, ⟨mem_univ _, hΘ⟩, hga⟩

/-- **The core of a cut frame is a manifold with boundary.** -/
theorem isTopologicalManifold_cutCore (hS : Canon.IsSmoothTwoSidedSurface S)
    (D : Canon.CutFrame S) : TopManifold.IsTopologicalManifold 3 D.cutCore := by
  have := (𝓡∂ 3).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun z => ?_
  rcases exists_chart_core hS D z with hz | ⟨-, h⟩
  · obtain ⟨φ, hφ⟩ := (TopManifold.IsTopologicalManifold.ofOther
      (Canon.isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3) (M := M))
      ).exists_halfSpace_chart z.1
    have hj : IsOpenEmbedding (inclusion (interior_subset : interior D.cutCore ⊆ D.cutCore)) :=
      ⟨IsEmbedding.inclusion _, by
        rw [range_inclusion]
        exact isOpen_interior.preimage continuous_subtype_val⟩
    have : Nonempty (interior D.cutCore : Set M) := ⟨⟨z, hz⟩⟩
    exact ⟨((isOpen_interior.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
      φ).lift_openEmbedding hj, ⟨z, hz⟩, ⟨mem_univ _, hφ⟩, rfl⟩
  · exact h

/-- **The core is orientable with the manifold.** -/
theorem isOrientableManifold_cutCore (hor : Canon.IsOrientableManifold 3 M)
    (hS : Canon.IsSmoothTwoSidedSurface S) (D : Canon.CutFrame S) :
    Canon.IsOrientableManifold 3 D.cutCore := by
  have hM := isTopologicalManifold_cutCore hS D
  rcases isEmpty_or_nonempty D.cutCore with he | hne
  · exact ⟨hM.toOther, ∅, fun x => (he.false x).elim, by simp⟩
  let U : Set D.cutCore := Subtype.val ⁻¹' interior D.cutCore
  rcases isEmpty_or_nonempty U with hU | hU
  · refine ⟨hM.toOther, ∅, fun x hx => ?_, by simp⟩
    rcases exists_chart_core hS D x with h | ⟨h, -⟩
    · exact (hU.false ⟨x, h⟩).elim
    · exact absurd hx (hM.boundary_eq_other.le h)
  have he : IsOpenEmbedding fun u : U => (u.1 : M) := by
    refine ⟨IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal (p := (· ∈ U))), ?_⟩
    rw [show range (fun u : U => (u.1 : M)) = interior D.cutCore from Subset.antisymm
      (range_subset_iff.2 fun u => u.2) fun x hx => ⟨⟨⟨x, interior_subset hx⟩, hx⟩, rfl⟩]
    exact isOpen_interior
  have : Nonempty U := hU
  have : Nonempty M := ⟨(hU.some.1 : M)⟩
  let ι : OpenPartialHomeomorph D.cutCore M := (he.toOpenPartialHomeomorph _).lift_openEmbedding
    (isOpen_interior.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
  refine Canon.isOrientableManifold_of_partialHomeomorph hM.toOther hor ι fun x hx => ?_
  rcases exists_chart_core hS D x with h | ⟨h, -⟩
  · exact ⟨⟨x, h⟩, mem_univ _, rfl⟩
  · exact absurd hx (hM.boundary_eq_other.le h)

variable {X X' : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace X'] [T2Space X']
  [CompactSpace X'] {q : X' → X} {A B : Set X'} {C : Canon.TwoSidedCut X}

omit [T2Space X'] in
/-- A cut along a surface that does not separate is connected. -/
theorem IsSplitting.preconnectedSpace_of_compl (hq : IsSplitting q C.surface A B)
    (hX' : TopManifold.IsTopologicalManifold 3 X') (hc : IsPreconnected C.surfaceᶜ) :
    PreconnectedSpace X' := by
  have : PreconnectedSpace ↥C.surfaceᶜ := isPreconnected_iff_preconnectedSpace.1 hc
  obtain ⟨r, hr⟩ := hq.exists_inverse_off
  have hdense : Dense (range r) := by
    refine (TopManifold.dense_compl_boundary_of_forall_exists_chart
      hX'.exists_halfSpace_chart).mono fun x hx => ?_
    have hxS : q x ∈ C.surfaceᶜ := fun h => hx (by
      rw [hq.boundary_eq]
      rcases hq.preimage_eq.le (show x ∈ q ⁻¹' C.surface from h) with h | h
      exacts [.inl (.inr h), .inr h])
    refine ⟨⟨q x, hxS⟩, hq.injOn_compl ?_ hxS (hr _)⟩
    show q (r ⟨q x, hxS⟩) ∈ C.surfaceᶜ
    rw [hr]
    exact hxS
  exact ⟨hdense.closure_eq ▸ (isPreconnected_range r.continuous).closure⟩

end Manifold3

end
