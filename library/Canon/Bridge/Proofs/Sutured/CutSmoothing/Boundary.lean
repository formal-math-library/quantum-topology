/-
A continuous injection of a compact three-manifold with boundary is smoothed in the interior,
keeping it on the boundary.
-/
import Canon.Bridge.Proofs.Sutured.CutSmoothing.Controlled
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoSmoothing
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Smoothing in the interior a continuous injection of manifolds with boundary

A continuous injection of a compact smooth three-manifold into another, with any model, becomes a
local diffeomorphism at every interior point after a motion of the source that fixes the boundary
and any given closed set where it needs no correction.  Nothing is assumed near the boundary: the
correcting motion of the open interior dies away at the end, so it extends by the identity.

## Main results

* `Homeomorph.exists_extend_of_tendsToIdAtEnd`: a motion of an open subset which dies away at its
  end extends by the identity.
* `Manifold3.SmoothUniqueness.exists_isLocalDiffeomorphAt_interior`: the smoothing.
-/

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

noncomputable section

open Manifold3.SmoothUniqueness in
/-- A homeomorphism of an open subset of a compact space which, seen by an embedding in a metric
space, dies away at the end, extends by the identity to the whole space. -/
theorem Homeomorph.exists_extend_of_tendsToIdAtEnd {U M X : Type*} [TopologicalSpace U]
    [TopologicalSpace M] [CompactSpace M] [T2Space M] [PseudoMetricSpace X] {κ : U → M}
    (hκ : IsOpenEmbedding κ) {e : M → X} (he : IsInducing e) (T : U ≃ₜ U)
    (hT : TendsToIdAtEnd (e ∘ κ) T) :
    ∃ T' : M ≃ₜ M, (∀ x, T' (κ x) = κ (T x)) ∧ ∀ y ∉ range κ, T' y = y := by
  have hdef : ∀ T : U ≃ₜ U, (∀ x, extend κ (κ ∘ T) id (κ x) = κ (T x)) ∧
      ∀ y ∉ range κ, extend κ (κ ∘ T) id y = y := fun T =>
    ⟨fun x => hκ.injective.extend_apply _ _ _,
      fun y hy => extend_apply' _ _ _ fun ⟨a, ha⟩ => hy ⟨a, ha⟩⟩
  obtain ⟨hin, hout⟩ := hdef T
  obtain ⟨hin', hout'⟩ := hdef T.symm
  let t : M ≃ M :=
    { toFun := extend κ (κ ∘ T) id
      invFun := extend κ (κ ∘ T.symm) id
      left_inv := fun y => by
        by_cases hy : y ∈ range κ
        · obtain ⟨x, rfl⟩ := hy
          rw [hin, hin', T.symm_apply_apply]
        · rw [hout y hy, hout' y hy]
      right_inv := fun y => by
        by_cases hy : y ∈ range κ
        · obtain ⟨x, rfl⟩ := hy
          rw [hin', hin, T.apply_symm_apply]
        · rw [hout' y hy, hout y hy] }
  have hc : Continuous t := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ range κ
    · obtain ⟨x, rfl⟩ := hy
      refine hκ.continuousAt_iff.1 ?_
      rw [show (t : M → M) ∘ κ = κ ∘ T from funext hin]
      exact (hκ.continuous.comp T.continuous).continuousAt
    · rw [he.continuousAt_iff, Metric.continuousAt_iff']
      intro ε hε
      obtain ⟨K, hK, hKT⟩ := hT (ε / 2) (half_pos hε)
      have hyK : y ∉ κ '' K := fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩
      filter_upwards [(hK.image hκ.continuous).isClosed.isOpen_compl.mem_nhds hyK,
        he.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))] with z hz hze
      have h₁ : dist (e (t z)) (e z) < ε / 2 := by
        by_cases hzr : z ∈ range κ
        · obtain ⟨x, rfl⟩ := hzr
          simpa [t, hin] using hKT x fun h => hz ⟨x, h, rfl⟩
        · simpa [t, hout z hzr] using half_pos hε
      calc dist ((e ∘ t) z) ((e ∘ t) y) = dist (e (t z)) (e y) := by simp [t, hout y hy]
        _ ≤ dist (e (t z)) (e z) + dist (e z) (e y) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add h₁ hze
        _ = ε := add_halves ε
  exact ⟨hc.homeoOfEquivCompactToT2, hin, hout⟩

namespace Manifold3.SmoothUniqueness

open BordismPresentation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

omit [IsManifold I ∞ N] in
/-- A continuous injection of manifolds of one dimension restricts to an open embedding of the
interior of the source, with values in the interior of the target. -/
theorem isOpenEmbedding_comp_interiorOpens {F : M → N} (hF : Continuous F)
    (hFi : Injective F) :
    IsOpenEmbedding (fun x : interiorOpens I M => F x.1) ∧
      ∀ x, I.IsInteriorPoint x → I.IsInteriorPoint (F x) := by
  have hc : Continuous fun x : interiorOpens I M => F x.1 := hF.comp continuous_subtype_val
  have hi : Injective fun x : interiorOpens I M => F x.1 := hFi.comp Subtype.val_injective
  have ho : IsOpenEmbedding fun x : interiorOpens I M => F x.1 :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi
      (Brouwer.isOpenMap_of_continuous_of_injective rfl I.continuous I.injective
        (fun p => (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I p).1
          (isInteriorPoint_interiorOpens p))
        (fun q => ⟨chartAt H q, mem_chart_source H q⟩) hc hi)
  exact ⟨ho, fun x hx => (Brouwer.isInteriorPoint_iff_of_isOpenEmbedding I I ho ⟨x, hx⟩).2
    (isInteriorPoint_interiorOpens _)⟩

/-- **Smoothing in the interior.**  A continuous injection of a compact three-manifold becomes,
after a motion of the source which fixes the boundary and a closed set at whose interior points
nothing needs correction, a local diffeomorphism at every interior point. -/
theorem exists_isLocalDiffeomorphAt_interior [CompactSpace M] [T2Space M]
    (hdim : Module.finrank ℝ E = 3) {F : M → N} (hF : Continuous F) (hFi : Injective F)
    {P : Set M} (hP : IsClosed P)
    (hreg : ∀ x ∈ P, I.IsInteriorPoint x → IsLocalDiffeomorphAt I I ∞ F x) :
    ∃ T : M ≃ₜ M, EqOn T id (I.boundary M ∪ P) ∧
      ∀ x, I.IsInteriorPoint x → IsLocalDiffeomorphAt I I ∞ (F ∘ T) x := by
  obtain ⟨L⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [hdim, finrank_euclideanSpace_fin])⟩
  let := interiorCharts (M := M) (I := I) L
  let := interiorCharts (M := N) (I := I) L
  have : IsManifold (𝓡 3) ∞ (InteriorSpace I M) := Canon.isManifold_rechartedSpace (I := I) _ _ L
  have : IsManifold (𝓡 3) ∞ (InteriorSpace I N) := Canon.isManifold_rechartedSpace (I := I) _ _ L
  have hι := isOpenEmbedding_interiorIncl (M := M) (I := I)
  have : T2Space (InteriorSpace I M) := hι.isEmbedding.t2Space
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : SecondCountableTopology (InteriorSpace I M) := hι.isEmbedding.secondCountableTopology
  have hκ := isLocalDiffeomorph_interiorIncl (M := M) (I := I) L
  have hκ' := isLocalDiffeomorph_interiorIncl (M := N) (I := I) L
  obtain ⟨hFo, hFint⟩ := isOpenEmbedding_comp_interiorOpens (I := I) hF hFi
  let g : InteriorSpace I M → InteriorSpace I N := fun x => ⟨⟨F x.down.1, hFint _ x.down.2⟩⟩
  have hg : IsOpenEmbedding g :=
    (IsOpenEmbedding.of_comp_iff g (isOpenEmbedding_interiorIncl (M := N))).1
      (hFo.comp Homeomorph.ulift.isOpenEmbedding)
  let W : Opens (InteriorSpace I N) := ⟨range g, hg.isOpen_range⟩
  let G₀ : InteriorSpace I M ≃ₜ W := hg.isEmbedding.toHomeomorph
  have hincl : IsLocalDiffeomorph (𝓡 3) I ∞ (interiorIncl I N ∘ Subtype.val (p := (· ∈ W))) :=
    fun w => IsLocalDiffeomorphAt.comp I N
      (FactorizationHomology.isLocalDiffeomorph_opens_val W w) (hκ' w.1)
  obtain ⟨n, e, -, he, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he' : IsInducing (EuclideanSpace.equiv (Fin n) ℝ ∘ e) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isInducing.comp he.isInducing
  obtain ⟨T, hTP, hT, hTe⟩ := exists_regular_tendsToIdAtEnd G₀ (hP.preimage hι.continuous)
    (fun x hx => IsLocalDiffeomorphAt.of_comp_left G₀.continuous.continuousAt (hincl (G₀ x))
      (IsLocalDiffeomorphAt.comp I N (hκ x) (hreg _ hx x.down.2)))
    ((EuclideanSpace.equiv (Fin n) ℝ ∘ e) ∘ interiorIncl I M) (he'.continuous.comp hι.continuous)
  obtain ⟨T', hT', hT'out⟩ := Homeomorph.exists_extend_of_tendsToIdAtEnd hι he' T hTe
  refine ⟨T', fun y hy => ?_, fun y hy => ?_⟩
  · by_cases hi : I.IsInteriorPoint y
    · have hyP : y ∈ P :=
        hy.resolve_left fun h => (I.isBoundaryPoint_iff_not_isInteriorPoint y).1 h hi
      have h := hT' ⟨⟨y, hi⟩⟩
      rwa [hTP (show (⟨⟨y, hi⟩⟩ : InteriorSpace I M) ∈ interiorIncl I M ⁻¹' P from hyP)] at h
    · exact hT'out y fun ⟨x, hx⟩ => hi (hx ▸ x.down.2)
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hκ ⟨⟨y, hy⟩⟩)
      (IsLocalDiffeomorphAt.comp I N (hT _) (hincl _))
      (Eventually.of_forall fun z => congrArg F (hT' z))

end Manifold3.SmoothUniqueness
