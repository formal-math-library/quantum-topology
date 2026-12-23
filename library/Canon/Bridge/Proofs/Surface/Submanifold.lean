/-
Proper surfaces with a bicollar as properly embedded two-sided surfaces.
-/
import Canon.TopManifold.Submanifold
import Canon.Manifold3.TwoSided
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Other.Proofs.Lemmas.Manifold.FlatSurface
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain

/-!
# Proper surfaces and their bicollars

A proper two-dimensional submanifold of a 3-manifold has charts in which it is the middle level of
`H² × ℝ`, and the open part of a bicollar compatible with the boundary is open in the manifold.
No countability of the manifold is assumed: it is used only on open pieces.

## Main results

* `TopManifold.IsProperSubmanifold.exists_middleLevelChart`;
* `TopManifold.IsProperSubmanifold.exists_surfaceChart`;
* `TopManifold.IsProperSubmanifold.isProperlyEmbeddedSurface_preimage`;
* `Manifold3.IsTwoSided.exists_open_bicollar`.
-/

open Set Topology TopologicalSpace

namespace TopManifold

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- `ℝ³` is the plane of the first two coordinates times the last coordinate. -/
noncomputable def planeProdLine :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 2) × ℝ where
  toFun y := (!₂[y 0, y 1], y 2)
  invFun p := !₂[p.1 0, p.1 1, p.2]
  left_inv y := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A point of `ℝ³` is in the model plane exactly when its last coordinate vanishes. -/
theorem mem_coordPlane_three_two_iff (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ coordPlane 3 2 ↔ y 2 = 0 := by
  refine ⟨fun h => h 2 le_rfl, fun h i hi => ?_⟩
  have : i = 2 := Fin.ext (by have := i.isLt; simp only [Fin.val_two]; omega)
  exact this ▸ h

/-- A proper surface has, at each of its points, a chart to `H² × ℝ` in which it is the middle
level. -/
theorem IsProperSubmanifold.exists_middleLevelChart (hS : IsProperSubmanifold 3 2 S) {p : M}
    (hp : p ∈ S) :
    ∃ c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ),
      p ∈ c.source ∧ ∀ x ∈ c.source, x ∈ S ↔ (c x).2 = 0 := by
  rcases hS.2.2 p hp with ⟨Φ, hpΦ, hΦ⟩ | ⟨-, Φ, hpΦ, -, hΦ⟩
  · refine ⟨(Φ.transHomeomorph planeProdLine).trans
      ((Canon.euclideanToHalfSpace (n := 2)).prod (OpenPartialHomeomorph.refl ℝ)), by simp [hpΦ],
      fun x hx => ?_⟩
    have hx' : x ∈ Φ.source := by simpa using hx.1
    rw [mem_iff_of_image_source_inter_eq Φ hΦ hx', mem_coordPlane_three_two_iff]
    rfl
  · refine ⟨Φ.transHomeomorph (Canon.halfSpaceProdLine (n := 2)).symm, by simp [hpΦ],
      fun x hx => ?_⟩
    have hx' : x ∈ Φ.source := by simpa using hx
    rw [mem_iff_of_image_source_inter_eq Φ hΦ hx']
    exact mem_coordPlane_three_two_iff _

/-- A proper surface has, at each of its points, a chart to the closed half-plane. -/
theorem IsProperSubmanifold.exists_surfaceChart (hS : IsProperSubmanifold 3 2 S) (p : S) :
    ∃ σ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), p ∈ σ.source := by
  rcases hS.2.2 p p.2 with h | h
  · obtain ⟨ψ, hψ⟩ := h.exists_chart_subtype hS.1 p.2
    exact ⟨ψ.trans Canon.euclideanToHalfSpace, by simpa using hψ⟩
  · obtain ⟨ψ, hψ, -⟩ := h.exists_chart_subtype hS.1 p.2
    exact ⟨ψ, hψ⟩

/-- In a second-countable open piece of a Hausdorff space a proper surface is a properly embedded
surface. -/
theorem IsProperSubmanifold.isProperlyEmbeddedSurface_preimage [T2Space M]
    (hS : IsProperSubmanifold 3 2 S) (U : Opens M) [SecondCountableTopology U] :
    Canon.IsProperlyEmbeddedSurface (Subtype.val ⁻¹' S : Set U) := by
  refine Canon.isProperlyEmbeddedSurface_of_charts (hS.2.1.preimage continuous_subtype_val)
    fun p hp => ?_
  obtain ⟨c, hc, hcS⟩ := hS.exists_middleLevelChart hp
  exact ⟨(U.openPartialHomeomorphSubtypeCoe ⟨p⟩).trans c, ⟨mem_univ p, hc⟩,
    fun x hx => hcS x hx.2⟩

end TopManifold

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] {S : Set M}

/-- The open part of a bicollar compatible with the boundary of a proper surface in a 3-manifold
is an open subset of the manifold. -/
theorem IsTwoSided.exists_open_bicollar [ChartedSpace (EuclideanHalfSpace 3) M]
    (h : IsTwoSided S) (hS : TopManifold.IsProperSubmanifold 3 2 S) :
    ∃ c : S × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding c ∧ ∀ x : S, c (x, ⟨0, by simp⟩) = x := by
  obtain ⟨e, he, hmid, -, hbd⟩ := h
  let c : S × Ioo (-1 : ℝ) 1 → M := e ∘ Prod.map id (Set.inclusion Ioo_subset_Icc_self)
  have hc : IsEmbedding c := he.comp (IsEmbedding.id.prodMap (IsEmbedding.inclusion _))
  refine ⟨c, ⟨hc, IsOpenMap.isOpen_range (IsOpenMap.of_nhds_le fun p s hs => ?_)⟩,
    fun x => hmid x _ rfl⟩
  obtain ⟨σ, hσ⟩ := hS.exists_surfaceChart p.1
  have hj : IsOpenEmbedding (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨p.2⟩
  let τ : OpenPartialHomeomorph (S × Ioo (-1 : ℝ) 1) (EuclideanHalfSpace 3) :=
    (σ.prod (hj.toOpenPartialHomeomorph _)).trans
      (Canon.halfSpaceProdLine (n := 2)).toOpenPartialHomeomorph
  let Φ := chartAt (EuclideanHalfSpace 3) (c p)
  let O : Opens (S × Ioo (-1 : ℝ) 1) :=
    ⟨τ.source ∩ c ⁻¹' Φ.source, τ.open_source.inter (Φ.open_source.preimage hc.continuous)⟩
  have hpO : p ∈ O := ⟨by simp [τ, hσ], mem_chart_source _ _⟩
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  let P : Opens M := ⟨Φ.source, Φ.open_source⟩
  have : SecondCountableTopology P := Φ.secondCountableTopology_source
  have : SecondCountableTopology O := by
    have := τ.secondCountableTopology_source
    exact (IsEmbedding.inclusion (inter_subset_left : (O : Set _) ⊆ τ.source)).isInducing
      |>.secondCountableTopology
  have : Nonempty O := ⟨⟨p, hpO⟩⟩
  have : Nonempty P := ⟨⟨c p, mem_chart_source _ _⟩⟩
  let τ' : OpenPartialHomeomorph O (EuclideanHalfSpace 3) :=
    (O.openPartialHomeomorphSubtypeCoe inferInstance).trans τ
  let Φ' : OpenPartialHomeomorph P (EuclideanHalfSpace 3) :=
    (P.openPartialHomeomorphSubtypeCoe inferInstance).trans Φ
  have hO : Canon.IsTopologicalManifoldWithBoundary 3 O :=
    ⟨inferInstance, inferInstance, fun q => ⟨τ', mem_univ q, q.2.1⟩⟩
  have hP : Canon.IsTopologicalManifoldWithBoundary 3 P :=
    ⟨inferInstance, inferInstance, fun q => ⟨Φ', mem_univ q, q.2⟩⟩
  let g : O → P := fun q => ⟨c q, q.2.2⟩
  have hg : IsOpenMap g := by
    refine Canon.isOpenMap_of_injective_boundary hO hP
      ((hc.continuous.comp continuous_subtype_val).subtype_mk _)
      (fun a b hab => Subtype.ext (hc.injective (congrArg Subtype.val hab))) fun q hq => ?_
    rw [Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff τ'
      (show q ∈ τ'.source from ⟨mem_univ q, q.2.1⟩),
      Canon.mem_manifoldBoundary_halfSpace_iff] at hq
    rw [Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff Φ'
      (show g q ∈ Φ'.source from ⟨mem_univ _, q.2.2⟩),
      Canon.mem_manifoldBoundary_halfSpace_iff]
    show (Φ (c q)).1 0 = 0
    rw [← TopManifold.mem_boundary_iff_of_mem_source Φ q.2.2]
    have hq' : (q.1.1 : M) ∈ TopManifold.boundary 3 M := by
      rw [← hS.mem_boundary_subtype_iff,
        TopManifold.mem_boundary_iff_of_mem_source σ (by simpa [τ] using q.2.1.1)]
      exact (Canon.halfSpaceProdLine_apply_zero (σ q.1.1, (q.1.2 : ℝ))).symm.trans hq
    exact (hbd.subset (mem_image_of_mem e
      (show (q.1.1, Set.inclusion Ioo_subset_Icc_self q.1.2) ∈ _ from hq'))).2
  rw [Filter.mem_map] at hs
  obtain ⟨u, hu, huo, hpu⟩ := mem_nhds_iff.1 hs
  refine Filter.mem_of_superset ((P.isOpen.isOpenMap_subtype_val _
    (hg _ (huo.preimage continuous_subtype_val))).mem_nhds
      ⟨g ⟨p, hpO⟩, ⟨⟨p, hpO⟩, hpu, rfl⟩, rfl⟩) ?_
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  exact hu hq

end Manifold3
