/-
The sides of a torus that cuts a manifold are manifolds.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.CutSides
import Canon.Bridge.Proofs.Manifold3.GraphFilling.Domain
import Canon.Lemmas.Manifold3.BoundaryToriOne
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Manifold3.BoundaryTori

/-!
# The sides of a cut torus

A bicollared torus lies in the interior of a 3-manifold, and each of the two closed sides that it
bounds is a 3-manifold, bounded by the torus and the boundary of the whole that lies in it.  For a
compact connected orientable manifold bounded by one torus, the sides are compact connected
orientable manifolds bounded by two tori and by one torus.

## Main results

* `Manifold3.CyclicSurgery.IsTorusCut.notMem_boundary`
* `Manifold3.CyclicSurgery.IsTorusCut.isTopologicalManifold_left`,
  `Manifold3.CyclicSurgery.IsTorusCut.boundary_left`
* `Manifold3.CyclicSurgery.IsTorusCut.exists_boundaryTori_left`,
  `Manifold3.CyclicSurgery.IsTorusCut.exists_boundaryTori_right`
-/

noncomputable section

open Set Topology Function TopologicalSpace
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

/-- The points of a bicollared torus are no boundary points. -/
theorem notMem_boundary_band {M : Type} [TopologicalSpace M] {e : (Circle × Circle) × ℝ → M}
    (he : IsOpenEmbedding e) (p : (Circle × Circle) × ℝ) : e p ∉ TopManifold.boundary 3 M := by
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding he]
  obtain ⟨ψ, hψ⟩ := TopManifold.exists_chart_circle_prod_circle p.1
  exact TopManifold.notMem_boundary_of_mem_source
    ((ψ.prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph (TopManifold.consCoord 2))
    (show p ∈ ψ.source ×ˢ univ from ⟨hψ, trivial⟩)

namespace IsTorusCut

variable {M : Type} [TopologicalSpace M] {e : (Circle × Circle) × ℝ → M} {A B : Set M}

/-- The points of the first side off the torus are those off the second side. -/
theorem compl_right_subset_left (hc : IsTorusCut e A B) : Bᶜ ⊆ A := fun x hx =>
  (eq_univ_iff_forall.1 hc.union_eq x).resolve_right hx

/-- The inclusion of the open part of the first side. -/
theorem isOpenEmbedding_inclusion_compl (hc : IsTorusCut e A B) :
    IsOpenEmbedding (inclusion hc.compl_right_subset_left) :=
  ⟨IsEmbedding.inclusion _, by
    rw [range_inclusion]
    exact hc.isClosed_right.isOpen_compl.preimage continuous_subtype_val⟩

/-- The collar of a bicollared torus lies in the interior. -/
theorem notMem_boundary (hc : IsTorusCut e A B) (x : (Circle × Circle) × ℝ) :
    e x ∉ TopManifold.boundary 3 M :=
  notMem_boundary_band hc.isOpenEmbedding x

/-- A point of the torus has a boundary chart of the first side. -/
theorem exists_boundaryChart (hc : IsTorusCut e A B) (x : Circle × Circle) :
    ∃ Φ : OpenPartialHomeomorph A (EuclideanHalfSpace 3),
      hc.leftTorus x ∈ Φ.source ∧ (Φ (hc.leftTorus x)).1 0 = 0 := by
  obtain ⟨ψ, hψ⟩ := TopManifold.exists_chart_circle_prod_circle x
  have hflat : TopManifold.IsFlatSideAt 2 (e ⁻¹' A) (x, (0 : ℝ)) := by
    refine ⟨ψ.prod (Homeomorph.neg ℝ).toOpenPartialHomeomorph, ⟨hψ, trivial⟩, neg_zero, ?_⟩
    rintro ⟨r, t⟩ -
    show 0 ≤ -t ↔ e (r, t) ∈ A
    rw [hc.mem_left_iff]
    exact neg_nonneg
  obtain ⟨Φ, hΦ, h0⟩ := hflat.exists_halfSpace_chart ((hc.mem_left_iff (x, 0)).2 le_rfl)
  refine ⟨Φ.lift_openEmbedding (hc.isOpenEmbedding.restrictPreimage A), ⟨_, hΦ, rfl⟩, ?_⟩
  show (Φ.lift_openEmbedding (hc.isOpenEmbedding.restrictPreimage A)
    (A.restrictPreimage e ⟨(x, 0), (hc.mem_left_iff (x, 0)).2 le_rfl⟩)).1 0 = 0
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact h0

/-- **The first side is a manifold.** -/
theorem isTopologicalManifold_left (hc : IsTorusCut e A B)
    (hM : TopManifold.IsTopologicalManifold 3 M) : TopManifold.IsTopologicalManifold 3 A := by
  have := hM.secondCountableTopology
  have := hM.t2Space
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  by_cases hx : (x : M) ∈ B
  · obtain ⟨y, hy⟩ := hc.inter_eq.subset ⟨x.2, hx⟩
    obtain rfl : hc.leftTorus y = x := Subtype.ext hy
    obtain ⟨Φ, hΦ, h0⟩ := hc.exists_boundaryChart y
    exact Or.inr ⟨⟨three_ne_zero⟩, Φ, hΦ, h0⟩
  have hi := hc.isOpenEmbedding_inclusion_compl
  rcases (hM.of_isOpen hc.isClosed_right.isOpen_compl).2.2 ⟨x, hx⟩ with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, h0⟩
  · exact Or.inl ⟨Φ.lift_openEmbedding hi, ⟨_, hΦ, rfl⟩⟩
  · refine Or.inr ⟨⟨three_ne_zero⟩, Φ.lift_openEmbedding hi, ⟨_, hΦ, rfl⟩, ?_⟩
    show (Φ.lift_openEmbedding hi (inclusion hc.compl_right_subset_left ⟨x, hx⟩)).1 0 = 0
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact h0

/-- **The boundary of the first side** is the torus and the boundary of the whole in it. -/
theorem boundary_left (hc : IsTorusCut e A B) :
    TopManifold.boundary 3 A =
      {x : A | (x : M) ∈ TopManifold.boundary 3 M ∨ x ∈ range hc.leftTorus} := by
  ext x
  by_cases hx : (x : M) ∈ B
  · obtain ⟨y, hy⟩ := hc.inter_eq.subset ⟨x.2, hx⟩
    obtain rfl : hc.leftTorus y = x := Subtype.ext hy
    exact iff_of_true (hc.exists_boundaryChart y) (Or.inr (mem_range_self y))
  have hn : x ∉ range hc.leftTorus := by
    rintro ⟨y, rfl⟩
    exact hx ((hc.mem_right_iff (y, 0)).2 le_rfl)
  show x ∈ TopManifold.boundary 3 A ↔ (x : M) ∈ TopManifold.boundary 3 M ∨ x ∈ range hc.leftTorus
  simp only [hn, or_false]
  exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding hc.isOpenEmbedding_inclusion_compl
    ⟨x, hx⟩).trans (TopManifold.mem_boundary_iff_of_isOpenEmbedding
      hc.isClosed_right.isOpen_compl.isOpenEmbedding_subtypeVal ⟨x, hx⟩).symm

variable [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The first side has a smooth structure in which it is orientable when the whole is. -/
theorem exists_orientedStructure_left [IsManifold (𝓡∂ 3) ∞ M]
    (hc : IsTorusCut e A B) (hor : Manifold.IsOrientableB (𝓡∂ 3) M) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) A) (_ : IsManifold (𝓡∂ 3) ∞ A),
      Manifold.IsOrientableB (𝓡∂ 3) A := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace
    (hc.isTopologicalManifold_left TopManifold.IsTopologicalManifold.of_chartedSpace)
  let := cs
  have : IsManifold (𝓡∂ 3) 1 A := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨cs, hsm, ?_⟩
  let U : Opens A :=
    ⟨Subtype.val ⁻¹' Bᶜ, hc.isClosed_right.isOpen_compl.preimage continuous_subtype_val⟩
  have himg : Subtype.val '' (U : Set A) = Bᶜ := by
    show Subtype.val '' (Subtype.val ⁻¹' Bᶜ : Set A) = Bᶜ
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hc.compl_right_subset_left]
  have hopen : IsOpen (Subtype.val '' (U : Set A)) := himg ▸ hc.isClosed_right.isOpen_compl
  have hU : Manifold3.IsOrientableManifold ↥U :=
    ((Manifold3.IsOrientableManifold.of_isOrientable hor).of_isOpen hopen).of_homeomorph
      (IsEmbedding.subtypeVal.homeomorphImage (U : Set A)).symm
  refine NormalSurfaces.TorusFamily.isOrientableB_of_forall_isInteriorPoint_mem (U := U)
    (fun z hz hzB => ?_) hU.isOrientable
  refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint z).1 hz ?_
  show z ∈ (𝓡∂ 3).boundary A
  rw [← TopManifold.boundary_eq_modelBoundary, hc.boundary_left]
  obtain ⟨y, hy⟩ := hc.inter_eq.subset ⟨z.2, hzB⟩
  exact Or.inr ⟨y, Subtype.ext hy⟩

variable [CompactSpace M] [ConnectedSpace M]

/-- **The side of the boundary torus** is a compact connected orientable manifold bounded by this
torus and the cut torus. -/
theorem exists_boundaryTori_left [IsManifold (𝓡∂ 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (TM : BoundaryTori M 1) (hc : IsTorusCut e A B)
    (hT : range (TM.torus 0) ⊆ A) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) A) (_ : IsManifold (𝓡∂ 3) ∞ A)
      (TA : BoundaryTori A 2), Manifold.IsOrientableB (𝓡∂ 3) A ∧ CompactSpace A ∧
        ConnectedSpace A ∧ (∀ x, (TA.torus 0 x : M) = TM.torus 0 x) ∧
        ∀ x, TA.torus 1 x = hc.leftTorus x := by
  have hbd := TM.boundary_eq_range
  obtain ⟨cs, hsm, ho⟩ := hc.exists_orientedStructure_left hor
  let := cs
  let t₀ : Circle × Circle → A := fun x => ⟨TM.torus 0 x, hT (mem_range_self x)⟩
  have hmix : Disjoint (range t₀) (range hc.leftTorus) := by
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    refine hc.notMem_boundary (y, 0) ?_
    rw [show e (y, 0) = TM.torus 0 x from congrArg Subtype.val hy, hbd]
    exact mem_range_self x
  let TA : BoundaryTori A 2 :=
    { torus := ![t₀, hc.leftTorus]
      isEmbedding := fun i => by
        fin_cases i
        · exact (TM.isEmbedding 0).codRestrict A fun x => hT (mem_range_self x)
        · exact .of_comp hc.leftTorus.continuous continuous_subtype_val
            (hc.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ)))
      disjoint := fun i j hij => by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | exact hmix | exact hmix.symm
      iUnion_range := by
        rw [← TopManifold.boundary_eq_modelBoundary, hc.boundary_left, hbd]
        ext z
        simp only [mem_iUnion, Fin.exists_fin_two, mem_ofPred_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        refine or_congr_left ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩,
          fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩ }
  have := (TopManifold.IsTopologicalManifold.of_chartedSpace
    (n := 3) (X := M)).locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace A := hc.pathConnectedSpace_left
  exact ⟨cs, hsm, TA, ho, isCompact_iff_compactSpace.1 hc.isClosed_left.isCompact,
    inferInstance, fun _ => rfl, fun _ => rfl⟩

/-- **The far side** is a compact connected orientable manifold bounded by the cut torus. -/
theorem exists_boundaryTori_right [IsManifold (𝓡∂ 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (TM : BoundaryTori M 1) (hc : IsTorusCut e A B)
    (hT : range (TM.torus 0) ⊆ A) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) B) (_ : IsManifold (𝓡∂ 3) ∞ B)
      (TB : BoundaryTori B 1), Manifold.IsOrientableB (𝓡∂ 3) B ∧ CompactSpace B ∧
        ConnectedSpace B ∧ ∀ x, TB.torus 0 x = hc.rightTorus x := by
  have hbd := TM.boundary_eq_range
  obtain ⟨cs, hsm, ho⟩ := hc.symm.exists_orientedStructure_left hor
  let := cs
  have hs : ∀ x, hc.symm.leftTorus x = hc.rightTorus x := fun x =>
    Subtype.ext (show e (x, -0) = e (x, 0) by rw [neg_zero])
  let TB : BoundaryTori B 1 :=
    { torus := fun _ => hc.rightTorus
      isEmbedding := fun _ => .of_comp hc.rightTorus.continuous continuous_subtype_val
        (hc.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ)))
      disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      iUnion_range := by
        rw [← TopManifold.boundary_eq_modelBoundary, hc.symm.boundary_left, hbd,
          show ⇑hc.symm.leftTorus = ⇑hc.rightTorus from funext hs, iUnion_const]
        ext z
        refine ⟨Or.inr, fun h => h.elim (fun hz => ?_) id⟩
        obtain ⟨y, hy⟩ := hc.inter_eq.subset ⟨hT hz, z.2⟩
        exact ⟨y, Subtype.ext hy⟩ }
  have := (TopManifold.IsTopologicalManifold.of_chartedSpace
    (n := 3) (X := M)).locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace B := hc.pathConnectedSpace_right
  exact ⟨cs, hsm, TB, ho, isCompact_iff_compactSpace.1 hc.isClosed_right.isCompact,
    inferInstance, fun _ => rfl⟩

end IsTorusCut

end Manifold3.CyclicSurgery
