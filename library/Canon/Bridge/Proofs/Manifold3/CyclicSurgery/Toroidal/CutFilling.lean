/-
A filling of a manifold cut by a torus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.FillingGroup
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.CutManifold
import Canon.Lemmas.Manifold3.BoundaryComponent

/-!
# Fillings cut by a torus

When a torus cuts a manifold bounded by one torus, it cuts each filling of the manifold as well:
into the filling of the side of the boundary torus and an unchanged copy of the far side.  The
first of these has the group of that side with the curve of the filling killed.

## Main results

* `Manifold3.CyclicSurgery.IsTorusCut.exists_cut_filling`
-/

noncomputable section

open Set Topology Function Metric
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery.IsTorusCut

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **A torus cuts a filling** into the filled near side and the far side. -/
theorem exists_cut_filling (TM : BoundaryTori M 1) {e : (Circle × Circle) × ℝ → M}
    {A B : Set M} (hc : IsTorusCut e A B) (hT : range (TM.torus 0) ⊆ A)
    [ChartedSpace (EuclideanHalfSpace 3) A] (TA : BoundaryTori A 2)
    (hTA : ∀ x, (TA.torus 0 x : M) = TM.torus 0 x) {p q : ℤ} (hpq : IsCoprime p q)
    {W : Type} [TopologicalSpace W]
    (hW : IsDehnFilling M (fun _ : Unit => range (TM.torus 0)) (fun _ => TM.curve 0 p q) W) :
    ∃ (_ : T2Space W) (_ : SecondCountableTopology W)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W) (_ : PathConnectedSpace W)
      (e' : (Circle × Circle) × ℝ → W) (A' B' : Set W) (hc' : IsTorusCut e' A' B')
      (jA : C(A, A')) (φ : B ≃ₜ B'),
      (∀ x, jA (hc.leftTorus x) = hc'.leftTorus x) ∧
      (∀ x, φ (hc.rightTorus x) = hc'.rightTorus x) ∧
      (∀ a₀ : A, Function.Surjective (FundamentalGroup.map jA a₀)) ∧
      ∃ hcont : Continuous (TA.curve 0 p q),
        ∀ (a₀ : A) {G : Type} [Group G] (ψ : FundamentalGroup A a₀ →* G),
          Canon.KillsLoopsThrough ψ ⟨TA.curve 0 p q, hcont⟩ →
          (FundamentalGroup.map jA a₀).ker ≤ ψ.ker := by
  have := (TopManifold.IsTopologicalManifold.of_chartedSpace
    (n := 3) (X := M)).locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace A := hc.pathConnectedSpace_left
  obtain ⟨j, g, hg⟩ := hW.exists_gluing
  obtain ⟨hWc, -, -⟩ := TM.fillingMap_of_gluing 0 hpq hW hg
  -- the filling is a manifold without boundary
  have hWm := hW.isTopologicalManifold_filling
  have hbdM := TM.boundary_eq_range.symm
  have hbdW : TopManifold.boundary 3 W = ∅ :=
    hW.boundary_eq_empty (by rw [iUnion_const, hbdM])
  choose cW hcW using hWm.boundary_eq_empty_iff.1 hbdW
  let csW : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W :=
    { atlas := univ, chartAt := cW, mem_chart_source := hcW,
      chart_mem_atlas := fun _ => mem_univ _ }
  -- the collar lies off the boundary torus
  have hoff : ∀ x, e x ∉ range (TM.torus 0) := fun x => hbdM ▸ hc.notMem_boundary x
  have hoff' : ∀ x, j (e x) ∉ range (g ()) := fun x hx =>
    hoff x ((hg.preimage_range ()).subset hx)
  have hU : IsOpen ((⋃ _ : Unit, range (TM.torus 0))ᶜ : Set M) :=
    (isClosed_iUnion_of_finite hg.isClosed_torus).isOpen_compl
  let e₁ : (Circle × Circle) × ℝ → ((⋃ _ : Unit, range (TM.torus 0))ᶜ : Set M) :=
    fun x => ⟨e x, fun h => hoff x (by rwa [iUnion_const] at h)⟩
  have he : IsOpenEmbedding (j ∘ e) := hg.isOpenEmbedding_compl.1.comp
    (IsOpenEmbedding.of_comp e₁ hU.isOpenEmbedding_subtypeVal hc.isOpenEmbedding :
      IsOpenEmbedding e₁)
  have hj := hg.1
  let A' : Set W := j '' A ∪ range (g ())
  let B' : Set W := j '' B
  have hA' : IsClosed A' := (hj.isClosedMap A hc.isClosed_left).union (hg.2.1 ()).isClosed_range
  have hc' : IsTorusCut (j ∘ e) A' B' :=
    { isOpenEmbedding := he
      isClosed_left := hA'
      isClosed_right := hj.isClosedMap B hc.isClosed_right
      union_eq := by
        refine eq_univ_of_forall fun y => ?_
        rcases hg.2.2.2.1.symm.subset (mem_univ y) with ⟨x, rfl⟩ | hy
        · exact (eq_univ_iff_forall.1 hc.union_eq x).imp
            (fun h => Or.inl (mem_image_of_mem j h)) (mem_image_of_mem j)
        · obtain ⟨_, hy⟩ := mem_iUnion.1 hy
          exact Or.inl (Or.inr hy)
      inter_eq := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨hy, x, hxB, rfl⟩
          have hxA : x ∈ A := by
            rcases hy with ⟨x', hx', h⟩ | hy
            · rwa [← hj.injective h]
            · exact hT ((hg.preimage_range ()).subset hy)
          obtain ⟨z, rfl⟩ := hc.inter_eq.subset ⟨hxA, hxB⟩
          exact ⟨z, rfl⟩
        · rintro _ ⟨z, rfl⟩
          exact ⟨Or.inl (mem_image_of_mem j ((hc.mem_left_iff (z, 0)).2 le_rfl)),
            mem_image_of_mem j ((hc.mem_right_iff (z, 0)).2 le_rfl)⟩
      mem_left_iff := fun x => by
        rw [← hc.mem_left_iff]
        exact ⟨fun h => h.elim hj.injective.mem_set_image.1 fun h => absurd h (hoff' x),
          fun h => Or.inl (mem_image_of_mem j h)⟩
      mem_right_iff := fun x => hj.injective.mem_set_image.trans (hc.mem_right_iff x) }
  let jA : C(A, A') := ⟨fun a => ⟨j a, Or.inl (mem_image_of_mem j a.2)⟩,
    (hj.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g' : Unit → closedBall (0 : ℂ) 1 × Circle → A' := fun _ x =>
    ⟨g () x, Or.inr (mem_range_self x)⟩
  -- the first side is the filling of the near side
  have hgA : IsDehnFillingGluing jA g' (fun _ : Unit => range (TA.torus 0))
      (fun _ => TA.curve 0 p q) := by
    refine ⟨(hA'.isClosedEmbedding_subtypeVal.of_comp_iff).1
        (hj.comp hc.isClosed_left.isClosedEmbedding_subtypeVal),
      fun _ => (hA'.isClosedEmbedding_subtypeVal.of_comp_iff).1 (hg.2.1 ()),
      fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_, fun _ => ?_,
      fun _ u => ?_⟩
    · refine eq_univ_of_forall fun y => ?_
      rcases y.2 with ⟨x, hx, h⟩ | ⟨x, h⟩
      · exact Or.inl ⟨⟨x, hx⟩, Subtype.ext h⟩
      · exact Or.inr (mem_iUnion.2 ⟨(), x, Subtype.ext h⟩)
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨a, rfl⟩, x, hx⟩
        obtain ⟨z, hz⟩ := (hg.preimage_range ()).subset
          (show j a ∈ range (g ()) from ⟨x, congrArg Subtype.val hx⟩)
        exact ⟨a, ⟨z, Subtype.ext ((hTA z).trans hz)⟩, rfl⟩
      · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        obtain ⟨x, hx⟩ := (hg.preimage_range ()).superset (mem_range_self z)
        exact ⟨mem_range_self _, x, Subtype.ext (hx.trans (congrArg j (hTA z).symm))⟩
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (hg.2.2.2.2.2.1 ()).subset (mem_image_of_mem (g ()) hx)
        exact ⟨TA.torus 0 z, mem_range_self z,
          Subtype.ext ((congrArg j (hTA z)).trans hz)⟩
      · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        obtain ⟨x, hx, hxz⟩ := (hg.2.2.2.2.2.1 ()).superset
          (mem_image_of_mem j (mem_range_self z))
        exact ⟨x, hx, Subtype.ext (hxz.trans (congrArg j (hTA z).symm))⟩
    · exact Subtype.ext ((hg.2.2.2.2.2.2 () u).trans (congrArg j (hTA _).symm))
  have hsub : range (TA.torus 0) ⊆ TopManifold.boundary 3 A := by
    rw [TopManifold.boundary_eq_modelBoundary, ← TA.iUnion_range]
    exact subset_iUnion (fun i => range (TA.torus i)) 0
  have hA : IsDehnFilling A (fun _ : Unit => range (TA.torus 0)) (fun _ => TA.curve 0 p q) A' :=
    hgA.isDehnFilling TopManifold.IsTopologicalManifold.of_chartedSpace fun _ =>
      exists_eq_component_of_torus (TA.isEmbedding 0).continuous (TA.isEmbedding 0).injective hsub
  obtain ⟨-, -, hker⟩ := TA.fillingMap_of_gluing 0 hpq hA hgA
  exact ⟨hWm.t2Space, hWm.secondCountableTopology, csW, hWc, j ∘ e, A', B', hc', jA,
    hj.isEmbedding.homeomorphImage B, fun _ => rfl, fun _ => rfl, fun a => (hker a).1,
    TA.continuous_curve 0 p q, fun a {G} _ ψ hψ => (hker a).2 ψ hψ⟩

end Manifold3.CyclicSurgery.IsTorusCut
