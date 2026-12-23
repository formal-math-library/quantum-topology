/-
Every piece of a marked surface has a model.
-/
import Canon.Lemmas.BordismPresentation.Markings.Connected.PieceExtend
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CutModel
import Canon.Lemmas.BordismPresentation.Markings.SmallSurfaces
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PulledOrientation
import Canon.Lemmas.FurtherNotions.CutComplex.ESurfaces
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# Models of pieces exist

The closure of a piece of a marked surface, with the curves which bound it on both sides taken twice,
is a compact surface.  It has a smooth structure and an orientation for which the map to the piece
preserves orientation, and the distinguished points mark its boundary circles.

## Main results

* `AdditionalLemmas.Lego.exists_isInnerModel`: the model.
-/

open scoped Manifold ContDiff
open Set Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {U : Set S}

omit [FiniteDimensional ℝ E] in
/-- A curve of a marking and a boundary circle carry one distinguished point. -/
theorem existsUnique_distinguished (M : Marking X) {d : Set S}
    (hd : d ∈ M.curves ∨ IsBoundaryCircle I d) :
    ∃! p, p ∈ M.points ∪ X.markedPoints ∧ p ∈ d := by
  rcases hd with hd | ⟨x, hx, rfl⟩
  · obtain ⟨p, ⟨hp, hpd⟩, hu⟩ := M.existsUnique_point d hd
    refine ⟨p, ⟨Or.inl hp, hpd⟩, fun q ⟨hq, hqd⟩ => hu q ⟨hq.resolve_right fun h => ?_, hqd⟩⟩
    exact disjoint_left.1 (M.disjoint_boundary d hd) hqd (X.markedPoints_subset h)
  · obtain ⟨p, ⟨hp, hpd⟩, hu⟩ := X.existsUnique_markedPoint x hx
    refine ⟨p, ⟨Or.inr hp, hpd⟩, fun q ⟨hq, hqd⟩ => hu q ⟨hq.resolve_left fun h => ?_, hqd⟩⟩
    obtain ⟨c, hc, hqc⟩ := M.points_subset h
    exact disjoint_left.1 (M.disjoint_boundary c hc) hqc (connectedComponentIn_subset _ _ hqd)

/-- **Models of pieces.**  A piece of a marked surface has a model, which is of the same type. -/
theorem exists_isInnerModel {g n : ℕ} (hS : IsOfType S g n 0) (hU : M.IsAdapted U) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 2) Y)
      (_ : IsManifold (𝓡∂ 2) ∞ Y) (Z : ESurface (𝓡∂ 2) Y) (π : Y → S), IsInnerModel Z M U π ∧
        ∀ h b, IsOfType U h 0 b → IsOfType Y h b 0 := by
  have hsub : outer M U ⊆ M.curves := fun c hc => hc.1
  obtain ⟨K, _, _, _, ⟨m⟩⟩ := exists_cutModel X hS (M.finite_curves.subset hsub)
    (fun c hc => M.isSimpleClosedCurve c hc.1) (M.pairwise_disjoint.mono hsub)
    (fun c hc => M.disjoint_boundary c hc.1) (isCutComponent_outer hU)
  obtain ⟨cs, hm, ⟨Z₀⟩⟩ := FurtherNotions.CutComplex.exists_eSurface_halfPlane m.isOfType
  set B := (𝓡∂ 2).boundary K with hB
  have hplanar : Bᶜ = {x | IsPlanarAt x} := by
    ext x
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).symm.trans
      (isPlanarAt_iff_isInteriorPoint (𝓡∂ 2) (by simp)).symm
  -- the boundary circles
  have hBU : B = ⋃ e, range (m.rim e) := by
    ext x
    rw [← not_not (a := x ∈ B), ← mem_compl_iff, hplanar, mem_iUnion]
    constructor
    · rintro hx
      obtain ⟨e, z, rfl⟩ := m.exists_rim x hx
      exact ⟨e, mem_range_self z⟩
    · rintro ⟨e, z, rfl⟩
      exact m.not_isPlanarAt_rim e z
  have hcirc : ∀ e z, connectedComponentIn B (m.rim e z) = range (m.rim e) := fun e z => by
    rw [hBU]
    exact connectedComponentIn_iUnion_eq_of_pairwise_disjoint
      (fun e => isConnected_range (m.continuous_rim e))
      (fun e => (isCompact_range (m.continuous_rim e)).isClosed) m.disjoint_rim (mem_range_self z)
  have hcirc' : ∀ d, IsBoundaryCircle (𝓡∂ 2) d → ∃ e, range (m.rim e) = d := by
    rintro d ⟨x, hx, rfl⟩
    obtain ⟨e, z, rfl⟩ := mem_iUnion.1 (hBU.subset hx)
    exact ⟨e, (hcirc e z).symm⟩
  have himg : ∀ e, m.toFun '' range (m.rim e) ∈ outer M U ∨
      IsBoundaryCircle I (m.toFun '' range (m.rim e)) := fun e => by
    rw [← range_comp]
    exact m.side_mem e
  have hinj : ∀ e, InjOn m.toFun (range (m.rim e)) := by
    rintro e _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ h
    rw [m.injective_side e h]
  obtain ⟨o, ho⟩ : ∃ o, PreservesInside o X.orientation m.toFun :=
    (preservesInside_or_neg X.finrank_eq_two (by simp) X.orientation Z₀.orientation m.continuous
      (hplanar ▸ m.injOn) (by
        rw [ModelWithCorners.compl_boundary]
        exact (isConnected_interior Z₀ m.isOfType).isPreconnected)).elim (⟨_, ·⟩) (⟨_, ·⟩)
  let Z : ESurface (𝓡∂ 2) K :=
    { orientation := o
      finrank_eq_two := by simp
      t2Space := inferInstance
      compactSpace := inferInstance
      markedPoints := {y ∈ B | m.toFun y ∈ M.points ∪ X.markedPoints}
      markedPoints_subset := fun y hy => hy.1
      existsUnique_markedPoint := fun x hx => by
        obtain ⟨e, z, rfl⟩ := mem_iUnion.1 (hBU.subset hx)
        rw [hcirc]
        obtain ⟨_, ⟨hp, y, hy, rfl⟩, hu⟩ := existsUnique_distinguished M ((himg e).imp_left And.left)
        refine ⟨y, ⟨⟨hBU.symm.subset (mem_iUnion.2 ⟨e, hy⟩), hp⟩, hy⟩, ?_⟩
        rintro w ⟨⟨-, hw⟩, hwe⟩
        exact hinj e hwe hy (hu _ ⟨hw, mem_image_of_mem _ hwe⟩) }
  have hπ : IsInnerModel Z M U m.toFun := by
    refine ⟨⟨m.continuous, hplanar ▸ m.injOn, ?_, ho, ?_, ?_, ?_, ?_, fun y hy => hy.2⟩, ?_⟩
    · rw [← hB, hplanar, m.image_eq]
      exact isCutComponent_outer hU
    · exact (finite_range fun e => range (m.rim e)).subset fun d hd => hcirc' d hd
    · intro d hd
      obtain ⟨e, rfl⟩ := hcirc' d hd
      exact ⟨m.rim e, ((m.continuous_rim e).isClosedEmbedding (m.injective_rim e)).isEmbedding, rfl⟩
    · intro d hd
      obtain ⟨e, rfl⟩ := hcirc' d hd
      exact hinj e
    · intro d hd
      obtain ⟨e, rfl⟩ := hcirc' d hd
      exact himg e
    · rw [← hB, hplanar, m.image_eq]
  refine ⟨K, inferInstance, cs, hm, Z, m.toFun, hπ, fun h b hUt => ?_⟩
  -- the interior is homeomorphic to the piece
  have hBo : IsOpen Bᶜ :=
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := K) (n := ∞) (by simp)).isOpen_compl
  let f : (Bᶜ : Set K) → S := fun y => m.toFun y
  have hf : Topology.IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap (m.continuous.comp continuous_subtype_val)
      (fun a b e => Subtype.ext (hπ.model.injOn a.2 b.2 e)) fun O hO => ?_
    have h := hπ.isOpen_image (hBo.isOpenMap_subtype_val _ hO) (by
      rintro _ ⟨y, -, rfl⟩
      exact y.2)
    rwa [← image_comp] at h
  have hr : range f = U := by
    rw [← hπ.image_eq, image_eq_range]
  have hK : IsOfType U m.genus 0 m.holes := by
    have h : IsOfType {x : K | IsPlanarAt x} m.genus 0 m.holes := m.isOfType.setOf_isPlanarAt
    rw [← hplanar] at h
    exact h.of_homeomorph (hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr))
  obtain ⟨rfl, rfl⟩ := eq_of_isOfType hUt hK
  exact m.isOfType

end AdditionalLemmas.Lego
