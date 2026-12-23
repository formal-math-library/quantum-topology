/-
The space of a punctured surface, moved to the universe of the field.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Stack.PathConnected
import Canon.FactorizationHomology.PuncturedSurface
import Canon.Lemmas.FactorizationHomology.PuncturedConnected
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PuncturedSurface
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.BoxFunctor
import Mathlib.Topology.Instances.Shrink

/-!
# The space of a punctured surface

A punctured surface is path connected, locally homeomorphic to the plane and small, so its
character stack is that of a plane-like space in the universe of the field.

## Main results

* `Stack.pathConnectedSpace_of_isPunctured`, `Stack.exists_opens_homeomorph_of_isPunctured`,
  `Stack.small_of_isPunctured`;
* `Stack.nonempty_qcoh_equivalence_of_isPunctured`: the sheaves on the character stack.
-/

open CategoryTheory Topology Set TopologicalSpace

universe w

noncomputable section

namespace FactorizationHomology.Bridge.Stack

variable {s : Bool} (N : Surface.{w} s)

/-- The chart at a point with values in the interior of the model. -/
def interiorChart (p : N) : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 2)) where
  toFun := extChartAt N.corners p
  invFun := (extChartAt N.corners p).symm
  source := (extChartAt N.corners p).source ∩
    extChartAt N.corners p ⁻¹' interior (range N.corners)
  target := (extChartAt N.corners p).target ∩ interior (range N.corners)
  map_source' _ h := ⟨(extChartAt N.corners p).map_source h.1, h.2⟩
  map_target' y h := ⟨(extChartAt N.corners p).map_target h.1, by
    rw [mem_preimage, (extChartAt N.corners p).right_inv h.1]
    exact h.2⟩
  left_inv' _ h := (extChartAt N.corners p).left_inv h.1
  right_inv' _ h := (extChartAt N.corners p).right_inv h.1
  open_source := (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
    isOpen_interior
  open_target := by
    have h : (extChartAt N.corners p).target ∩ interior (range N.corners) =
        N.corners.symm ⁻¹' (chartAt N.model p).target ∩ interior (range N.corners) := by
      rw [extChartAt_target, inter_assoc, inter_eq_self_of_subset_right interior_subset]
    rw [h]
    exact ((chartAt N.model p).open_target.preimage N.corners.continuous_symm).inter isOpen_interior
  continuousOn_toFun := (continuousOn_extChartAt p).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm p).mono inter_subset_left

/-- A point of a boundaryless surface is in the source of its interior chart. -/
theorem mem_interiorChart_source [BoundarylessManifold N.corners N] (p : N) :
    p ∈ (interiorChart N p).source :=
  ⟨mem_extChartAt_source p, BoundarylessManifold.isInteriorPoint (I := N.corners)⟩

/-- A compact boundaryless surface is small. -/
theorem small_of_compactSpace [CompactSpace N] [BoundarylessManifold N.corners N] :
    Small.{0} N := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : N => (interiorChart N p).source) (fun p => (interiorChart N p).open_source)
    fun p _ => mem_iUnion.2 ⟨p, mem_interiorChart_source N p⟩
  let e := t.equivFin
  refine small_of_surjective
    (f := fun z : Fin t.card × EuclideanSpace ℝ (Fin 2) =>
      (interiorChart N (e.symm z.1)).symm z.2) fun x => ?_
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact ⟨(e ⟨p, hp⟩, interiorChart N p x), by simpa using (interiorChart N p).left_inv hx⟩

end FactorizationHomology.Bridge.Stack

namespace FactorizationHomology.Bridge.Stack

variable {S : Surface.{w + 1} false}

/-- A punctured surface is small. -/
theorem small_of_isPunctured (hS : S.IsPunctured) : Small.{w} S := by
  obtain ⟨N, _, e, _, _, _, -, -⟩ := hS
  have h₀ := small_of_compactSpace N
  have h₁ : Small.{w} N.carrier := small_map (α := N.carrier) (equivShrink.{0} N.carrier)
  exact @small_of_injective _ _ h₁ _ e.2.1.1

/-- Every point of a punctured surface has a chart into the plane. -/
theorem mem_manifoldInterior_of_isPunctured (hS : S.IsPunctured) (x : S) :
    x ∈ Canon.manifoldInterior 2 S := by
  obtain ⟨N, _, e, _, _, _, -, -⟩ := hS
  have : Nonempty S := ⟨x⟩
  exact ⟨(e.2.1.isOpenEmbedding.toOpenPartialHomeomorph _).trans (interiorChart N (e.1 x)),
    ⟨mem_univ _, mem_interiorChart_source N (e.1 x)⟩⟩

/-- Every point of a punctured surface has an open neighbourhood homeomorphic to the plane. -/
theorem exists_opens_homeomorph_of_isPunctured (hS : S.IsPunctured) (x : S) :
    ∃ A : Opens S, x ∈ A ∧ Nonempty ((A : Set S) ≃ₜ EuclideanSpace ℝ (Fin 2)) :=
  Canon.exists_opens_homeomorph_of_mem_interior (mem_manifoldInterior_of_isPunctured hS x)

/-- A punctured surface is path connected. -/
theorem pathConnectedSpace_of_isPunctured (hS : S.IsPunctured) : PathConnectedSpace S := by
  choose c hc using mem_manifoldInterior_of_isPunctured hS
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨N, F, e, _, _, _, hF, hrange⟩ := hS
  have hpre : PreconnectedSpace S := by
    refine ⟨e.2.1.isOpenEmbedding.isInducing.isPreconnected_image.1 ?_⟩
    rw [image_univ, hrange]
    exact N.isPreconnected_compl_finset F
  obtain ⟨p, hp⟩ := hF
  have hne : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hall : (univ : Set N) = F := by
      have : (∅ : Set N) = (↑F : Set N)ᶜ := by rw [← hrange, range_eq_empty]
      rw [← compl_compl (↑F : Set N), ← this, compl_empty]
    let γ := interiorChart N p
    have hfin : γ.target.Finite := by
      rw [← γ.image_source_eq_target]
      exact ((hall ▸ F.finite_toSet : (univ : Set N).Finite).subset (subset_univ _)).image _
    exact (infinite_of_mem_nhds (γ p)
      (γ.open_target.mem_nhds (γ.map_source (mem_interiorChart_source N p)))) hfin
  have : ConnectedSpace S := ⟨hne⟩
  exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance

/-- A copy of a punctured surface in the universe of the field is Hausdorff and locally
Euclidean. -/
theorem isHausdorffLocallyEuclidean_shrink [Small.{w} S] (hS : S.IsPunctured) :
    Canon.IsHausdorffLocallyEuclidean 2 (Shrink.{w} S) where
  t2Space := (Shrink.homeomorph S).t2Space
  exists_disc x := by
    let h := Shrink.homeomorph S
    obtain ⟨A, hA, ⟨φ⟩⟩ := exists_opens_homeomorph_of_isPunctured hS (h.symm x)
    refine ⟨⟨h.symm ⁻¹' A, A.2.preimage h.symm.continuous⟩, hA,
      ⟨((h.symm.subtype fun y => Iff.rfl).trans φ)⟩⟩

/-- The sheaves on the character stack of a punctured surface are those on the quotient stack of
homomorphisms of the fundamental group of a copy in the universe of the field. -/
theorem nonempty_qcoh_equivalence_of_isPunctured (k : Type w) [Field k] (H : Type w) [CommRing H]
    [HopfAlgebra k H] [Small.{w} S] (hS : S.IsPunctured) (y : Shrink.{w} S) :
    Nonempty ((CharacterStack k H S).QCoh ≌
      Canon.CharacterStackQCoh (Canon.affineGroupPoints k H)
        (FundamentalGroup (Shrink.{w} S) y)) :=
  have := pathConnectedSpace_of_isPunctured hS
  nonempty_qcoh_equivalence_characterStackQCoh k H (Shrink.homeomorph S) y

end FactorizationHomology.Bridge.Stack
