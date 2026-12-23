/-
The closed values of cobordisms without ribbons.
-/
import Canon.Homfly.GraphBasis.Proofs.Closed.Unique
import Canon.Lemmas.Braid.ClosureSurgeryBasic
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# The closed values of cobordisms without ribbons

When the graph invariant of the empty graph of a connected manifold is a surgery value of the
manifold, the closed value of a cobordism without ribbons is the power of the anomaly for its
weight times the invariant of the manifold.

## Main results

* `SkeinStructure.GraphBasis.exists_isInvariant_closedValue_plain`.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB RibbonGraphB Set TopologicalSpace TensorCat
open ReshetikhinTuraev (IsGraphInvariant IsInvariant)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ}

/-- **The closed value of a cobordism without ribbons** is the power of the anomaly for its
weight times the invariant of its manifold. -/
theorem exists_isInvariant_closedValue_plain (hmod : IsModular ℂ θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject ℂ X) (hD : D ^ 2 = premodularDim ℂ θ)
    (hbridge : ∀ (N : ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
      (T : InManifold C N.orientation) (z : ℂ), T.figure = (∅, ∅) →
      IsGraphInvariant ℂ θ D T 0 z →
        IsInvariant.IsSurgeryValue ℂ θ D N.carrier N.orientation z)
    (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) :
    ∃ z, IsInvariant ℂ θ D X.toBordismB.carrier X.toBordismB.orientation z ∧
      closedValue ℂ θ D (DecoratedCobordism.plain
          (S := (DecoratedSurface.empty : DecoratedSurface C))
          (S' := DecoratedSurface.empty) rfl rfl X.toBordismB X.weight) =
        (D / gaussSum ℂ θ (-1)) ^ X.weight * z := by
  classical
  let Y : Closed C := DecoratedCobordism.plain
    (S := (DecoratedSurface.empty : DecoratedSurface C))
    (S' := DecoratedSurface.empty) rfl rfl X.toBordismB X.weight
  have hfig : Y.graph.figure = (∅, ∅) := CobordismGraph.figure_withoutRibbons rfl rfl _
  have huniq : HasUniqueInvariant ℂ θ D := hasUniqueInvariant hmod
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have hcomp : CompactSpace Y.toBordismB.carrier := inferInstance
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) Y.toBordismB.carrier
  let U : ConnectedComponents Y.toBordismB.carrier → Opens Y.toBordismB.carrier := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩
  have hU : ∀ c, U c ∈ componentSet Y := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine ⟨(isClosed_discrete {ConnectedComponents.mk x}).preimage
      ConnectedComponents.continuous_coe, ?_⟩
    show IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  have hcs : componentSet Y = range U := by
    refine Subset.antisymm (fun V hV => ?_) (range_subset_iff.2 hU)
    obtain ⟨x, hx⟩ := hV.2.nonempty
    refine ⟨ConnectedComponents.mk x, Opens.ext ?_⟩
    show ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} = SetLike.coe V
    rw [connectedComponents_preimage_singleton]
    exact Subset.antisymm (IsClopen.connectedComponent_subset ⟨hV.1, V.isOpen⟩ hx)
      (hV.2.isPreconnected.subset_connectedComponent hx)
  have hinj : Function.Injective U := fun c c' h => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hx : x ∈ (U c' : Set Y.toBordismB.carrier) := h ▸ (rfl : x ∈ U (ConnectedComponents.mk x))
    exact hx
  have key : ∀ c, IsInvariant.IsSurgeryValue ℂ θ D (U c)
      (Y.toBordismB.orientation.restrictOpens (U c)) (partInvariant ℂ θ D Y (U c)) := fun c => by
    have : Nonempty (U c : Opens Y.toBordismB.carrier) := (hU c).2.nonempty.to_subtype
    obtain ⟨T, hT⟩ := Y.exists_isPartGraph (U c) (hU c).1
    obtain ⟨N, hN, f, hf⟩ := Y.toBordismB.exists_partModel (U c) (hU c).1 (hU c).2
    obtain ⟨z, hz⟩ := exists_isGraphInvariant hmod hS hD (T.mapDiffeomorph f hf)
    rw [partInvariant_eq huniq (hU c) ⟨T, hT, isGraphInvariant_of_mapDiffeomorph f hf hz⟩]
    have hTfig : T.figure = (∅, ∅) := by
      have h : BordismFigure.map (Subtype.val : U c → Y.toBordismB.carrier) T.figure =
          (∅, ∅) := by
        rw [show BordismFigure.map Subtype.val T.figure = Y.graph.figure.part (U c) from hT, hfig]
        exact Prod.ext (eq_empty_of_forall_notMem fun z hz => hz.1)
          (eq_empty_of_forall_notMem fun w hw => hw.1)
      exact Prod.ext (image_eq_empty.1 (congrArg Prod.fst h))
        (image_eq_empty.1 (congrArg Prod.snd h))
    have hT' : (T.mapDiffeomorph f hf).figure = (∅, ∅) := by
      refine Prod.ext ?_ ?_
      · show _ '' T.strands = ∅
        rw [show T.strands = ∅ from congrArg Prod.fst hTfig, image_empty]
      · show _ '' T.coupons = ∅
        rw [show T.coupons = ∅ from congrArg Prod.snd hTfig, image_empty]
    obtain ⟨n, w, hw, hz'⟩ := hbridge N _ z hT' hz
    exact ⟨n, w, hw.of_diffeomorphic ⟨f.symm, hf.diffeomorph_symm⟩, hz'⟩
  refine ⟨∏ᶠ c, partInvariant ℂ θ D Y (U c), ⟨⟨hmod, hS⟩, hD, finrank_euclideanSpace_fin, hcomp,
    fun c => partInvariant ℂ θ D Y (U c), fun c => ⟨U c, rfl, key c⟩, rfl⟩, ?_⟩
  show componentProduct (partInvariant ℂ θ D) _ Y = _
  rw [componentProduct, hcs, finprod_mem_range hinj]
  rfl

end SkeinStructure.GraphBasis

end
