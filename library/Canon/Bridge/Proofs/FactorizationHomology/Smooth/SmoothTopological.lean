/-
Embedded planes and embedded discs have equivalent fundamental groupoids.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Cover.DiscComponents
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.ChartEquivalence
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Smooth and topological discs of a surface

On an oriented surface without boundary, taking the discs of embedded planes with the tame topology
is an equivalence of fundamental groupoids onto all embedded discs.

## Main definitions

* `FactorizationHomology.Bridge.gatherPlanes`: planes in disjoint regions as one family.

## Main results

* `FactorizationHomology.Bridge.isEquivalence_smoothMap`
-/

open Set Function CategoryTheory Topology
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

variable {M : Surface.{u} false} [BoundarylessManifold M.corners M] {r : ℕ} {U : Fin r → Set M}
  (hU : Pairwise (onFun Disjoint U))

/-- The families of planes whose discs lie in the regions. -/
abbrev planesInto (M : Surface.{u} false) [BoundarylessManifold M.corners M] {r : ℕ}
    (U : Fin r → Set M) : Set (TamePlanes M r) :=
  (DiscSystem.smoothMap M).toMap r ⁻¹' discsIn (surfaceOrientation M) U

/-- Single planes in disjoint regions as one family. -/
def gatherPlanes (g : ∀ i, planesIn M (U i)) : TamePlanes M r :=
  ⟨⟨fun i => (g i).1.planes.1 0, fun i j hij => by
    simp only [onFun, range_toContinuousMap]
    exact (hU hij).mono (range_subset_iff.2 fun v => embeddedPlane_mem_of_planesIn (g i).2 v)
      (range_subset_iff.2 fun v => embeddedPlane_mem_of_planesIn (g j).2 v)⟩⟩

theorem gatherPlanes_mem (g : ∀ i, planesIn M (U i)) : gatherPlanes hU g ∈ planesInto M U :=
  fun i z => (g i).2 0 z

theorem continuous_gatherPlanes : Continuous (gatherPlanes hU) := by
  have h : ∀ i, Continuous fun g : ∀ i, planesIn M (U i) => (g i).1 := fun i =>
    continuous_subtype_val.comp (continuous_apply i)
  exact continuous_induced_rng.2 (((continuous_pi fun i => (continuous_apply 0).comp
    (continuous_subtype_val.comp (TamePlanes.continuous_planes.comp (h i)))).subtype_mk _).prodMk
      (continuous_pi fun i => (TamePlanes.continuous_planeTangent 0).comp (h i)))

omit hU [BoundarylessManifold M.corners M] in
theorem embeddedPlane_pick (g : TamePlanes M r) (i : Fin r) (v : ℂ) :
    embeddedPlane ((g.precomp (spreadConfig (pickConfig i))).planes.1 0) v =
      embeddedPlane (g.planes.1 i) v := by
  rw [TamePlanes.precomp, embeddedPlane_precomp, complexMap_spreadConfig]
  exact congrArg _ (congrFun spreadMap_zero_one v)

omit hU in
theorem pick_mem {g : TamePlanes M r} (hg : g ∈ planesInto M U) (i : Fin r) :
    g.precomp (spreadConfig (pickConfig i)) ∈ planesIn M (U i) := by
  show (DiscSystem.smoothMap M).toMap 1 ((DiscSystem.smooth M).pre (pickConfig i) g) ∈
    discsIn (surfaceOrientation M) fun _ : Fin 1 => U i
  rw [(DiscSystem.smoothMap M).toMap_pre]
  exact pickConfig_precomp_mem hg i

/-- Families of planes in disjoint regions are tuples of single planes in them. -/
def planesIntoHomeomorph : planesInto M U ≃ₜ ∀ i, planesIn M (U i) where
  toFun g i := ⟨g.1.precomp (spreadConfig (pickConfig i)), pick_mem g.2 i⟩
  invFun g := ⟨gatherPlanes hU g, gatherPlanes_mem hU g⟩
  left_inv g := Subtype.ext (TamePlanes.ext (planesInto_ext fun i v =>
    embeddedPlane_pick g.1 i v))
  right_inv g := funext fun i => planesIn_ext fun v => embeddedPlane_pick (gatherPlanes hU g) i v
  continuous_toFun := continuous_pi fun _ => (TamePlanes.continuous_precomp_spreadConfig
    continuous_subtype_val continuous_const).subtype_mk _
  continuous_invFun := (continuous_gatherPlanes hU).subtype_mk _

variable (M) in
/-- A surface is locally connected. -/
theorem locallyConnectedSpace_surface : LocallyConnectedSpace M :=
  let _ : ChartedSpace ℂ M :=
    { atlas := range fun f : Surface.plane.{u} false ⟶ M => embeddedPlaneChart f
      chartAt := fun x => embeddedPlaneChart (exists_mem_embeddedPlaneChart_source M x).choose
      mem_chart_source := fun x => (exists_mem_embeddedPlaneChart_source M x).choose_spec
      chart_mem_atlas := fun _ => mem_range_self _ }
  ChartedSpace.locallyConnectedSpace ℂ M

include hU in
/-- Over families in small disjoint regions taking discs is an equivalence of fundamental
groupoids. -/
theorem overFunctor_discsIn (hUo : ∀ i, IsOpen (U i))
    (hUs : ∀ i, ∃ χ : Surface.plane.{u} false ⟶ M, U i ⊆ range (embeddedPlane χ)) :
    (overFunctor ((DiscSystem.smoothMap M).toMap r)
      (discsIn (surfaceOrientation M) U)).IsEquivalence := by
  have := locallyConnectedSpace_surface M
  have h1 : ∀ i, (overFunctor ((DiscSystem.smoothMap M).toMap 1)
      (discsIn (surfaceOrientation M) fun _ : Fin 1 => U i)).IsEquivalence := fun i => by
    obtain ⟨χ, hχ⟩ := hUs i
    exact overFunctor_of_components (DiscSystem.smoothMap M) (hUo i) fun C hC hC' hsub =>
      overFunctor_discsIn_of_connected χ (hsub.trans hχ) hC hC'
  refine (isEquivalence_map_iff_of_square
    (f := ((DiscSystem.smoothMap M).toMap r).restrictPreimage (discsIn (surfaceOrientation M) U))
    (f' := ContinuousMap.piMap fun i => ((DiscSystem.smoothMap M).toMap 1).restrictPreimage
      (discsIn (surfaceOrientation M) fun _ : Fin 1 => U i))
    (planesIntoHomeomorph hU : C(_, _))
    (discsInHomeomorph (o := surfaceOrientation M) hU : C(_, _)) ?_
    (isEquivalence_map_homeomorph _) (isEquivalence_map_homeomorph _)).2
    (isEquivalence_map_piMap _ h1)
  exact ContinuousMap.ext fun g => funext fun i =>
    Subtype.ext ((DiscSystem.smoothMap M).toMap_pre (pickConfig i) g.1)

variable (M) in
/-- Taking discs, from embedded planes with the tame topology to embedded discs, is an
equivalence of fundamental groupoids. -/
instance isEquivalence_smoothMap (r : ℕ) :
    (FundamentalGroupoid.map ((DiscSystem.smoothMap M).toMap r)).IsEquivalence :=
  isEquivalence_map_of_regions (DiscSystem.smoothMap M)
    (fun U => ∃ χ : Surface.plane.{u} false ⟶ M, U ⊆ range (embeddedPlane χ))
    (fun _ _ h ⟨χ, hχ⟩ => ⟨χ, h.trans hχ⟩)
    (fun x => by
      obtain ⟨f, z, hz⟩ := exists_embeddedPlane_eq M x
      exact ⟨_, (isOpenEmbedding_embeddedPlane f).isOpen_range, ⟨z, hz⟩, f, subset_rfl⟩)
    fun _ hUo hd hs => overFunctor_discsIn hd hUo hs

end FactorizationHomology.Bridge

end
