/-
The tame topology and the compact-open topology on embedded planes.
-/
import Canon.Lemmas.FactorizationHomology.SmoothPaths.Proofs.TamePaths

/-!
# Two topologies on the embedded planes of a surface

On an oriented surface without boundary the families of embedded planes with the compact-open
topology have the same fundamental groupoid as with the tame topology, in which the derivatives
converge too: every path of smooth embeddings that is continuous in the compact-open topology is
homotopic to one with continuous derivatives, in only one way. Both are equivalent to the
fundamental groupoid of all embedded discs.

## Main results

* `FactorizationHomology.Bridge.isEquivalence_planesMap`
* `FactorizationHomology.Bridge.isEquivalence_map_planes`
-/

open Set Function CategoryTheory Topology

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

variable {M : Surface.{u} false} [BoundarylessManifold M.corners M] {r : ℕ}

/-- Over the discs in a connected region of a chart taking discs, from the compact-open topology, is
an equivalence of fundamental groupoids. -/
theorem overFunctor_planes_of_connected (χ : Surface.plane.{u} false ⟶ M) {V : Set M}
    (hV : V ⊆ range (embeddedPlane χ)) (hVo : IsOpen V) (hc : IsConnected V) :
    (overFunctor ((DiscSystem.planesMap M).toMap 1)
      (discsIn (surfaceOrientation M) fun _ : Fin 1 => V)).IsEquivalence :=
  (isEquivalence_map_iff_of_square
    (f := ((DiscSystem.smoothMap M).toMap 1).restrictPreimage
      (discsIn (surfaceOrientation M) fun _ : Fin 1 => V)) forgetTame (ContinuousMap.id _) rfl
    (isEquivalence_forgetTame χ hV hVo) (isEquivalence_map_homeomorph (Homeomorph.refl _))).1
      (overFunctor_discsIn_of_connected χ hV hVo hc)

variable {U : Fin r → Set M} (hU : Pairwise (onFun Disjoint U))

/-- Families of planes in disjoint regions are tuples of single planes in them. -/
def regionPlanesHomeomorph : ((DiscSystem.planesMap M).toMap r ⁻¹'
    discsIn (surfaceOrientation M) U : Set (PlanesInto M r)) ≃ₜ ∀ i, regionPlanes M (U i) where
  toFun g i := ⟨g.1.precomp (spreadConfig (pickConfig i)), pick_mem (g := ⟨g.1⟩) g.2 i⟩
  invFun g := ⟨(gatherPlanes hU fun i => toTame (g i)).planes,
    gatherPlanes_mem hU fun i => toTame (g i)⟩
  left_inv g := Subtype.ext (planesInto_ext fun i v => embeddedPlane_pick ⟨g.1⟩ i v)
  right_inv g := funext fun i => regionPlanes_ext fun v =>
    embeddedPlane_pick (gatherPlanes hU fun i => toTame (g i)) i v
  continuous_toFun := continuous_pi fun _ => (continuous_planesInto_spreadConfig
    continuous_subtype_val continuous_const).subtype_mk _
  continuous_invFun := ((continuous_pi fun i => (continuous_apply 0).comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply i)))).subtype_mk
      _).subtype_mk _

include hU in
/-- Over families in small disjoint regions taking discs, from the compact-open topology, is an
equivalence of fundamental groupoids. -/
theorem overFunctor_planes (hUo : ∀ i, IsOpen (U i))
    (hUs : ∀ i, ∃ χ : Surface.plane.{u} false ⟶ M, U i ⊆ range (embeddedPlane χ)) :
    (overFunctor ((DiscSystem.planesMap M).toMap r)
      (discsIn (surfaceOrientation M) U)).IsEquivalence := by
  have := locallyConnectedSpace_surface M
  have h1 : ∀ i, (overFunctor ((DiscSystem.planesMap M).toMap 1)
      (discsIn (surfaceOrientation M) fun _ : Fin 1 => U i)).IsEquivalence := fun i => by
    obtain ⟨χ, hχ⟩ := hUs i
    exact overFunctor_of_components (DiscSystem.planesMap M) (hUo i) fun C hC hC' hsub =>
      overFunctor_planes_of_connected χ (hsub.trans hχ) hC hC'
  refine (isEquivalence_map_iff_of_square
    (f := ((DiscSystem.planesMap M).toMap r).restrictPreimage (discsIn (surfaceOrientation M) U))
    (f' := ContinuousMap.piMap fun i => ((DiscSystem.planesMap M).toMap 1).restrictPreimage
      (discsIn (surfaceOrientation M) fun _ : Fin 1 => U i))
    (regionPlanesHomeomorph hU : C(_, _))
    (discsInHomeomorph (o := surfaceOrientation M) hU : C(_, _)) ?_
    (isEquivalence_map_homeomorph _) (isEquivalence_map_homeomorph _)).2
    (isEquivalence_map_piMap _ h1)
  exact ContinuousMap.ext fun g => funext fun i =>
    Subtype.ext ((DiscSystem.planesMap M).toMap_pre (pickConfig i) g.1)

variable (M)

/-- Taking discs, from embedded planes with the compact-open topology to all embedded discs, is an
equivalence of fundamental groupoids. -/
theorem isEquivalence_planesMap (r : ℕ) :
    (FundamentalGroupoid.map ((DiscSystem.planesMap M).toMap r)).IsEquivalence :=
  isEquivalence_map_of_regions (DiscSystem.planesMap M)
    (fun U => ∃ χ : Surface.plane.{u} false ⟶ M, U ⊆ range (embeddedPlane χ))
    (fun _ _ h ⟨χ, hχ⟩ => ⟨χ, h.trans hχ⟩)
    (fun x => by
      obtain ⟨f, z, hz⟩ := exists_embeddedPlane_eq M x
      exact ⟨_, (isOpenEmbedding_embeddedPlane f).isOpen_range, ⟨z, hz⟩, f, subset_rfl⟩)
    fun _ hUo hd hs => overFunctor_planes hd hUo hs

/-- **The tame topology and the compact-open topology on embedded planes have equivalent fundamental
groupoids.** -/
theorem isEquivalence_map_planes (r : ℕ) :
    (FundamentalGroupoid.map (⟨TamePlanes.planes, TamePlanes.continuous_planes⟩ :
      C(TamePlanes M r, PlanesInto M r))).IsEquivalence := by
  have h1 := isEquivalence_planesMap M r
  have h2 : (FundamentalGroupoid.map (⟨TamePlanes.planes, TamePlanes.continuous_planes⟩ :
      C(TamePlanes M r, PlanesInto M r)) ⋙
        FundamentalGroupoid.map ((DiscSystem.planesMap M).toMap r)).IsEquivalence := by
    rw [← FundamentalGroupoid.map_comp]
    exact isEquivalence_smoothMap M r
  exact Functor.isEquivalence_of_comp_right _
    (FundamentalGroupoid.map ((DiscSystem.planesMap M).toMap r))

end FactorizationHomology.Bridge

end
