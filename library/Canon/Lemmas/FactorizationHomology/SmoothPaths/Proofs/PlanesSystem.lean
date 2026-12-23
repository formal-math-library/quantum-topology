/-
The system of embedded planes of a surface with the compact-open topology.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.SmoothTopological
import Canon.Lemmas.FactorizationHomology.SmoothPaths.Proofs.LoopSmoothing

/-!
# The system of embedded planes with the compact-open topology

The embedded planes of an oriented surface, with the compact-open topology, are closed under the
configurations of smaller round discs, continuously; so they form a system of discs. Single planes
in a region of a chart are continuous families of maps of the coordinate.

## Main definitions

* `FactorizationHomology.Bridge.DiscSystem.planes`, `DiscSystem.planesMap`
* `FactorizationHomology.Bridge.forgetTame`: the tame planes of a region in the compact-open
  topology.
* `FactorizationHomology.Bridge.planeFamily`: a family of maps of the coordinate as planes.
-/

open Set Function CategoryTheory Topology
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

variable {M : Surface.{u} false} {r s : ℕ} {T : Type*} [TopologicalSpace T]

/-- A continuous family of embedded planes after a tame family of embeddings of planes. -/
theorem continuous_planesInto_precomp {F : T → PlanesInto M r} (hF : Continuous F)
    {H : T → PlanesEmbedding s r} (hH : IsTame H) : Continuous fun t => (F t).precomp (H t) := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact continuous_of_const fun t => isEmptyElim t
  refine continuous_planesInto fun i => ((TamePlanes.continuous_embeddedPlane hF
    ((H t₀).index i)).comp (continuous_fst.prodMk (hH.continuous_map i))).congr fun q => ?_
  simp only [Function.comp_apply, embeddedPlane_precomp, hH.index_eq t₀ q.1]

/-- A continuous family of embedded planes after configurations of smaller discs. -/
theorem continuous_planesInto_spreadConfig {F : T → PlanesInto M r} (hF : Continuous F)
    {c : T → Canon.DiscConfiguration s r} (hc : Continuous c) :
    Continuous fun t => (F t).precomp (spreadConfig (c t)) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  let U : Set T := {t' | (c t').target = (c t).target}
  have hd : Continuous fun d : Canon.DiscConfiguration s r => (d.target, d.centre, d.scale) :=
    continuous_induced_dom
  have hU : IsOpen U := (isOpen_discrete {(c t).target}).preimage (hd.comp hc).fst
  refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_) (hU.mem_nhds rfl)
  exact continuous_planesInto_precomp (hF.comp continuous_subtype_val)
    (isTame_spreadConfig (c := fun t' : U => c t') (fun t' => t'.2)
      ((hd.comp hc).snd.fst.comp continuous_subtype_val)
      ((hd.comp hc).snd.snd.comp continuous_subtype_val))

variable (M)

/-- The embedded planes of a surface with the compact-open topology as a system of discs. -/
@[reducible]
def DiscSystem.planes : DiscSystem.{u} where
  Y r := PlanesInto M r
  pre c := ⟨fun g => g.precomp (spreadConfig c),
    continuous_planesInto_spreadConfig continuous_id continuous_const⟩
  pre_pre c d g := by
    show (g.precomp (spreadConfig d)).precomp (spreadConfig c) =
      g.precomp (spreadConfig (compConfig c d))
    rw [spreadConfig_compConfig, PlanesInto.precomp_precomp]
  pre_one g := g.precomp_spreadConfig_one
  continuous_pre := continuous_planesInto_spreadConfig continuous_snd continuous_fst

variable [BoundarylessManifold M.corners M]

/-- Taking discs, from embedded planes with the compact-open topology to all embedded discs. -/
def DiscSystem.planesMap :
    DiscSystem.Map (DiscSystem.planes M) (DiscSystem.disc (surfaceOrientation M)) where
  toMap r := embeddedDiscs M r
  toMap_pre c g := (DiscSystem.smoothMap M).toMap_pre c ⟨g⟩

/-- The single embedded planes with discs in a region, in the compact-open topology. -/
abbrev regionPlanes (V : Set M) : Set (PlanesInto M 1) :=
  (DiscSystem.planesMap M).toMap 1 ⁻¹' discsIn (surfaceOrientation M) fun _ => V

variable {M} {V : Set M}

/-- Tame planes in a region in the compact-open topology. -/
def forgetTame : C(planesIn M V, regionPlanes M V) :=
  ⟨fun g => ⟨g.1.planes, g.2⟩, (TamePlanes.continuous_planes.comp continuous_subtype_val
    ).subtype_mk _⟩

/-- A plane in a region as a point of the space of tame planes. -/
def toTame (g : regionPlanes M V) : planesIn M V :=
  ⟨⟨g.1⟩, g.2⟩

variable (χ : Surface.plane.{u} false ⟶ M) (hV : V ⊆ range (embeddedPlane χ))

include hV in
/-- Planes in a region of a chart, read in it, are a continuous family. -/
theorem isPlaneFamily_planeRead :
    IsPlaneFamily (fun _ => embeddedPlane χ ⁻¹' V)
      fun g : regionPlanes M V => planeRead χ (g.1.1 0) where
  embedding g := (isTameInto_planeRead χ hV).embedding (toTame g)
  mem g := (isTameInto_planeRead χ hV).mem (toTame g)
  continuous := (TamePlanes.continuousOn_planeRead continuous_subtype_val χ 0).comp_continuous
    continuous_id fun q => hV (embeddedPlane_mem_of_planesIn (toTame q.1).2 q.2)

variable {f : T → ℂ → ℂ}

/-- A continuous family of maps into the preimage of a region, as a family of planes in it. -/
def planeFamily (hf : IsPlaneFamily (fun _ => embeddedPlane χ ⁻¹' V) f) :
    C(T, regionPlanes M V) where
  toFun t := ⟨(singlePlane χ).precomp (singleEmbedding (f t) (hf.embedding t)), fun i z => by
    rw [Subsingleton.elim i 0]
    show embeddedPlane (((singlePlane χ).precomp
      (singleEmbedding (f t) (hf.embedding t))).1 0) (spreadDisc z) ∈ V
    exact (embeddedPlane_precomp_single χ _ _ _).symm ▸ hf.mem t _⟩
  continuous_toFun := (continuous_planesInto fun i => by
    refine ((isOpenEmbedding_embeddedPlane χ).continuous.comp hf.continuous).congr fun q => ?_
    rw [Subsingleton.elim i 0]
    exact (embeddedPlane_precomp_single χ _ _ _).symm).subtype_mk _

theorem embeddedPlane_planeFamily (hf : IsPlaneFamily (fun _ => embeddedPlane χ ⁻¹' V) f) (t : T)
    (v : ℂ) : embeddedPlane ((planeFamily χ hf t).1.1 0) v = embeddedPlane χ (f t v) :=
  embeddedPlane_precomp_single χ _ _ v

theorem regionPlanes_ext {g g' : regionPlanes M V}
    (h : ∀ v, embeddedPlane (g.1.1 0) v = embeddedPlane (g'.1.1 0) v) : g = g' :=
  Subtype.ext (planesInto_ext fun i v => by rw [Subsingleton.elim i 0]; exact h v)

end FactorizationHomology.Bridge

end
