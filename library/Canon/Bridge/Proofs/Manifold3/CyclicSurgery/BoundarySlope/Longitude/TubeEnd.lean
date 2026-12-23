/-
One end of a surface tubed between two surfaces.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.Step

/-!
# The ends of a surface tubed between two surfaces

A surface tubed between two surfaces contains each of them without the foot of the tube and the
other punctures.  An end records one of them with discs at these points, its map to the tubed
surface, a path from the base point and the loop round the foot.  The group of an end fixes a
vertex of each tree with free edges in which the loops at its punctures and at the foot do, and a
loop round a puncture is, up to a path, a loop of the tubed surface near a puncture of it.

## Main definitions

* `CyclicSurgery.TubeEnd`: an end.
* `CyclicSurgery.TubeEnd.hom`, `CyclicSurgery.TubeEnd.sideHom`: its group in the group of the
  tubed surface and in that of a side.

## Main results

* `CyclicSurgery.TubeEnd.exists_forall_smul_eq`
* `CyclicSurgery.TubeEnd.exists_loop_near_map`
-/

noncomputable section

open Set Metric Function Topology Canon MulAction
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace CyclicSurgery

/-- One of the two surfaces that a tube joins, in the tubed surface. -/
structure TubeEnd {T : ClosedOrientedManifold 2} {Q : Set T.carrier}
    (y₀ : (Qᶜ : Set T.carrier)) where
  /-- The closed surface. -/
  surface : ClosedOrientedManifold 2
  connected : ConnectedSpace surface.carrier
  /-- The punctures off the tube. -/
  punctures : Set surface.carrier
  /-- The foot of the tube. -/
  foot : surface.carrier
  foot_notMem : foot ∉ punctures
  finite : punctures.Finite
  /-- The discs at the punctures and at the foot. -/
  disc : surface.carrier → ℂ → surface.carrier
  isOpenEmbedding_disc : ∀ p ∈ insert foot punctures, IsOpenEmbedding (disc p)
  disc_zero : ∀ p ∈ insert foot punctures, disc p 0 = p
  disc_inter : ∀ p ∈ insert foot punctures, range (disc p) ∩ insert foot punctures ⊆ {p}
  disjoint_disc : ∀ p ∈ insert foot punctures, ∀ p' ∈ insert foot punctures, p ≠ p' →
    Disjoint (range (disc p)) (range (disc p'))
  /-- The map to the tubed surface. -/
  map : C(({foot}ᶜ : Set surface.carrier), T.carrier)
  map_mem : ∀ x : ({foot}ᶜ : Set surface.carrier), (x : surface.carrier) ∈ punctures → map x ∈ Q
  /-- The map off the punctures. -/
  emb : C(((insert foot punctures)ᶜ : Set surface.carrier), (Qᶜ : Set T.carrier))
  emb_eq : ∀ (x : ((insert foot punctures)ᶜ : Set surface.carrier))
    (hx : (x : surface.carrier) ∈ ({foot}ᶜ : Set surface.carrier)),
    (emb x : T.carrier) = map ⟨x, hx⟩
  /-- The base point. -/
  base : ((insert foot punctures)ᶜ : Set surface.carrier)
  /-- The path from the base point of the tubed surface. -/
  path : Path y₀ (emb base)
  /-- A piece at the foot. -/
  vertex : Piece base
    (Subtype.val ⁻¹' range (disc foot) : Set ((insert foot punctures)ᶜ : Set surface.carrier))
  /-- The loop round the foot. -/
  loop : FundamentalGroup ((insert foot punctures)ᶜ : Set surface.carrier) base
  mem_zpowers : ∀ g, g • vertex = vertex → g ∈ Subgroup.zpowers loop

namespace TubeEnd

variable {T : ClosedOrientedManifold 2} {Q : Set T.carrier} {y₀ : (Qᶜ : Set T.carrier)}
  (E : TubeEnd y₀)

/-- The group of the end. -/
abbrev group : Type :=
  FundamentalGroup ((insert E.foot E.punctures)ᶜ : Set E.surface.carrier) E.base

/-- Its group in the group of the tubed surface. -/
def hom : E.group →* FundamentalGroup (Qᶜ : Set T.carrier) y₀ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath E.path.symm).toMonoidHom.comp
    (FundamentalGroup.map E.emb E.base)

/-- The loops round the punctures, as far as a vertex of their discs. -/
def peripheral : Set E.group :=
  {c | ∃ p ∈ E.punctures, ∃ v : Piece E.base
    (Subtype.val ⁻¹' range (E.disc p) : Set ((insert E.foot E.punctures)ᶜ : Set E.surface.carrier)),
    c • v = v}

/-- The end with the foot filled. -/
def fillIncl :
    C(((insert E.foot E.punctures)ᶜ : Set E.surface.carrier),
      (E.puncturesᶜ : Set E.surface.carrier)) :=
  ContinuousMap.inclusion (compl_subset_compl.2 (subset_insert _ _))

theorem surjective_map_fillIncl : Surjective (FundamentalGroup.map E.fillIncl E.base) :=
  have := E.connected
  surjective_map_of_subset (E.finite.insert _) (subset_insert _ _) E.base

/-- **An end is indecomposable with respect to its punctures and its foot.** -/
theorem exists_forall_smul_eq (Y : Type) [MulAction E.group Y] (S : SimpleGraph Y)
    (hS : TreeAction.IsFreeOnEdges E.group S)
    (hell : ∀ b ∈ insert E.loop E.peripheral, ∃ y : Y, b • y = y) :
    ∃ y : Y, ∀ b : E.group, b • y = y :=
  have := E.connected
  exists_forall_smul_eq_of_tube (a := E.foot) (b := E.foot) (P := E.punctures)
    (E.finite.insert _) (by rw [insert_eq_of_mem (mem_insert _ _)]) E.disc E.isOpenEmbedding_disc
    E.disc_zero E.disc_inter E.disjoint_disc E.base E.mem_zpowers E.mem_zpowers Y S hS
    fun c hc => hell c (by rwa [insert_eq_of_mem (mem_insert _ _)] at hc)

/-- A loop round a puncture is a loop of the tubed surface near its image, up to a path. -/
theorem exists_loop_near_map {p : E.surface.carrier} (hp : p ∈ E.punctures) {c : E.group}
    (hc : ∃ v : Piece E.base
      (Subtype.val ⁻¹' range (E.disc p) : Set ((insert E.foot E.punctures)ᶜ : Set E.surface.carrier)),
      c • v = v) {W : Set T.carrier}
    (hW : W ∈ 𝓝 (E.map ⟨p, fun h => E.foot_notMem (mem_singleton_iff.1 h ▸ hp)⟩)) :
    ∃ (x : (Qᶜ : Set T.carrier)) (q : Quotient y₀ x) (l : Path x x),
      (∀ t, (l t : T.carrier) ∈ W) ∧ (E.hom c)⁻¹.toPath.trans q = q.trans (qmk l) := by
  obtain ⟨x, q, l, hl, hq⟩ := exists_loop_near (subset_insert _ _) E.disc E.isOpenEmbedding_disc
    E.disc_zero E.disc_inter hp hc (W := Subtype.val '' (E.map ⁻¹' W))
    ((isOpen_compl_singleton).isOpenMap_subtype_val.image_mem_nhds
      (E.map.continuous.continuousAt.preimage_mem_nhds hW))
  refine ⟨E.emb x, (qmk E.path).trans (q.map E.emb), l.map E.emb.continuous, fun t => ?_, ?_⟩
  · obtain ⟨y, hy, hyl⟩ := hl t
    show (E.emb (l t) : T.carrier) ∈ W
    rw [E.emb_eq (l t) (hyl ▸ y.2), show (⟨(l t : E.surface.carrier), hyl ▸ y.2⟩ :
      ({E.foot}ᶜ : Set E.surface.carrier)) = y from Subtype.ext hyl.symm]
    exact hy
  · have h := congrArg (fun r => r.map E.emb) hq
    simp only [quotient_map_trans] at h
    rw [Path.Homotopic.Quotient.mk_map, ← map_inv, hom, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
      Path.symm_symm]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm]
    rw [← Path.Homotopic.Quotient.trans_assoc (qmk E.path).symm (qmk E.path),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    exact congrArg (Path.Homotopic.Quotient.trans (qmk E.path)) h

section Side

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  (L : LevelSide T Q N)

/-- The group of the end in the group of a side of the tubed surface. -/
def sideHom : E.group →* FundamentalGroup L.side (L.inclusion y₀) :=
  (FundamentalGroup.map L.inclusion y₀).comp E.hom

/-- Each puncture has a loop that lives in the side. -/
def IsAlive : Prop :=
  ∀ p ∈ E.punctures, ∃ c : E.group, (∃ v : Piece E.base
    (Subtype.val ⁻¹' range (E.disc p) : Set ((insert E.foot E.punctures)ᶜ : Set E.surface.carrier)),
    c • v = v) ∧ E.sideHom L c ≠ 1

end Side

end TubeEnd

end CyclicSurgery

end
