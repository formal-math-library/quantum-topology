/-
The labelled disc system of a plane system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.EraseSideless
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Gaps
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Sideless
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Slots
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.StripPairs
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.UpperBall
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.UpperFaces
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.StateMap

/-!
# The labelled disc system of a plane system

The edges of a plane system are the slots of a code with the state map of the code: the face walk,
the gaps at the bands, the circles below and the nodes joined along bands above.  The discs over
faces without collars carry no slot and are bumps, so they are left out; the other discs have two
edges or more and no monogon, and their lower balls lie in lower polyhedra.  Their gaps are gaps
of the plane system between the same slots.

## Main results

* `SkeinStructure.Guts.StateMap.lo_eq_and_sameBlock_iff`
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.slotFace_eq_iff`
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.exists_labels`
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.exists_labels_of_slotCollars`
-/

open Set Topology Metric Manifold3 Equiv Equiv.Perm
open scoped Manifold

noncomputable section

namespace SkeinStructure.Guts

open DiscSystem

/-- **One circle and one piece are one side of a circle.** -/
theorem StateMap.lo_eq_and_sameBlock_iff {U : Canon.UnorientedDiagram} (hU : U.IsPlanar)
    (x y : StateMap.Slot U) :
    lo U x = lo U y ∧ SameBlock (faceWalk U) (across U) x y ↔ U.side x.1 = U.side y.1 := by
  rw [sameBlock_iff_pieces, ← sameCycle_nextOnSide_iff x y,
    ← sameCycle_inv (f := nextOnSide U), ← faceWalk_mul_across]
  exact (Setoid.ext_iff.1 (isPrimed hU).vertices x y).symm

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m} {S V : Type*}
  {slot : (Σ i, Fin (D.sides i)) ≃ S} {down : Fin m → Bool} {lo : S → V} {next : Perm S}
  {across : S → S} {up : S → S → Prop}

/-- A labelled disc with an edge has two. -/
theorem IsLabelled.two_le_sides (h : IsLabelled D slot down lo next across up) {i : Fin m}
    (hi : 0 < D.sides i) : 2 ≤ D.sides i := by
  by_contra hne
  have : Subsingleton (Fin (D.sides i)) := Fin.subsingleton_iff_le_one.2 (by omega)
  refine h.lo_next_ne (slot ⟨i, ⟨0, hi⟩⟩) (congrArg lo ?_)
  rcases h.next_slot i with hn | hn
  · rw [hn, Subsingleton.elim (finRotate _ (⟨0, hi⟩ : Fin (D.sides i))) ⟨0, hi⟩]
  · have h' := hn ⟨0, hi⟩
    rwa [Subsingleton.elim (finRotate _ (⟨0, hi⟩ : Fin (D.sides i))) ⟨0, hi⟩] at h'

end DiscSystem

end SkeinStructure.Guts

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.DiscSystem
  SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {r R : ℝ} {S : X.StateDiscs}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {Y : Type} [TopologicalSpace Y] {π : Y → E}
  {m : ℕ}
  {Ds : SkeinStructure.Guts.DiscSystem
    (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))) m}
  {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}

/-- **The lower faces of a plane system**: two slots have their edges on one face of sides `true`
just when they are at one circle in one piece. -/
theorem IsPlaneSystem.slotFace_eq_iff
    (hPS : X.IsPlaneSystem (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face)
    (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos))
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
    (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R) (hclearNhd : Eᶜ ⊆ X.clearNhd)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    (hfr : frontier (X.underBody r R 0) ⊆
      S.canSurface (1 / 4) one_pos ∪ X.plugs r ∪ ⋃ K, ⋃ (_ : X.IsFace K), X.levelSet K r R 0)
    {U : Canon.UnorientedDiagram} (hU : U.IsPlanar)
    (d : StateMap.Slot U ≃ D.crossings × Bool)
    (j : StateMap.Slot U → Fin S.count) (hj : ∀ y, X.nearCorner (d y) ∈ S.circle (j y))
    (hside : ∀ y z K K', X.IsFace K → X.IsFace K' → d y ∈ X.sideSet K → d z ∈ X.sideSet K' →
      ∀ a ∈ K, ∀ b ∈ K', U.side y.1 = U.side z.1 ↔
        j y = j z ∧ (a ∈ S.openDisc (j y) ↔ b ∈ S.openDisc (j y)))
    (slot : (Σ i, Fin (Ds.sides i)) ≃ StateMap.Slot U)
    (hmem : ∀ p, d (slot p) ∈ X.sideSet (face p.1))
    (hpt : ∀ p t, ∃ z ∈ Ds.edgeArc p.1 p.2,
      (π (Ds.slab p.1 (z, t)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv
        (X.levelMap (face p.1) r (slabLevel t) (X.nearCorner (d (slot p))))) :
    ∀ x y, Ds.slotFace slot (fun _ => true) x = Ds.slotFace slot (fun _ => true) y ↔
      StateMap.lo U x = StateMap.lo U y ∧
        SameBlock (StateMap.faceWalk U) (StateMap.across U) x y := by
  intro x y
  have hd : ∀ x, d x ∈ X.sideSet (face (slot.symm x).1) := fun x => by
    have := hmem (slot.symm x)
    rwa [slot.apply_symm_apply] at this
  obtain ⟨zx, hzx, hx⟩ := hpt (slot.symm x) 1
  obtain ⟨zy, hzy, hy⟩ := hpt (slot.symm y) 1
  rw [slot.apply_symm_apply] at hx hy
  have hoff : ∀ i, face i ⊆ X.stateCurvesᶜ := fun i q hq hq' =>
    (hPS.isFace i).subset_compl hq (Or.inl hq')
  obtain ⟨a, ha⟩ := (hPS.isFace (slot.symm x).1).isConnected.nonempty
  obtain ⟨b, hb⟩ := (hPS.isFace (slot.symm y).1).isConnected.nonempty
  refine (hPS.edgeFace_eq_iff_of_corner hπ hr hR hE hround hfr hF hclearNhd (hd x) (hd y) hzx
    hzy hx hy (hj x) (hj y)).trans ?_
  rw [StateMap.lo_eq_and_sameBlock_iff hU,
    S.subset_openDisc_iff _ (hPS.isFace _).isConnected.isPreconnected (hoff _) ha,
    S.subset_openDisc_iff _ (hPS.isFace _).isConnected.isPreconnected (hoff _) hb]
  exact (hside x y _ _ (hPS.isFace _) (hPS.isFace _) (hd x) (hd y) a ha b hb).symm

/-- **The labelled system of a plane system.**  Given the dictionary between the slots of a planar
adequate code and the collars, and one node along each upper face, the discs of the faces with
collars make a disc system without monogons labelled by all slots, with the upper ball apart from
the lower balls, each of which is a lower ball of the plane system inside a lower polyhedron. -/
theorem IsPlaneSystem.exists_labels
    (hPS : X.IsPlaneSystem (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face)
    (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos))
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
    (hX : Guts.IsPared
      (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))))
    (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R)
    (hclear : Disjoint (frontier E) (Knot.stereoInv '' X.clearSet))
    (hclearNhd : Eᶜ ⊆ X.clearNhd)
    (hbox : ∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) bandProfile
      fun s => -bandProfile s)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    (hfr : frontier (X.underBody r R 0) ⊆
      S.canSurface (1 / 4) one_pos ∪ X.plugs r ∪ ⋃ K, ⋃ (_ : X.IsFace K), X.levelSet K r R 0)
    (hcol : X.HasColumns E R) {P : Diagram.PD} {o : P.Orientation} (h : P.Presents o D)
    (hc : P.IsConnected) {U : Canon.UnorientedDiagram} (hU : U.IsPlanar) (hA : U.IsAAdequate)
    (d : StateMap.Slot U ≃ D.crossings × Bool)
    (hnext : ∀ K, X.IsFace K → ∀ y, d y ∈ X.sideSet K →
      d (StateMap.faceWalk U y) ∈ X.sideSet K ∧
        X.nearCorner (d (StateMap.faceWalk U y)) ∈
          connectedComponentIn (frontier K \ X.window K) (X.farCorner (d y)))
    (j : StateMap.Slot U → Fin S.count) (hj : ∀ y, X.nearCorner (d y) ∈ S.circle (j y))
    (hside : ∀ y z K K', X.IsFace K → X.IsFace K' → d y ∈ X.sideSet K → d z ∈ X.sideSet K' →
      ∀ a ∈ K, ∀ b ∈ K', U.side y.1 = U.side z.1 ↔
        j y = j z ∧ (a ∈ S.openDisc (j y) ↔ b ∈ S.openDisc (j y)))
    (hupper : ∀ slot : (Σ i, Fin (Ds.sides i)) ≃ StateMap.Slot U,
      (∀ p, d (slot p) ∈ X.sideSet (face p.1)) →
      (∀ p t, ∃ z ∈ Ds.edgeArc p.1 p.2,
        (π (Ds.slab p.1 (z, t)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv
          (X.levelMap (face p.1) r (slabLevel t) (X.nearCorner (d (slot p))))) →
      ∀ x y, Ds.slotFace slot (fun _ => false) x = Ds.slotFace slot (fun _ => false) y →
        (SimpleGraph.fromRel fun u v =>
          ∃ a, u = StateMap.node U a ∧ v = StateMap.parent U a).Reachable
            (StateMap.node U x) (StateMap.node U y)) :
    ∃ (m' : ℕ) (D' : SkeinStructure.Guts.DiscSystem
        (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))) m')
      (slot : (Σ i, Fin (D'.sides i)) ≃ StateMap.Slot U)
      (up : StateMap.Slot U → StateMap.Slot U → Prop) (ι : Fin m' → Fin m),
      IsLabelled D' slot (fun _ => true) (StateMap.lo U) (StateMap.faceWalk U)
        (StateMap.across U) up ∧
      (∀ x y, up x y → (SimpleGraph.fromRel fun u v =>
        ∃ a, u = StateMap.node U a ∧ v = StateMap.parent U a).Reachable
          (StateMap.node U x) (StateMap.node U y)) ∧
      (∀ i i', D'.sideBall i true ≠ D'.sideBall i' false) ∧
      (∀ i i', D'.sideBall i false = D'.sideBall i' false) ∧
      D'.HasNoMonogon ∧
      (∀ i, ∃ Lp ∈ Knot.lowerPolyhedra hF hE hπ, D'.sideBall i true ⊆ Lp) ∧
      Ds.cut ⊆ D'.cut ∧ Function.Injective ι ∧ (∀ i, D'.slab i = Ds.slab (ι i)) ∧
      (∀ x, d x ∈ X.sideSet (face (ι (slot.symm x).1))) ∧
      (∀ i, D'.sideBall i true = Ds.sideBall (ι i) true) ∧
      ∃ slot₀ : (Σ i, Fin (Ds.sides i)) ≃ StateMap.Slot U,
        (∀ p, d (slot₀ p) ∈ X.sideSet (face p.1)) ∧
        (∀ p t, ∃ z ∈ Ds.edgeArc p.1 p.2,
          (π (Ds.slab p.1 (z, t)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv
            (X.levelMap (face p.1) r (slabLevel t) (X.nearCorner (d (slot₀ p))))) ∧
        ∀ p, ∃ p₀, slot p = slot₀ p₀ ∧ slot (D'.nextSlot p) = slot₀ (Ds.nextSlot p₀) ∧
          ∀ b u, D'.side p.1 b (D'.gapArc p.1 p.2 u) =
            Ds.side p₀.1 b (Ds.gapArc p₀.1 p₀.2 u) := by
  have := hX.t2Space
  obtain ⟨slot, hmem, hpt, hnext'⟩ := hPS.exists_slot
    (continuous_subtype_val.comp hπ.2.2.1) S (fun _ => Iff.rfl) hR hr h hc d
    (StateMap.faceWalk U) hnext
  have hd : ∀ x, d x ∈ X.sideSet (face (slot.symm x).1) := fun x => by
    have := hmem (slot.symm x)
    rwa [slot.apply_symm_apply] at this
  have hL : IsLabelled Ds slot (fun _ => true) (StateMap.lo U) (StateMap.faceWalk U)
      (StateMap.across U) fun x y => (SimpleGraph.fromRel fun u v =>
        ∃ a, u = StateMap.node U a ∧ v = StateMap.parent U a).Reachable
          (StateMap.node U x) (StateMap.node U y) :=
    ⟨hnext', StateMap.lo_faceWalk_ne hA, fun x => (StateMap.lo_faceWalk x).symm,
      StateMap.lo_faceWalk_across,
      hPS.slotFace_eq_iff hF hE hπ hr hR hclearNhd hround hfr hU d j hj hside slot hmem hpt,
      fun x y e => .rel _ _ (hupper slot hmem hpt x y e),
      fun x y => hPS.edgeFace_ne hE hround hπ hr hR hfr _ _⟩
  have hbump : ∀ i, Ds.sides i = 0 → Ds.IsBump i true := fun i hi => by
    refine hPS.isBump_of_sideSet_eq_empty hE hround hπ hr hR hfr h hc
      (eq_empty_of_forall_notMem fun k hk => ?_)
    have hk' := hd (d.symm k)
    rw [d.apply_symm_apply] at hk'
    have e := hPS.injective ((hPS.isFace i).eq_of_mem_sideSet (hPS.isFace _) hk hk')
    have := (slot.symm (d.symm k)).2.pos
    rw [← e, hi] at this
    exact lt_irrefl _ this
  obtain ⟨m', D', slot', ι, hL', hpos, hsep, hone, hcut, hι, hslab, hslot, hball, hgap, hnear⟩ :=
    IsLabelled.exists_erase_sideless hX.isManifold true m Ds slot hL hbump
      (hPS.sideBall_ne hE hround hπ hr hR hfr) (hPS.sideBall_false_eq hπ hr hR hcol)
      (hPS.gapArc_notMem_connectedComponentIn hF hE hπ hX hr hR hclear hround)
  refine ⟨m', D', slot', _, ι, hL', fun x y e => e, hsep, hone,
    D'.hasNoMonogon_of_gaps hX (fun i => hL'.two_le_sides (hpos i)) hgap, fun i => ?_, hcut, hι,
    hslab, fun x => by rw [hslot]; exact hd x, hball, slot, hmem, hpt, hnear⟩
  rw [hball]
  have hk := hd (slot' ⟨i, ⟨0, hpos i⟩⟩)
  rw [← hslot, slot'.symm_apply_apply] at hk
  exact hPS.exists_lowerPolyhedra_sideBall hE hround hπ hr hR hfr hF hbox hk

/-- The circle and the side of a circle of a slot in the dictionary. -/
theorem SlotCollars.exists_circle_side {P : Diagram.PD} {o : P.Orientation}
    (C : SlotCollars S o) (hU : (P.toLinkDiagram o).toUnorientedDiagram.IsPlanar) :
    ∃ j : StateMap.Slot (P.toLinkDiagram o).toUnorientedDiagram → Fin S.count,
      (∀ y, X.nearCorner (C.toCollar y) ∈ S.circle (j y)) ∧
      ∀ y z K K', X.IsFace K → X.IsFace K' → C.toCollar y ∈ X.sideSet K →
        C.toCollar z ∈ X.sideSet K' → ∀ a ∈ K, ∀ b ∈ K',
        ((P.toLinkDiagram o).toUnorientedDiagram.side y.1 =
            (P.toLinkDiagram o).toUnorientedDiagram.side z.1 ↔
          j y = j z ∧ (a ∈ S.openDisc (j y) ↔ b ∈ S.openDisc (j y))) := by
  have h1 : ∀ e : Bool, |StripFigure.sign e| = 1 := fun e => by
    cases e <;> simp [StripFigure.sign]
  have hcurve : ∀ k, X.nearCorner k ∈ ⋃ l, S.circle l := fun k => S.iUnion_eq.ge
    ((X.stripPlane_mem_stateCurves_iff_of_mem k.1 (p := StripFigure.sign k.2)
      (t := StripFigure.sign k.2 * (3 / 2)) (by rw [h1]; norm_num)
      (by rw [abs_mul, h1]; norm_num)).2 (h1 _))
  choose j hj using fun y => mem_iUnion.1 (hcurve (C.toCollar y))
  refine ⟨j, hj, fun y z K K' hK hK' hy hz a ha b hb => ?_⟩
  rw [← StateMap.lo_eq_and_sameBlock_iff hU, C.lo_eq_iff (hj y) (hj z), sameBlock_iff_pieces,
    ← C.region_iff hK hK' y z hy hz a ha b hb]
  refine and_congr_right fun hjj => ?_
  have hoff : ∀ {K}, X.IsFace K → K ⊆ X.stateCurvesᶜ := fun hK q hq hq' =>
    hK.subset_compl hq (Or.inl hq')
  rw [S.connectedComponentIn_eq_iff_of_circle (j y) hK.isConnected.isPreconnected
    hK'.isConnected.isPreconnected (hoff hK) (hoff hK') ha hb
    (frontier_subset_closure (hK.endPoint_mem_frontier hy (abs_le.1 (h1 _).le))) (hj y)
    (frontier_subset_closure (hK'.endPoint_mem_frontier hz (abs_le.1 (h1 _).le))) (hjj ▸ hj z),
    S.subset_openDisc_iff _ hK.isConnected.isPreconnected (hoff hK) ha,
    S.subset_openDisc_iff _ hK'.isConnected.isPreconnected (hoff hK') hb]

/-- **The labelled system of a plane system over the dictionary of slots and collars.** -/
theorem IsPlaneSystem.exists_labels_of_slotCollars
    (hPS : X.IsPlaneSystem (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face)
    (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos))
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
    (hX : Guts.IsPared
      (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))))
    (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R) (hdeep : S.IsDeep R)
    (hclear : Disjoint (frontier E) (Knot.stereoInv '' X.clearSet))
    (hclearNhd : Eᶜ ⊆ X.clearNhd)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    (hfr : frontier (X.underBody r R 0) ⊆
      S.canSurface (1 / 4) one_pos ∪ X.plugs r ∪ ⋃ K, ⋃ (_ : X.IsFace K), X.levelSet K r R 0)
    (hcol : X.HasColumns E R)
    (hflat : ∀ i ρ, (∀ x : D.crossings, D i ρ ∉ X.box x '' square) → L i ρ = lift (D i ρ) 0)
    (hbox : ∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) bandProfile
      fun u => -bandProfile u)
    {P : Diagram.PD} {o : P.Orientation} (h : P.Presents o D) (hc : P.IsConnected)
    (hU : (P.toLinkDiagram o).toUnorientedDiagram.IsPlanar)
    (hA : (P.toLinkDiagram o).toUnorientedDiagram.IsAAdequate) (C : SlotCollars S o)
    {ν : Set (EuclideanSpace ℝ (Fin 2)) → Fin S.count →
      Quotient (SameCycle.setoid (StateMap.facePerm (P.toLinkDiagram o).toUnorientedDiagram)) ×
        (P.toLinkDiagram o).toUnorientedDiagram.Side}
    (hν : ∀ K, X.IsFace K → ∀ j,
      (∀ y, C.toCollar y ∈ X.sideSet K → X.nearCorner (C.toCollar y) ∈ S.circle j →
        ν K j = StateMap.node _ y) ∧
      (∀ y, C.toCollar y ∈ X.sideSet K → X.farCorner (C.toCollar y) ∈ S.circle j →
        ν K j = StateMap.node _ (StateMap.faceWalk _ y)) ∧
      ∀ x b, X.boxPlane x (2 * StripFigure.sign b, 0) ∈ K →
        X.boxPlane x (StripFigure.sign b, 0) ∈ S.circle j →
        ν K j = StateMap.parent _ (C.toCollar.symm (x, !b))) :
    ∃ (m' : ℕ) (D' : SkeinStructure.Guts.DiscSystem
        (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))) m')
      (slot : (Σ i, Fin (D'.sides i)) ≃ StateMap.Slot (P.toLinkDiagram o).toUnorientedDiagram)
      (up : StateMap.Slot (P.toLinkDiagram o).toUnorientedDiagram →
        StateMap.Slot (P.toLinkDiagram o).toUnorientedDiagram → Prop) (ι : Fin m' → Fin m),
      IsLabelled D' slot (fun _ => true) (StateMap.lo _) (StateMap.faceWalk _)
        (StateMap.across _) up ∧
      (∀ x y, up x y → (SimpleGraph.fromRel fun u v =>
        ∃ a, u = StateMap.node _ a ∧ v = StateMap.parent _ a).Reachable
          (StateMap.node _ x) (StateMap.node _ y)) ∧
      (∀ i i', D'.sideBall i true ≠ D'.sideBall i' false) ∧
      (∀ i i', D'.sideBall i false = D'.sideBall i' false) ∧
      D'.HasNoMonogon ∧
      (∀ i, ∃ Lp ∈ Knot.lowerPolyhedra hF hE hπ, D'.sideBall i true ⊆ Lp) ∧
      Ds.cut ⊆ D'.cut ∧ Function.Injective ι ∧ (∀ i, D'.slab i = Ds.slab (ι i)) ∧
      (∀ x, C.toCollar x ∈ X.sideSet (face (ι (slot.symm x).1))) ∧
      (∀ i, D'.sideBall i true = Ds.sideBall (ι i) true) ∧
      ∃ slot₀ : (Σ i, Fin (Ds.sides i)) ≃ StateMap.Slot (P.toLinkDiagram o).toUnorientedDiagram,
        (∀ p, C.toCollar (slot₀ p) ∈ X.sideSet (face p.1)) ∧
        (∀ p t, ∃ z ∈ Ds.edgeArc p.1 p.2,
          (π (Ds.slab p.1 (z, t)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv
            (X.levelMap (face p.1) r (slabLevel t) (X.nearCorner (C.toCollar (slot₀ p))))) ∧
        ∀ p, ∃ p₀, slot p = slot₀ p₀ ∧ slot (D'.nextSlot p) = slot₀ (Ds.nextSlot p₀) ∧
          ∀ b u, D'.side p.1 b (D'.gapArc p.1 p.2 u) =
            Ds.side p₀.1 b (Ds.gapArc p₀.1 p₀.2 u) := by
  obtain ⟨j, hj, hside⟩ := C.exists_circle_side hU
  exact hPS.exists_labels hF hE hπ hX hr hR hclear hclearNhd hbox hround hfr hcol h hc hU hA C.toCollar
    C.hasNext j hj hside fun slot hmem hpt x y =>
      hPS.reachable_of_upperFace_eq hE hround hπ hr hR hdeep hfr hflat hbox h hc hν slot hmem hpt
        x y

end SkeinStructure.StateSurface.BoxSystem

end
