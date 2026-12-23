/-
Placing tangle diagrams into the holes of a planar arc diagram: the result exists, is unique up
to renumbering and depends only on the diagrams drawn by the pieces.
-/
import Canon.BarNatan.TangleAct
import Canon.Lemmas.BarNatan.RegionSubstClass
import Canon.Lemmas.BarNatan.RegionSubstExists
import Canon.Lemmas.BarNatan.RegionSubstUnique
import Canon.Lemmas.BarNatan.RegionSubstUnit
import Canon.Lemmas.BarNatan.PlanarRadial
import Canon.Lemmas.BarNatan.TangleActRegions
import Canon.Lemmas.BarNatan.UnorientedRenaming

/-!
# Tangle diagrams in the holes of a planar arc diagram

The relation `BarNatan.PlanarArcCode.IsPlacement` says that a record of a tangle diagram is the
result of placing records of tangle diagrams into the holes of a record of a planar arc diagram.
This file shows that a result always exists, that it is determined up to the numbering of its
closed curves and regions, that it does not depend on the record of the planar arc diagram, that
pieces which are records of the same diagrams give records of one diagram, and that a radial
diagram gives the diagram in its hole back.  Forgetting the directions of oriented diagrams turns
`BarNatan.OrientedPlanarArcCode.IsActOriented` into this relation.

## Main results

* `BarNatan.TangleDiagram.Iso.refl`, `BarNatan.TangleDiagram.Iso.symm`,
  `BarNatan.TangleDiagram.Iso.trans`: being records of one tangle diagram is an equivalence
  relation.
* `BarNatan.OrientedTangleDiagram.Iso.toTangleDiagram`: records of one oriented tangle diagram
  are, without the directions, records of one tangle diagram.
* `BarNatan.PlanarArcCode.exists_isPlacement`: a result exists.
* `BarNatan.PlanarArcCode.IsPlacement.iso`: two results are records of one diagram.
* `BarNatan.PlanarArcCode.IsPlacement.of_iso`: the result does not depend on the record of the
  planar arc diagram.
* `BarNatan.PlanarArcCode.IsPlacement.iso_congr`: records of the same pieces give records of the
  same result.
* `BarNatan.PlanarArcCode.IsPlacement.radial`: a radial diagram gives the diagram in its hole back.
* `BarNatan.PlanarArcCode.IsPlacement.outside`: single crossings placed into the holes of the planar
  arc diagram that a tangle diagram is outside its crossings give the tangle diagram back.
* `BarNatan.OrientedPlanarArcCode.IsActOriented.isPlacement`: the result of placing oriented
  diagrams is, without the directions, the result of placing the diagrams without directions.
-/

namespace BarNatan

open ArcDiagram

namespace TangleDiagram

variable {k : ℕ}

/-- A record of a tangle diagram is a record of the same diagram as itself. -/
theorem Iso.refl (T : TangleDiagram k) : T.Iso T :=
  ⟨Equiv.refl _, fun _ => 0, Equiv.refl _, Equiv.refl _,
    fun x => by rw [relabel_refl_zero, relabel_refl_zero],
    fun c => by
      rw [show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false from by decide, Bool.bne_false]
      rfl,
    fun x => by rw [relabel_refl_zero]; rfl, rfl,
    fun l => (congrFun Sym2.map_id' (T.sides l)).symm⟩

/-- Being records of one tangle diagram is symmetric. -/
theorem Iso.symm {T T' : TangleDiagram k} (h : T.Iso T') : T'.Iso T := by
  obtain ⟨e, r, eL, eR, hpair, hodd, hregion, hbase, hsides⟩ := h
  refine ⟨e.symm, fun c => -r (e.symm c), eL.symm, eR.symm, fun x => ?_, fun c => ?_, fun x => ?_,
    ?_, fun l => ?_⟩
  · have h1 := hpair (relabel e.symm (fun c => -r (e.symm c)) x)
    rw [relabel_relabel_symm] at h1
    rw [h1, relabel_symm_relabel]
  · have h1 := hodd (e.symm c)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    have key : ∀ (ρ : Fin 4) (a : Bool),
        a = ((a != decide (ρ = 1 ∨ ρ = 3)) != decide (-ρ = 1 ∨ -ρ = 3)) := by decide
    exact key _ _
  · have h1 := hregion (relabel e.symm (fun c => -r (e.symm c)) x)
    rw [relabel_relabel_symm] at h1
    rw [h1, Equiv.symm_apply_apply]
  · rw [hbase, Equiv.symm_apply_apply]
  · have h1 := hsides (eL.symm l)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, Sym2.map_map]
    simp

/-- Being records of one tangle diagram is transitive. -/
theorem Iso.trans {T T' T'' : TangleDiagram k} (h : T.Iso T') (h' : T'.Iso T'') : T.Iso T'' := by
  obtain ⟨e, r, eL, eR, hpair, hodd, hregion, hbase, hsides⟩ := h
  obtain ⟨e', r', eL', eR', hpair', hodd', hregion', hbase', hsides'⟩ := h'
  refine ⟨e.trans e', fun c => r c + r' (e c), eL.trans eL', eR.trans eR', fun x => ?_,
    fun c => ?_, fun x => ?_, ?_, fun l => ?_⟩
  · rw [relabel_trans, relabel_trans, hpair', hpair]
  · change T''.oddOver (e' (e c)) = _
    rw [hodd', hodd]
    have key : ∀ (ρ ρ' : Fin 4) (a : Bool),
        ((a != decide (ρ = 1 ∨ ρ = 3)) != decide (ρ' = 1 ∨ ρ' = 3)) =
          (a != decide (ρ + ρ' = 1 ∨ ρ + ρ' = 3)) := by decide
    exact key _ _ _
  · rw [relabel_trans, hregion', hregion]
    rfl
  · rw [hbase', hbase]
    rfl
  · change T''.sides (eL' (eL l)) = _
    rw [hsides', hsides, Sym2.map_map]
    rfl

/-- Records of one tangle diagram have the same number of crossings. -/
theorem Iso.numCrossings_eq {T T' : TangleDiagram k} (h : T.Iso T') :
    T.numCrossings = T'.numCrossings := by
  obtain ⟨e, -⟩ := h
  simpa using Fintype.card_congr e

/-- Records of one tangle diagram have the same number of closed curves without crossings. -/
theorem Iso.loops_eq {T T' : TangleDiagram k} (h : T.Iso T') : T.arcs.loops = T'.arcs.loops := by
  obtain ⟨-, -, eL, -⟩ := h
  simpa using Fintype.card_congr eL

/-- Records of one tangle diagram have the same number of regions. -/
theorem Iso.regions_eq {T T' : TangleDiagram k} (h : T.Iso T') : T.regions = T'.regions := by
  obtain ⟨-, -, -, eR, -⟩ := h
  simpa using Fintype.card_congr eR

/-- Records of one planar arc diagram give, with the same crossings, records of one tangle
diagram. -/
theorem ofOutside_iso {n : ℕ} {F F' : PlanarArcCode (Fin n) (fun _ => 4) k}
    (oddOver : Fin n → Bool) (h : F.Iso F') :
    (ofOutside F oddOver).Iso (ofOutside F' oddOver) := by
  obtain ⟨eL, eR, hpair, hregion, hbase, hsides⟩ := h
  have hrel : ∀ x : ArcEnd (Fin n) (fun _ => 4) k,
      relabel (Equiv.refl (Fin n)) (fun _ => 0) x = x := relabel_refl_zero
  refine ⟨Equiv.refl (Fin n), fun _ => 0, eL, eR, fun x => ?_, fun c => ?_, fun x => ?_,
    hbase none, hsides⟩
  · exact (congrArg _ (hrel x)).trans ((hpair x).trans (hrel _).symm)
  · rw [show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false from by decide, Bool.bne_false]
    rfl
  · exact (congrArg _ (hrel x)).trans (hregion x)

/-- A tangle diagram is the diagram with its crossings that is, outside small disks around
them, the planar arc diagram outside its crossings. -/
theorem ofOutside_outside (T : TangleDiagram k) : ofOutside T.outside T.oddOver = T :=
  rfl

/-- The relabelling along a renumbering of the crossings that is made of two namings of the
crossings, read on the marked points. -/
theorem relabel_symm_trans {κ : Type} {n n' : ℕ} (τ : κ ≃ Fin n) (τ' : κ ≃ Fin n')
    (x : ArcEnd (Fin n) (fun _ => 4) k) :
    relabel (τ.symm.trans τ') (fun _ => 0) x =
      reindexEnd (ks := fun _ => 4) τ' (reindexEndSymm (ks := fun _ => 4) τ x) := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · change (Sum.inr ⟨τ' (τ.symm c), p + 0⟩ : ArcEnd (Fin n') (fun _ => 4) k) = _
    rw [add_zero]
    rfl

end TangleDiagram

namespace OrientedTangleDiagram

variable {s : List Bool}

/-- Records of one oriented tangle diagram are, without the directions, records of one tangle
diagram. -/
theorem Iso.toTangleDiagram {T T' : OrientedTangleDiagram s} (h : T.Iso T') :
    T.toTangleDiagram.Iso T'.toTangleDiagram := by
  obtain ⟨e, r, eL, eR, hpair, hodd, -, hregion, hbase, hsides, -⟩ := h
  exact ⟨e, r, eL, eR, hpair, hodd, hregion, hbase, hsides⟩

end OrientedTangleDiagram

namespace PlanarArcCode

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}

/-- **Placing tangle diagrams into the holes of a planar arc diagram always has a result.** -/
theorem exists_isPlacement (D : PlanarArcCode (Fin d) ks k) (T : ∀ i, TangleDiagram (ks i)) :
    ∃ U, D.IsPlacement T U := by
  obtain ⟨F, hF⟩ := D.exists_isSubst (fun i => (T i).outside) finSigmaFinEquiv
  exact ⟨_, F, hF, rfl⟩

/-- The crossings of the result are the crossings of the pieces. -/
theorem IsPlacement.numCrossings_eq {D : PlanarArcCode (Fin d) ks k} {T : ∀ i, TangleDiagram (ks i)}
    {U : TangleDiagram k} (h : D.IsPlacement T U) : U.numCrossings = ∑ i, (T i).numCrossings := by
  obtain ⟨F, -, rfl⟩ := h
  rfl

/-- Two results of placing tangle diagrams into the holes of a planar arc diagram are records of
one tangle diagram. -/
theorem IsPlacement.iso {D : PlanarArcCode (Fin d) ks k} {T : ∀ i, TangleDiagram (ks i)}
    {U U' : TangleDiagram k} (h : D.IsPlacement T U) (h' : D.IsPlacement T U') : U.Iso U' := by
  obtain ⟨F, hF, rfl⟩ := h
  obtain ⟨F', hF', rfl⟩ := h'
  exact TangleDiagram.ofOutside_iso _ (hF.iso hF')

/-- The result of placing tangle diagrams into the holes of a planar arc diagram does not depend
on the record of the planar arc diagram. -/
theorem IsPlacement.of_iso {D D' : PlanarArcCode (Fin d) ks k} {T : ∀ i, TangleDiagram (ks i)}
    {U : TangleDiagram k} (hD : D.Iso D') (h : D.IsPlacement T U) : D'.IsPlacement T U := by
  obtain ⟨F, hF, rfl⟩ := h
  exact ⟨F, hF.of_iso hD (fun _ => ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun l => (congrFun Sym2.map_id' _).symm⟩), rfl⟩

/-- **Records of the same pieces give records of the same result.**  If, for every hole, the
tangle diagrams `T i` and `T' i` are records of one diagram, with the crossings, the darts, the
closed curves and the regions numbered differently, then so are the results of placing them into
the holes of a planar arc diagram. -/
theorem IsPlacement.iso_congr {D : PlanarArcCode (Fin d) ks k} {T T' : ∀ i, TangleDiagram (ks i)}
    {U U' : TangleDiagram k} (h : D.IsPlacement T U) (h' : D.IsPlacement T' U')
    (hT : ∀ i, (T i).Iso (T' i)) : U.Iso U' := by
  obtain ⟨F, ⟨hw, J, g⟩, rfl⟩ := h
  obtain ⟨F', ⟨hw', J', g'⟩, rfl⟩ := h'
  choose e r eL eR hpair hodd hregion hbase hsides using hT
  obtain ⟨eLF, eRF, hJl, hJr, hS⟩ := IsGluing.exists_equiv_of_renaming g g' eL eR
    (fun i p => hregion i (Sum.inl p)) hbase hsides
    (onSubstLoop_relabel_iff D.toArcDiagram e r hpair)
  have h1 : ∀ x : ArcEnd (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) k,
      F'.toArcDiagram.pair (TangleDiagram.relabel (actEquiv e) (actRot r) x) =
        TangleDiagram.relabel (actEquiv e) (actRot r) (F.toArcDiagram.pair x) := by
    intro x
    rw [hw', hw]
    exact reindex_subst_pair_relabel D.toArcDiagram e r hpair x
  have h2 : ∀ c : Fin (∑ i, (T i).numCrossings),
      (T' (finSigmaFinEquiv.symm (actEquiv e c)).1).oddOver
          (finSigmaFinEquiv.symm (actEquiv e c)).2 =
        ((T (finSigmaFinEquiv.symm c).1).oddOver (finSigmaFinEquiv.symm c).2 !=
          decide (actRot r c = 1 ∨ actRot r c = 3)) := by
    intro c
    rw [symm_actEquiv]
    exact hodd _ _
  have h4 : ∀ (c : Fin (∑ i, (T i).numCrossings)) (p : Fin 4),
      F'.region (Sum.inr ⟨actEquiv e c, p + actRot r c⟩) =
        eRF (F.region (Sum.inr ⟨c, p⟩)) := by
    intro c p
    refine (g'.region_hole (actEquiv e c) (p + actRot r c)).trans ?_
    rw [symm_actEquiv]
    refine (congrArg (fun b => J' (Sum.inr ⟨_, b⟩)) (hregion _ (Sum.inr ⟨_, p⟩))).trans ?_
    exact (hJr _ _).symm.trans (congrArg eRF (g.region_hole c p).symm)
  refine ⟨actEquiv e, actRot r, eLF, eRF, h1, h2, ?_,
    g'.base_outer.trans ((hJl _).symm.trans (congrArg eRF g.base_outer.symm)), hS⟩
  rintro (q | ⟨c, p⟩)
  · exact (g'.region_outer q).trans ((hJl _).symm.trans (congrArg eRF (g.region_outer q).symm))
  · exact h4 c p

/-- **The radial diagrams are units for placing tangle diagrams into holes.**  A result of
placing the tangle diagram `T` into the hole of a radial diagram is a record of the diagram of
`T`. -/
theorem IsPlacement.radial {R : PlanarArcCode (Fin 1) (fun _ => k) k} {T U : TangleDiagram k}
    (hR : R.toArcDiagram = ArcDiagram.radial k) (h : R.IsPlacement (fun _ => T) U) : U.Iso T := by
  obtain ⟨F, ⟨hw, J, g⟩, rfl⟩ := h
  obtain ⟨-, J', g'⟩ := isSubst_radial_left R T.outside hR
  obtain ⟨eLF, eRF, hJl, hJr, hS⟩ := IsGluing.exists_equiv_of_renaming g g'
    (fun _ => Equiv.refl _) (fun _ => Equiv.refl _) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ l => (congrFun Sym2.map_id' _).symm) (fun _ _ => Iff.rfl)
  have h1 : ∀ x : ArcEnd (Fin (∑ _ : Fin 1, T.numCrossings)) (fun _ => 4) k,
      T.arcs.pair (TangleDiagram.relabel (radialEquiv T.numCrossings) (fun _ => 0) x) =
        TangleDiagram.relabel (radialEquiv T.numCrossings) (fun _ => 0)
          (F.toArcDiagram.pair x) := by
    intro x
    rw [hw, hR]
    change _ = TangleDiagram.relabel (radialEquiv T.numCrossings) (fun _ => 0)
      (reindexEnd finSigmaFinEquiv (((ArcDiagram.radial k).subst fun _ => T.arcs).pair
        (reindexEndSymm finSigmaFinEquiv x)))
    rw [relabel_radialEquiv, relabel_radialEquiv, reindexEndSymm_reindexEnd,
      radialProj_subst_pair]
  have h2 : ∀ c : Fin (∑ _ : Fin 1, T.numCrossings),
      T.oddOver (radialEquiv T.numCrossings c) =
        (T.oddOver (finSigmaFinEquiv.symm c).2 != decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3)) := by
    intro c
    rw [show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false from by decide, Bool.bne_false]
    rfl
  have h4 : ∀ (c : Fin (∑ _ : Fin 1, T.numCrossings)) (p : Fin 4),
      T.region (Sum.inr ⟨radialEquiv T.numCrossings c, p + 0⟩) =
        eRF (F.region (Sum.inr ⟨c, p⟩)) := by
    intro c p
    rw [add_zero]
    refine (g'.region_hole (radialEquiv T.numCrossings c) p).trans ?_
    refine Eq.trans ?_ ((hJr _ _).symm.trans (congrArg eRF (g.region_hole c p).symm))
    exact congrArg (fun i : Fin 1 => J' (Sum.inr
      ⟨i, T.region (Sum.inr ⟨radialEquiv T.numCrossings c, p⟩)⟩)) (Subsingleton.elim _ _)
  refine ⟨radialEquiv T.numCrossings, fun _ => 0, eLF, eRF, h1, h2, ?_,
    g'.base_outer.trans ((hJl _).symm.trans (congrArg eRF g.base_outer.symm)), hS⟩
  rintro (q | ⟨c, p⟩)
  · exact (g'.region_outer q).trans ((hJl _).symm.trans (congrArg eRF (g.region_outer q).symm))
  · exact h4 c p

/-- The over strands of the result are those of the pieces, crossing by crossing. -/
theorem IsPlacement.oddOver_eq {D : PlanarArcCode (Fin d) ks k} {T : ∀ i, TangleDiagram (ks i)}
    {U : TangleDiagram k} (h : D.IsPlacement T U) (c : Fin (∑ i, (T i).numCrossings)) :
    U.oddOver (Fin.cast h.numCrossings_eq.symm c) =
      (T (finSigmaFinEquiv.symm c).1).oddOver (finSigmaFinEquiv.symm c).2 := by
  obtain ⟨F, -, rfl⟩ := h
  rfl

/-- A result of placing tangle diagrams into the holes of a planar arc diagram has the crossings,
the arcs and the over strands of the diagram built from the wiring diagrams alone. -/
theorem IsPlacement.codeIso {D : PlanarArcCode (Fin d) ks k} {T : ∀ i, TangleDiagram (ks i)}
    {U : TangleDiagram k} (h : D.IsPlacement T U) :
    U.CodeIso (D.toArcDiagram.wireAct D.isRegions.1 T) := by
  obtain ⟨F, hF, rfl⟩ := h
  refine ⟨congrArg ArcDiagram.loops hF.1, Equiv.refl _, fun _ => 0, fun x => ?_, fun c => ?_⟩
  · exact (congrArg _ (TangleDiagram.relabel_refl_zero x)).trans
      ((congrArg (fun A : ArcDiagram _ _ _ => A.pair x) hF.1).symm.trans
        (TangleDiagram.relabel_refl_zero _).symm)
  · exact (Bool.xor_false _).symm

/-- **Putting the crossings back.**  Let `T` be a tangle diagram.  Placing a single crossing into
every hole of the planar arc diagram that `T` is outside small disks around its crossings, with
the over strand of the crossing of `T` there, gives `T` back: every result is a record of the
diagram of `T`.  The single crossing in the hole `c` is given by a record `R c` of the radial
diagram with four arcs, which it is outside a small disk around its crossing. -/
theorem IsPlacement.outside {T U : TangleDiagram k}
    (R : ∀ _ : Fin T.numCrossings, PlanarArcCode (Fin 1) (fun _ => 4) 4)
    (hR : ∀ c, (R c).toArcDiagram = ArcDiagram.radial 4)
    (h : T.outside.IsPlacement (fun c => TangleDiagram.ofOutside (R c) fun _ => T.oddOver c) U) :
    U.Iso T := by
  obtain ⟨F, hF, rfl⟩ := h
  have hF' : T.outside.IsSubst R finSigmaFinEquiv F := hF
  obtain ⟨hw, J, g⟩ := hF'
  obtain ⟨hw', J', g'⟩ := isSubst_radial_right T.outside R hR
  obtain ⟨eLF, eRF, hJl, hJr, hS⟩ := IsGluing.exists_equiv_of_renaming g g'
    (fun _ => Equiv.refl _) (fun _ => Equiv.refl _) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ l => (congrFun Sym2.map_id' _).symm) (fun _ _ => Iff.rfl)
  have hpF : ∀ x, F.toArcDiagram.pair x = reindexEnd finSigmaFinEquiv
      ((T.outside.toArcDiagram.subst fun c => (R c).toArcDiagram).pair
        (reindexEndSymm finSigmaFinEquiv x)) := fun x => congrFun (congrArg ArcDiagram.pair hw) x
  have hpT : ∀ y, T.arcs.pair y = reindexEnd (Equiv.sigmaUnique (Fin T.numCrossings) fun _ => Fin 1)
      ((T.outside.toArcDiagram.subst fun c => (R c).toArcDiagram).pair
        (reindexEndSymm (Equiv.sigmaUnique (Fin T.numCrossings) fun _ => Fin 1) y)) :=
    fun y => congrFun (congrArg ArcDiagram.pair hw') y
  refine ⟨finSigmaFinEquiv.symm.trans (Equiv.sigmaUnique (Fin T.numCrossings) fun _ => Fin 1),
    fun _ => 0, eLF, eRF, fun x => ?_, fun c => ?_, ?_,
    g'.base_outer.trans ((hJl _).symm.trans (congrArg eRF g.base_outer.symm)), hS⟩
  · have e1 : ∀ y : ArcEnd (Fin (∑ _ : Fin T.numCrossings, 1)) (fun _ => 4) k,
        TangleDiagram.relabel (finSigmaFinEquiv.symm.trans
            (Equiv.sigmaUnique (Fin T.numCrossings) fun _ => Fin 1)) (fun _ => 0) y =
          reindexEnd (ks := fun _ => 4) (Equiv.sigmaUnique (Fin T.numCrossings) fun _ => Fin 1)
            (reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv y) :=
      TangleDiagram.relabel_symm_trans finSigmaFinEquiv _
    refine ((congrArg T.arcs.pair (e1 x)).trans ((hpT _).trans ?_)).trans
      ((e1 _).trans (congrArg (fun y => reindexEnd (ks := fun _ => 4)
        (Equiv.sigmaUnique (Fin T.numCrossings) fun _ => Fin 1)
        (reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv y)) (hpF x))).symm
    rw [reindexEndSymm_reindexEnd, reindexEndSymm_reindexEnd]
  · rw [show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false from by decide, Bool.bne_false]
    rfl
  · rintro (q | ⟨c, p⟩)
    · exact (g'.region_outer q).trans ((hJl _).symm.trans (congrArg eRF (g.region_outer q).symm))
    · change T.region (Sum.inr ⟨(finSigmaFinEquiv.symm c).1, p + 0⟩) = _
      rw [add_zero]
      refine (g'.region_hole (finSigmaFinEquiv.symm c).1 p).trans ?_
      refine Eq.trans ?_ ((hJr _ _).symm.trans (congrArg eRF (g.region_hole c p).symm))
      exact congrArg (fun y : (_ : Fin T.numCrossings) × Fin 1 =>
        J' (Sum.inr ⟨y.1, (R y.1).region (Sum.inr ⟨y.2, p⟩)⟩))
        (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))

/-- Every disk with `k` marked points on its boundary has a record of the radial diagram. -/
theorem exists_radial (k : ℕ) :
    ∃ R : PlanarArcCode (Fin 1) (fun _ => k) k, R.toArcDiagram = ArcDiagram.radial k :=
  (ArcDiagram.isDrawable_radial k).exists_planarArcCode

end PlanarArcCode

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- **Forgetting the directions.**  The result of placing oriented tangle diagrams into the holes
of an oriented planar arc diagram is, without the directions, the result of placing the tangle
diagrams without directions into the holes of the planar arc diagram without directions. -/
theorem IsActOriented.isPlacement {D : OrientedPlanarArcCode (Fin d) ss s}
    {T : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s}
    (h : D.IsActOriented T U) :
    D.toPlanarArcCode.IsPlacement (fun i => (T i).toTangleDiagram) U.toTangleDiagram := by
  obtain ⟨F, ⟨hw, J, g, -⟩, rfl⟩ := h
  exact ⟨F.toPlanarArcCode, ⟨hw, J, g⟩, rfl⟩

end OrientedPlanarArcCode

end BarNatan
