/-
Placing oriented tangle diagrams into the holes of an oriented planar arc diagram: the result is
unique up to renumbering and depends only on the tangles drawn by the pieces.
-/
import Canon.Lemmas.BarNatan.ActOriented
import Canon.Lemmas.BarNatan.OrientedSubstRenaming
import Canon.Lemmas.BarNatan.TangleAct

/-!
# Oriented tangle diagrams in the holes of an oriented planar arc diagram

The relation `BarNatan.OrientedPlanarArcCode.IsActOriented` says that a record of an oriented
tangle diagram is the result of placing records of oriented tangle diagrams into the holes of a
record of an oriented planar arc diagram.  This file shows that the result, which always exists,
is determined up to the numbering of its closed curves and regions, that it does not depend on
the record of the planar arc diagram, and that pieces which are records of the same diagrams,
with their crossings, darts, closed curves and regions numbered differently, give records of one
diagram.

## Main results

* `BarNatan.OrientedTangleDiagram.Iso.refl`, `BarNatan.OrientedTangleDiagram.Iso.symm`,
  `BarNatan.OrientedTangleDiagram.Iso.trans`: being records of one oriented tangle diagram is an
  equivalence relation.
* `BarNatan.OrientedPlanarArcCode.IsActOriented.iso`: two results are records of one diagram.
* `BarNatan.OrientedPlanarArcCode.IsActOriented.of_iso`: the result does not depend on the
  record of the planar arc diagram.
* `BarNatan.OrientedPlanarArcCode.IsActOriented.iso_congr`: records of the same pieces give
  records of the same result.
-/

namespace BarNatan

open ArcDiagram

namespace ArcDiagram

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {n n' : Fin d → ℕ}

/-- Relabellings of the pieces that carry arcs to arcs give a relabelling of the composite wiring
diagram, with the crossings of the pieces numbered in one list, that carries arcs to arcs. -/
theorem reindex_subst_pair_relabel (D : ArcDiagram (Fin d) ks k)
    {A : ∀ i, ArcDiagram (Fin (n i)) (fun _ => 4) (ks i)}
    {A' : ∀ i, ArcDiagram (Fin (n' i)) (fun _ => 4) (ks i)}
    (e : ∀ i, Fin (n i) ≃ Fin (n' i)) (r : ∀ i, Fin (n i) → Fin 4)
    (h : ∀ i x, (A' i).pair (TangleDiagram.relabel (e i) (r i) x) =
      TangleDiagram.relabel (e i) (r i) ((A i).pair x))
    (x : ArcEnd (Fin (∑ i, n i)) (fun _ => 4) k) :
    ((D.subst A').reindex finSigmaFinEquiv).pair
        (TangleDiagram.relabel (actEquiv e) (actRot r) x) =
      TangleDiagram.relabel (actEquiv e) (actRot r)
        (((D.subst A).reindex finSigmaFinEquiv).pair x) := by
  change reindexEnd finSigmaFinEquiv ((D.subst A').pair
      (reindexEndSymm finSigmaFinEquiv (TangleDiagram.relabel (actEquiv e) (actRot r) x))) =
    TangleDiagram.relabel (actEquiv e) (actRot r) (reindexEnd finSigmaFinEquiv
      ((D.subst A).pair (reindexEndSymm finSigmaFinEquiv x)))
  rw [reindexEndSymm_relabel, subst_pair_sigmaRelabel e r D h, reindexEnd_sigmaRelabel]

/-- Relabelled pieces give the same closed curves through the seams: a marked point of a hole
lies on a closed curve with the pieces exactly when it does with the relabelled pieces. -/
theorem onSubstLoop_relabel_iff (D : ArcDiagram (Fin d) ks k)
    {A : ∀ i, ArcDiagram (Fin (n i)) (fun _ => 4) (ks i)}
    {A' : ∀ i, ArcDiagram (Fin (n' i)) (fun _ => 4) (ks i)}
    (e : ∀ i, Fin (n i) ≃ Fin (n' i)) (r : ∀ i, Fin (n i) → Fin 4)
    (h : ∀ i x, (A' i).pair (TangleDiagram.relabel (e i) (r i) x) =
      TangleDiagram.relabel (e i) (r i) ((A i).pair x)) (i : Fin d) (p : Fin (ks i)) :
    PlanarArcCode.OnSubstLoop D A i p ↔ PlanarArcCode.OnSubstLoop D A' i p := by
  have hiff := curveSetoid_apply_iff (substRelabel (ks := ks) (k := k) e r)
    (substArc_involutive D A) substSeam_involutive (substArc_involutive D A')
    substSeam_involutive (substRelabel_substArc e r D h) (substRelabel_substSeam e r)
  constructor
  · intro hO x' hx'
    obtain ⟨x, rfl⟩ := (substRelabel (ks := ks) (k := k) e r).surjective x'
    have h1 := hO x ((hiff _ x).1 hx')
    rw [← substRelabel_substSeam]
    exact fun h2 => h1 ((substRelabel e r).injective h2)
  · intro hO x hx
    have h1 := hO (substRelabel e r x) ((hiff _ x).2 hx)
    rw [← substRelabel_substSeam] at h1
    exact fun h2 => h1 (congrArg (substRelabel e r) h2)

end ArcDiagram

namespace TangleDiagram

variable {k n n' n'' : ℕ}

/-- Relabelling twice is relabelling once, along the composite renumbering of the crossings and
with the rotations added. -/
theorem relabel_trans (e : Fin n ≃ Fin n') (r : Fin n → Fin 4) (e' : Fin n' ≃ Fin n'')
    (r' : Fin n' → Fin 4) (x : ArcEnd (Fin n) (fun _ => 4) k) :
    relabel (e.trans e') (fun c => r c + r' (e c)) x = relabel e' r' (relabel e r x) := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · simp [relabel, add_assoc]

/-- Relabelling back along the inverse renumbering, with the opposite rotations. -/
theorem relabel_symm_relabel (e : Fin n ≃ Fin n') (r : Fin n → Fin 4)
    (x : ArcEnd (Fin n) (fun _ => 4) k) :
    relabel e.symm (fun c => -r (e.symm c)) (relabel e r x) = x := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · simp [relabel]

/-- Relabelling along the inverse renumbering, with the opposite rotations, and back. -/
theorem relabel_relabel_symm (e : Fin n ≃ Fin n') (r : Fin n → Fin 4)
    (x : ArcEnd (Fin n') (fun _ => 4) k) :
    relabel e r (relabel e.symm (fun c => -r (e.symm c)) x) = x := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · simp [relabel]

end TangleDiagram

namespace OrientedTangleDiagram

variable {s : List Bool}

/-- A record of an oriented tangle diagram is a record of the same diagram as itself. -/
theorem Iso.refl (T : OrientedTangleDiagram s) : T.Iso T :=
  ⟨Equiv.refl _, fun _ => 0, Equiv.refl _, Equiv.refl _,
    fun x => by rw [TangleDiagram.relabel_refl_zero, TangleDiagram.relabel_refl_zero],
    fun c => by
      rw [show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false from by decide, Bool.bne_false]
      rfl,
    fun x => by rw [TangleDiagram.relabel_refl_zero],
    fun x => by rw [TangleDiagram.relabel_refl_zero]; rfl, rfl,
    fun l => (congrFun Sym2.map_id' (T.sides l)).symm, fun _ => rfl⟩

/-- Being records of one oriented tangle diagram is symmetric. -/
theorem Iso.symm {T T' : OrientedTangleDiagram s} (h : T.Iso T') : T'.Iso T := by
  obtain ⟨e, r, eL, eR, hpair, hodd, hstart, hregion, hbase, hsides, hleft⟩ := h
  refine ⟨e.symm, fun c => -r (e.symm c), eL.symm, eR.symm, fun x => ?_, fun c => ?_, fun x => ?_,
    fun x => ?_, ?_, fun l => ?_, fun l => ?_⟩
  · have h1 := hpair (TangleDiagram.relabel e.symm (fun c => -r (e.symm c)) x)
    rw [TangleDiagram.relabel_relabel_symm] at h1
    rw [h1, TangleDiagram.relabel_symm_relabel]
  · have h1 := hodd (e.symm c)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    have key : ∀ (ρ : Fin 4) (a : Bool),
        a = ((a != decide (ρ = 1 ∨ ρ = 3)) != decide (-ρ = 1 ∨ -ρ = 3)) := by decide
    exact key _ _
  · have h1 := hstart (TangleDiagram.relabel e.symm (fun c => -r (e.symm c)) x)
    rw [TangleDiagram.relabel_relabel_symm] at h1
    exact h1.symm
  · have h1 := hregion (TangleDiagram.relabel e.symm (fun c => -r (e.symm c)) x)
    rw [TangleDiagram.relabel_relabel_symm] at h1
    rw [h1, Equiv.symm_apply_apply]
  · rw [hbase, Equiv.symm_apply_apply]
  · have h1 := hsides (eL.symm l)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, Sym2.map_map]
    simp
  · have h1 := hleft (eL.symm l)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, Equiv.symm_apply_apply]

/-- Being records of one oriented tangle diagram is transitive. -/
theorem Iso.trans {T T' T'' : OrientedTangleDiagram s} (h : T.Iso T') (h' : T'.Iso T'') :
    T.Iso T'' := by
  obtain ⟨e, r, eL, eR, hpair, hodd, hstart, hregion, hbase, hsides, hleft⟩ := h
  obtain ⟨e', r', eL', eR', hpair', hodd', hstart', hregion', hbase', hsides', hleft'⟩ := h'
  refine ⟨e.trans e', fun c => r c + r' (e c), eL.trans eL', eR.trans eR', fun x => ?_,
    fun c => ?_, fun x => ?_, fun x => ?_, ?_, fun l => ?_, fun l => ?_⟩
  · rw [TangleDiagram.relabel_trans, TangleDiagram.relabel_trans, hpair', hpair]
  · change T''.oddOver (e' (e c)) = _
    rw [hodd', hodd]
    have key : ∀ (ρ ρ' : Fin 4) (a : Bool),
        ((a != decide (ρ = 1 ∨ ρ = 3)) != decide (ρ' = 1 ∨ ρ' = 3)) =
          (a != decide (ρ + ρ' = 1 ∨ ρ + ρ' = 3)) := by decide
    exact key _ _ _
  · rw [TangleDiagram.relabel_trans, hstart', hstart]
  · rw [TangleDiagram.relabel_trans, hregion', hregion]
    rfl
  · rw [hbase', hbase]
    rfl
  · change T''.sides (eL' (eL l)) = _
    rw [hsides', hsides, Sym2.map_map]
    rfl
  · change T''.left (eL' (eL l)) = _
    rw [hleft', hleft]
    rfl

/-- Records of one oriented planar arc diagram give, with the same crossings, records of one
oriented tangle diagram. -/
theorem ofOutside_iso {n : ℕ} (st : Fin n → Fin 4 → Bool)
    (hst : ∀ c p, st c (p + 2) = !st c p)
    {F F' : OrientedPlanarArcCode (Fin n) (fun c => dartString (st c)) s} (oddOver : Fin n → Bool)
    (h : F.Iso F') : (ofOutside st hst F oddOver).Iso (ofOutside st hst F' oddOver) := by
  obtain ⟨eL, eR, ⟨hpair, hregion, hbase, hsides⟩, hl⟩ := h
  have hrel : ∀ x : ArcEnd (Fin n) (fun _ => 4) s.length,
      TangleDiagram.relabel (Equiv.refl (Fin n)) (fun _ => 0) x = x :=
    TangleDiagram.relabel_refl_zero
  refine ⟨Equiv.refl (Fin n), fun _ => 0, eL, eR, fun x => ?_, fun c => ?_, fun x => ?_,
    fun x => ?_, hbase none, hsides, hl⟩
  · exact (congrArg _ (hrel x)).trans ((hpair x).trans (hrel _).symm)
  · rw [show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false from by decide, Bool.bne_false]
    rfl
  · exact congrArg _ (hrel x)
  · exact (congrArg _ (hrel x)).trans (hregion x)

end OrientedTangleDiagram

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- Two results of placing oriented tangle diagrams into the holes of an oriented planar arc
diagram are records of one oriented tangle diagram. -/
theorem IsActOriented.iso {D : OrientedPlanarArcCode (Fin d) ss s}
    {T : ∀ i, OrientedTangleDiagram (ss i)} {U U' : OrientedTangleDiagram s}
    (h : D.IsActOriented T U) (h' : D.IsActOriented T U') : U.Iso U' := by
  obtain ⟨F, hF, rfl⟩ := h
  obtain ⟨F', hF', rfl⟩ := h'
  exact OrientedTangleDiagram.ofOutside_iso _ _ _ (hF.iso hF')

/-- The result of placing oriented tangle diagrams into the holes of an oriented planar arc
diagram does not depend on the record of the planar arc diagram. -/
theorem IsActOriented.of_iso {D D' : OrientedPlanarArcCode (Fin d) ss s}
    {T : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s} (hD : D.Iso D')
    (h : D.IsActOriented T U) : D'.IsActOriented T U := by
  obtain ⟨F, hF, rfl⟩ := h
  exact ⟨F, hF.of_iso hD (fun _ => Iso.refl _), rfl⟩

/-- **Records of the same pieces give records of the same result.**  If, for every hole, the
oriented tangle diagrams `T i` and `T' i` are records of one diagram, with the crossings, the
darts, the closed curves and the regions numbered differently, then so are the results of placing
them into the holes of an oriented planar arc diagram. -/
theorem IsActOriented.iso_congr {D : OrientedPlanarArcCode (Fin d) ss s}
    {T T' : ∀ i, OrientedTangleDiagram (ss i)} {U U' : OrientedTangleDiagram s}
    (h : D.IsActOriented T U) (h' : D.IsActOriented T' U') (hT : ∀ i, (T i).Iso (T' i)) :
    U.Iso U' := by
  obtain ⟨F, ⟨hw, J, g, hl⟩, rfl⟩ := h
  obtain ⟨F', ⟨hw', J', g', hl'⟩, rfl⟩ := h'
  choose e r eL eR hpair hodd hstart hregion hbase hsides hleft using hT
  obtain ⟨eLF, eRF, hJl, hJr, hS, hL⟩ := IsLeftGluing.exists_equiv_of_renaming g hl g' hl' eL eR
    (fun i p => hregion i (Sum.inl p)) hbase hsides hleft
    (onSubstLoop_relabel_iff D.toPlanarArcCode.toArcDiagram e r hpair)
  have h1 : ∀ x : ArcEnd (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) s.length,
      F'.toPlanarArcCode.toArcDiagram.pair (TangleDiagram.relabel (actEquiv e) (actRot r) x) =
        TangleDiagram.relabel (actEquiv e) (actRot r) (F.toPlanarArcCode.toArcDiagram.pair x) := by
    intro x
    rw [hw', hw]
    exact reindex_subst_pair_relabel D.toPlanarArcCode.toArcDiagram e r hpair x
  have h2 : ∀ c : Fin (∑ i, (T i).numCrossings),
      (T' (finSigmaFinEquiv.symm (actEquiv e c)).1).oddOver
          (finSigmaFinEquiv.symm (actEquiv e c)).2 =
        ((T (finSigmaFinEquiv.symm c).1).oddOver (finSigmaFinEquiv.symm c).2 !=
          decide (actRot r c = 1 ∨ actRot r c = 3)) := by
    intro c
    rw [symm_actEquiv]
    exact hodd _ _
  have h3 : ∀ (c : Fin (∑ i, (T i).numCrossings)) (p : Fin 4),
      (T' (finSigmaFinEquiv.symm (actEquiv e c)).1).start
          (Sum.inr ⟨(finSigmaFinEquiv.symm (actEquiv e c)).2, p + actRot r c⟩) =
        (T (finSigmaFinEquiv.symm c).1).start (Sum.inr ⟨(finSigmaFinEquiv.symm c).2, p⟩) := by
    intro c p
    rw [symm_actEquiv]
    exact hstart _ (Sum.inr ⟨_, p⟩)
  have h4 : ∀ (c : Fin (∑ i, (T i).numCrossings)) (p : Fin 4),
      F'.toPlanarArcCode.region (Sum.inr ⟨actEquiv e c, p + actRot r c⟩) =
        eRF (F.toPlanarArcCode.region (Sum.inr ⟨c, p⟩)) := by
    intro c p
    refine (g'.region_hole (actEquiv e c) (p + actRot r c)).trans ?_
    rw [symm_actEquiv]
    refine (congrArg (fun b => J' (Sum.inr ⟨_, b⟩)) (hregion _ (Sum.inr ⟨_, p⟩))).trans ?_
    exact (hJr _ _).symm.trans (congrArg eRF (g.region_hole c p).symm)
  refine ⟨actEquiv e, actRot r, eLF, eRF, h1, h2, ?_, ?_,
    g'.base_outer.trans ((hJl _).symm.trans (congrArg eRF g.base_outer.symm)), hS, hL⟩
  · rintro (q | ⟨c, p⟩)
    · rfl
    · exact h3 c p
  · rintro (q | ⟨c, p⟩)
    · exact (g'.region_outer q).trans ((hJl _).symm.trans (congrArg eRF (g.region_outer q).symm))
    · exact h4 c p

end OrientedPlanarArcCode

end BarNatan
