/-
The closed curves of composite and of relabelled diagrams, and the renamings of the loops.
-/
import Canon.Lemmas.BarNatan.Assembly.RenamingEntry
import Canon.Lemmas.BarNatan.Ends.Naturality
import Canon.Lemmas.BarNatan.Ends.Relabel

/-!
# The same closed curve

The matching of the closed curves of the smoothings of a composite diagram with those composed from
the smoothings of the pieces is the renaming of the loops that keeps the curves; and so is the
matching of the closed curves of a record with those of a relabelled record.

## Main results

* `BarNatan.OrientedPlanarArcCode.sameClosedCurve_iff`: composite diagrams.
* `BarNatan.OrientedTangleDiagram.Renaming.sameRelabelledCurve_iff`: relabelled records.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

namespace OrientedTangleDiagram

variable {s : List Bool} (T : OrientedTangleDiagram s) (a : T.State)

theorem stateCurve_of_mk_eq {x : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length}
    {γ : T.arcs.SubstLoop fun c => (crossingSmoothing (T.oddOver c) (a c)).toArcDiagram}
    (h : Quotient.mk _ (Sum.inl x) = γ.1) :
    T.stateCurve a (Curves.thru x) = Curves.closed (Sum.inr (Sum.inr γ)) :=
  (T.stateJoint a).curveAt_of_mk_eq h

end OrientedTangleDiagram

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcCode (Fin d) ss s)
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)
  (a : (D.composite T J ν hJ).State)

/-- The renaming of the loops of a smoothing of a composite diagram that keeps the curves. -/
noncomputable abbrev compositeIso : ((D.composite T J ν hJ).smoothing a).Iso
    (D.toArcDiagram.smoothing fun i => (T i).smoothing (pieceState T a i)) :=
  (D.compositeAssembly T J ν hJ).stateIso (b := pieceState T a) fun _ => rfl

theorem curve_compositeIso_outer (c : D.Strand) : (D.compositeIso T J ν hJ a).curve
    ((D.composite T J ν hJ).stateCurve a ((D.compositeJoint T J ν hJ).outer c)) =
      (Assembly.partJoint D (pieceState T a)).outer c :=
  (D.compositeAssembly T J ν hJ).stateIso_outer (b := pieceState T a) (fun _ => rfl) c

theorem curve_compositeIso_inner (i : Fin d) (c : (T i).Strand) : (D.compositeIso T J ν hJ a).curve
    ((D.composite T J ν hJ).stateCurve a ((D.compositeJoint T J ν hJ).inner ⟨i, c⟩)) =
      (Assembly.partJoint D (pieceState T a)).inner ⟨i, (T i).stateCurve (pieceState T a i) c⟩ :=
  (D.compositeAssembly T J ν hJ).stateIso_inner (b := pieceState T a) (fun _ => rfl) i c

theorem curve_compositeIso_of_sameClosedCurve : ∀ l l', D.SameClosedCurve T J ν hJ a l l' →
    (D.compositeIso T J ν hJ a).curve (Curves.closed l) = Curves.closed l'
  | Sum.inl n, Sum.inl l, h => by
    obtain rfl : (D.compositeJoint T J ν hJ).label (Sum.inl (Sum.inl l)) = n := Fin.ext h.symm
    exact D.curve_compositeIso_outer T J ν hJ a (Curves.closed l)
  | Sum.inl n, Sum.inr (Sum.inl ⟨i, Sum.inl l⟩), h => by
    obtain rfl : (D.compositeJoint T J ν hJ).label (Sum.inl (Sum.inr ⟨i, l⟩)) = n := Fin.ext h.symm
    exact D.curve_compositeIso_inner T J ν hJ a i (Curves.closed l)
  | Sum.inl n, Sum.inr (Sum.inr δ), ⟨q, z, hn, h1, h2⟩ => by
    obtain rfl : (D.compositeJoint T J ν hJ).label (Sum.inr (ν q)) = n := by
      refine Fin.ext (Eq.trans ?_ hn.symm)
      show _ + (ν.symm (ν q) : ℕ) = _
      rw [Equiv.symm_apply_apply]
    refine (congrArg (fun c => (D.compositeIso T J ν hJ a).curve
      ((D.composite T J ν hJ).stateCurve a c))
      ((D.compositeJoint T J ν hJ).curveAt_of_mk_eq h1).symm).trans ?_
    exact (D.curve_compositeIso_outer T J ν hJ a (Curves.thru z)).trans
      ((Assembly.partJoint D (pieceState T a)).curveAt_of_mk_eq h2)
  | Sum.inr (Sum.inr γ), Sum.inr (Sum.inl ⟨i, Sum.inr (Sum.inr δ)⟩), ⟨c, p, h1, h2⟩ => by
    refine (congrArg (D.compositeIso T J ν hJ a).curve
      (((D.composite T J ν hJ).stateCurve_of_mk_eq a h1).symm.trans
        (congrArg ((D.composite T J ν hJ).stateCurve a)
          ((D.compositeAssembly T J ν hJ).inner_dart i c p).symm))).trans ?_
    exact (D.curve_compositeIso_inner T J ν hJ a i _).trans
      (congrArg (fun c => (Assembly.partJoint D (pieceState T a)).inner ⟨i, c⟩)
        ((T i).stateCurve_of_mk_eq (pieceState T a i) h2))
  | Sum.inr (Sum.inr γ), Sum.inr (Sum.inr δ), ⟨i, c, p, z, h1, h2, h3⟩ => by
    refine (congrArg (D.compositeIso T J ν hJ a).curve
      (((D.composite T J ν hJ).stateCurve_of_mk_eq a h1).symm.trans
        (congrArg ((D.composite T J ν hJ).stateCurve a)
          (((D.compositeAssembly T J ν hJ).inner_dart i c p).symm.trans
            ((D.compositeJoint T J ν hJ).curveAt_congr h2).symm)))).trans ?_
    exact (D.curve_compositeIso_outer T J ν hJ a (Curves.thru z)).trans
      ((Assembly.partJoint D (pieceState T a)).curveAt_of_mk_eq h3)
  | Sum.inr (Sum.inl u), _, _ => u.2.elim0
  | Sum.inl _, Sum.inr (Sum.inl ⟨_, Sum.inr (Sum.inl u)⟩), _ => u.2.elim0
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl ⟨_, Sum.inr (Sum.inl u)⟩), _ => u.2.elim0

/-- **The matching of the closed curves of a composite diagram** is the renaming of the loops that
keeps the curves. -/
theorem sameClosedCurve_iff (l l') :
    D.SameClosedCurve T J ν hJ a l l' ↔ (D.compositeIso T J ν hJ a).loop l = l' := by
  have h1 := fun l' h => Curves.closed_injective
    (D.curve_compositeIso_of_sameClosedCurve T J ν hJ a l l' h)
  refine ⟨h1 l', ?_⟩
  rintro rfl
  obtain ⟨l', h, -⟩ := (existsUnique_sameClosedCurve (hD := D.toPlanarArcCode.isRegions.1)
    D.toArcDiagram (fun i => (T i).toTangleDiagram) ν a).1 l
  rw [← D.sameClosedCurve_eq T J ν hJ a] at h
  exact h1 l' h ▸ h

end OrientedPlanarArcCode

namespace OrientedTangleDiagram.Renaming

variable {s : List Bool} {X Y : OrientedTangleDiagram s} (R : X.Renaming Y)
  {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y R.cross R.turn π)
  (hπ : ∀ l, R.strand (Curves.closed l) = Curves.closed (π l)) {a : X.State} {a' : Y.State}
  (ha : ∀ c, a' (R.cross c) = a c)

include hπ in
theorem curve_stateIso_of_sameRelabelledCurve : ∀ l l',
    SameRelabelledCurve R.cross R.turn π a a' l l' →
      (R.stateIso ha).curve (Curves.closed l) = Curves.closed l'
  | Sum.inl n, Sum.inl n', h => by
    obtain rfl : π n = n' := h
    refine (R.stateIso_stateCurve ha (Curves.closed n)).trans ?_
    rw [hπ]
    rfl
  | Sum.inr (Sum.inr γ), Sum.inr (Sum.inr γ'), ⟨c, p, h1, h2⟩ => by
    refine (congrArg (R.stateIso ha).curve (X.stateCurve_of_mk_eq a h1).symm).trans ?_
    refine (R.stateIso_stateCurve ha _).trans ?_
    rw [R.strand_thru]
    exact Y.stateCurve_of_mk_eq a' h2
  | Sum.inr (Sum.inl u), _, _ => u.2.elim0
  | _, Sum.inr (Sum.inl u), _ => u.2.elim0

include h hπ in
/-- **The matching of the closed curves of a relabelled record** is the renaming of the loops that
keeps the curves. -/
theorem sameRelabelledCurve_iff (l l') :
    SameRelabelledCurve R.cross R.turn π a a' l l' ↔ (R.stateIso ha).loop l = l' := by
  have h1 := fun l' h => Curves.closed_injective
    (R.curve_stateIso_of_sameRelabelledCurve hπ ha l l' h)
  refine ⟨h1 l', ?_⟩
  rintro rfl
  obtain rfl : a' = cubeReindex R.cross a := funext fun c => by
    obtain ⟨c, rfl⟩ := R.cross.surjective c
    rw [ha, cubeReindex_apply]
  have h2 := (BarNatan.sameRelabelledCurve_iff R.cross R.turn π h.1 h.2.1 a l _).2 rfl
  exact h1 _ h2 ▸ h2

include h hπ in
/-- The entries of the chain map of a relabelling are the product cobordisms that keep the curves,
with the sign of the renumbering of the crossings. -/
theorem tangleRelabelEntry_eq (a : X.State) (a' : Y.State) :
    tangleRelabelEntry R.cross R.turn π a a' =
      cubeInvSign inferInstance (LinearOrder.lift' R.cross R.cross.injective) a •
        R.entry a a' := by
  unfold tangleRelabelEntry
  by_cases ha : ∀ c, a' (R.cross c) = a c
  · rw [if_pos ha, R.entry_eq ha,
      Cobordism.ofMatching_eq_ofIso _ (R.sameRelabelledCurve_iff h hπ ha)]
  · rw [if_neg ha, R.entry_eq_zero ha, smul_zero]

end OrientedTangleDiagram.Renaming

end BarNatan
