/-
The smoothings of records that are put together or relabelled.
-/
import Canon.Lemmas.BarNatan.Assembly.Renaming
import Canon.Lemmas.BarNatan.PlanarRelabel

/-!
# The smoothings of records put together

The curves of a smoothing of a record are its curves outside the crossings, joined as the state
says.  So the smoothings of a record put together from records are composed from those of the
records, and relabelled records have the same smoothings.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.stateCurve`: the curve of a smoothing to which a curve outside the
  crossings belongs.
* `BarNatan.OrientedPlanarArcCode.Assembly.stateIso`: the smoothings of a record put together.
* `BarNatan.OrientedTangleDiagram.Renaming.stateIso`: the smoothings of a relabelled record.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedTangleDiagram

variable {s : List Bool} (T : OrientedTangleDiagram s) (a : T.State)

/-- The curves of a smoothing are those of the record and of the smoothed crossings. -/
abbrev stateJoint := T.arcs.smoothingJoint T.planar fun c => crossingSmoothing (T.oddOver c) (a c)

/-- The curve of a smoothing to which a curve outside the crossings belongs. -/
noncomputable def stateCurve : T.Strand → (T.smoothing a).Curve := (T.stateJoint a).outer

theorem stateCurve_end (q : Fin s.length) :
    T.stateCurve a (Curves.thru (Sum.inl q)) = (T.smoothing a).endCurve q :=
  (T.stateJoint a).curveAt_inc (Sum.inl q)

theorem stateCurve_surjective : Function.Surjective (T.stateCurve a) := by
  intro c
  rcases (T.stateJoint a).isGlued.cover c with h | ⟨⟨i, c⟩, rfl⟩
  · exact h
  · rcases Smoothing.Curve.exists_rep (O := crossingSmoothing (T.oddOver i) (a i)) c
      with ⟨p, rfl⟩ | ⟨l, -⟩
    · exact ⟨Curves.thru (Sum.inr ⟨i, p⟩), (T.stateJoint a).isGlued.seam ⟨i, p⟩⟩
    · exact Fin.elim0 l

/-- Two darts that are joined at a smoothed crossing lie on one curve. -/
theorem stateCurve_pair (c : Fin T.numCrossings) (p : Fin 4) :
    T.stateCurve a (Curves.thru (Sum.inr ⟨c, (crossingSmoothing (T.oddOver c) (a c)).pair p⟩)) =
      T.stateCurve a (Curves.thru (Sum.inr ⟨c, p⟩)) := by
  refine ((T.stateJoint a).isGlued.seam ⟨c, _⟩).trans (Eq.trans ?_
    ((T.stateJoint a).isGlued.seam ⟨c, p⟩).symm)
  exact congrArg (fun y => (T.stateJoint a).inner ⟨c, y⟩)
    (Curves.thru_apply (a := (crossingSmoothing (T.oddOver c) (a c)).toArcDiagram.pair) (Sum.inl p))

/-- The curves outside the crossings are only joined at the smoothed crossings. -/
theorem exists_stateCurve_desc {S : Type} (f : T.Strand → S)
    (hf : ∀ c p, f (Curves.thru (Sum.inr ⟨c, (crossingSmoothing (T.oddOver c) (a c)).pair p⟩)) =
      f (Curves.thru (Sum.inr ⟨c, p⟩))) :
    ∃ h : (T.smoothing a).Curve → S, ∀ c, h (T.stateCurve a c) = f c := by
  let g : ∀ c, (crossingSmoothing (T.oddOver c) (a c)).Curve → S := fun c =>
    Curves.lift (Sum.elim (fun p => f (Curves.thru (Sum.inr ⟨c, p⟩))) fun z => Fin.elim0 z.1)
      (fun l => Fin.elim0 l) (by
        rintro (p | z)
        · exact hf c p
        · exact z.1.elim0)
  obtain ⟨h, h1, -⟩ := (T.stateJoint a).isGlued.desc f (fun y => g y.1 y.2) fun _ => rfl
  exact ⟨h, h1⟩

/-- A renaming of the loops of a smoothing is determined by its effect on the curves outside the
crossings. -/
theorem iso_ext {O : Smoothing s.length} {φ ψ : (T.smoothing a).Iso O}
    (h : ∀ c, φ.curve (T.stateCurve a c) = ψ.curve (T.stateCurve a c)) : φ = ψ :=
  Smoothing.Iso.ext_curve fun c => by
    obtain ⟨c, rfl⟩ := T.stateCurve_surjective a c
    exact h c

section Renaming

variable {X Y : OrientedTangleDiagram s} (R : X.Renaming Y) {a : X.State} {a' : Y.State}
  (h : ∀ c, a' (R.cross c) = a c)

include h in
/-- The darts joined at a smoothed crossing, in the two records. -/
theorem Renaming.pair_add_turn (c : Fin X.numCrossings) (p : Fin 4) :
    (crossingSmoothing (Y.oddOver (R.cross c)) (a' (R.cross c))).pair (p + R.turn c) =
      (crossingSmoothing (X.oddOver c) (a c)).pair p + R.turn c :=
  (TangleDiagram.crossingRot (X.oddOver c) (a c) (R.turn c) _ _ (R.oddOver_cross c)
    (h c)).pair_add p

include h in
/-- **A relabelled record has the same smoothings.** -/
theorem Renaming.exists_stateIso : ∃ φ : (X.smoothing a).Iso (Y.smoothing a'),
    ∀ c, φ.curve (X.stateCurve a c) = Y.stateCurve a' (R.strand c) := by
  have hthru : ∀ c p, R.strand (Curves.thru (Sum.inr ⟨c, p⟩)) =
      Curves.thru (Sum.inr ⟨R.cross c, p + R.turn c⟩) := fun c p => R.strand_thru (Sum.inr ⟨c, p⟩)
  let e := Equiv.ofBijective R.strand R.bijective
  have he : ∀ c, e.symm (R.strand c) = c := e.symm_apply_apply
  obtain ⟨F, hF⟩ := X.exists_stateCurve_desc a (fun c => Y.stateCurve a' (R.strand c)) fun c p => by
    rw [hthru, hthru, ← R.pair_add_turn h, Y.stateCurve_pair]
  obtain ⟨G, hG⟩ := Y.exists_stateCurve_desc a' (fun c => X.stateCurve a (e.symm c)) fun c p => by
    obtain ⟨c, rfl⟩ := R.cross.surjective c
    obtain ⟨p, rfl⟩ : ∃ p', p' + R.turn c = p := ⟨p - R.turn c, sub_add_cancel _ _⟩
    rw [R.pair_add_turn h, ← hthru, ← hthru, he, he, X.stateCurve_pair]
  have hFG : Function.Bijective F := Function.bijective_iff_has_inverse.2 ⟨G, fun c => by
    obtain ⟨c, rfl⟩ := X.stateCurve_surjective a c
    rw [hF, hG, he], fun c => by
    obtain ⟨c, rfl⟩ := Y.stateCurve_surjective a' c
    obtain ⟨c, rfl⟩ := R.bijective.2 c
    rw [hG, he, hF]⟩
  obtain ⟨φ, hφ⟩ := Smoothing.exists_iso F hFG fun q => by
    rw [← X.stateCurve_end, hF, R.strand_thru]
    exact Y.stateCurve_end a' q
  exact ⟨φ, fun c => by rw [hφ, hF]⟩

/-- The renaming of the loops between the smoothings of a record and of the relabelled record. -/
noncomputable def Renaming.stateIso : (X.smoothing a).Iso (Y.smoothing a') :=
  (R.exists_stateIso h).choose

theorem Renaming.stateIso_stateCurve (c : X.Strand) :
    (R.stateIso h).curve (X.stateCurve a c) = Y.stateCurve a' (R.strand c) :=
  (R.exists_stateIso h).choose_spec c

end Renaming

end OrientedTangleDiagram

namespace OrientedPlanarArcCode.Assembly

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {D : OrientedPlanarArcCode ι ss s} {V : ∀ i, OrientedTangleDiagram (ss i)}
  {U : OrientedTangleDiagram s} (A : D.Assembly V U) {a : U.State}

/-- The curves of the smoothing that `D` composes from smoothings of the records in its holes. -/
abbrev partJoint (D : OrientedPlanarArcCode ι ss s) {V : ∀ i, OrientedTangleDiagram (ss i)}
    (b : ∀ i, (V i).State) :=
  D.toArcDiagram.smoothingJoint D.toPlanarArcCode.planar fun i => (V i).smoothing (b i)

variable {b : ∀ i, (V i).State} (h : ∀ x, a (A.cross x) = b x.1 x.2)

include h in
/-- **The smoothings of a record put together** are composed from those of the records. -/
theorem exists_stateIso :
    ∃ φ : (U.smoothing a).Iso (D.toArcDiagram.smoothing fun i => (V i).smoothing (b i)),
      (∀ c, φ.curve (U.stateCurve a (A.outer c)) = (partJoint D b).outer c) ∧
      ∀ i c, φ.curve (U.stateCurve a (A.inner ⟨i, c⟩)) =
        (partJoint D b).inner ⟨i, (V i).stateCurve (b i) c⟩ := by
  have hs : ∀ i c, crossingSmoothing (U.oddOver (A.cross ⟨i, c⟩)) (a (A.cross ⟨i, c⟩)) =
      crossingSmoothing ((V i).oddOver c) (b i c) := fun i c => by
    rw [h, A.oddOver_cross]
  obtain ⟨f, f1, f2⟩ := A.isGlued.desc (partJoint D b).outer
    (fun y => (partJoint D b).inner ⟨y.1, (V y.1).stateCurve (b y.1) y.2⟩) fun x => by
      rw [(V x.1).stateCurve_end]
      exact (partJoint D b).isGlued.seam x
  obtain ⟨F, hF⟩ := U.exists_stateCurve_desc a f fun c p => by
    obtain ⟨⟨i, c⟩, rfl⟩ := A.cross.surjective c
    rw [hs, ← A.inner_dart, ← A.inner_dart, f2, f2, (V i).stateCurve_pair]
  choose g hg using fun i => (V i).exists_stateCurve_desc (b i)
    (fun c => U.stateCurve a (A.inner ⟨i, c⟩)) fun c p => by
      rw [A.inner_dart, A.inner_dart, ← hs, U.stateCurve_pair]
  obtain ⟨G, G1, G2⟩ := (partJoint D b).isGlued.desc (fun c => U.stateCurve a (A.outer c))
    (fun y => g y.1 y.2) fun x => by
      rw [A.isGlued.seam, ← hg, (V x.1).stateCurve_end]
  have hFG : Function.Bijective F := Function.bijective_iff_has_inverse.2 ⟨G, fun c => by
    obtain ⟨c, rfl⟩ := U.stateCurve_surjective a c
    rw [hF]
    rcases A.isGlued.cover c with ⟨c, rfl⟩ | ⟨⟨i, c⟩, rfl⟩
    · rw [f1, G1]
    · rw [f2, G2, hg], fun c => by
    rcases (partJoint D b).isGlued.cover c with ⟨c, rfl⟩ | ⟨⟨i, c⟩, rfl⟩
    · rw [G1, hF, f1]
    · obtain ⟨c, rfl⟩ := (V i).stateCurve_surjective (b i) c
      rw [G2, hg, hF, f2]⟩
  obtain ⟨φ, hφ⟩ := Smoothing.exists_iso F hFG fun q => by
    rw [← U.stateCurve_end, hF, ← A.outer_end, f1]
    exact (partJoint D b).curveAt_inc (Sum.inl q)
  exact ⟨φ, fun c => by rw [hφ, hF, f1], fun i c => by rw [hφ, hF, f2]⟩

/-- The renaming of the loops from a smoothing of a record put together to the smoothing composed
from those of the records in the holes. -/
noncomputable def stateIso :
    (U.smoothing a).Iso (D.toArcDiagram.smoothing fun i => (V i).smoothing (b i)) :=
  (A.exists_stateIso h).choose

theorem stateIso_outer (c : D.Strand) :
    (A.stateIso h).curve (U.stateCurve a (A.outer c)) = (partJoint D b).outer c :=
  (A.exists_stateIso h).choose_spec.1 c

theorem stateIso_inner (i : ι) (c : (V i).Strand) :
    (A.stateIso h).curve (U.stateCurve a (A.inner ⟨i, c⟩)) =
      (partJoint D b).inner ⟨i, (V i).stateCurve (b i) c⟩ :=
  (A.exists_stateIso h).choose_spec.2 i c

/-- A renaming of the loops of a smoothing of a record put together is determined by its effect on
the curves of the parts. -/
theorem iso_ext {O : Smoothing s.length} {φ ψ : (U.smoothing a).Iso O}
    (h1 : ∀ c, φ.curve (U.stateCurve a (A.outer c)) = ψ.curve (U.stateCurve a (A.outer c)))
    (h2 : ∀ i c, φ.curve (U.stateCurve a (A.inner ⟨i, c⟩)) =
      ψ.curve (U.stateCurve a (A.inner ⟨i, c⟩))) : φ = ψ :=
  U.iso_ext a fun c => A.isGlued.ext (h := fun c => φ.curve (U.stateCurve a c))
    (h' := fun c => ψ.curve (U.stateCurve a c)) h1 (fun y => h2 y.1 y.2) c

end OrientedPlanarArcCode.Assembly

end BarNatan
