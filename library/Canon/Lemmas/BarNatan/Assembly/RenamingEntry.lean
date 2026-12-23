/-
The product cobordisms between the smoothings of relabelled records.
-/
import Canon.Lemmas.BarNatan.Assembly.Entry

/-!
# The product cobordisms of relabelled records

A relabelling of a record renames the loops of its smoothings.  When records put together are
relabelled because the records in the holes are, the product cobordism of this renaming is composed
from those in the holes.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.Renaming.entry`: the product cobordism between corresponding
  smoothings, and zero between others.
* `BarNatan.OrientedPlanarArcCode.Assembly.entry_renaming`: the product cobordisms of records put
  together.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

namespace OrientedTangleDiagram.Renaming

variable {s : List Bool} {X Y : OrientedTangleDiagram s} (R : X.Renaming Y)

/-- The product cobordism from the smoothing of a record in the state `a` to that of the relabelled
record in the state `a'`, if the states correspond, and zero otherwise. -/
noncomputable def entry (a : X.State) (a' : Y.State) :
    Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a') :=
  open Classical in if h : ∀ c, a' (R.cross c) = a c then (R.stateIso h).hom else 0

variable {a : X.State} {a' : Y.State}

theorem entry_eq (h : ∀ c, a' (R.cross c) = a c) : R.entry a a' = (R.stateIso h).hom := dif_pos h

theorem entry_eq_zero (h : ¬ ∀ c, a' (R.cross c) = a c) : R.entry a a' = 0 := dif_neg h

theorem refl_entry (X : OrientedTangleDiagram s) (a a' : X.State) :
    (refl X).entry a a' = cubeDelta (fun u => Cob3l.of (X.smoothing u)) a a' := by
  by_cases h : a = a'
  · subst h
    rw [(refl X).entry_eq (a := a) (a' := a) fun _ => rfl, cubeDelta_self]
    refine (congrArg Smoothing.Iso.hom (X.iso_ext a fun c => ?_)).trans
      ((congrArg Cob3l.homMk (Cobordism.ofIso_refl _)).trans rfl)
    exact ((refl X).stateIso_stateCurve _ c).trans (Smoothing.Iso.curve_refl _).symm
  · rw [entry_eq_zero _ fun h' => h (funext fun c => (h' c).symm), cubeDelta_of_ne _ h]

end OrientedTangleDiagram.Renaming

namespace OrientedPlanarArcCode.Assembly

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {D : OrientedPlanarArcCode ι ss s} {V V' : ∀ i, OrientedTangleDiagram (ss i)}
  {U U' : OrientedTangleDiagram s} (A : D.Assembly V U) (A' : D.Assembly V' U')
  (R : ∀ i, (V i).Renaming (V' i)) (S : U.Renaming U')
  (hc : ∀ x, S.cross (A.cross x) = A'.cross ⟨x.1, (R x.1).cross x.2⟩)
  (ho : ∀ c, S.strand (A.outer c) = A'.outer c)
  (hi : ∀ i c, S.strand (A.inner ⟨i, c⟩) = A'.inner ⟨i, (R i).strand c⟩)
  {a : U.State} {a' : U'.State} {b : ∀ i, (V i).State} {b' : ∀ i, (V' i).State}
  (h : ∀ x, a (A.cross x) = b x.1 x.2) (h' : ∀ x, a' (A'.cross x) = b' x.1 x.2)

include hc ho hi in
/-- **The product cobordisms of relabelled records put together** are composed from those of the
records in the holes. -/
theorem entry_renaming : S.entry a a' = A.entry A' h h' fun i => (R i).entry (b i) (b' i) := by
  by_cases hR : ∀ i c, b' i ((R i).cross c) = b i c
  · have hS : ∀ c, a' (S.cross c) = a c := fun c => by
      obtain ⟨x, rfl⟩ := A.cross.surjective c
      rw [hc, h', h]
      exact hR x.1 x.2
    refine A.eq_entry A' h h' ?_
    rw [S.entry_eq hS, Smoothing.Iso.hom_comp_hom]
    simp only [fun i => (R i).entry_eq (hR i)]
    rw [smoothingHom_hom, Smoothing.Iso.hom_comp_hom]
    refine congrArg Smoothing.Iso.hom (A.iso_ext (fun c => ?_) fun i c => ?_)
    · rw [Smoothing.Iso.curve_trans, Smoothing.Iso.curve_trans, S.stateIso_stateCurve, ho,
        A'.stateIso_outer, A.stateIso_outer]
      exact (D.toArcDiagram.mapIso_outer _ _ c).symm
    · rw [Smoothing.Iso.curve_trans, Smoothing.Iso.curve_trans, S.stateIso_stateCurve, hi,
        A'.stateIso_inner, A.stateIso_inner, ← (R i).stateIso_stateCurve (hR i)]
      exact (D.toArcDiagram.mapIso_inner D.toPlanarArcCode.planar
        (fun i => (R i).stateIso (hR i)) i _).symm
  · rw [S.entry_eq_zero fun hS => hR fun i c => ?_]
    · obtain ⟨i, hi⟩ := not_forall.1 hR
      unfold entry
      rw [smoothingHom_eq_zero D.toArcDiagram D.toPlanarArcCode.planar _ i
        ((R i).entry_eq_zero hi), Limits.zero_comp, Limits.comp_zero]
    · rw [← h' ⟨i, (R i).cross c⟩, ← h ⟨i, c⟩, ← hS, hc]

end OrientedPlanarArcCode.Assembly

end BarNatan
