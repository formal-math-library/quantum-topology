/-
A record in the hole of a radial diagram.
-/
import Canon.Lemmas.BarNatan.Assembly.Record
import Canon.Lemmas.BarNatan.PlanarRadial
import Canon.Lemmas.BarNatan.RegionExists
import Canon.Lemmas.BarNatan.RegionSubstUnit

/-!
# A record in the hole of a radial diagram

Every record is put together from itself in the hole of a radial diagram.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.exists_radial`: there are radial diagrams.
* `BarNatan.OrientedPlanarArcCode.radialAssembly`: a record in the hole of a radial diagram.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedPlanarArcCode

theorem exists_radial (s : List Bool) : ∃ R : OrientedPlanarArcCode (Fin 1) (fun _ => s) s,
    R.toArcDiagram = radial s.length := by
  obtain ⟨R, hR⟩ := (isDrawable_radial s.length).exists_planarArcCode
  have hl : R.toArcDiagram.loops = 0 := congrArg loops hR
  refine ⟨.mk R (fun l => (finCongr hl l).elim0) (fun l => (finCongr hl l).elim0) ?_, hR⟩
  rw [hR]
  rintro (q | ⟨i, p⟩)
  · rfl
  · exact (Bool.not_not _).symm

variable {s : List Bool} (R : OrientedPlanarArcCode (Fin 1) (fun _ => s) s)
  (hR : R.toArcDiagram = radial s.length) (T : OrientedTangleDiagram s)

/-- The end of the disk to which an arc of the radial diagram leads. -/
def radialEnd (x : ArcEnd (Fin 1) (fun _ => s.length) s.length) : Fin s.length :=
  Sum.elim id (fun y => y.2) x

include hR in
theorem radialEnd_pair (x : ArcEnd (Fin 1) (fun _ => s.length) s.length) :
    radialEnd (R.toArcDiagram.pair x) = radialEnd x := by
  rw [hR]
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- The curves of the radial diagram, as curves of the record in its hole. -/
def radialStrand : R.Strand → T.Strand :=
  Curves.lift (fun x => Curves.thru (Sum.inl (radialEnd x)))
    (fun l => (finCongr (congrArg loops hR) l).elim0) fun x =>
      congrArg (fun q => Curves.thru (Sum.inl q)) (R.radialEnd_pair hR x)

/-- The regions of the radial diagram, as regions of the record in its hole. -/
noncomputable def radialRegion (a : Fin R.regions) : Fin T.regions :=
  PlanarArcCode.radialOutGlue R.toPlanarArcCode T.outside.toPlanarArcCode (Sum.inl a)

include hR in
theorem exists_thru_inl (c : R.Strand) : ∃ q, Curves.thru (Sum.inl q) = c := by
  rcases c.exists_rep with ⟨q | ⟨i, p⟩, rfl⟩ | ⟨l, rfl⟩
  · exact ⟨q, rfl⟩
  · refine ⟨p, (Curves.thru_apply _).symm.trans (congrArg Curves.thru ?_)⟩
    rw [hR]
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · exact (finCongr (congrArg loops hR) l).elim0

/-- **A record in the hole of a radial diagram.** -/
noncomputable def radialAssembly : R.Assembly (fun _ => T) T where
  cross := ⟨fun x => x.2, fun c => ⟨0, c⟩, fun ⟨i, c⟩ => by rw [Subsingleton.elim i 0],
    fun _ => rfl⟩
  outer := R.radialStrand hR T
  inner y := y.2
  outerRegion := R.radialRegion T
  innerRegion y := y.2
  oddOver_cross _ := rfl
  start_cross _ _ := rfl
  isGlued := by
    refine ⟨fun _ => rfl, fun c => Or.inr ⟨⟨0, c⟩, rfl⟩, fun {S} f' g' h =>
      ⟨fun c => g' ⟨0, c⟩, fun c => ?_, fun ⟨i, c⟩ => by rw [Subsingleton.elim i 0]⟩⟩
    obtain ⟨q, rfl⟩ := R.exists_thru_inl hR c
    refine (h ⟨0, q⟩).symm.trans (congrArg f' ((Curves.thru_apply _).symm.trans ?_))
    rw [hR]
    rfl
  outer_end _ := rfl
  inner_dart _ _ _ := rfl
  isGlued_region := by
    have g := PlanarArcCode.isGluing_radialOutGlue R.toPlanarArcCode T.outside.toPlanarArcCode hR
    refine .of_forall_bool g.1 (fun ⟨i, o⟩ => ?_) fun k hk a b => g.2.2.2.1 k
      (fun i p => hk ⟨i, some p⟩) (fun i => hk ⟨i, none⟩) a b
    cases o with
    | none => exact g.2.2.1 i
    | some p => exact g.2.1 i p
  base_none := (PlanarArcCode.radialOutGlue_base R.toPlanarArcCode T.outside.toPlanarArcCode hR
    none).symm
  rightLeft_outer c := by
    have g := PlanarArcCode.isGluing_radialOutGlue R.toPlanarArcCode T.outside.toPlanarArcCode hR
    obtain ⟨q, rfl⟩ := R.exists_thru_inl hR c
    have h1 : R.radialRegion T (R.region (Sum.inl q)) = T.region (Sum.inl q) :=
      (g.2.2.2.2.1 q).symm
    have h2 : R.radialRegion T (R.region (R.toArcDiagram.pair (Sum.inl q))) =
        T.region (T.arcs.pair (Sum.inl q)) := by
      rw [hR]
      exact (g.2.1 0 q).trans (T.outside.region_rotPerm (Sum.inl q))
    show (if s.get q = true then _ else _) = Prod.map _ _ (if s.get q = true then _ else _)
    split
    · exact Prod.ext h1.symm h2.symm
    · exact Prod.ext h2.symm h1.symm
  rightLeft_inner i c := rfl

end OrientedPlanarArcCode

end BarNatan
