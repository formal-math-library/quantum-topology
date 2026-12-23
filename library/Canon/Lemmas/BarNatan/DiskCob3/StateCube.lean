/-
The cube of a drawn tangle diagram as a cube of the smoothings of its picture.
-/
import Canon.Lemmas.BarNatan.DiskCob3.DrawingBracket
import Canon.Lemmas.BarNatan.DiskCob3.States

/-!
# The cube of a drawn tangle diagram as a cube of states of its picture

The smoothings of a crossing whose odd strand is under are those of a crossing whose odd strand is
over, exchanged.  So the smoothings of a drawn tangle diagram are smoothings of a picture of
crossings, whichever strands are over.

## Main results

* `BarNatan.TangleDiagram.Drawing.exists_complex_iso_state`: the complex of a drawn tangle diagram
  is that of a cube of smoothings of its picture, with the coordinates renamed and exchanged.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

namespace DiskCob3

/-- The smoothings of a crossing whose odd strand is under are those of a crossing whose odd strand
is over, exchanged. -/
theorem crossing_eq (o b : Bool) : crossing o b = crossing true (o == b) := by
  cases o <;> cases b <;> rfl

theorem crossingCob_comp_eqToHom (o b b' : Bool) :
    crossingCob o b b' ≫ eqToHom (crossing_eq o b') =
      eqToHom (crossing_eq o b) ≫ crossingCob true (o == b) (o == b') := by
  cases o <;> cases b <;> cases b' <;> exact (Category.comp_id _).trans (Category.id_comp _).symm

end DiskCob3

namespace TangleDiagram.Drawing

variable {k : ℕ} {T : TangleDiagram k} (P : T.Drawing)

/-- The states of a picture of crossings that belong to the states of the diagram. -/
theorem exists_iso_state : ∃ θ : ∀ s : T.State,
    P.smoothing s ≅ ArcPicture.state P.isCollared fun c => T.oddOver c == s c,
    ∀ s s', P.cubeCob s s' ≫ (θ s').hom = (θ s).hom ≫ ArcPicture.stateCob P.isCollared _ _ := by
  refine ⟨fun s => P.cobOp.mapIso (Pi.isoMk fun c => eqToIso (DiskCob3.crossing_eq _ _)),
    fun s s' => ?_⟩
  refine (P.cobOp.map_comp _ _).symm.trans ((congrArg P.cobOp.map (funext fun c =>
    DiskCob3.crossingCob_comp_eqToHom (T.oddOver c) (s c) (s' c))).trans (P.cobOp.map_comp _ _))

/-- The formal complex of a drawn tangle diagram is that of a cube of states of its picture, with
the coordinates renamed. -/
theorem exists_complex_iso_state {κ : Type} [Fintype κ] [DecidableEq κ] (f : T.Crossing ≃ κ)
    {g : (κ → Bool) → T.State} (hg : ∀ s c, g s c = (T.oddOver c == s (f c))) :
    ∃ hM : IsCommCube fun s s' => (DiskCob3l.proj (circlePoints k)).map
        (ArcPicture.stateCob P.isCollared (g s) (g s')),
      ∀ (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (lo' : LinearOrder κ)
        (so' : LinearOrder (κ → Bool)) (shift : ℤ),
        Nonempty ((P.complex lo so shift).obj ≅ cubeComplex _ hM lo' so' shift) := by
  obtain ⟨θ, hθ⟩ := P.exists_iso_state
  obtain rfl : g = fun s c => T.oddOver c == cubeReindex f.symm s c :=
    funext fun s => funext fun c => hg s c
  let Θ (s : κ → Bool) := (DiskCob3l.proj (circlePoints k)).mapIso (θ (cubeReindex f.symm s))
  have hΘ (s s' : κ → Bool) := congrArg (DiskCob3l.proj (circlePoints k)).map
    (hθ (cubeReindex f.symm s) (cubeReindex f.symm s'))
  simp only [Functor.map_comp] at hΘ
  have hM := (P.isCommCube_cubeClass.reindex f.symm).of_isCubeHom Θ fun s s' _ => hΘ s s'
  refine ⟨hM, fun lo so lo' so' shift => ?_⟩
  obtain ⟨i⟩ := nonempty_cubeComplex_iso_of_reindex f.symm hM P.isCommCube_cubeClass
    (fun s => (Θ s).symm) (fun s s' => (Iso.inv_comp_eq _).2
      (((Iso.eq_comp_inv _).2 (hΘ s s')).trans (Category.assoc _ _ _))) lo' so' lo so shift
  exact ⟨i.symm⟩

end TangleDiagram.Drawing

end BarNatan
