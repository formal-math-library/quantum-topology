/-
Tangle diagrams up to planar isotopy are their records up to renumbering.
-/
import Canon.Lemmas.BarNatan.TangleActUnoriented
import Canon.Lemmas.BarNatan.TanglePicture.Arcs
import Canon.Lemmas.BarNatan.TanglePicture.Isotopic
import Canon.Lemmas.BarNatan.TanglePicture.Realised
import Canon.Lemmas.BarNatan.TanglePicture.Renumbering
import Canon.Lemmas.BarNatan.TanglePicture.Straight
import Canon.Lemmas.Logic.QuotRelation

/-!
# Tangle diagrams and their records

A tangle diagram is a picture in the disc, `BarNatan.TanglePicture`.  The records
`BarNatan.TangleDiagram` list its crossings, the arcs between them and the regions.  Every record is
drawn, every tangle diagram has a record, and two tangle diagrams are isotopic in the plane exactly
when their records differ by the numbering of the crossings, darts, closed curves and regions.

## Main results

* `BarNatan.TanglePicture.exists_drawing`: every tangle diagram has a record.
* `BarNatan.TangleDiagram.exists_equiv_isotopy_classes`: the records up to renumbering are the
  tangle diagrams up to planar isotopy.
-/

open Metric Topology

namespace BarNatan

variable {k : ℕ}

/-- Every tangle diagram is isotopic to the picture that a record draws. -/
theorem TanglePicture.exists_drawing (D : TanglePicture k) :
    ∃ (T : TangleDiagram k) (P : T.Drawing), P.picture.Isotopic D := by
  obtain ⟨F, n, H, ε, hF, hε, h1, hX, hD⟩ := D.exists_straight
  obtain ⟨hFr, hFd⟩ := isotopicB_of_fix hF
  let D' : TanglePicture k := D.image hFd (hF 1 (by simp))
  obtain ⟨Q, rfl, hangle, harcs⟩ := D'.exists_arcPicture H hε h1 hX fun i w hw => (hD i w hw).1
  obtain ⟨c, hc⟩ := Q.exists_isRecord
  let T : TangleDiagram k := .ofOutside c fun _ => false
  obtain ⟨P⟩ : Nonempty T.Drawing := PlanarArcDiagram.nonempty_drawing _
  exact ⟨T, P, (P.isotopic_of_isRecord (D := D') (fun _ => rfl) hε h1 hc hX hangle hD harcs).trans
    (D.isotopic_image hFr hFd _).symm⟩

/-- **Tangle diagrams up to planar isotopy are their records up to renumbering.** -/
theorem TangleDiagram.exists_equiv_isotopy_classes :
    ∃ e : Quot (fun T T' : TangleDiagram k => T.Iso T') ≃
        Quot (fun D D' : TanglePicture k => D.Isotopic D'),
      ∀ (T : TangleDiagram k) (P : T.Drawing), e (Quot.mk _ T) = Quot.mk _ P.picture := by
  have hex : ∀ T : TangleDiagram k, Nonempty T.Drawing := fun T =>
    PlanarArcDiagram.nonempty_drawing _
  obtain ⟨e, he⟩ := Quot.exists_equiv_of_relation
    (ρ := fun (T : TangleDiagram k) (D : TanglePicture k) =>
      ∃ P : T.Drawing, P.picture.Isotopic D)
    (r := fun T T' => T.Iso T') (s := fun D D' => D.Isotopic D')
    (fun T => let ⟨P⟩ := hex T; ⟨P.picture, P, .refl _⟩) (fun D => D.exists_drawing)
    (fun {T T' D} ⟨P, h⟩ => ⟨fun ⟨P', h'⟩ => P.iso_of_isotopic P' (h.trans h'.symm), fun h' =>
      let ⟨P'⟩ := hex T'; ⟨P', (P.isotopic_of_iso P' h').symm.trans h⟩⟩)
    fun {T D D'} ⟨P, h⟩ => ⟨fun ⟨P', h'⟩ =>
      h.symm.trans ((P.isotopic_of_iso P' (.refl T)).trans h'), fun h' => ⟨P, h.trans h'⟩⟩
  exact ⟨e, fun T P => (he T P.picture).2 ⟨P, .refl _⟩⟩

end BarNatan
