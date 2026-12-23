/-
Planar arc diagrams are the isotopy classes of their pictures.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Record
import Canon.Lemmas.BarNatan.ArcDrawing.RecordUnique

/-!
# Planar arc diagrams as isotopy classes of pictures

Every planar arc diagram has a picture (`RefinedNotions.nonempty_pictureOf`).  Conversely every picture
is one of exactly one planar arc diagram, and two pictures are of one diagram exactly when they are
isotopic.

## Main results

* `RefinedNotions.ArcPicture.existsUnique_pictureOf`: the diagram of a picture.
* `RefinedNotions.PictureOf.eq_iff_isotopic`: the pictures of one diagram.
-/

open BarNatan
open scoped unitInterval

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ}

/-- **Every picture is a picture of exactly one planar arc diagram.** -/
theorem ArcPicture.existsUnique_pictureOf (P : ArcPicture ks p) :
    ∃! D : PlanarArcDiagram (Fin d) ks k, ∃ Q : PictureOf D p, Q.toArcPicture = P := by
  obtain ⟨D, hD⟩ := P.exists_shows
  refine ⟨.mk D, ⟨⟨P, hD⟩, rfl⟩, ?_⟩
  rintro D' ⟨Q, rfl⟩
  obtain ⟨D', rfl⟩ := D'.exists_mk
  exact Quot.sound (Q.shows.iso hD)

/-- **Two pictures are pictures of one planar arc diagram exactly when they are isotopic** in the
disc, where the points of the unit circle are kept and hole is carried to hole. -/
theorem PictureOf.eq_iff_isotopic {D D' : PlanarArcDiagram (Fin d) ks k} (Q : PictureOf D p)
    (Q' : PictureOf D' p) : D = D' ↔ ∃ F : I → ℂ ≃ₜ ℂ, Continuous (fun x : I × ℂ => F x.1 x.2) ∧
      (∀ t z, ‖z‖ = 1 → F t z = z) ∧ (∀ z, F 0 z = z) ∧
      (∀ i w, ‖w‖ ≤ 2 → F 1 (Q.hole i w) = Q'.hole i w) ∧ F 1 '' Q.strands = Q'.strands := by
  obtain ⟨D, rfl⟩ := D.exists_mk
  obtain ⟨D', rfl⟩ := D'.exists_mk
  have hQ : Q.toArcPicture.Shows D := Q.shows
  have hQ' : Q'.toArcPicture.Shows D' := Q'.shows
  rw [← hQ.iff_isotopic, PlanarArcDiagram.mk_eq_mk_iff]
  exact ⟨fun h => hQ'.of_iso h.symm, fun h => h.iso hQ'⟩

end RefinedNotions
