/-
Oriented tangle diagrams up to planar isotopy are their records up to renumbering.
-/
import Canon.Lemmas.BarNatan.TanglePicture.Directions
import Canon.Lemmas.BarNatan.TanglePicture.IsotopyClasses
import Canon.Lemmas.BarNatan.TanglePicture.OrientedDrawn
import Canon.Lemmas.BarNatan.TanglePicture.OrientedIsotopic
import Canon.Lemmas.BarNatan.TanglePicture.Pullback

/-!
# Oriented tangle diagrams and their records

An oriented tangle diagram is a picture in the disc, `BarNatan.OrientedTanglePicture`.  Every record
`BarNatan.OrientedTangleDiagram` draws such pictures, every picture is isotopic to one that a record
draws, and two pictures are isotopic in the plane exactly when their records differ by the numbering
of the crossings, darts, closed curves and regions.

## Main results

* `BarNatan.OrientedTangleDiagram.exists_equiv_isotopy_classes`: the records up to renumbering are
  the oriented tangle diagrams up to planar isotopy.
-/

namespace BarNatan

variable {s : List Bool}

/-- Every oriented tangle diagram is isotopic to one that a record draws. -/
theorem OrientedTanglePicture.exists_draws (D : OrientedTanglePicture s) :
    ∃ (T : OrientedTangleDiagram s) (D' : OrientedTanglePicture s), T.Draws D' ∧ D'.Isotopic D := by
  obtain ⟨T, P, f, hf⟩ := D.toTanglePicture.exists_drawing
  obtain ⟨D', hD', h⟩ := exists_isIsotopic hf
  obtain ⟨T', hT'⟩ := exists_draws_of_picture hD'.symm
  exact ⟨T', D', hT', f, h⟩

/-- **Oriented tangle diagrams up to planar isotopy are their records up to renumbering**: the class
of a record corresponds to the class of the diagrams that it draws. -/
theorem OrientedTangleDiagram.exists_equiv_isotopy_classes :
    ∃ e : Quot (fun T T' : OrientedTangleDiagram s => T.Iso T') ≃
        Quot (fun D D' : OrientedTanglePicture s => D.Isotopic D'),
      ∀ T D, e (Quot.mk _ T) = Quot.mk _ D ↔ ∃ D', T.Draws D' ∧ D'.Isotopic D :=
  Quot.exists_equiv_of_relation
    (fun T => let ⟨D, h⟩ := T.exists_draws; ⟨D, D, h, .refl D⟩) (fun D => D.exists_draws)
    (fun {_ T' _} ⟨_, h, h₁⟩ => ⟨fun ⟨_, h', h₂⟩ => h.iso h' (h₁.trans h₂.symm), fun hT =>
      let ⟨D₂, h'⟩ := T'.exists_draws; ⟨D₂, h', (h.isotopic h' hT).symm.trans h₁⟩⟩)
    fun {T _ _} ⟨D₁, h, h₁⟩ => ⟨fun ⟨_, h', h₂⟩ =>
      h₁.symm.trans ((h.isotopic h' (.refl T)).trans h₂), fun hD => ⟨D₁, h, h₁.trans hD⟩⟩

end BarNatan
