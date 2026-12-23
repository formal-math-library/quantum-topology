import Canon.Lemmas.BarNatan.ArcPicture.Realisation
import Canon.Lemmas.BarNatan.ArcPicture.Uniqueness
import Canon.Lemmas.Logic.QuotRelation

/-!
# Planar arc diagrams are pictures up to planar isotopy

## Main results

* `BarNatan.PlanarArcDiagram.exists_equiv_isotopy_classes`: the planar arc diagrams are the isotopy
  classes of their pictures.
-/

namespace BarNatan

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- **The planar arc diagrams are the pictures of planar arc diagrams up to planar isotopy**: the
diagram of a picture is the class of its records. -/
theorem PlanarArcDiagram.exists_equiv_isotopy_classes :
    ∃ e : Quot (fun P P' : ArcPicture ι ks k => P.Isotopic P') ≃ PlanarArcDiagram ι ks k,
      ∀ P c, e (Quot.mk _ P) = mk c ↔ P.IsRecord c :=
  Quot.exists_equiv_of_relation ArcPicture.exists_isRecord ArcPicture.exists_picture
    (fun h => ⟨h.isotopic, fun h' => h'.isRecord h⟩) fun h => ⟨h.iso, h.of_iso⟩

end BarNatan
