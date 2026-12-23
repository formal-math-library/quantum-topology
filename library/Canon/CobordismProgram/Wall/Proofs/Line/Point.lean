import Canon.CobordismGeneral.Assembly.Proofs.FieldModel
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Loop

/-!
# Evaluation at a vertex as restriction, and the framed point of dimension one

Evaluation of coherent transformations at a vertex is restriction of mapping spaces along the map
out of the corepresented diagram.  By the framed theorem in dimension one restriction to the
point with its standard frame is a weak equivalence for targets with duals.

## Main results

* `CobordismProgram.Line.isWeakEquivalence_evalAt_iff`
* `CobordismProgram.Line.isWeakEquivalence_precomp_framesPoint`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord
open CobordismLow (Local.Diagram Local.Index Local.model Opens.fieldBord)
open CobordismGeneral.Assembly (framesPoint exists_coreToFieldBord)

noncomputable section

namespace CobordismProgram.Line

open CobordismLow

/-- **Evaluation at a vertex** is a weak equivalence exactly when restriction along its map out of
the corepresented diagram is one. -/
theorem isWeakEquivalence_evalAt_iff {N : ℕ} {F : Local.Diagram N} {d : Local.Index N}
    (x : (F.obj d) _⦋0⦌) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) :
    IsWeakEquivalence (coherentNat.evalAt (F := F) (G := Functor.uncurry.obj C) d x) ↔
      Canon.IsWeakEquivalence
        (Canon.mapSpace.precomp (Slices.elementMap x) (Local.model C)) := by
  have hid : IsWeakEquivalence
      (coherentNat.evalAt (F := Local.corep d) (G := Functor.uncurry.obj C) d (𝟙 d)) :=
    UniversalElement.isWeakEquivalence_evalAt
      (P := coyoneda.obj (op d))
      { elt := 𝟙 _
        arrow := fun p ↦ p
        map_arrow := fun p ↦ Category.id_comp p
        arrow_map := fun f ↦ Category.id_comp f } (Functor.uncurry.obj C)
  have key : Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp (Slices.elementMap x) (Local.model C)) ↔
        IsWeakEquivalence (coherentNat.precomp (Slices.elementMap x) (Functor.uncurry.obj C)) := by
    rw [← Bridge.isWeakEquivalence_iff, Bridge.precomp_eq,
      Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _),
      Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)]
  rw [key, ← Slices.precomp_elementMap_evalAt]
  exact ⟨fun h ↦ IsWeakEquivalence.of_comp_right hid h, fun h ↦ h.comp hid⟩

/-- **The framed point of dimension one.** For a target with duals restriction from the framed
curves to the point with its standard frame is a weak equivalence. -/
theorem isWeakEquivalence_precomp_framesPoint {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp (Slices.elementMap (framesPoint 1)) (Local.model C)) := by
  obtain ⟨E, hE, hEeval⟩ := exists_coreToFieldBord C hC
  have h := ((cobordism_hypothesis_framed_general_form_one_proved C hC).2 hD).2
  exact (isWeakEquivalence_evalAt_iff _ C).1
    (hE.of_comp_left (h.of_homotopyClass_eq hEeval))

end CobordismProgram.Line
