import Canon.Lemmas.AnnularIsotopy.Proofs.GeneralPosition
import Canon.Lemmas.FurtherNotions.AnnularLink
import Canon.FurtherNotions.AnnularIsotopy.Proofs

/-!
# The annular diagram of a tangle in the plane

An annular Temperley–Lieb tangle in the plane is isotopic to one that is read as a word of cups and
caps, and the word draws a shaded annular diagram and some circles that bound discs.  So the shaded
annular diagrams are the tangles without such circles, up to isotopies of the annulus that fix both
rectangles.

## Main results

* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.exists_shadedDiagram`: the two notions agree.
-/

open AnnularTL PlanarAlgebraB FurtherNotions.AnnularLink

namespace ComparisonTheorems.AnnularIsotopy

open Examples

/-- **Annular diagrams are annular tangles in the plane up to isotopy.**  Every tangle has a shaded
diagram and a number of circles that bound discs, those of any word that reads the tangle.  Isotopic
tangles have the same ones, every shaded diagram is that of a tangle without such circles, and this
tangle is determined up to an isotopy of the annulus that fixes both rectangles. -/
theorem GeometricTangle.exists_shadedDiagram (a b : ShadedObj) :
    ∃ F : GeometricTangle a b → ShadedDiagram a b × ℕ,
      (∀ (w : AnnularTLTangle a b) (T : GeometricTangle a b), T.Realizes w →
        (F T).1.1 = diagram w ∧ (F T).2 = circles w) ∧
      (∀ T T' : GeometricTangle a b, T.IsIsotopic T' → F T = F T') ∧
      (∀ D : ShadedDiagram a b, ∃ T : GeometricTangle a b, F T = (D, 0)) ∧
      ∀ T T' : GeometricTangle a b, F T = F T' → (F T).2 = 0 → T.IsIsotopic T' := by
  obtain ⟨hex, hiff⟩ := isIsotopic_iff_isIsotopic_of_realizes_proved a b
  choose R W hR hW using fun T : GeometricTangle a b => T.exists_isIsotopic_realizes
  have hF {w : AnnularTLTangle a b} {T : GeometricTangle a b} (hT : T.Realizes w) :
      diagram (W T) = diagram w ∧ circles (W T) = circles w :=
    (eq_of_isIsotopic ((hiff _ _ _ _ hT (hW T)).2 (hR T))).imp Eq.symm Eq.symm
  refine ⟨fun T => (⟨diagram (W T), isShaded_diagram (W T)⟩, circles (W T)), fun w T hT => hF hT,
    fun T T' h => ?_, fun D => ?_, fun T T' h h₀ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := eq_of_isIsotopic ((hiff _ _ _ _ (hW T) (hW T')).2
      (isIsotopic_trans (isIsotopic_symm (hR T)) (isIsotopic_trans h (hR T'))))
    exact Prod.ext (Subtype.ext h₁) h₂
  · obtain ⟨w, h₁, h₂⟩ := exists_diagram_eq D
    obtain ⟨T, hT⟩ := hex w
    exact ⟨T, Prod.ext (Subtype.ext ((hF hT).1.trans h₁)) ((hF hT).2.trans h₂)⟩
  · have h₁ : diagram (W T) = diagram (W T') := congrArg (fun X => X.1.1) h
    have h₂ : circles (W T) = circles (W T') := congrArg Prod.snd h
    have h₃ : (W T).IsIsotopic (W T') :=
      isIsotopic_of_drawing_eq (by rw [drawing_eq, drawing_eq, h₁, h₂]) h₀
    exact isIsotopic_trans (hR T) (isIsotopic_trans ((hiff _ _ _ _ (hW T) (hW T')).1 h₃)
      (isIsotopic_symm (hR T')))

end ComparisonTheorems.AnnularIsotopy
