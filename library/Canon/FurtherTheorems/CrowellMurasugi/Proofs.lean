/-
The genus of the surface of Seifert's algorithm, for every alternating diagram of a knot: proof.
-/
import Canon.Lemmas.Knot.Split
import Canon.FurtherTheorems.CrowellMurasugi.Statements
import Canon.StandardForms.AlexanderBreadth.Proofs

/-!
# Seifert's algorithm on an alternating diagram of a knot: proof

* `FurtherTheorems.CrowellMurasugi.isOfType_genus_and_breadth_of_isAlternating_proved`: the theorem.
-/

open scoped Manifold LaurentPolynomial

namespace FurtherTheorems.CrowellMurasugi

open Knot StandardForms.AlexanderBreadth

/-- **Seifert's algorithm on any alternating diagram gives a surface of least genus.**

Route: this is the case of one component of the theorem on links,
`StandardForms.AlexanderBreadth.exists_surface_and_genus_and_breadth_proved`, whose diagrams may
have nugatory crossings; a knot is never split. -/
theorem isOfType_genus_and_breadth_of_isAlternating_proved
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : Diagram.PD) (o : D.Orientation)
    (hD : D.IsDiagramOf o K) (ha : D.IsAlternating) :
    (∃ F, IsSeifertAlgorithmSurface D o K F) ∧
      (∀ F, IsSeifertAlgorithmSurface D o K F → Surface.IsOfType F K.genus 1 0) ∧
      (∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix K V) ∧
      ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix K V →
        LaurentPolynomial.breadth V.seifertAlexander = ((2 * K.genus : ℕ) : WithBot ℕ) := by
  obtain ⟨⟨F, hF⟩, h⟩ := exists_surface_and_genus_and_breadth_proved K one_pos
    (K.not_isSplitLink_of_le_one le_rfl) D o hD ha
  obtain ⟨g, -, -, -, ⟨r, V, ν, hν, hV⟩, -, h1⟩ := h F hF
  obtain ⟨rfl, hbr⟩ := h1 rfl
  refine ⟨⟨F, hF⟩, fun F' hF' => ?_, ⟨r, V, F, ν, hν, hV⟩, hbr⟩
  obtain ⟨g', ⟨-, hg'⟩, -, -, -, -, h1'⟩ := h F' hF'
  exact (h1' rfl).1 ▸ hg'

end FurtherTheorems.CrowellMurasugi
