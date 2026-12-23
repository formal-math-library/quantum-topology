/-
Grid presentations of the two levels of a birth or of a saddle.
-/
import Canon.KnotFloer.Tau.Proofs.LevelBraid
import Canon.KnotFloer.Tau.Proofs.LevelSaddle
import Canon.Lemmas.Diagram.BirthBraid
import Canon.Lemmas.Diagram.SaddleBraid
import Canon.Lemmas.Grid.Concordance.BraidBirth

/-!
# Presentations of the two levels of a step

Let two plane diagrams differ by the birth of a curve or by a saddle, and let grid presentations of
their links, at marked columns, be labelled by the numbers of the components.  Then the labelled
braids of the presentations differ by one straight strand, or by one letter.

## Main results

* `Grid.Diagram.isBraidBirth_of_isBirthIn`: the two levels of a birth.
* `Grid.Diagram.isBraidSaddle_of_isSaddleIn`: the two levels of a saddle.
-/

open scoped Manifold
open _root_.Diagram (PlaneDiagram)

namespace Grid

namespace Diagram

variable {n n' l : ℕ} {G : Diagram n} {G' : Diagram n'} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- **Presentations of the two levels of a birth differ by a straight strand.** -/
theorem isBraidBirth_of_isBirthIn {D : PlaneDiagram l} {D' : PlaneDiagram (l + 1)}
    {j₀ : Fin (l + 1)} (h : D.IsBirthIn D' j₀ x r)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hL : D.IsDiagramOf L)
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (l + 1)}
    (hL' : D'.IsDiagramOf L')
    {start : Fin l → Fin n} (hG : G.PresentsAt start L.toSphere)
    {start' : Fin (l + 1) → Fin n'} (hG' : G'.PresentsAt start' L'.toSphere)
    {lab : Fin n → Fin l} (hlab : ∀ c, lab (G.next c) = lab c) (hstart : ∀ i, lab (start i) = i)
    {lab' : Fin n' → Fin (l + 1)} (hlab' : ∀ c, lab' (G'.next c) = lab' c)
    (hstart' : ∀ i, lab' (start' i) = i) :
    IsBraidBirth G lab G' lab' j₀ := by
  obtain ⟨s, w, f, g, C, w', f', C', hC, hCL, hg, hgf, hw', hC', hCL', hg', hgf'⟩ :=
    h.exists_labelledBraids hL hL'
  refine ⟨s, w, g, hg, hG.lMarkovEquiv_closedBraid hlab hstart hC
    (Knot.Link.isotopic_toSphere_iff.2 hCL) hg hgf, ?_⟩
  rw [← hw']
  exact hG'.lMarkovEquiv_closedBraid hlab' hstart' hC'
    (Knot.Link.isotopic_toSphere_iff.2 hCL') hg' hgf'

/-- **Presentations of the two levels of a saddle differ by a letter**, the numbers mapped by
having a common branch off the disc. -/
theorem isBraidSaddle_of_isSaddleIn {D : PlaneDiagram (l + 1)} {D' : PlaneDiagram l}
    (h : D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (l + 1)}
    (hL : D.IsDiagramOf L)
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hL' : D'.IsDiagramOf L')
    {start : Fin (l + 1) → Fin n} (hG : G.PresentsAt start L.toSphere)
    {start' : Fin l → Fin n'} (hG' : G'.PresentsAt start' L'.toSphere)
    {lab : Fin n → Fin (l + 1)} (hlab : ∀ c, lab (G.next c) = lab c)
    (hstart : ∀ i, lab (start i) = i)
    {lab' : Fin n' → Fin l} (hlab' : ∀ c, lab' (G'.next c) = lab' c)
    (hstart' : ∀ i, lab' (start' i) = i)
    {π : Fin (l + 1) → Fin l} (hπ : ∀ i j, D.SharesBranchOff D' x r i j → π i = j) :
    IsBraidSaddle G lab G' lab' π := by
  obtain ⟨s, w, w', i, b, f, f', C, C', g, g', hw, hC, hCL, hC', hCL', hgf, hg, hgf', hg', hsb,
    -⟩ := PlaneDiagram.IsSaddleIn.exists_closedBraids h hL hL'
  have hgg : ∀ k, π (g k) = g' k := fun k => hπ _ _ (hsb k)
  exact isBraidSaddle_of_presentsAt hG hG' hlab hstart hlab' hstart' hw hC
    (Knot.Link.isotopic_toSphere_iff.2 hCL) hC' (Knot.Link.isotopic_toSphere_iff.2 hCL') hg hgf
    (fun k => by simp only [hgg, hg']) (fun c => by rw [hgg, hgf'])

end Diagram

end Grid
