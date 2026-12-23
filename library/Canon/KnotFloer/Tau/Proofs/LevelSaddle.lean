/-
Grid presentations of two numbered links whose closed braids differ by a letter.
-/
import Canon.KnotFloer.Tau.Proofs.LevelBraid
import Canon.Lemmas.Grid.Concordance.BraidSaddle

/-!
# Presentations of the two sides of a saddle

If two numbered links are closures of braid words that differ by the first letter, the labels of
the strands of the second being those of the first under a map `π` of the numbers, then any two
grid presentations of the links, labelled by the numbers, form a saddle between labelled braids.

## Main results

* `Grid.Diagram.isBraidSaddle_of_presentsAt`: the saddle of two presentations.
-/

open scoped Manifold

namespace Grid

namespace Diagram

/-- **Presentations of closed braids that differ by a letter form a saddle of labelled braids.** -/
theorem isBraidSaddle_of_presentsAt {n n' l s : ℕ} {G : Diagram n} {G' : Diagram n'}
    {start : Fin (l + 1) → Fin n} {start' : Fin l → Fin n'}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1)}
    {K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hG : G.PresentsAt start K) (hG' : G'.PresentsAt start' K')
    {lab : Fin n → Fin (l + 1)} (hlab : ∀ c, lab (G.next c) = lab c)
    (hstart : ∀ i, lab (start i) = i)
    {lab' : Fin n' → Fin l} (hlab' : ∀ c, lab' (G'.next c) = lab' c)
    (hstart' : ∀ i, lab' (start' i) = i)
    {w w' : List (Fin (s - 1) × Bool)} {i : Fin (s - 1)} {b : Bool}
    (hw : w' = (i, b) :: w ∨ w = (i, b) :: w') {f : Fin (l + 1) → Fin s} {f' : Fin l → Fin s}
    {C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (l + 1)}
    {C' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hC : Braid.IsClosedBraidFrom w f C) (hCK : C.toSphere.IsotopicB K)
    (hC' : Braid.IsClosedBraidFrom w' f' C') (hCK' : C'.toSphere.IsotopicB K')
    {g : Fin s → Fin (l + 1)} {π : Fin (l + 1) → Fin l}
    (hg : ∀ k, g (Braid.strandPerm w k) = g k) (hgf : ∀ c, g (f c) = c)
    (hg' : ∀ k, π (g (Braid.strandPerm w' k)) = π (g k)) (hgf' : ∀ c, π (g (f' c)) = c) :
    IsBraidSaddle G lab G' lab' π :=
  ⟨s, w, w', i, b, g, hw, hg, hg', hG.lMarkovEquiv_closedBraid hlab hstart hC hCK hg hgf,
    hG'.lMarkovEquiv_closedBraid hlab' hstart' hC' hCK' (g := π ∘ g) hg' hgf'⟩

end Diagram

end Grid
