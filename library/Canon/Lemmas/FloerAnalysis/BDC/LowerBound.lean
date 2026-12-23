/-
The determinant bounds the hat Heegaard Floer homology of the double branched cover from below.
-/
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.FloerAnalysis.BDC.CodeOrientation
import Canon.Lemmas.FloerAnalysis.BDC.CoverHomology
import Canon.Lemmas.FloerAnalysis.BDC.SignedCrossings

/-!
# The lower bound

On a cell code with bigon and square faces the absolute value of the signed crossing matrix is at
most the dimension of the homology of the code, and this matrix presents the first homology of
the manifold.  For the double branched cover of a link the first homology has as many elements as
the determinant, if this is not zero (Ozsváth–Szabó, *On the Heegaard Floer homology of branched
double-covers*, proof of Corollary 1.2).

## Main results

* `FloerAnalysis.BDC.le_finrank_of_isHatHomology`.
-/

open scoped Manifold
open Metric Manifold3

namespace FloerAnalysis.BDC

universe u

/-- Let `Y` be a double cover of the sphere branched along a link of determinant `n` and `V` a hat
Heegaard Floer homology of `Y`.  Then `n` is at most the dimension of `V`, given two facts about
codes of admissible nice diagrams: the combinatorial differential squares to zero, and the signed
crossing matrix presents the first homology of the manifold. -/
theorem le_finrank_of_isHatHomology
    {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    (hsquare : ∀ {g : ℕ} {H₁ H₂ : Set Y} {a b : Fin g → Circle → Y} {w : Y} {m : ℕ}
      {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
      {P : Finset (Fin m × ZMod 4)}, IsHeegaardDiagram g H₁ H₂ a b →
      HeegaardFloer.IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w edge circ P →
      HeegaardFloer.HasBigonSquareFaces edge P → HeegaardFloer.IsAdmissibleCode edge P →
        CodeDarts.IsDartCode edge circ ∧
          HeegaardFloer.hatDifferential edge circ P ∘ₗ
            HeegaardFloer.hatDifferential edge circ P = 0)
    (hpres : ∀ [PathConnectedSpace Y] {g : ℕ} {H₁ H₂ : Set Y} {a b : Fin g → Circle → Y} {w : Y} {m : ℕ}
      {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
      {P : Finset (Fin m × ZMod 4)}, IsHeegaardDiagram g H₁ H₂ a b →
      HeegaardFloer.IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w edge circ P →
        ∀ y₀ : Y, Finite (Additive (Abelianization (FundamentalGroup Y y₀))) →
          ∃ s, IsEndOrientation edge s ∧
            Nat.card (Additive (Abelianization (FundamentalGroup Y y₀))) =
              (crossingMatrix circ (crossingSign s)).det.natAbs)
    {k : ℕ} (hk : 1 ≤ k) {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {D : Diagram.PD} {o : D.Orientation} (hD : D.IsDiagramOf o L)
    {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hπ : IsDoubleBranchedCover π L.toSphere.carrier) {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {n : ℕ} (hn : Knot.IsDeterminant L n)
    (hV : HeegaardFloer.IsHatHomology Y V) : n ≤ Module.finrank (ZMod 2) V := by
  rcases eq_or_ne n 0 with h0 | h0
  · simp [h0]
  obtain ⟨hpc, hcard⟩ := natCard_abelianization_eq_of_isDeterminant hk hD hπ hn h0
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, hdiag, hcode, hfaces, hadm, ⟨e⟩⟩ := hV
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  obtain ⟨hfin, hn'⟩ := hcard y₀
  obtain ⟨s, hs, hdet⟩ := hpres hdiag hcode y₀ hfin
  rw [e.finrank_eq, ← hn', hdet]
  obtain ⟨hc, hd⟩ := hsquare hdiag hcode hfaces hadm
  exact natAbs_det_le_finrank_hatHomology hc hfaces hs hd

end FloerAnalysis.BDC
