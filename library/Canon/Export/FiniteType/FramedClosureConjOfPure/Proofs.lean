/-
Proof that conjugation by a pure braid keeps the framed closure.
-/
import Canon.Bridge.Proofs.Export.FiniteType.FramedClosure
import Canon.Export.FiniteType.FramedClosureConjOfPure.Statements

/-!
# Conjugation of framed braids: proof
-/

open scoped Manifold

namespace Export

open Braid

/-- Conjugation by a pure braid keeps the framed closures.

Route: conjugate braids have isotopic closures matched along the strands
(`Canon.BraidWord.isIsotopicMatching_closedLink_conj`, the step cited by the older
`closureClass_conj_of_pure`); a pure conjugator fixes the names, so the framings agree
(`Export.IsBraidClosureThrough.conj_of_pure`). -/
theorem isFramedBraidClosure_conj_of_pure_proved {n m : ℕ} (β g : BraidGroup n)
    (hg : g ∈ PureBraidGroup n) (φ : Fin n → ℤ) (lab : Fin n → Fin m)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    (IsBraidClosureThrough (g⁻¹ * β * g) lab L.toLink ∧ ∀ p, L.framing (lab p) = φ p) ↔
      (IsBraidClosureThrough β lab L.toLink ∧ ∀ p, L.framing (lab p) = φ p) :=
  and_congr_left' (IsBraidClosureThrough.conj_of_pure hg)

end Export
