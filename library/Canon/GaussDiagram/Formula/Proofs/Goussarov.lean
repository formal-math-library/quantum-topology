import Canon.GaussDiagram.Formula.Statements
import Canon.Lemmas.GaussDiagram.Goussarov.Assembly
import Canon.Lemmas.GaussDiagram.Goussarov.FingerMove

/-!
# Goussarov's theorem: proof

Finite type invariants of long knots are given by Gauss diagram formulas.

## Main results

* `GaussDiagramFormula.exists_pairing_eq_of_isVassilievOfOrderLE_proved`.
-/

open Knot

namespace GaussDiagramFormula

/-- **Goussarov's theorem.** For every integer-valued invariant `v` of long knots of order at
most `n` there is a finite integer combination `A` of based Gauss diagrams with at most `n`
arrows each such that, for every long knot `K` and every generic diagram of it, with Gauss
diagram `G`, one has `v K = ⟨A, G⟩`.

Route: the proof of the source (13.1.2 to 13.1.7), by the descending algorithm on diagrams of
singular long knots. The Vassiliev skein relation removes leftward arrows
(`GaussWord.Drawing.exists_skein`), finger moves remove prohibited pairs and keep the value
(`GaussWord.Drawing.exists_finger`), and the invariant vanishes on more than `n` chords
(`GaussWord.Drawing.value_eq_zero`). So it extends to all Gauss diagrams
(`GaussWord.Theory.ext_eq_value`). Of Lemma 13.1.5 the uniqueness is used
(`GaussWord.Drawing.value_descending`), not the existence: the extension is zero on a descending
diagram whose chords come from no singular knot with such a diagram. The coefficients are the finite
differences of the extension (`GaussWord.Theory.sum_coeff_restrict`), and they vanish above `n`
arrows (`GaussWord.Theory.coeff_eq_zero`). -/
theorem exists_pairing_eq_of_isVassilievOfOrderLE_proved (n : ℕ) (v : LongKnot → ℤ)
    (hv : LongKnot.IsVassilievOfOrderLE n v) :
    ∃ A : BasedGaussDiagram.ZGD, (∀ B ∈ A.support, B.arrows ≤ n) ∧
      ∀ (K K' : LongKnot) (G : BasedGaussDiagram), K.Isotopic K' → K'.HasGaussDiagram G →
        v K = BasedGaussDiagram.pairing A G :=
  GaussWord.Drawing.exists_pairing_eq hv fun d _ _ _ _ _ _ _ _ h h₁ h₂ hb =>
    d.exists_finger hv.1 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h₁ h₂ hb

end GaussDiagramFormula
