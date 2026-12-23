import Canon.GaussDiagram.Formula.Statements
import Canon.Lemmas.GaussDiagram.Formula.ArrowDiagram
import Canon.Lemmas.GaussDiagram.Formula.LongIsotopy
import Canon.Lemmas.GaussDiagram.Formula.Restriction
import Canon.Lemmas.GaussDiagram.Long.Isotopy

/-!
# Gauss diagram formulas for long knots: proofs

The pairing with arrow diagrams and the restriction of finite type invariants of long virtual
knots to classical long knots.  Goussarov's theorem is proved in
`Canon.GaussDiagram.Formula.Proofs.Goussarov`.

## Main results

* `GaussDiagramFormula.gaussDiagram_pairing_longKnot_proved`.
* `GaussDiagramFormula.exists_toVirtual_isVassilievOfOrderLE_proved`.
-/

open Knot

namespace GaussDiagramFormula

/-- **The Gauss diagram pairing for long knots.** Two based Gauss diagrams have the same arrow
diagram exactly when an order isomorphism of their ends keeps the arrows and their heads, and
there is then only one. For an arrow diagram `A` the pairing `⟨A, G⟩` is the coefficient of `A`
in the subdiagram sum of `G`, each signed version of `A` counted with the product of its signs,
and for a finite combination `∑ i, c i A i` it is `∑ i, c i ⟨A i, G⟩`. Every regular diagram
of a long knot has exactly one Gauss diagram, every long knot has a
diagram, and a pairing that does not depend on the diagram defines exactly one invariant.

Route: `BasedGaussDiagram.toArrowDiagram_eq_iff` and `BasedGaussDiagram.arrowPairing_single_eq_sum`
for the algebra; general position of a diagram is `Knot.LongKnot.exists_isotopic_isRegular`, a
shear along a regular direction found by Sard's lemma; the Gauss diagram of a regular knot is the
code of its finitely many crossings (`Knot.LongKnot.existsUnique_hasGaussDiagram`). -/
theorem gaussDiagram_pairing_longKnot_proved :
    (∀ D D' : BasedGaussDiagram, D.toArrowDiagram = D'.toArrowDiagram ↔
      ∃! σ : Fin (2 * D.arrows) ≃o Fin (2 * D'.arrows),
        (∀ i, σ (D.partner i) = D'.partner (σ i)) ∧ ∀ i, D'.isHead (σ i) = D.isHead i) ∧
    (∀ (A : WKnot.ArrowDiagram) (G : BasedGaussDiagram),
      BasedGaussDiagram.arrowPairing (Finsupp.single A 1) G =
        (BasedGaussDiagram.subdiagramMap (Finsupp.single G 1)).sum fun B c =>
          if B.toArrowDiagram = A then
            (∏ i ∈ Finset.univ.filter (fun i => B.isHead i = true), (B.sign i : ℤ)) * c
          else 0) ∧
    (∀ (m : ℕ) (c : Fin m → ℤ) (A : Fin m → WKnot.ArrowDiagram) (G : BasedGaussDiagram),
      BasedGaussDiagram.arrowPairing (∑ i, Finsupp.single (A i) (c i)) G =
        ∑ i, c i * BasedGaussDiagram.arrowPairing (Finsupp.single (A i) 1) G) ∧
    (∀ K : LongKnot, K.IsRegular → ∃! G : BasedGaussDiagram, K.HasGaussDiagram G) ∧
    (∀ K : LongKnot, ∃ K', K.Isotopic K' ∧ K'.IsRegular) ∧
    ∀ A : WKnot.ArrowDiagram →₀ ℤ,
      (∀ (K K' : LongKnot) (G G' : BasedGaussDiagram), K.Isotopic K' →
        K.HasGaussDiagram G → K'.HasGaussDiagram G' →
          BasedGaussDiagram.arrowPairing A G = BasedGaussDiagram.arrowPairing A G') →
      ∃! F : LongKnot → ℤ, (∀ K K', K.Isotopic K' → F K = F K') ∧
        ∀ K G, K.HasGaussDiagram G → F K = BasedGaussDiagram.arrowPairing A G := by
  refine ⟨fun D D' => BasedGaussDiagram.toArrowDiagram_eq_iff D D',
    fun A G => BasedGaussDiagram.arrowPairing_single_eq_sum A G,
    fun m c A G => BasedGaussDiagram.arrowPairing_sum_single Finset.univ c A G,
    fun K hK => LongKnot.existsUnique_hasGaussDiagram hK,
    fun K => K.exists_isotopic_isRegular, fun A hA => ?_⟩
  choose D G hD hG using exists_diagram
  refine ⟨fun K => BasedGaussDiagram.arrowPairing A (G K), ⟨fun K K' h => ?_, fun K G' hG' => ?_⟩,
    fun F ⟨hF, hFG⟩ => funext fun K => (hF _ _ (hD K)).trans (hFG _ _ (hG K))⟩
  · exact hA _ _ _ _ (LongKnot.Isotopic.trans
      (LongKnot.Isotopic.trans (LongKnot.Isotopic.symm (hD K)) h) (hD K'))
      (hG K) (hG K')
  · exact (hA _ _ _ _ (hD K) hG' (hG K)).symm

/-- **Finite type invariants of long virtual knots restrict to Vassiliev invariants.** Sending a
classical long knot to the long virtual knot of the Gauss diagram of any of its generic diagrams
is a well defined map `φ`, and if `v` is of finite type of order at most `n` on long virtual
knots, then `v ∘ φ` is a Vassiliev invariant of long knots of order at most `n`.

Route: every long knot has a generic diagram by `GaussDiagramFormula.exists_diagram`; the
Reidemeister theorem for long knots is `Knot.LongKnot.ofDiagram_eq_of_isotopic`, by a generic
perturbation of the isotopy; the resolutions of a singular long knot are crossing changes of one
diagram by `Knot.SingularLongKnot.exists_switch_family`; a crossing change takes an arrow out and
puts its reverse in, so that switched and dashed arrows have one alternating sum:
`Virtual.VirtualLongKnot.IsFiniteTypeLE.sum_switch_eq_zero`. -/
theorem exists_toVirtual_isVassilievOfOrderLE_proved :
    (∀ K : LongKnot, ∃ (K' : LongKnot) (G : BasedGaussDiagram),
      K.Isotopic K' ∧ K'.HasGaussDiagram G) ∧
    ∃ φ : LongKnot → Virtual.VirtualLongKnot,
      (∀ K K' : LongKnot, K.Isotopic K' → φ K = φ K') ∧
      (∀ (K K' : LongKnot) (G : BasedGaussDiagram), K.Isotopic K' → K'.HasGaussDiagram G →
        φ K = Virtual.VirtualLongKnot.ofDiagram G) ∧
      ∀ {A : Type*} [AddCommGroup A] (n : ℕ) (v : Virtual.VirtualLongKnot → A),
        Virtual.VirtualLongKnot.IsFiniteTypeLE n v →
          LongKnot.IsVassilievOfOrderLE n (v ∘ φ) :=
  ⟨exists_diagram, exists_toVirtual⟩

end GaussDiagramFormula
