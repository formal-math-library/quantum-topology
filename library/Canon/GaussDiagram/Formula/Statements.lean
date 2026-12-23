import Canon.GaussDiagram.Formula.LongGaussDiagram
import Canon.GaussDiagram.Formula.LongFiniteType
import Canon.GaussDiagram.Formula.Pairing
import Canon.GaussDiagram.Formula.LongVirtualKnot

/-!
# Gauss diagram formulas for long knots: statements

The pairing with arrow diagrams and the invariants it defines, Goussarov's theorem, and the
restriction of finite type invariants of long virtual knots to classical long knots.
-/

open Knot

namespace GaussDiagramFormula

/-- **The Gauss diagram pairing for long knots.** Two based Gauss diagrams have the same arrow
diagram exactly when an order isomorphism of their ends keeps the arrows and their heads, and
there is then only one. For an arrow diagram `A` the pairing `⟨A, G⟩` is the coefficient of `A`
in the subdiagram sum of `G`, each signed version of `A` counted with the product of its signs,
and for a finite combination `∑ i, c i A i` it is `∑ i, c i ⟨A i, G⟩`. Every regular diagram
of a long knot has exactly one Gauss diagram, every long knot has a
diagram, and whenever the value `⟨A, G_D⟩` is the same for all diagrams `D` of each long knot,
there is exactly one invariant of long knots taking this value on every diagram.

Catalogue: qt-thm-w-gauss-diagram-pairing-a-g-for-long-knots
First proved or stated (we believe): Polyak, Viro (1994), Gauss diagram formulas for Vassiliev invariants. -/
theorem gaussDiagram_pairing_longKnot :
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
        ∀ K G, K.HasGaussDiagram G → F K = BasedGaussDiagram.arrowPairing A G := sorry

/-- **Goussarov's theorem.** For every integer-valued invariant `v` of long knots of order at
most `n` there is a finite integer combination `A` of based Gauss diagrams with at most `n`
arrows each such that, for every long knot `K` and every generic diagram of it, with Gauss
diagram `G`, one has `v K = ⟨A, G⟩`.

Catalogue: qt-thm-w-goussarov-s-theorem-vassiliev-invariants-of-long
First proved or stated (we believe): Goussarov, in Goussarov, Polyak, Viro (2000), Finite-type invariants of classical and virtual knots. -/
theorem exists_pairing_eq_of_isVassilievOfOrderLE (n : ℕ) (v : LongKnot → ℤ)
    (hv : LongKnot.IsVassilievOfOrderLE n v) :
    ∃ A : BasedGaussDiagram.ZGD, (∀ B ∈ A.support, B.arrows ≤ n) ∧
      ∀ (K K' : LongKnot) (G : BasedGaussDiagram), K.Isotopic K' → K'.HasGaussDiagram G →
        v K = BasedGaussDiagram.pairing A G := sorry

/-- **Finite type invariants of long virtual knots restrict to Vassiliev invariants.** Sending a
classical long knot to the long virtual knot of the Gauss diagram of any of its generic diagrams
is a well defined map `φ`, and if `v` is of finite type of order at most `n` on long virtual
knots, with values in an abelian group, then `v ∘ φ` is a Vassiliev invariant of long knots of
order at most `n`.

Catalogue: qt-thm-w-restricting-gpv-virtual-finite-type-invariants-t
First proved or stated (we believe): Goussarov, Polyak, Viro (2000), Finite-type invariants of classical and virtual knots. -/
theorem exists_toVirtual_isVassilievOfOrderLE :
    (∀ K : LongKnot, ∃ (K' : LongKnot) (G : BasedGaussDiagram),
      K.Isotopic K' ∧ K'.HasGaussDiagram G) ∧
    ∃ φ : LongKnot → Virtual.VirtualLongKnot,
      (∀ K K' : LongKnot, K.Isotopic K' → φ K = φ K') ∧
      (∀ (K K' : LongKnot) (G : BasedGaussDiagram), K.Isotopic K' → K'.HasGaussDiagram G →
        φ K = Virtual.VirtualLongKnot.ofDiagram G) ∧
      ∀ {A : Type*} [AddCommGroup A] (n : ℕ) (v : Virtual.VirtualLongKnot → A),
        Virtual.VirtualLongKnot.IsFiniteTypeLE n v →
          LongKnot.IsVassilievOfOrderLE n (v ∘ φ) := sorry

end GaussDiagramFormula
