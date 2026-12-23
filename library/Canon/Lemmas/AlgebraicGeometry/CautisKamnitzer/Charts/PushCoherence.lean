import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.CechFinite
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushCoherent

/-!
# Pushforward along a factor `Y_n` keeps bounded coherent objects

The stack charts of `Y_n` are projective chart data, so for an object on `Y_n × Y` with bounded
coherent cohomology the Čech complex in the stack charts of `Y_n` of its restrictions to the opens
of `Y` has bounded coherent cohomology.

## Main results

* `CautisKamnitzer.isBoundedCoherent_descend_totalOn_sndSystem`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace CautisKamnitzer

variable {N n : ℕ} {hn : n ≤ N} {ι : Type} [LinearOrder ι] [Fintype ι]
  {e : ι ≃ (Fin n → Fin 2)} {d : ℤ} {w : Fin 2 → ℤ} {Q : Type} [Preorder Q]
  {Y : GradedRingDiagram Q}

/-- **Pushforward on derived categories keeps bounded coherent objects.** -/
theorem isBoundedCoherent_descend_totalOn_sndSystem [IsLocalizing Y]
    {A : DerivedCategory ((chartDiagram hn d w).prod Y).Modules}
    (hA : isBoundedCoherent ((chartDiagram hn d w).prod Y) A) :
    isBoundedCoherent Y ((CochainComplex.descend (AlternatingCech.totalOn
      (sndSystem (X := chartDiagram hn d w) (Y := Y) (chartPos e) fun hS h => chartPos_mono e hS h)
      (AlternatingCech.isUpperFamily_nonemptyFamily ι))).obj A) :=
  GradedRingDiagram.isBoundedCoherent_descend_totalOn_sndSystem
    (fun V _ hM => nonempty_chartRatios_cechSystem hn e V hM) hA

end CautisKamnitzer
