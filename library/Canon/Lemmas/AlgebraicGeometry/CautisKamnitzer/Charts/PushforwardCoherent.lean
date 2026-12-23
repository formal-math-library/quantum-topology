import Canon.AlgebraicGeometry.EquivariantSheaf.Pushforward
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.PushCoherence

/-!
# The derived pushforward from `Y_n × Y` to `Y` keeps bounded coherent objects

The derived pushforward along the second projection is the Čech complex in the stack charts of
`Y_n`, so it sends the bounded coherent derived category of `Y_n × Y` to that of `Y`.

## Main results

* `CautisKamnitzer.isBoundedCoherent_derivedPushforwardSnd`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace CautisKamnitzer

variable {N n : ℕ} (hn : n ≤ N) [LinearOrder (Fin n → Fin 2)] (d : ℤ) (w : Fin 2 → ℤ) {Q : Type}
  [Preorder Q] (Y : GradedRingDiagram Q)

omit [LinearOrder (Fin n → Fin 2)] in
/-- The charts of a set of words, in the numbering by the words themselves. -/
theorem chartPos_refl :
    chartPos (Equiv.refl (Fin n → Fin 2)) = (GradedRingDiagram.chartPos : Finset _ → ChartSet n) :=
  funext fun S => Subtype.ext <| by
    by_cases h : S.Nonempty
    · simp [chartPos, GradedRingDiagram.chartPos, h]
    · simp [chartPos, GradedRingDiagram.chartPos, h]

/-- **The derived pushforward keeps bounded coherent objects.** -/
theorem isBoundedCoherent_derivedPushforwardSnd [IsLocalizing Y]
    {A : DerivedCategory ((chartDiagram hn d w).prod Y).Modules}
    (hA : isBoundedCoherent ((chartDiagram hn d w).prod Y) A) :
    isBoundedCoherent Y ((derivedPushforwardSnd (chartDiagram hn d w) Y).obj A) := by
  have key : ∀ (pos : Finset (Fin n → Fin 2) → ChartSet n)
      (hpos : ∀ {S T : Finset (Fin n → Fin 2)}, S.Nonempty → S ⊆ T → pos S ≤ pos T),
      pos = chartPos (Equiv.refl _) →
      isBoundedCoherent Y ((CochainComplex.descend (AlternatingCech.totalOn
        (sndSystem (X := chartDiagram hn d w) (Y := Y) pos hpos)
        (AlternatingCech.isUpperFamily_nonemptyFamily _))).obj A) := by
    rintro pos hpos rfl
    exact isBoundedCoherent_descend_totalOn_sndSystem (e := Equiv.refl _) hA
  exact key _ _ chartPos_refl.symm

end CautisKamnitzer
