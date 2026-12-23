/-
The exchange of the dots at the kernels of crossings.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CrossingLiftDiagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerExchanges
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.Unoriented

/-!
# The exchange of the dots at the kernels of crossings

The two sheaves of a crossing, in every shift and twist, are asked to exchange at bounded coherent
objects the dot of a direction with that of the direction with the two crossed entries swapped.
This covers the kernels of the four types of crossings and the plain sheaves.

## Main definitions

* `CautisKamnitzer.HasCrossingExchanges`

## Main results

* `CautisKamnitzer.HasCrossingExchanges.sheaf`, `CautisKamnitzer.HasCrossingExchanges.kernel`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N : ℕ}

variable (N) in
/-- The shifted and twisted sheaves of the crossings exchange the two entries of a direction that
they cross. -/
def HasCrossingExchanges : Prop :=
  ∀ {n : ℕ} (hn : n + 2 < N) (i : Fin (n + 1)) (s t : ℤ)
    (M : (crossingProduct hn.le 2 w).Modules),
    (M = crossingSheaf 2 w hn.le i ∨ M = twistedCrossingSheaf 2 w hn.le i) →
    ∀ (K : DerivedCategory (crossingProduct hn.le 2 w).Modules),
      Nonempty (K ≅ (shiftTwist _ s t).obj (inDegreeZero hn.le 2 w M)) →
      ∀ (e : Fin (n + 2) → ℂ) {A}, isBoundedCoherent _ A →
        ExchangesDots w hn hn K e (swapDirection i e) A

variable {w} {n : ℕ} {hn : n + 2 < N} {A : DerivedCategory (chartDiagram hn.le 2 w).Modules}

/-- The sheaf of a crossing exchanges. -/
theorem HasCrossingExchanges.sheaf (hZ : HasCrossingExchanges w N) (i : Fin (n + 1))
    (e : Fin (n + 2) → ℂ) (hA : isBoundedCoherent _ A) :
    ExchangesDots w hn hn (inDegreeZero hn.le 2 w (crossingSheaf 2 w hn.le i)) e
      (swapDirection i e) A :=
  hZ hn i 0 0 _ (.inl rfl) _ ⟨((shiftTwistZeroIso _).app _).symm⟩ e hA

/-- The kernel of a crossing exchanges. -/
theorem HasCrossingExchanges.kernel (hZ : HasCrossingExchanges w N) (l : Fin 4) (i : Fin (n + 1))
    (e : Fin (n + 2) → ℂ) (hA : isBoundedCoherent _ A) :
    ExchangesDots w hn hn (crossingKernel w hn.le l i) e (swapDirection i e) A := by
  obtain ⟨M, m, k, hM, hK⟩ : ∃ (M : (crossingProduct hn.le 2 w).Modules) (m k : ℤ),
      (M = crossingSheaf 2 w hn.le i ∨ M = twistedCrossingSheaf 2 w hn.le i) ∧
        crossingKernel w hn.le l i = shiftedSheaf M m k := by
    fin_cases l
    exacts [⟨_, _, _, .inl rfl, rfl⟩, ⟨_, _, _, .inr rfl, rfl⟩, ⟨_, _, _, .inl rfl, rfl⟩,
      ⟨_, _, _, .inr rfl, rfl⟩]
  rw [hK]
  refine hZ hn i (-m) k M hM _ ?_ e hA
  obtain ⟨f⟩ := nonempty_shiftedSheaf_iso M (m := m) (k := k) (k' := 0) (s := -m) (t := k) rfl
    (zero_add k)
  exact ⟨f ≪≫ (shiftTwist _ (-m) k).mapIso ((derivedTwistZeroIso _).app _)⟩

end CautisKamnitzer

end
