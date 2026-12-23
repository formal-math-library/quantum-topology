import Canon.Export.Skein.StableProjectionJonesWenzl.Statements
import Canon.Lemmas.Export.Skein.StableRecursion
import Canon.Lemmas.Export.Skein.StableTangleAlgebra

/-!
# Stable projections and Jones–Wenzl idempotents: proof

The recursion of the stable projections is Wenzl's recursion, read through the maps of the
Temperley–Lieb algebras into the stable tangles.
-/

open TemperleyLiebB

namespace Export

/-- The stable projections are the images of the Jones–Wenzl idempotents.

Route: `Export.eq_map_jonesWenzl_of_recursion` applied to the maps `StableTangle.of`, which are
unital, multiplicative and blind to a strand on the right (`Export.stableTangle_of_one`,
`Export.stableTangle_of_mul`, `Export.stableTangle_of_addStrand`); the shifted turnback is the last
generator (`Export.shift_iterate_turnback`) and the quotient of quantum integers is that of the
Chebyshev values (`Export.eval_S_div_eq_neg_qInt_div`).  Departures: the older theorem over a field
is not used. -/
theorem projection_stableStrands_proved {k : Type*} [CommRing k] (q : kˣ) :
    let δ : k := -QuantumGroup.qInt q 2
    (∀ n, stableProjection k q n = StableTangle.of k δ n (jonesWenzl k δ n)) ∧
      (stableProjection k q 0 = 1 ∧ StableTangle.of k δ 0 (jonesWenzl k δ 0) = 1) ∧
      (stableProjection k q 1 = 1 ∧ StableTangle.of k δ 1 (jonesWenzl k δ 1) = 1) ∧
      ∀ n : ℕ, stableProjection k q (n + 2) = stableProjection k q (n + 1) -
        ((Polynomial.Chebyshev.S k n).eval δ *
            Ring.inverse ((Polynomial.Chebyshev.S k (n + 1)).eval δ)) •
          (stableProjection k q (n + 1) *
            StableTangle.of k δ (n + 2) (TL.gen k δ n (Nat.lt_succ_self (n + 1))) *
            stableProjection k q (n + 1)) := by
  intro δ
  have hδ : δ = -QuantumGroup.qInt q 2 := rfl
  have h0 : stableProjection k q 0 = 1 := rfl
  have h1 : stableProjection k q 1 = 1 := by
    simp only [stableProjection, Nat.cast_zero, QuantumGroup.qInt_zero, zero_mul, zero_smul,
      add_zero]
  have hstep : ∀ n, stableProjection k q (n + 2) = stableProjection k q (n + 1) +
      (QuantumGroup.qInt q (n + 1 : ℕ) * Ring.inverse (QuantumGroup.qInt q (n + 2 : ℕ))) •
        (stableProjection k q (n + 1) *
          StableTangle.of k δ (n + 2) (TL.gen k δ n (Nat.lt_succ_self (n + 1))) *
          stableProjection k q (n + 1)) := fun n => by
    rw [← shift_iterate_turnback n]
    rfl
  refine ⟨eq_map_jonesWenzl_of_recursion q hδ (fun n => StableTangle.of k δ n) _ _
      stableTangle_of_one (fun _ => stableTangle_of_mul) (fun _ => stableTangle_of_addStrand)
      (fun _ => rfl) h0 h1 hstep,
    ⟨h0, stableTangle_of_one 0⟩, ⟨h1, stableTangle_of_one 1⟩, fun n => ?_⟩
  rw [hstep n, eval_S_div_eq_neg_qInt_div q hδ, neg_smul, sub_neg_eq_add]

end Export
