/-
The U(N) invariant of a plumbed 3-manifold as a sum over the fundamental chamber.
-/
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.KirbyColour

/-!
# The sum over the fundamental chamber

The fermion cancels between the plumbing link and the unknots that normalise it, which leaves the
sum over the weights of the fundamental chamber, translated as the spin structure needs.

## Main results

* `ChernSimons.unitaryPlumbingValue_eq_chamber`
-/

open FurtherTheory.UnitaryPlumbing

namespace ChernSimons

/-- **The invariant by the weights of the fundamental chamber.** -/
theorem unitaryPlumbingValue_eq_chamber (N k : ℕ) {s : ℕ} (Γ : Plumbing.Graph s)
    (hΓ : Γ.graph.IsAcyclic) (hdet : Γ.linkingMatrix.det ≠ 0) (c : Fin s → ℤ)
    (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2]) :
    unitaryPlumbingValue N k Γ hΓ hdet c hc = chamberKirbySum N k Γ c /
      (chamberKirbySum N k (Plumbing.singleVertex 1) 1 ^
          (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
        chamberKirbySum N k (Plumbing.singleVertex (-1)) 1 ^
          (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia) := by
  rw [unitaryPlumbingValue]
  rcases N with _ | n
  · have hC : ∀ t, unitaryColours 0 k t = Set.univ := fun t => by
      ext a; simp [unitaryColours, StrictMono]
    have hA : ∀ e, unitaryChamber 0 k e = Set.univ := fun e => by
      ext a; simp [unitaryChamber, StrictMono]
    have hC' : ⋃ t, unitaryColours 0 k t = Set.univ := by simp only [hC, Set.iUnion_const]
    simp only [chamberKirbySum]
    rw [unitaryKirbySum_zero k Γ _ fun v => hC _, unitaryKirbySum_zero k Γ _ fun v => hA _,
      unitaryKirbySum_zero k _ _ fun _ => hC', unitaryKirbySum_zero k _ _ fun _ => hC',
      unitaryKirbySum_zero k _ _ fun v => hA _, unitaryKirbySum_zero k _ _ fun v => hA _]
  · have hin := Matrix.posInertia_add_negInertia_map_intCast_of_det_ne_zero
      Γ.linkingMatrix_isSymm hdet
    rw [Fintype.card_fin] at hin
    rw [unitaryKirbySum_eq_chamber Γ c hc, unitaryKirbySum_unknot (Or.inl rfl),
      unitaryKirbySum_unknot (Or.inr rfl), mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, hin,
      mul_div_mul_left _ _ (pow_ne_zero s (orbitCard_ne_zero k))]

end ChernSimons
