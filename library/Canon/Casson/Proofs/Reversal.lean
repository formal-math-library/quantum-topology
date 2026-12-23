import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Casson.Statements
import Canon.Other.Proofs.Manifold.Casson.Basic.Proofs

/-!
# The Casson invariant under reversal of orientation: proof

The invariant of the other part of the library is carried over by `Casson.isCassonInvariant_toOurs`, and
`Casson.IsCassonInvariant.eq_toOurs` says that no other function has the axioms.

## Main results

* `Casson.invariant_neg_orientation_proved`
-/

open scoped Manifold ContDiff

namespace Casson

/-- **The Casson invariant changes sign under reversal of orientation.**

Route: the invariant exists and is unique (`Canon.existsUnique_cassonInvariant_proved`, carried over
by `Casson.isCassonInvariant_toOurs` and `Casson.IsCassonInvariant.eq_toOurs`). The negative of its
value on the reversed manifold has Casson's axioms too, as reversal turns surgery with coefficient
`1 / n` into surgery with `-1 / n` (`Canon.IsCassonInvariant.apply_reverse`), so
`Canon.cassonInvariant_reverse_proved` follows from uniqueness; an orientation reversed by the
identity is the opposite one. Departure: Casson's intersection count of representations is not
used. -/
theorem invariant_neg_orientation_proved :
    (∃ lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ,
        IsCassonInvariant lam) ∧
      ∀ lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ,
        IsCassonInvariant lam →
          ∀ (M : Type) [TopologicalSpace M] [T2Space M]
            [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
            (o o' : Manifold.Orientation (𝓡 3) M)
            (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M),
            o.Reverses o' id → lam M o' hM = -lam M o hM := by
  obtain ⟨f, hf, -⟩ := Canon.existsUnique_cassonInvariant_proved.2
  refine ⟨⟨toOurs f, isCassonInvariant_toOurs hf⟩, fun lam h M _ _ _ _ o o' hM hr => ?_⟩
  obtain rfl : o' = -o := by
    ext1 x
    obtain ⟨A, hA, hAo⟩ := hr x
    have hid : A = LinearEquiv.refl ℝ _ := LinearEquiv.ext fun v => by
      rw [hA]; simp
    subst hid
    simp at hAo
    change o.toFun x = -o'.toFun x at hAo
    show o'.toFun x = -o.toFun x
    rw [hAo]
    exact (neg_neg (o'.toFun x)).symm
  rw [h.eq_toOurs hf]
  exact Canon.cassonInvariant_reverse_proved.2 f hf (Canon.OrientedHomologySphere.ofData M o hM)

end Casson
