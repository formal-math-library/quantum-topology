/-
The phases of gapped Hamiltonians as the K-theory of momentum space.
-/
import Canon.Lemmas.FreeFermion.Labels
import Canon.Lemmas.FreeFermion.MomentumGroups

/-!
# The phases on momentum space as a relative K-group

Infinity in momentum space is the boundary of a large ball. The phases of a class of degree `s`
form the K-group, in degree `-s`, of the ball relative to its boundary; for a real class the ball
carries the involution `k ↦ -k`.

## Main results

* `AltlandZirnbauer.MomentumPhases.nonempty_equiv_relativeBall`: the isomorphisms.
-/

namespace AltlandZirnbauer.MomentumPhases

open KTheory FreeFermion

/-- **The phases on momentum space form the K-group of the ball relative to its boundary.** For a
real class of degree `s` the group is `KR^{-s}(B^d, S^{d-1})`, the ball with the involution
`k ↦ -k`; for a complex class it is `K^{-s}(B^d, S^{d-1})`. -/
theorem nonempty_equiv_relativeBall (L : CartanLabel) (d : ℕ) :
    (∀ s : ZMod 8, L.degree = Sum.inl s →
      Nonempty (MomentumPhases L d ≃+ higherKR s.val (RealSpace.ball d 0) (RealSpace.sphere d 0)
        (RealSpace.mapsTo_sphere d 0))) ∧
    ∀ s : ZMod 2, L.degree = Sum.inr s →
      Nonempty (MomentumPhases L d ≃+
        higherK s.val (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
          {v | ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1}) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨f⟩ := momentumPhases_real hs d
    obtain ⟨g⟩ := nonempty_momentumKR s.val d
    exact ⟨f.trans ((congrPoint (congrArg realClass (by rw [ZMod.natCast_zmod_val]))).trans
      g.symm)⟩
  · obtain ⟨f⟩ := momentumPhases_complex hs d
    obtain ⟨g⟩ := nonempty_momentumK s.val d
    exact ⟨f.trans ((congrPoint (congrArg complexClass (by rw [ZMod.natCast_zmod_val]))).trans
      g.symm)⟩

end AltlandZirnbauer.MomentumPhases
