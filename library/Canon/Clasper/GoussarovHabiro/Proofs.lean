/-
Proof of the Goussarov–Habiro theorem on Vassiliev equivalence of knots.
-/
import Canon.Bridge.Proofs.Clasper.KnotTFAE
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Clasper.GoussarovHabiro.Statements

/-!
# The Goussarov–Habiro theorem on Vassiliev equivalence of knots

## Main results

* `Clasper.Link.vEquivalent_tfae_proved`: Habiro's Theorem 1.1.
-/

open scoped Manifold ContDiff

-- the statement finds this structure on Euclidean spaces; keep it so over the larger imports
attribute [local instance 2000] chartedSpaceSelf

namespace Clasper.Link

open ModelBridge

/-- **Goussarov–Habiro theorem** (Habiro, Theorem 1.1).

Route: the source (Theorem 6.18) rests on three results. Corollary 6.8, that moves of claspers keep
the invariants, is `Clasper.Link.CEquivalent.vEquivalent_proved`. Departures: Theorem 5.12 (claspers
and commutators of pure braids) and Theorem 6.17 (the universal additive invariant) are not used. In
their place, the first two conditions agree by Stanford's theorem
(`Canon.isNEquivalent_iff_reflTransGen_braidCommutator`), carried from knot types of space to knots
of the 3-sphere by `Clasper.Link.vEquivalent_iff_reflTransGen_braidCommutator`; and equivalent knot
types are joined by the moves of Goussarov and Habiro on Brunnian tangles
(`Canon.isNEquivalent_iff_brunnianMove_proved`), so by simple moves of claspers given by charts of
nodes, leaves, disk-leaves and edges (`Canon.reflTransGen_isSimpleCkMove_of_eqvGen`, here as
`Clasper.Link.reflTransGen_isSimpleCMove_of_vEquivalent`). Explicit diffeomorphisms between those
boxes and star charts turn such a move into surgery on a simple strict tree clasper
(`Clasper.Link.exists_isSimpleCMove_of_starModel`). -/
theorem vEquivalent_tfae_proved (k : ℕ)
    {P : Fin 0 × Bool → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (γ γ' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1) :
    List.TFAE [
      γ.VEquivalent (Manifold.sphereOrientation 3) k γ',
      Relation.ReflTransGen
        (fun K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1 =>
          ∃ (n : ℕ) (β c : Braid.BraidGroup n)
            (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
            1 ≤ n ∧ c ∈ (Braid.PureBraidGroup n).lowerCentralSeries k ∧
              Braid.IsClosure β L ∧ Braid.IsClosure (β * c) L' ∧
              Knot.SmoothAmbientIsotopic (𝓡 3) (L.toSphere 0) (K.toFun 0) ∧
              Knot.SmoothAmbientIsotopic (𝓡 3) (L'.toSphere 0) (K'.toFun 0)) γ γ',
      Relation.ReflTransGen
        (fun γ₁ γ₂ : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1 =>
          γ₁.IsSimpleCMove (Manifold.sphereOrientation 3) (k + 1) γ₂ ∨ γ₁.Equivalent γ₂)
        γ γ'] := by
  obtain ⟨ψ, hψ⟩ := exists_backModel_isCarrying
  exact vEquivalent_tfae_of_models hψ backModel_axis forthModel k γ γ'

end Clasper.Link
