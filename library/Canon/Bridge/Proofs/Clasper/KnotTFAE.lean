/-
The three conditions of the Goussarov–Habiro theorem, from maps of the clasper models.
-/
import Canon.Bridge.Proofs.Clasper.KnotCommutator
import Canon.Bridge.Proofs.Clasper.KnotMove
import Canon.Bridge.Proofs.Clasper.KnotMoveChain
import Canon.Clasper.Vassiliev.Proofs
import Canon.Manifold.Orientation.Sphere
import Mathlib.Data.List.TFAE

/-!
# The conditions of the Goussarov–Habiro theorem are equivalent, given maps of the models

The conditions on filtration and on braid commutators agree by the bridge of knot types, simple
moves of knot types are simple tree surgeries by the maps of the models, and chains of simple
moves give equivalence by Habiro's Corollary 6.8.

## Main results

* `Clasper.Link.vEquivalent_tfae_of_models`: the equivalence of the three conditions.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Clasper.Link

/-- The three conditions of the Goussarov–Habiro theorem are equivalent, given maps of the models
in both directions, the one on disk-leaves keeping the axis. -/
theorem vEquivalent_tfae_of_models {m : StarModel}
    {ψ : Canon.Clasper.Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}
    (hm : m.IsCarrying ψ)
    (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (fm : ForthModel) (k : ℕ) {P : Fin 0 × Bool → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (γ γ' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1) :
    List.TFAE [
      γ.VEquivalent (Manifold.sphereOrientation 3) k γ',
      Relation.ReflTransGen
        (fun K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1 =>
          ∃ (n : ℕ) (β c : Braid.BraidGroup n)
            (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
            1 ≤ n ∧ c ∈ (Braid.PureBraidGroup n).lowerCentralSeries k ∧
              Braid.IsClosure β L ∧ Braid.IsClosure (β * c) L' ∧
              Knot.SmoothAmbientIsotopic (𝓡 3) (L.toSphere 0) (K.toFun 0) ∧
              Knot.SmoothAmbientIsotopic (𝓡 3) (L'.toSphere 0) (K'.toFun 0)) γ γ',
      Relation.ReflTransGen
        (fun γ₁ γ₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1 =>
          γ₁.IsSimpleCMove (Manifold.sphereOrientation 3) (k + 1) γ₂ ∨ γ₁.Equivalent γ₂)
        γ γ'] := by
  tfae_have 1 ↔ 2 := vEquivalent_iff_reflTransGen_braidCommutator k γ γ'
  tfae_have 1 → 3 :=
    reflTransGen_isSimpleCMove_of_vEquivalent (P₀ := isEmptyElim)
      fun _ _ h => exists_isSimpleCMove_of_starModel hm haxis fm h
  tfae_have 3 → 1 := fun h =>
    CEquivalent.vEquivalent_proved (I := 𝓡 3)
      { orientation := Manifold.sphereOrientation 3
        finrank_eq_three := finrank_euclideanSpace_fin
        t2Space := inferInstance
        secondCountableTopology := inferInstance }
      k (cEquivalent_of_reflTransGen h)
  tfae_finish

end Clasper.Link
