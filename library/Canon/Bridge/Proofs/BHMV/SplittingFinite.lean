/-
The space of a Heegaard splitting at a root of unity is finite dimensional.
-/
import Canon.Bridge.Proofs.BHMV.SplittingSurjectivity

/-!
# Finiteness of the space of a splitting

At a primitive root of unity of order `2p`, `p ≥ 3`, the space of a Heegaard splitting is an image
of a finite dimensional state space.

## Main results

* `WRT.HeegaardSplitting.finite_bhmvSpace`: the space of a splitting is finite dimensional.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Skein Skein.OtherBridge Canon

namespace WRT.HeegaardSplitting

/-- The space of a Heegaard splitting at a primitive root of unity of order `2p` is finite
dimensional. -/
theorem finite_bhmvSpace {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F]
    {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ} (s : HeegaardSplitting oF g) {p : ℕ} (hp : 3 ≤ p)
    {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) : Module.Finite ℂ (BHMVSpace s ℂ A) := by
  have : T2Space F := T2Space.of_injective_continuous
    (f := fun x : F => s.bicollar (x, 0))
    (fun _ _ h => congrArg Prod.fst (s.injective h))
    (s.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ΦL, -, hΦL⟩ := exists_hom_of_triple s.lowerOrientation ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨ΦS, -, hΦS⟩ := exists_hom_of_triple s.orientation ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨e, he⟩ := s.exists_sideDiffeomorph
  obtain ⟨Θ, hΘ, -⟩ := s.exists_stateSpace_surjection ΦL hΦL ΦS hΦS hp hA e he
  have hA' : IsPrimitiveRoot A (2 * p) := IsPrimitiveRoot.coe_units_iff.1 hA
  have : Module.Finite ℂ (bhmvStateSpace ℂ A [g]) := BHMVPlanar.finite_bhmvStateSpace
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * p, by omega, hA'.pow_eq_one⟩)
    (hA'.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)) [g]
  exact Module.Finite.of_surjective Θ hΘ

end WRT.HeegaardSplitting

end
