/-
Immersions of space preserve or reverse an orientation.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold.Orientation.Euclidean
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Immersions of space preserve or reverse an orientation

## Main results

* `Clasper.Link.preserves_or_preserves_neg_of_bijective`: a smooth map of `ℝ³` into `M` with
  bijective differential preserves or reverses each orientation of `M`.
-/

open scoped Manifold ContDiff

namespace Clasper

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c : ℕ} {P : Fin a × Bool → M}

/-- A smooth map of `ℝ³` into `M` with bijective differential at every point preserves or
reverses every orientation of `M`, the space `ℝ³` being connected. -/
theorem preserves_or_preserves_neg_of_bijective (o : Manifold.Orientation I M)
    {i : EuclideanSpace ℝ (Fin 3) → M} (hi : ContMDiff (𝓡 3) I ∞ i)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 3) I i x)) :
    (Manifold.Orientation.euclidean 3).Preserves o i ∨
      (Manifold.Orientation.euclidean 3).Preserves (-o) i := by
  have hi1 : ContMDiffOn (𝓡 3) I 1 i Set.univ := (hi.of_le (by simp)).contMDiffOn
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o
    (hbij 0) with h0 | h0
  · exact Or.inl fun x =>
      Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
        isPreconnected_univ hi1 (fun y _ => hbij y) (Set.mem_univ 0) h0 (Set.mem_univ x)
  · exact Or.inr fun x =>
      Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
        isPreconnected_univ hi1 (fun y _ => hbij y) (Set.mem_univ 0) h0 (Set.mem_univ x)

end Link

end Clasper
