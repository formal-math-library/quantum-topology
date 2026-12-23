import Canon.CobordismLurie.StandardEquivariant
import Canon.HigherCat.WeakEquivalence
import Canon.Topology.OrthonormalFrameBundle
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Continuous and simplicial equivariant maps out of a frame bundle agree: statement

The space of `O(n)`-equivariant maps from the orthonormal frames of a vector bundle with inner
product on a CW complex is weakly equivalent, through singular complexes, to the simplicial set
of equivariant maps of singular complexes.
-/

open CategoryTheory Simplicial HigherCat

namespace CobordismLurie

/-- **Topological and simplicial equivariant maps agree** (for Lurie, Theorem 2.4.18). Let `X` be
a CW complex, `E` a real vector bundle of rank `n` on `X` with inner product, with bundle of
orthonormal frames `X̃`, and let `Y` be a space with a continuous action of `O(n)`. Passing to
singular complexes is a weak homotopy equivalence from the simplicial set of continuous
equivariant maps `X̃ × Δ^l → Y` to the simplicial set of maps `Sing X̃ → Sing Y` that are strictly
equivariant for the simplicial group `Sing O(n)`.

Catalogue: qt-thm-w-bridge-topological-equivariant-maps

First proved or stated (we believe): Standard.
See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: X and Y are small. -/
theorem isWeakEquivalence_stdSingularEquivariantMap (n : ℕ)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (Y : Type) [TopologicalSpace Y] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) Y]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Y] :
    IsWeakEquivalence (stdSingularEquivariantMap (Matrix.orthogonalGroup (Fin n) ℝ)
      (Bundle.orthonormalFrameBundle n E).TotalSpace Y) := sorry

end CobordismLurie
