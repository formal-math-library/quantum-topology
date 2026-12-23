/-
The state spaces of Blanchet, Habegger, Masbaum and Vogel at roots of unity are finite
dimensional.
-/
import Canon.Export.TQFT.StandardStateSpace
import Canon.Export.TQFT.SurfaceStateSpace
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Finite dimensionality of the BHMV state spaces
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

open WRT

/-- **The state spaces `V_A(Σ)` have finite dimension.**  Let `K` be a field and `A` a root of
unity in `K` with `A⁴ ≠ 1`.  A closed oriented surface is the disjoint union of open pieces, its
components, each with a Heegaard splitting of the 3-sphere along it of the genus of the piece,
and for every such decomposition and every such splitting the state space of the surface, the
tensor product over the pieces of their spaces in skein form, is finite dimensional over `K`.
So is the space of the surface taken as a whole: the skeins of standard handlebodies of the genera
of all pieces together, modulo those pairing to zero with the links outside all of them.

Catalogue: qt-thm-w-export-finite-bhmvstatespace
Convention: over a general field, where the normalising constants of the invariant need not exist, `V_A` of a connected surface is in skein form (`WRT.BHMVSpace`: skeins of a handlebody modulo those pairing to zero with the complementary one in the sphere); a disjoint union has the tensor product. -/
theorem finite_bhmvStateSpace :
    ∀ {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
      [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
      (oF : Manifold.Orientation (𝓡 2) F) {K : Type*} [Field K] (A : Kˣ),
      IsOfFinOrder A → A ^ 4 ≠ 1 →
      (∃ (n : ℕ) (U : Fin n → TopologicalSpace.Opens F)
        (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin n → ℕ),
        (∀ x : F, ∃! i, x ∈ U i) ∧ (∀ i, (oU i).Preserves oF Subtype.val) ∧
        ∀ i, Nonempty (HeegaardSplitting (oU i) (g i))) ∧
      ∀ {n : ℕ} (U : Fin n → TopologicalSpace.Opens F)
        (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin n → ℕ),
        (∀ x : F, ∃! i, x ∈ U i) → (∀ i, (oU i).Preserves oF Subtype.val) →
        ∀ s : ∀ i, HeegaardSplitting (oU i) (g i),
          Module.Finite K (surfaceStateSpace s K A) ∧
            Module.Finite K (StandardStateSpace (List.ofFn g) K A) := sorry

end Export

end
