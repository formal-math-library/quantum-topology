/-
The skein algebra of a surface surjects onto the endomorphisms of its state space.
-/
import Canon.Export.TQFT.SurfaceStateSpace
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Finiteness.Defs

/-!
# The skein algebra surjects onto the endomorphisms of the state space
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Export

open WRT

/-- **The skein algebra surjects onto `End V_p(Σ)`.**  Let `k` be a field, `p ≥ 3`, and `A` a
primitive `2p`-th root of unity in `k`.  A closed oriented surface has a partition into open
pieces with Heegaard splittings of the 3-sphere along them.  For every such partition the state
space is finite-dimensional, and a surjective homomorphism of `k`-algebras from the skein algebra
of the surface onto the endomorphisms of the state space sends the class of every framed link to
the operator of the cylinder containing it.

Catalogue: qt-thm-w-export-exists-surjective-alghom-istqftoperator
Convention: `V_p` is `Export.surfaceStateSpace` of any Heegaard splittings along the components, the standard handlebodies being a case; the operator of the cylinder is `Export.IsCylinderOperator`; the thickened surface is `Σ × ℝ`. -/
theorem exists_surjective_algHom_isTQFTOperator
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
    (oF : Manifold.Orientation (𝓡 2) F) {k : Type*} [Field k] (p : ℕ) (hp : 3 ≤ p) (A : kˣ)
    (hA : IsPrimitiveRoot (A : k) (2 * p)) :
    (∃ (m : ℕ) (U : Fin m → TopologicalSpace.Opens F)
      (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ),
      (∀ x : F, ∃! i, x ∈ U i) ∧ (∀ i, (oU i).Preserves oF Subtype.val) ∧
      ∀ i, Nonempty (HeegaardSplitting (oU i) (g i))) ∧
    ∀ {m : ℕ} (U : Fin m → TopologicalSpace.Opens F)
      (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ),
      (∀ x : F, ∃! i, x ∈ U i) → (∀ i, (oU i).Preserves oF Subtype.val) →
      ∀ s : ∀ i, HeegaardSplitting (oU i) (g i),
      Module.Finite k (surfaceStateSpace s k A) ∧
      ∃ ρ : Skein.SkeinModule (Skein.thickenedOrientation oF) k A →ₐ[k]
          Module.End k (surfaceStateSpace s k A),
        (∀ L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
          IsCylinderOperator oF s L
            (ρ (Skein.SkeinModule.mk (Skein.thickenedOrientation oF) k A L))) ∧
        Function.Surjective ρ := sorry

end Export

end
