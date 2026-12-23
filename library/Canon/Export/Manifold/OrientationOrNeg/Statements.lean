/-
Homeomorphisms of connected closed oriented three-manifolds preserve or reverse orientation.
-/
import Canon.Export.Manifold.Orientation
import Canon.TopManifold.Closed

/-!
# Preserving or reversing orientation

The statement that a homeomorphism of connected closed oriented three-manifolds is either
orientation preserving or orientation reversing, and the same read on fundamental classes.
-/

universe u

namespace Export.Manifold

open AlgebraicTopology CategoryTheory

/-- Let `M` and `N` be connected closed three-manifolds with orientations `o` and `o'`, and let
`h` be a homeomorphism from `M` onto `N`.  Exactly one holds: `h` preserves `o` and `o'` at every
point, or it preserves `o` and the reversed orientation `-o'` at every point.  Both manifolds have
a unique fundamental class, and `h` preserves, respectively reverses, orientation exactly when it
carries `[M]` to `[N]`, respectively to `-[N]`; one of these two equations always holds.

Catalogue: qt-thm-w-export-istopologicallyorientationpreserving-or-neg-of-homeomorph -/
theorem preservesOrientation_or_neg_of_homeomorph {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] (hM : TopManifold.IsClosedManifold 3 M)
    (hN : TopManifold.IsClosedManifold 3 N) [ConnectedSpace M] [ConnectedSpace N]
    (o : TopManifold.ROrientation ℤ 3 M) (o' : TopManifold.ROrientation ℤ 3 N) (h : M ≃ₜ N) :
    Xor' (∀ x, PreservesOrientationAt o o' h x)
        (∀ x, PreservesOrientationAt o (reverseOrientation o') h x) ∧
      (∃! z, IsFundamentalClass o z) ∧ (∃! z', IsFundamentalClass o' z') ∧
      ∀ z z', IsFundamentalClass o z → IsFundamentalClass o' z' →
        ((∀ x, PreservesOrientationAt o o' h x) ↔
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 3).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (h : C(M, N)))).hom z = z') ∧
        ((∀ x, PreservesOrientationAt o (reverseOrientation o') h x) ↔
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 3).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (h : C(M, N)))).hom z = -z') ∧
        ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 3).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (h : C(M, N)))).hom z = z' ∨
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 3).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (h : C(M, N)))).hom z = -z') := sorry

end Export.Manifold
