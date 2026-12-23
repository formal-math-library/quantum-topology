/-
Kuperberg's invariant is the state sum invariant of the category of representations: statement.
-/
import Canon.Hopf.FDRep.Pivotal
import Canon.Hopf.Integral
import Canon.Kuperberg.Invariant
import Canon.StateSum.ManifoldInvariant
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Kuperberg's invariant and the state sum of the category of representations

For a finite-dimensional involutory Hopf algebra `H` whose dimension is not zero in the
algebraically closed ground field, Kuperberg's invariant of a closed connected oriented
3-manifold is `dim H` times the state sum invariant of Barrett and Westbury for the spherical
category of finite-dimensional representations of `H`.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe u v w

namespace Kuperberg

/-- **Kuperberg's invariant is a Barrett–Westbury invariant** (Müger, Remark 7.2).  Kuperberg's
construction and the state sum each carry a convention for the orientation; accordingly there
is a truth value `s`, the same for all fields, Hopf algebras and manifolds, such that the
following holds.  Let `F` be an algebraically closed field and `H` a finite-dimensional Hopf
algebra over `F` whose antipode is an involution and whose dimension is not zero in `F`.  Then
`1` is a pivotal element of `H`, the category of finite-dimensional representations of `H` with
the pivotal structure of `1` is spherical, and for the state sum invariants of this category:

* on the 3-sphere with any orientation, `1` is the only value of Kuperberg's invariant, and
  `(dim H)⁻¹` is the only state sum invariant;
* for every closed connected oriented 3-manifold `(M, o)`, with `o'` the opposite orientation
  of `M` (the identity map reverses orientation from `o` to `o'`), there is a scalar `z` which
  is the only state sum invariant of `M`, taken with the orientation `o` if `s` is false and
  with the opposite orientation `o'` if `s` is true, and `dim H * z` is the only value of
  Kuperberg's invariant of `(M, o)`.

Catalogue: qt-cor-kuperberg-invariant-is-a-barrett-westbury-invariant-of-the-m
First proved or stated (we believe): Barrett, Westbury (1995), The equality of 3-manifold invariants. -/
theorem isValue_iff_eq_finrank_mul_isManifoldInvariant :
    ∃ s : Bool, ∀ (F : Type u) [Field F] [IsAlgClosed F] (H : Type v) [Ring H] [HopfAlgebra F H]
      [FiniteDimensional F H], Hopf.IsInvolutory F H → (Module.finrank F H : F) ≠ 0 →
      ∃ hg : Hopf.IsPivotalElem F (1 : H),
        letI := Hopf.FDRep.pivotalCategory hg
        IsSpherical (Hopf.FDRep F H) ∧
        (∀ o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          (∀ z : F, IsValue F H o z ↔ z = 1) ∧
          ∀ z : F, StateSum.IsManifoldInvariant F (Hopf.FDRep F H)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o z ↔
              z = (Module.finrank F H : F)⁻¹) ∧
        ∀ (M : Type w) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
          [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
          (o o' : Manifold.Orientation (𝓡∂ 3) M), o.Reverses o' id →
          ∃ z : F,
            (∀ z' : F, StateSum.IsManifoldInvariant F (Hopf.FDRep F H) M
              (if s then o' else o) z' ↔ z' = z) ∧
            ∀ z' : F, IsValue F H o z' ↔ z' = (Module.finrank F H : F) * z :=
  sorry

end Kuperberg
