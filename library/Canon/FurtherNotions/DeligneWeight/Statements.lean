/-
Deligne's weight filtration is the weight filtration of the library.
-/
import Canon.FurtherNotions.DeligneWeight.Filtration
import Canon.FurtherNotions.DeligneWeight.PullbackKernel
import Canon.FurtherNotions.DeligneWeight.TruncatedHypercovering

/-!
# Deligne's weight filtration

Deligne finds the weight filtration of a complex variety from a smooth hypercovering with normal
crossings compactifications.  The library takes the hypercoverings with the levels `0, …, i + 1` and
the intersection of their filtrations.  This file states that all these filtrations agree.
-/

open Module Module.Grassmannian FurtherNotions

namespace ComparisonTheorems.DeligneWeight

/-- **The weight filtration of the library is Deligne's.**  Let `X` be a complex variety with the
points `M`.  It has a smooth proper hypercovering with normal crossings compactifications, and one
with the levels `0, …, i + 1`.  The filtration `W` of `H^i(X; ℚ)` that Deligne finds from a
hypercovering `S` of the first kind is that of each hypercovering `H` of the second kind.  So it does
not depend on `S`, and it is the weight filtration of the library, the intersection of the
filtrations of all `H`.

For a projective variety `Z` the classes of weight at most `k` are those whose pull-backs to all
semi-simplicial smooth projective varieties over `Z` with at most `i - k` levels vanish.

Catalogue: qt-thm-w-std-bridge2-1-17-weight-filtration -/
theorem weightFiltration_eq :
    (∀ {M : Type} [TopologicalSpace M] (X : ComplexVariety M) (i : ℕ),
      Nonempty (SmoothHypercovering X) ∧ Nonempty (CompactifiedHypercovering X (i + 1)) ∧
      ∀ S : SmoothHypercovering X,
        (∀ H : CompactifiedHypercovering X (i + 1), H.weightFiltration = S.weightFiltration i) ∧
        Grassmannian.weightFiltration M X i = S.weightFiltration i) ∧
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {a b : ℕ}
        {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hZ : IsZariskiClosedPair Z),
      letI := Grassmannian.classicalTopology ℂ V a
      letI := Grassmannian.classicalTopology ℂ V b
      ∀ (S : SmoothHypercovering (ComplexVariety.ofPair hZ)) (i k : ℕ),
        S.weightFiltration i k =
          ⨅ (r : ℕ) (_ : r ≤ i - k) (D : SmoothTruncation Z r), pullbackKernel D i := sorry

end ComparisonTheorems.DeligneWeight
