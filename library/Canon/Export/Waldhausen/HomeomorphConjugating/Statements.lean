/-
Surfaces carrying one fundamental group: statement.
-/
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Surfaces that carry one fundamental group

Two closed orientable surfaces mapped into a space by isomorphisms of fundamental groups are
related by a homeomorphism that commutes with the maps on fundamental groups.
-/

open Path.Homotopic (Quotient)

namespace Export

/-- Let `A` and `C` be closed connected orientable surfaces with base points `a`, `c`, with
`π₁(A, a)` nontrivial, and let `jA : A → M`, `jC : C → M` induce isomorphisms of fundamental
groups at these points, the two image points being joined by a path of `M`. Then there are a
homeomorphism `g : A → C` and a path class `w` from `jA a` to `jC (g a)` such that the image
under `jA` of each loop class `β` at `a` is the image under `jC ∘ g` of `β` conjugated by `w`.

Catalogue: qt-thm-w-export-exists-homeomorph-conjugating -/
theorem exists_homeomorph_conjugating {A C M : Type} [TopologicalSpace A] [TopologicalSpace C]
    [TopologicalSpace M] [ConnectedSpace A] [ConnectedSpace C]
    (hA : TopManifold.IsClosedManifold 2 A) (hC : TopManifold.IsClosedManifold 2 C)
    (hAo : Nonempty (TopManifold.Orientation 2 A))
    (hCo : Nonempty (TopManifold.Orientation 2 C)) {a : A} {c : C}
    (ha : Nontrivial (FundamentalGroup A a)) {jA : C(A, M)} {jC : C(C, M)}
    (hjA : Function.Bijective (FundamentalGroup.map jA a))
    (hjC : Function.Bijective (FundamentalGroup.map jC c))
    (hγ : Joined (jA a) (jC c)) :
    ∃ (g : A ≃ₜ C) (w : Quotient (jA a) (jC (g a))), ∀ β : Quotient a a,
      β.map jA = w.trans ((β.map (jC.comp (g : C(A, C)))).trans w.symm) :=
  sorry

end Export
