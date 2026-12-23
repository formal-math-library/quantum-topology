/-
The generalized Dehn surgery coefficient is infinite exactly at the cusps.
-/
import Canon.FurtherNotions.CompleteEnd

/-!
# Complete ends are cusps

* `ComparisonTheorems.DehnSurgery.isCompleteNear_iff_hasCuspForm`: near an end that has the form of a cusp
  or of a tube, a hyperbolic structure is complete as a metric space exactly when the end is a cusp;
  for ends of other forms this fails.
-/

open Hyperbolic

namespace ComparisonTheorems.DehnSurgery

universe u

/-- Let `X = H³/Γ` be a hyperbolic 3-manifold with complete structure `S`, let `E` be an end of `X`
that is a cusp of `S`, with generators `m` and `l` of its group, and let `P` be a second hyperbolic
structure on `X`, complete or not.

1. Suppose that for `P` the end has the form of a cusp or the form of a tube. Then `P` is complete
   near the end, as a metric space, if and only if the end has the form of a cusp. Hence the
   generalized Dehn surgery coefficient of `P` at the end is `∞` exactly when the end has the form
   of a cusp, and no end has both forms.
2. Suppose that `m` and `l` generate the whole group `Γ`, so that `X` is the quotient of `H³` by a
   parabolic group of rank two and has two ends. There are homeomorphisms `f` of `X` that swap the
   two ends, that is, that move some neighbourhood of the end `E` off itself. For each of them some
   hyperbolic structure `P` on `X` is the pull-back of `S` along `f`, which means that `f` is an
   isometry from `X` with the path metric of `P` to `X` with that of `S`; and `P` is complete near
   the end `E`, but the end has neither the form of a cusp nor the form of a tube. So the other end
   of `X`, which `f` carries to `E`, is metrically complete for `S` but is no cusp.
3. Such a manifold, with such a structure `P`, exists: in the first part the assumption on the form
   of the end cannot be dropped.

Catalogue: qt-thm-w-std-bridge-2-31-has-dehn-surgery-coefficient
First proved or stated (we believe): This library. -/
theorem isCompleteNear_iff_hasCuspForm :
    (∀ {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} (E : TorusEnd S)
      (P : DevelopingPair S.universalCovering.homeomorph), E.HasCuspForm P ∨ E.HasTubeForm P →
        (E.IsCompleteNear P ↔ E.HasCuspForm P) ∧
        (E.HasSurgeryCoefficient P OnePoint.infty ↔ E.HasCuspForm P) ∧
        ¬ (E.HasCuspForm P ∧ E.HasTubeForm P)) ∧
    (∀ {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} (E : TorusEnd S),
      @Subgroup.closure _ S.universalCovering.group {E.m, E.l} = ⊤ →
        (∃ f : X ≃ₜ X, ∃ V, E.IsNeighbourhood V ∧ Disjoint (f '' V) V) ∧
        ∀ f : X ≃ₜ X, (∃ V, E.IsNeighbourhood V ∧ Disjoint (f '' V) V) →
          ∃ P : DevelopingPair S.universalCovering.homeomorph,
            (∀ x y, P.hyperbolicEDist x y = S.developingPair.hyperbolicEDist (f x) (f y)) ∧
            E.IsCompleteNear P ∧ ¬ E.HasCuspForm P ∧ ¬ E.HasTubeForm P) ∧
    ∃ (X : Type) (_ : TopologicalSpace X) (S : CompleteStructure X) (E : TorusEnd S)
      (P : DevelopingPair S.universalCovering.homeomorph),
      @Subgroup.closure _ S.universalCovering.group {E.m, E.l} = ⊤ ∧
        E.IsCompleteNear P ∧ ¬ E.HasCuspForm P ∧ ¬ E.HasTubeForm P := sorry

end ComparisonTheorems.DehnSurgery
