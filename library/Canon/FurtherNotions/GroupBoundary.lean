/-
The boundary at infinity of a hyperbolic group.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov

/-!
# The boundary of a hyperbolic group

A finite generating set makes a group a metric space, with the word length of `g⁻¹ h` as the
distance of `g` and `h`.  The boundary at infinity of a hyperbolic group is the space of its
geodesic rays, two of which are identified when they stay at bounded distance.

## Main definitions

* `ComparisonTheorems.Anosov.GeodesicRay S`: the geodesic rays for the generating set `S`, with the action
  of the group by left translations.
* `ComparisonTheorems.Anosov.GroupBoundary S`: the boundary at infinity, with its topology and the action
  of the group.
-/

namespace ComparisonTheorems.Anosov

open FockGoncharov

variable {G : Type*} [Group G]

/-- The **geodesic rays** of a group with the word metric of a generating set `S`: the sequences of
elements in which the distance of the `i`-th and the `j`-th, the word length of the quotient, is
`j - i` for all `i ≤ j`.  They may start anywhere. -/
def GeodesicRay (S : Set G) : Type _ :=
  {r : ℕ → G // ∀ i j, i ≤ j → wordLength S ((r i)⁻¹ * r j) = j - i}

variable {S : Set G}

namespace GeodesicRay

/-- The topology of pointwise convergence: close rays agree on a long initial piece. -/
instance : TopologicalSpace (GeodesicRay S) :=
  .induced Subtype.val (@Pi.topologicalSpace ℕ (fun _ => G) fun _ => ⊥)

/-- The group moves the rays by left translations. -/
instance : MulAction G (GeodesicRay S) where
  smul g r := ⟨fun i => g * r.1 i, fun i j h => by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, r.2 i j h]⟩
  one_smul r := Subtype.ext (funext fun i => one_mul (r.1 i))
  mul_smul g h r := Subtype.ext (funext fun i => mul_assoc g h (r.1 i))

/-- Two rays are **asymptotic** when they stay at bounded distance. -/
def IsAsymptotic (r s : GeodesicRay S) : Prop :=
  ∃ D, ∀ i, wordLength S ((r.1 i)⁻¹ * s.1 i) ≤ D

end GeodesicRay

/-- The **boundary at infinity** of a hyperbolic group with the finite generating set `S`: the
geodesic rays of the word metric, two rays being identified when they stay at bounded distance.  Its
topology is the quotient of that of pointwise convergence of rays.

Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Kapovich–Benakli, Boundaries of hyperbolic groups, arXiv:math/0202286, Definitions 2.7 and
2.12; Druţu–Kapovich, Geometric Group Theory, Definition 3.78; Guilbault, Ends, shapes, and
boundaries in manifold topology and geometric group theory, arXiv:1210.6741
Convention: rays in the Cayley graph are given by the vertices that they pass, and may start at any vertex; it is meant for finite generating sets of hyperbolic groups. -/
def GroupBoundary (S : Set G) : Type _ :=
  Quot (GeodesicRay.IsAsymptotic (S := S))

/-- The point of the boundary to which a geodesic ray runs. -/
def GeodesicRay.endpoint (r : GeodesicRay S) : GroupBoundary S :=
  Quot.mk _ r

namespace GroupBoundary

instance : TopologicalSpace (GroupBoundary S) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The group moves the points of the boundary by moving the rays. -/
instance : MulAction G (GroupBoundary S) where
  smul g := Quot.map (g • ·) fun r s ⟨D, h⟩ => ⟨D, fun i => by
    show wordLength S ((g * r.1 i)⁻¹ * (g * s.1 i)) ≤ D
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact h i⟩
  one_smul := by
    rintro ⟨r⟩
    exact congrArg (Quot.mk _) (one_smul G r)
  mul_smul g h := by
    rintro ⟨r⟩
    exact congrArg (Quot.mk _) (mul_smul g h r)

end GroupBoundary

end ComparisonTheorems.Anosov
