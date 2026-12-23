/-
Moves between pointed Heegaard diagrams, and the diagrams of manifolds and of knots.
-/
import Canon.FloerAnalysis.Diagram
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Manifold3.HeegaardMove
import Canon.Manifold3.KnotDiagram
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Moves between pointed diagrams

A pointed diagram here is a Riemann surface with two families of smooth circles and basepoints,
and a move may also respect a further set `z` of points of the surface.  The moves are
isotopies and handleslides that avoid all these points, stabilisations and destabilisations;
orientation-preserving diffeomorphisms of diagrams are counted among them.  Every notion of
this file speaks of the circles through their images only, so neither their numbering nor their
parametrisation matters.

## Main definitions

* `FloerAnalysis.IsSmoothCircleIsotopy`, `FloerAnalysis.IsSmoothHandleslide`: the two moves of
  one family of circles on a surface.
* `FloerAnalysis.PointedDiagram.IsPointedDiffeomorphism`,
  `FloerAnalysis.PointedDiagram.AreDiffeomorphic`: diffeomorphisms of diagrams.
* `FloerAnalysis.PointedDiagram.IsIsotopic`, `FloerAnalysis.PointedDiagram.IsHandleslide`,
  `FloerAnalysis.PointedDiagram.IsStabilisation`, `FloerAnalysis.PointedDiagram.IsMove`: the
  moves of diagrams.
* `FloerAnalysis.PointedDiagram.IsDiagramOf`, `FloerAnalysis.PointedDiagram.IsKnotDiagramOf`:
  diagrams of an oriented three-manifold and of a knot in it.
-/

open Set Topology

open scoped Manifold ContDiff

namespace FloerAnalysis

section Surface

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S']

/-- The map `f` between Riemann surfaces preserves orientation at the points of `s`: at each of
them its real derivative, read in the complex charts, has positive determinant. -/
def IsOrientationPreservingOn (f : S → S') (s : Set S) : Prop :=
  ∀ x ∈ s, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det

/-- The family `γ'` of circles is obtained from the family `γ` by a *smooth isotopy through
disjoint circles avoiding the set `avoid`*: there are smooth maps `F i` of `ℝ × S¹` into the
surface such that at every time between `0` and `1` they give smoothly embedded, pairwise
disjoint circles off `avoid`, and such that the circles at time `0` are those of `γ` and the
circles at time `1` those of `γ'`, as sets of unparametrised circles. For disjoint circles on a
smooth surface, read in complex charts, this is a smooth isotopy on the surface itself that never
meets `avoid`: `ComplementaryLemmas.TrisectionMoves.isSmoothCircleIsotopy_image_iff`. On a closed surface,
off a closed set, it is the same that an isotopy of the surface which fixes the set carries the
circles of `γ` to those of `γ'`: `FloerAnalysis.isSmoothCircleIsotopy_iff_exists_diffeotopy`.

See more: ozsvath-szabo-holomorphic-disks p.5 ; ozsvath-szabo-holomorphic-disks p.6 ; ozsvath-szabo-holomorphic-disks p.7
Convention: smooth means jointly smooth in time and parameter; a family enters through the set of the images of its circles, so numbering and parametrisation are free at both ends; only the times from `0` to `1`, both included, matter. -/
def IsSmoothCircleIsotopy (avoid : Set S) {n m : ℕ} (γ : Fin n → Circle → S)
    (γ' : Fin m → Circle → S) : Prop :=
  ∃ F : Fin n → ℝ × Circle → S,
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (F i)) ∧
    (range fun i => range fun u => F i (0, u)) = range (range ∘ γ) ∧
    (range fun i => range fun u => F i (1, u)) = range (range ∘ γ') ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u => F i (t, u)) ∧
        Disjoint (range fun u => F i (t, u)) avoid) ∧
      Pairwise fun i j => Disjoint (range fun u => F i (t, u)) (range fun u => F j (t, u))

/-- The family `γ'` of circles is obtained from the family `γ` by a *handleslide avoiding the
set `avoid`*: after a renumbering the two families consist of the same circles except at one
index `j`, and there is a smoothly embedded pair of pants off `avoid` whose three boundary
circles are, in some order, another circle `γ i`, the old circle `γ j` and the new one, and which
meets no further circle of the family.  The pair of pants is given by a smooth injective map with
injective derivative on an open subset of `ℂ` that contains the closed disc of radius `3`
without the open discs of radius `1 / 4` about `0` and `1`.  On a compact connected Riemann surface
a topologically embedded pair of pants does as well
(`Published2.Links.HeegaardDiagram.isSmoothHandleslide_iff`).  A handleslide does not change the
handlebody: two-handles attached along the circles of either family give diffeomorphic manifolds,
with the surface fixed at the bottom
(`FurtherNotions.CompressionBody.isEquivalent_of_isSmoothHandleslide`).

See more: ozsvath-szabo-holomorphic-disks p.5 ; sarkar-wang-algorithm-heegaard-floer p.3
Convention: the pair of pants is smoothly embedded, with either orientation; the circles enter through their images only. -/
def IsSmoothHandleslide (avoid : Set S) {n m : ℕ} (γ : Fin n → Circle → S)
    (γ' : Fin m → Circle → S) : Prop :=
  ∃ (σ : Fin n ≃ Fin m) (i j : Fin n), i ≠ j ∧
    (∀ l, l ≠ j → range (γ' (σ l)) = range (γ l)) ∧
    ∃ (U : Set ℂ) (P : ℂ → S), IsOpen U ∧ Manifold3.discWithHoles 2 ⊆ U ∧ InjOn P U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U ∧
      (∀ ζ ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) ∧
      Disjoint (P '' Manifold3.discWithHoles 2) avoid ∧
      (∀ l, l ≠ i → l ≠ j → Disjoint (P '' Manifold3.discWithHoles 2) (range (γ l))) ∧
      ({P '' Metric.sphere 0 3, P '' Metric.sphere 0 (1 / 4), P '' Metric.sphere 1 (1 / 4)} :
          Set (Set S)) = {range (γ i), range (γ j), range (γ' (σ j))}

end Surface

namespace PointedDiagram

variable (D : PointedDiagram) (z : Set D.Surface) (D' : PointedDiagram) (z' : Set D'.Surface)

/-- The diffeomorphism `e` of the surfaces is a *diffeomorphism of the pointed diagrams* `D` and
`D'`: it preserves orientation, carries the lower circles of `D` to those of `D'`, the upper
circles to the upper circles and the basepoints to the basepoints.

See more: ozsvath-szabo-holomorphic-disks p.6
Convention: circles are compared as sets of unparametrised circles and basepoints as a set, so all renumberings are allowed; the surfaces are oriented by their complex structures. -/
def IsPointedDiffeomorphism (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) : Prop :=
  IsOrientationPreservingOn e univ ∧
    range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) ∧
    range (fun i => range (e ∘ D.upper i)) = range (range ∘ D'.upper) ∧
    e '' range D.w = range D'.w

/-- The diagrams `D`, with the further points `z`, and `D'`, with the further points `z'`, are
*diffeomorphic*: some diffeomorphism of the pointed diagrams carries `z` to `z'`.

See more: ozsvath-szabo-holomorphic-disks p.6
Convention: diagrams carry marked points, which are respected: the basepoints and a further set `z`, empty for singly pointed diagrams. -/
def AreDiffeomorphic : Prop :=
  ∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface,
    IsPointedDiffeomorphism D D' e ∧ e '' z = z'

/-- The diagram `D'` is *isotopic* to `D` away from the marked points: the two have the same
Riemann surface with the same basepoints and further points, through an identification `e`, and
the lower circles of one go to those of the other by a smooth isotopy through disjoint circles
that avoids all these points, and likewise the upper circles.

See more: ozsvath-szabo-holomorphic-disks p.5 ; ozsvath-szabo-holomorphic-disks p.6 ; ozsvath-szabo-holomorphic-disks p.7
Convention: the same surface means a biholomorphism carrying the marked points of one diagram to those of the other; during the isotopy a lower circle may meet an upper circle in any way. -/
def IsIsotopic : Prop :=
  ∃ e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface, e '' range D.w = range D'.w ∧ e '' z = z' ∧
    IsSmoothCircleIsotopy (range D'.w ∪ z') (fun i => e ∘ D.lower i) D'.lower ∧
    IsSmoothCircleIsotopy (range D'.w ∪ z') (fun i => e ∘ D.upper i) D'.upper

/-- The diagram `D'` is obtained from `D` by a *handleslide* away from the marked points: the two
have the same Riemann surface with the same basepoints and further points, through an
identification `e`, one of the two families consists of the same circles in both, and the other
changes by a handleslide over a pair of pants that contains none of these points.

See more: ozsvath-szabo-holomorphic-disks p.6 ; ozsvath-szabo-holomorphic-disks p.7
Convention: the same surface means a biholomorphism carrying the marked points of one diagram to those of the other; one circle of one family is slid. -/
def IsHandleslide : Prop :=
  ∃ e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface, e '' range D.w = range D'.w ∧ e '' z = z' ∧
    ((range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) ∧
        IsSmoothHandleslide (range D'.w ∪ z') (fun i => e ∘ D.upper i) D'.upper) ∨
      (range (fun i => range (e ∘ D.upper i)) = range (range ∘ D'.upper) ∧
        IsSmoothHandleslide (range D'.w ∪ z') (fun i => e ∘ D.lower i) D'.lower))

/-- The diagram `D'` is a *stabilisation* of `D`: it is the connected sum of `D`, at a point `p`
off the circles and the basepoints, with a torus carrying one new lower circle `a` and one
new upper circle `b` that meet in exactly one point.  Since the complement of two such circles in
the torus is a disc, this says that an orientation-preserving diffeomorphism of the surface of
`D` without `p` onto that of `D'` without `a` and `b` carries the lower circles, the upper
circles and the basepoints of `D` to those of `D'`, the two new circles apart.

The diagrams of a knot carry further points.  If such points `z` of `D` and `z'` of `D'` are
given, `p` is none of `z` and the diffeomorphism also carries `z` to `z'`.

See more: ozsvath-szabo-holomorphic-disks p.6 ; ozsvath-szabo-holomorphic-disks p.91
Convention: there are no further points unless they are given; the point of the connected sum may lie in any region; the connected sum is given by the diffeomorphism off the point and the two new circles, and no complex structure of the summands is kept; the new circles cross transversally as in every diagram. -/
def IsStabilisation (D : PointedDiagram) (z : Set D.Surface := ∅) (D' : PointedDiagram)
    (z' : Set D'.Surface := ∅) : Prop :=
  ∃ (p : D.Surface) (a b : Fin D'.d) (c : D'.Surface)
    (f : OpenPartialHomeomorph D.Surface D'.Surface),
    p ∉ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z ∧
    range (D'.lower a) ∩ range (D'.upper b) = {c} ∧
    f.source = {p}ᶜ ∧ f.target = (range (D'.lower a) ∪ range (D'.upper b))ᶜ ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target ∧
    IsOrientationPreservingOn f f.source ∧
    range (range ∘ D'.lower) =
      insert (range (D'.lower a)) (range fun i => range (f ∘ D.lower i)) ∧
    range (range ∘ D'.upper) =
      insert (range (D'.upper b)) (range fun i => range (f ∘ D.upper i)) ∧
    f '' range D.w = range D'.w ∧ f '' z = z'

/-- The diagram `D'` is obtained from `D` by a *pointed Heegaard move, or diffeomorphism of
diagrams:* one step along a chain of diagrams, which is an isotopy, a handleslide, a stabilisation,
a destabilisation, or a diffeomorphism of diagrams, each respecting the basepoints.  If further
points `z` of `D` and `z'` of `D'` are given, as for the diagrams of a knot, the step respects them
too.

See more: ozsvath-szabo-holomorphic-disks p.6 ; ozsvath-szabo-holomorphic-disks p.7 ; jtz-naturality-mapping-class p.9
Convention: an orientation-preserving diffeomorphism of diagrams is counted as a move, the sources connecting diagrams up to diffeomorphism; there are no further points unless they are given. -/
def IsMove (D : PointedDiagram) (z : Set D.Surface := ∅) (D' : PointedDiagram)
    (z' : Set D'.Surface := ∅) : Prop :=
  AreDiffeomorphic D z D' z' ∨ IsIsotopic D z D' z' ∨ IsHandleslide D z D' z' ∨
    IsStabilisation D z D' z' ∨ IsStabilisation D' z' D z

section Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The number of circles of each kind, written as Heegaard diagrams of splittings count it. -/
theorem genus_add_k_sub_one : D.genus + D.k - 1 = D.d := by
  have := D.d_add_one
  omega

/-- The diagram `D` is a *pointed diagram of the oriented three-manifold* `(M, o)`: for some
Heegaard splitting `(H₁, H₂)` of genus `D.genus` and some embedding `ι` of the surface of `D`
onto the Heegaard surface, oriented as the boundary of `H₁`, the circles and basepoints of `D`
go to a pointed Heegaard diagram in general position, the lower circles being attaching circles
of `H₁` and the upper ones of `H₂`.

See more: ozsvath-szabo-holomorphic-disks p.5 ; ozsvath-szabo-holomorphic-disks p.7
Convention: any number of basepoints, one for the singly pointed diagrams of the source; the Heegaard surface is oriented as the boundary of the handlebody of the lower circles. -/
def IsDiagramOf (o : Manifold.Orientation (𝓡 3) M) : Prop :=
  ∃ (H₁ H₂ : Set M) (ι : D.Surface → M),
    HeegaardFloer.IsComplexHeegaardDiagram o D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι

/-- The diagram `D` with the second family `z` of basepoints is a *diagram of the oriented knot*
`K` in the oriented three-manifold `(M, o)`: one embedding of the surface makes `D` a pointed
diagram of `(M, o)` on a splitting `(H₁, H₂)` and, together with `z`, a Heegaard diagram
compatible with `K`, the knot passing from `H₁` to `H₂` at the points `w` and back at the points
`z`.  With one basepoint of each kind this is a doubly pointed diagram of the knot.

See more: ozsvath-szabo-knot-invariants p.8 ; manolescu-ozsvath-sarkar-combinatorial p.6
Convention: any number of pairs of basepoints; the surface is oriented as the boundary of the handlebody of the lower circles, and the knot leaves this handlebody at the points `w`. -/
def IsKnotDiagramOf (o : Manifold.Orientation (𝓡 3) M) (z : Fin D.k → D.Surface)
    (K : Knot.Link (𝓡 3) M 1) : Prop :=
  ∃ (H₁ H₂ : Set M) (ι : D.Surface → M),
    HeegaardFloer.IsComplexHeegaardDiagram o D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι ∧
    Manifold3.IsKnotDiagram D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ z) K

end Manifold

end PointedDiagram

end FloerAnalysis
