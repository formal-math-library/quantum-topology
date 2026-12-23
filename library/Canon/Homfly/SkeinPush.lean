/-
Framed links carried from one surface into another by families of embeddings with disjoint
images.
-/
import Canon.Homfly.ClosedSkein

/-!
# Pushing framed links along disjoint embeddings

Finitely many orientation-preserving embeddings of the thickened interiors of surfaces `F i` of
the plane, with disjoint images in the thickened interior of a surface `F'`, carry a tuple of
framed links, one over each `F i`, to one framed link over `F'`: the union of their images, framed
by the images of the fields. Placing one annulus inside another and forming satellites are of this kind.

## Main definitions

* `Homfly.IsEmbeddingFamily F F' E`: the maps `E i` are such embeddings.
* `Homfly.pushPoints e`: the action of a map on framed points.
* `Homfly.pushUnion E D`: the union of the images of the framed curves `D i` under the `E i`.
-/

noncomputable section

namespace Homfly

open Set Manifold
open scoped ContDiff

/-- The maps `E i` of three-space together form an orientation-preserving smooth embedding of the
three-manifold `M`, the disjoint sum of the thickened interiors of the surfaces `F i`, into the
three-manifold `N`, the thickened interior of `F'`: each is an embedding and their images are
pairwise disjoint. Their values elsewhere play no part.

See more: przytycki-skein-modules-handbook p.22
See more: aiston-morton-idempotents-hecke p.5
See more: aiston-morton-idempotents-hecke p.9
Convention: the orientation-preserving embeddings of three-manifolds for this M and N, the standard orientation of three-space on each summand and on N; the inclusion of a wiring is the case of one surface, and a closed fixed diagram is pushed from a further one. -/
structure IsEmbeddingFamily {k : ℕ} (F : Fin k → Set ℂ) (F' : Set ℂ)
    (E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- Each map is smooth on the thickened interior of its surface. -/
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (E i) (thickening (F i))
  /-- Each differential preserves the standard orientation there. -/
  preservesAt : ∀ i, ∀ p ∈ thickening (F i),
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) (E i) p
  /-- The maps are injective there and their images are disjoint. -/
  eq_imp : ∀ i j, ∀ p ∈ thickening (F i), ∀ q ∈ thickening (F j), E i p = E j q → i = j ∧ p = q
  /-- The images lie over the interior of `F'`. -/
  mapsTo : ∀ i, MapsTo (E i) (thickening (F i)) (thickening F')

/-- The action of a map of three-space and its differential on framed points. -/
def pushPoints (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (e q.1, fderiv ℝ e q.1 q.2.1, fderiv ℝ e q.1 q.2.2)

/-- The union of the images of closed framed curves `D i` under the maps `E i`, each field being
carried by the differential. The closed curves of the result are numbered through those of
`D 0`, then those of `D 1`, and so on; arcs are left out. -/
def pushUnion {k : ℕ} (E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D : Fin k → FramedCurves) : FramedCurves :=
  ⟨0, ∑ i, (D i).2.1, Fin.elim0, fun j =>
    (fun t => E (finSigmaFinEquiv.symm j).1
        (((D (finSigmaFinEquiv.symm j).1).2.2.2 (finSigmaFinEquiv.symm j).2).1 t),
      fun t => fderiv ℝ (E (finSigmaFinEquiv.symm j).1)
        (((D (finSigmaFinEquiv.symm j).1).2.2.2 (finSigmaFinEquiv.symm j).2).1 t)
        (((D (finSigmaFinEquiv.symm j).1).2.2.2 (finSigmaFinEquiv.symm j).2).2 t))⟩

end Homfly
