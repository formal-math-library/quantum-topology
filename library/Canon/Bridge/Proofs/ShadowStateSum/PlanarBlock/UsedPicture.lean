/-
Pictures of a space in the exterior of some of the fingers and arcs of a block.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Model

/-!
# Pictures of the used part of a block

A block of a shadow uses some of the five fingers and some of the ten arcs; the others only fill
the row and are deleted.  A picture of the used part carries a space onto the sphere less the
cones at the used fingers and the cut tubes of the used arcs.

## Main definitions

* `Canon.CraneYetter.BlockArcs.usedTubes`: the cut tubes of some of the arcs;
* `Canon.CraneYetter.UsedPicture`: a picture in the complement of the used cones and tubes.
-/

open Set

noncomputable section

namespace Canon.CraneYetter

/-- The open tubes of the arcs `J` up to the tops of the cones. -/
def BlockArcs.usedTubes (B : BlockArcs) (J : Set (Fin 10)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 1 ≤ 24 - 1 / 16 ∧ ∃ j ∈ J, ∃ p : ℝ × ℂ, ‖p.2‖ < 1 ∧ ribbonTube (B.arc j) p = x}

/-- A picture of a space in the complement of the cones at the fingers `K` and the cut tubes of
the arcs `J`: the faces go to the cones in given coordinates, the rims to the tubes in given
angles. -/
structure UsedPicture (B : BlockArcs) (K : Set (Fin 5)) (J : Set (Fin 10)) {X : Type*}
    [TopologicalSpace X] (R : Set X) (face : Fin 5 → Set X) (faceCoord : Fin 5 → X → ℂ × ℝ)
    (rim : Fin 10 → Set X) (angle : Fin 10 → X → Circle) where
  /-- The picture. -/
  picture : X → SphereThree
  continuousOn_picture : ContinuousOn picture R
  injOn_picture : InjOn picture R
  image_picture :
    picture '' R = (toSphereThree '' ((⋃ k ∈ K, modelCone k) ∪ B.usedTubes J))ᶜ
  mem_face_iff : ∀ k ∈ K, ∀ y ∈ R, y ∈ face k ↔ picture y ∈ toSphereThree '' modelConeBoundary k
  picture_face : ∀ k ∈ K, ∀ y ∈ R ∩ face k,
    picture y = toSphereThree (fingerPoint k (faceCoord k y))
  mem_rim_iff : ∀ j ∈ J, ∀ y ∈ R, y ∈ rim j ↔ ∃ p : ℝ × ℂ, ‖p.2‖ = 1 ∧
    ribbonTube (B.arc j) p 1 ≤ 24 - 1 / 16 ∧ picture y = toSphereThree (ribbonTube (B.arc j) p)
  picture_rim : ∀ j ∈ J, ∀ y ∈ R ∩ rim j, ∃ s : ℝ,
    picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle j y : ℂ)))

end Canon.CraneYetter

end
