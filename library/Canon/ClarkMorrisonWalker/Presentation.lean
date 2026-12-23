/-
Diagrams chosen for links, and movies that present cobordisms and isotopies between them.
-/
import Canon.BarNatan.MovieCode
import Canon.BarNatan.PlaneRecord
import Canon.Knot.CobordismStack
import Canon.Knot.IsotopyTrack
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack
import Mathlib.Combinatorics.Quiver.Path.Vertices

/-!
# Chosen diagrams and presentations

The chain map of a cobordism between links is computed from a movie between diagrams chosen for
its ends.  A chosen diagram of a link is the diagram of a link in general position, with the regions
into which it cuts the plane, together with an isotopy to that link; a movie presents a cobordism
if it presents the cobordism that the tracks of these isotopies make of it.

## Main definitions

* `Knot.LinkCobordism.IsTrack`: the cobordisms that are tracks of isotopies.
* `ClarkMorrisonWalker.DiagramChoice`, `ClarkMorrisonWalker.SphereDiagramChoice`: chosen diagrams
  of links in space and in the 3-sphere.
* `BarNatan.Movie.HasPlaneFrames`: the frames of a movie that show its diagrams.
* `ClarkMorrisonWalker.IsPresentedBy`, `ClarkMorrisonWalker.IsSpherePresentedBy`: presentation of
  cobordisms and of isotopies in the 3-sphere by movies between chosen diagrams.
-/

open BarNatan
open scoped Manifold
open Metric

/-- The link cobordism `S` is **a track**: it is the track of some isotopy that starts at its
first link.

See more: clark-morrison-walker-functoriality p.3 -/
def Knot.LinkCobordism.IsTrack {m m' : ℕ} {A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {B : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} (S : Knot.LinkCobordism A B) : Prop :=
  ∃ (A' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (f : Knot.Link.Isotopy A A'),
    S.IsTrackOf f

/-- The frames of the list `J` **show the plane diagrams between the ends** of the movie `m`: there
is one, in their order, for each diagram of the movie other than the first and the last, and the
record of that diagram shows its plane diagram, regions included.  The code of a diagram does not
know how its pieces lie in one another, and these frames do. -/
def BarNatan.Movie.HasPlaneFrames {X Y : BarNatan.OrientedTangleDiagram []} (m : BarNatan.Movie X Y)
    (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)) : Prop :=
  ∃ K : List (Σ Z : BarNatan.OrientedTangleDiagram [], Knot.Frame Z.toCode),
    K.map Sigma.fst = (@Quiver.Path.vertices _ BarNatan.movieQuiver _ _ m).tail.dropLast ∧
      K.map (fun p => ⟨p.1.toCode, p.2⟩) = J ∧ ∀ p ∈ K, p.1.IsPlaneRecord p.2

namespace ClarkMorrisonWalker

/-- A **chosen diagram** of an oriented link `L` of `ℝ³`: a diagram, a frame of it, that is a link in
general position with this diagram, the record having the regions and the directions of the
plane diagram of that link, and an isotopy from `L` to that link.

See more: clark-morrison-walker-functoriality p.15
Convention: any isotopy to a link in general position is allowed, not only a small one; the numberings of the components are matched by a bijection. -/
structure DiagramChoice {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) where
  /-- The diagram. -/
  diagram : OrientedTangleDiagram []
  /-- A link in general position with this diagram. -/
  frame : Knot.Frame diagram.toCode
  /-- The regions of the diagram, its outer region and the directions of its free circles are
  those that the plane diagram of this link shows. -/
  showsFrame : diagram.IsPlaneRecord frame
  /-- The component of that link for each component of the given one. -/
  components : Fin n ≃ Fin frame.n
  /-- The isotopy into general position. -/
  isotopy : Knot.Link.Isotopy L (frame.link.sublink components.toEmbedding)

/-- The track of the isotopy of a chosen diagram: the cobordism from the link to the link of the
frame whose level at each height is the link of the isotopy at that time. -/
noncomputable def DiagramChoice.track {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (D : DiagramChoice L) : Knot.LinkCobordism L D.frame.link :=
  D.isotopy.track D.components fun _ _ => rfl

/-- A **chosen diagram** of an oriented link `L` of the 3-sphere: a diagram, a link of `ℝ³` with this
diagram and, the 3-sphere less a point being `ℝ³`, an isotopy in the sphere from `L` to that
link.

See more: clark-morrison-walker-functoriality p.3
Convention: a link is brought off the pole by an isotopy in place of moving the deleted point. -/
structure SphereDiagramChoice {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) where
  /-- The diagram. -/
  diagram : OrientedTangleDiagram []
  /-- A link in general position with this diagram. -/
  frame : Knot.Frame diagram.toCode
  /-- The regions of the diagram, its outer region and the directions of its free circles are
  those that the plane diagram of this link shows. -/
  showsFrame : diagram.IsPlaneRecord frame
  /-- The component of that link for each component of the given one. -/
  components : Fin n ≃ Fin frame.n
  /-- The isotopy to the link of the frame. -/
  isotopy : Knot.Link.Isotopy L (frame.link.sublink components.toEmbedding).associatedSphereLink

variable {n n' : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}

/-- The movie between the chosen diagrams **presents the cobordism** `S` of their links: with some
frames between the two, which show the plane diagrams of the movie, it presents a cobordism that,
after the track of the first isotopy, is isotopic relative to the boundary to `S` followed by the
track of the second.

See more: clark-morrison-walker-functoriality p.15
Convention: the cobordism is carried to the diagrams by composing with the tracks, which are invertible up to isotopy. -/
def IsPresentedBy (D : DiagramChoice L) (D' : DiagramChoice L') (S : Knot.LinkCobordism L L')
    (m : Movie D.diagram D'.diagram) : Prop :=
  ∃ (J : _) (S' : Knot.LinkCobordism D.frame.link D'.frame.link),
    m.HasPlaneFrames J ∧ m.toKnot.Represents D.frame J D'.frame S' ∧
      (D.track.stack S').IsotopicB (S.stack D'.track)

/-- The movie between the chosen diagrams **presents the isotopy** `f` in the 3-sphere: with some
frames between the two, which show the plane diagrams of the movie, it presents the track of an
isotopy in `ℝ³` that agrees with `f`, up to isotopy of isotopies, under the chosen isotopies of the
ends.

See more: clark-morrison-walker-functoriality p.3 ; clark-morrison-walker-functoriality p.15 -/
def IsSpherePresentedBy {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (D : SphereDiagramChoice L) (D' : SphereDiagramChoice L') (f : Knot.Link.Isotopy L L')
    (m : Movie D.diagram D'.diagram) : Prop :=
  ∃ (J : _) (S : Knot.LinkCobordism D.frame.link D'.frame.link)
    (g : Knot.Link.Isotopy (D.frame.link.sublink D.components.toEmbedding)
      (D'.frame.link.sublink D'.components.toEmbedding)),
    m.HasPlaneFrames J ∧ m.toKnot.Represents D.frame J D'.frame S ∧ S.IsTrackOf g ∧
      (D.isotopy.trans g.toSphere).IsIsotopic (f.trans D'.isotopy)

end ClarkMorrisonWalker
