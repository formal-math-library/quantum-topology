import Canon.CobordismSingularities.DomainWall
import Canon.CobordismSingularities.Link.Sanity
import Canon.CobordismSingularities.Structured.ConeComparison
import Canon.CobordismSingularities.Structured.Evaluation.Sanity
import Canon.Lemmas.CobordismSingularities.Structured.Cone.Tuple
import Canon.Lemmas.CobordismSingularities.Structured.IsolatedPoints
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingPoints
import Canon.Lemmas.CobordismSingularities.Structured.WallConnected
import Canon.Lemmas.CobordismSingularities.Structured.WallExample

/-!
# Tests for the comparison of the cones of a framed datum with the structured ones

A map is the span with the identity as its first leg: the span sends cones to cones if and only if
the map carries every cone into the component of the product of the half-interval with the link at
every smoothing of the standard frame.  A span with nothing over a cone, or whose first leg
forgets the singular points, or with different cells over the two cones, does not; a span through
which one that does factors, does.

For any datum, whatever the links: every standard frame has a smoothing, so the definition is
not empty, and for a map it says that the cones at those smoothings have exactly one component,
that of the image of the cone; only the components of the images of the cones matter, and a path suffices; the
component demanded is that of the image under the map of framed bordisms to structured ones.
At the wall of a domain wall this is the half-interval times the two points, in every dimension;
in dimension one it has a singular point, so forgetting all manifolds does not send such cones to
cones.  Over empty links, in every dimension and at every rank of the frame, and in length one
whatever the links, so at a domain wall, that map sends cones to cones.
For spheres as links, with any number of looped directions, the structured cone is exhibited.

In dimension one:

* with two labels of isolated singular points, the map of framed bordisms to structured ones sends
  cones to cones, exactly and not only up to paths;
* no map followed by forgetting all manifolds does, at a label with any link;
* a map that does keeps the label of the singular point, so it puts the cones at two labels in
  different components.
-/

namespace CobordismSingularities.ConeComparisonSanity

open CategoryTheory Simplicial Opposite HigherBord HigherCat
open IsolatedPoints

variable {n k : ℕ} {X : SingularityDatum n (k + 1)} {f g : X.bord ⟶ X.toStructured.bord}

/-- The image of a cone. -/
noncomputable abbrev coneImage (f : X.bord ⟶ X.toStructured.bord)
    (x : X.Label (Fin.last (k + 1))) :
    ((X.toStructured.bord.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1)))) _⦋0⦌ :=
  ((f.app (1 : ℕ)).app (op (morphismIndex n (k + 1)))).app (op ⦋0⦌) (X.cone x)

/-- A map sends cones to cones, as the span with the identity as first leg, if and only if at every
smoothing of the standard frames the image of the cone is in the component of the cone there. -/
theorem sendsConesToCones_id_iff :
    SendsConesToCones X (𝟙 X.bord) f ↔
      ∀ x, ∀ s, X.toStructured.forgetSmoothing.app (op ⦋0⦌) s =
          ContinuousMap.const (ExtSimplex 0) (X.labelFrame x) →
        SSet.π₀.mk (coneImage f x) = SSet.π₀.mk (X.toStructured.cone s) := by
  refine ⟨fun hf x s hs => ?_, fun h x => ⟨X.exists_forgetSmoothing_eq x, X.cone x, rfl, h x⟩⟩
  obtain ⟨-, w, hw, hs'⟩ := hf x
  exact (congrArg (SSet.mapπ₀ ((f.app (1 : ℕ)).app (op (morphismIndex n (k + 1))))) hw :).symm.trans
    (hs' s hs)

/-- A map sends cones to cones if and only if, at every label, the cones at the smoothings of the
standard frame have exactly one component, and the image of the cone lies in it: a frame without a
smoothing would not do. -/
theorem sendsConesToCones_id_iff_image_eq_singleton :
    SendsConesToCones X (𝟙 X.bord) f ↔
      ∀ x, (fun s => SSet.π₀.mk (X.toStructured.cone s)) ''
          {s | X.toStructured.forgetSmoothing.app (op ⦋0⦌) s =
            ContinuousMap.const (ExtSimplex 0) (X.labelFrame x)} =
        {SSet.π₀.mk (coneImage f x)} := by
  refine sendsConesToCones_id_iff.trans ⟨fun h x => ?_, fun h x s hs => ?_⟩
  · exact Set.eq_singleton_iff_unique_mem.2
      ⟨⟨X.linkFrame x, rfl, (h x _ rfl).symm⟩, fun _ ⟨s, hs, e⟩ => e ▸ (h x s hs).symm⟩
  · exact ((h x).subset ⟨s, hs, rfl⟩).symm

/-- A span that sends cones to cones after a map into its apex already does so before it. -/
theorem of_comp {W W' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (e : W' ⟶ W) {f : W ⟶ X.bord}
    {g : W ⟶ X.toStructured.bord} (h : SendsConesToCones X (e ≫ f) (e ≫ g)) :
    SendsConesToCones X f g := fun x =>
  have ⟨hne, w, hw, hs⟩ := h x
  ⟨hne, ((e.app (1 : ℕ)).app (op (morphismIndex n (k + 1)))).app (op ⦋0⦌) w, hw, hs⟩

/-- **Non-example.** A span with no cells in its apex does not send cones to cones, if there is a
label. -/
theorem not_of_isEmpty {W : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    [IsEmpty (((W.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1)))) _⦋0⦌)]
    (x : X.Label (Fin.last (k + 1))) (f : W ⟶ X.bord) (g : W ⟶ X.toStructured.bord) :
    ¬ SendsConesToCones X f g := fun h =>
  have ⟨_, w, _⟩ := h x
  isEmptyElim w

/-- Only the components of the images of the cones matter. -/
theorem congr_of_component
    (h : ∀ x, SSet.π₀.mk (coneImage f x) = SSet.π₀.mk (coneImage g x))
    (hf : SendsConesToCones X (𝟙 X.bord) f) : SendsConesToCones X (𝟙 X.bord) g :=
  sendsConesToCones_id_iff.2 fun x s hs =>
    (h x).symm.trans (sendsConesToCones_id_iff.1 hf x s hs)

/-- The standard frame over every label has a smoothing, whatever the links, so that sending cones
to cones is never true for want of one. -/
theorem exists_smoothing (x : X.Label (Fin.last (k + 1))) :
    ∃ s, X.toStructured.forgetSmoothing.app (op ⦋0⦌) s =
      ContinuousMap.const (ExtSimplex 0) (X.labelFrame x) :=
  X.exists_forgetSmoothing_eq x

/-- A map that sends cones to cones has, for every label, the image of the cone in the component
of the cone at some smoothing of the standard frame. -/
theorem exists_mk_eq (hf : SendsConesToCones X (𝟙 X.bord) f) (x : X.Label (Fin.last (k + 1))) :
    ∃ s, X.toStructured.forgetSmoothing.app (op ⦋0⦌) s =
        ContinuousMap.const (ExtSimplex 0) (X.labelFrame x) ∧
      SSet.π₀.mk (coneImage f x) = SSet.π₀.mk (X.toStructured.cone s) :=
  ⟨X.linkFrame x, rfl, sendsConesToCones_id_iff.1 hf x _ rfl⟩

/-- A path between the images of the cones suffices. -/
theorem congr_of_edge (e : ∀ x, SSet.Edge (coneImage f x) (coneImage g x))
    (hf : SendsConesToCones X (𝟙 X.bord) f) : SendsConesToCones X (𝟙 X.bord) g :=
  congr_of_component (fun x => SSet.π₀.sound (e x)) hf

/-- A map sends cones to cones only if it sends every cone into the component of its image under
the map of framed bordisms to structured ones, whatever the links. -/
theorem mk_coneImage_eq_toStructuredBord (hf : SendsConesToCones X (𝟙 X.bord) f)
    (x : X.Label (Fin.last (k + 1))) :
    SSet.π₀.mk (coneImage f x) = SSet.π₀.mk (coneImage X.toStructuredBord x) :=
  (sendsConesToCones_id_iff.1 hf x (X.linkFrame x) rfl).trans
    (congrArg SSet.π₀.mk (X.toStructuredTuple_cone x).symm)

/-- **A link of two points.** At the wall of a domain wall, in every dimension, that component is
the one of the half-interval times the two points, smoothed at the standard frame. -/
theorem wallDatum_cone (d : ℕ) (x : (wallDatum d).Label (Fin.last 1)) :
    ∃ s, (wallDatum d).toStructured.forgetSmoothing.app (op ⦋0⦌) s =
        ContinuousMap.const (ExtSimplex 0) ((wallDatum d).labelFrame x) ∧
      coneImage (wallDatum d).toStructuredBord x = (wallDatum d).toStructured.cone s :=
  ⟨(wallDatum d).linkFrame x, rfl, (wallDatum d).toStructuredTuple_cone x⟩

/-- **Example.** The map of framed bordisms to structured ones sends the cone on the two points of
a domain wall to the cones there, at every smoothing of the standard frame, in every dimension. -/
theorem sendsConesToCones_wallDatum (d : ℕ) :
    SendsConesToCones (wallDatum d) (𝟙 _) (wallDatum d).toStructuredBord :=
  sendsConesToCones_id_iff.2 fun x s hs =>
    (congrArg SSet.π₀.mk ((wallDatum d).toStructuredTuple_cone x)).trans
      (WallConnected.mk_cone_eq_of_forget_eq (p := (wallDatum d).linkFrame x) (q := s) hs.symm)

/-- **Example.** In length one, for every datum and every finite set of points as link, the map
of framed bordisms to structured ones sends cones to cones. -/
theorem sendsConesToCones_lengthOne (X : SingularityDatum n 1) :
    SendsConesToCones X (𝟙 X.bord) X.toStructuredBord :=
  sendsConesToCones_id_iff.2 fun x s hs =>
    (congrArg SSet.π₀.mk (X.toStructuredTuple_cone x)).trans
      (X.toStructured.mk_cone_eq_of_forget_eq (p := X.linkFrame x) (q := s) hs.symm)

/-- The cone it is compared with there has a singular point, strata beside it and a wall. -/
theorem wallDatum_cone_nonempty (d : ℕ) :
    ∃ s, (wallDatum d).toStructured.forgetSmoothing.app (op ⦋0⦌) s =
        ContinuousMap.const (ExtSimplex 0) ((wallDatum d).labelFrame PUnit.unit) ∧
      ((((wallDatum d).toStructured.cone s).1.2.1 (Fin.last 1) (0 : Fin 1)).Nonempty ∧
        ((((wallDatum d).toStructured.cone s).1.2.1 0 (0 : Fin 1)).Nonempty ∧
          (((wallDatum d).toStructured.cone s).1.2.2 0 0 (0 : Fin 1)).Nonempty)) :=
  ⟨WallExample.smoothFrame d, rfl, WallExample.cone_top_nonempty d,
    WallExample.cone_bulk_nonempty d, WallExample.cone_wall_nonempty d⟩

/-- **Looped directions.** For the sphere `S^i` as link, `i` directions looped, the cone at the
smoothed standard frame is the image of the framed cone: it has a vertex, regular points at every
radial coordinate below `1`, and goes from the unit, trivial on the looped boundary. -/
theorem sphere_cone (n : ℕ) (i : Fin n) {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    let Y := LinkSanity.sphere n i
    let c := Y.datum.toStructured.cone (Y.datum.linkFrame Y.singularLabel)
    coneImage Y.datum.toStructuredBord Y.singularLabel = c ∧
      (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn
        (A := Y.datum.toStructured.bord) c ∧
      (c.1.2.1 (Fin.last (i.val + 1)) (0 : Fin 1)).Nonempty ∧
      ∃ z ∈ c.1.2.1 ((0 : Fin (i.val + 1)).castSucc) (0 : Fin 1), z.1.1.1 0 = a := by
  intro Y c
  have e : coneImage Y.datum.toStructuredBord Y.singularLabel = c :=
    Y.datum.toStructuredTuple_cone Y.singularLabel
  refine ⟨e, Y.datum.toStructured.isTrivialOn_cone _, ?_⟩
  rw [← e]
  exact LinkSanity.sphere_cone n i h0 h1

/-- **Example.** Over empty links, in every dimension and at every rank of the frame, the map of
framed bordisms to structured ones sends cones to cones. -/
theorem sendsConesToCones_of_empty_link (h : ∀ x j, X.link (Fin.last k) x j = ∅) :
    SendsConesToCones X (𝟙 X.bord) X.toStructuredBord :=
  sendsConesToCones_id_iff.2 fun x s hs => congrArg SSet.π₀.mk (toStructuredBord_cone X h x s hs)

/-- **Example.** In particular it sends the cones of isolated singular points to cones. -/
theorem sendsConesToCones_toStructuredBord :
    SendsConesToCones IsolatedPoints.datum (𝟙 _) IsolatedPoints.datum.toStructuredBord :=
  sendsConesToCones_of_empty_link fun _ _ => rfl

/-- A map that sends cones to cones keeps the labels of the singular points, in any datum of
dimension one, whatever the links. -/
theorem hasPoint_coneImage {X : SingularityDatum 1 1} {f : X.bord ⟶ X.toStructured.bord}
    (hf : SendsConesToCones X (𝟙 X.bord) f) (x y : X.Label (Fin.last 1)) :
    HasPoint y (coneImage f x) ↔ y = x :=
  (hasPoint_congr y (mk_coneImage_eq_toStructuredBord hf x)).trans
    (hasPoint_toStructuredBord_cone x y)

/-- A map that sends cones to cones puts those at two labels in different components. -/
theorem mk_coneImage_ne {X : SingularityDatum 1 1} {f : X.bord ⟶ X.toStructured.bord}
    (hf : SendsConesToCones X (𝟙 X.bord) f) {x y : X.Label (Fin.last 1)} (h : x ≠ y) :
    SSet.π₀.mk (coneImage f x) ≠ SSet.π₀.mk (coneImage f y) := fun e =>
  h ((hasPoint_coneImage hf y x).1 ((hasPoint_congr x e).1 ((hasPoint_coneImage hf x x).2 rfl)))

/-- **Non-example.** Whatever map is followed by forgetting all manifolds does not send cones to
cones, in any datum of dimension one with a label, whatever the links. -/
theorem not_forgetAll {X : SingularityDatum 1 1} (x : X.Label (Fin.last 1))
    (f : X.bord ⟶ X.toStructured.bord) :
    ¬ SendsConesToCones X (𝟙 X.bord) (f ≫ forgetAll X.toStructured) :=
  fun h => not_hasPoint_forgetAll x _ ((hasPoint_congr x (mk_coneImage_eq_toStructuredBord h x)).2
    ((hasPoint_toStructuredBord_cone x x).2 rfl))

/-- Of a domain wall in particular, whose link is two points. -/
theorem not_forgetAll_wallDatum (f : (wallDatum 0).bord ⟶ (wallDatum 0).toStructured.bord) :
    ¬ SendsConesToCones (wallDatum 0) (𝟙 _) (f ≫ forgetAll (wallDatum 0).toStructured) :=
  not_forgetAll PUnit.unit f

/-- **Non-example.** A span whose first leg forgets every manifold does not send cones to cones, in
any datum of dimension one with a label, whatever the second leg. -/
theorem not_forgetAll_left {X : SingularityDatum 1 1} (x : X.Label (Fin.last 1))
    (g : X.bord ⟶ X.toStructured.bord) :
    ¬ SendsConesToCones X (forgetAllFramed X) g := by
  intro h
  obtain ⟨-, w, hw, -⟩ := h x
  have e := congrArg
    (SSet.mapπ₀ ((X.toStructuredBord.app (1 : ℕ)).app (op (morphismIndex 1 1)))) hw
  exact not_hasPoint_toStructuredBord_forgetAllFramed x w
    ((hasPoint_congr x e).2 ((hasPoint_toStructuredBord_cone x x).2 rfl))

/-- **Non-example.** One cell has to lie over both cones: a span whose first leg reaches the framed
cones on one copy only and whose second leg reaches the structured ones on the other copy only
does not send cones to cones. -/
theorem not_separate_cells {X : SingularityDatum 1 1} (x : X.Label (Fin.last 1)) :
    ¬ SendsConesToCones X (onCopies (𝟙 X.bord) (forgetAllFramed X))
      (onCopies (X.toStructuredBord ≫ forgetAll X.toStructured) X.toStructuredBord) := by
  intro h
  obtain ⟨-, ⟨w, b⟩, hw, hs⟩ := h x
  cases b
  · exact not_hasPoint_toStructuredBord_forgetAllFramed x w
      ((hasPoint_congr x (congrArg (SSet.mapπ₀
        ((X.toStructuredBord.app (1 : ℕ)).app (op (morphismIndex 1 1)))) hw)).2
          ((hasPoint_toStructuredBord_cone x x).2 rfl))
  · exact not_hasPoint_forgetAll x _ ((hasPoint_congr x ((hs (X.linkFrame x) rfl).trans
      (congrArg SSet.π₀.mk (X.toStructuredTuple_cone x).symm))).2
        ((hasPoint_toStructuredBord_cone x x).2 rfl))

/-- Without labels of the greatest codimension every span sends cones to cones. -/
theorem sendsConesToCones_of_isEmpty [IsEmpty (X.Label (Fin.last (k + 1)))]
    {W : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (f : W ⟶ X.bord)
    (g : W ⟶ X.toStructured.bord) : SendsConesToCones X f g :=
  fun x => isEmptyElim x

end CobordismSingularities.ConeComparisonSanity
