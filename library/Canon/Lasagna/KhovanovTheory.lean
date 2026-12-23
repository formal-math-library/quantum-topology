/-
The lasagna algebra of `gl₂` Khovanov–Rozansky homology, as a property of lasagna algebras.
-/
import Canon.BarNatan.GradedHomology
import Canon.BarNatan.MovieHomology
import Canon.ClarkMorrisonWalker.Presentation
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Khovanov.FrobeniusAlgebra
import Canon.Knot.Standard
import Canon.Knot.Stereographic
import Canon.Lasagna.Theory
import Canon.Lemmas.BarNatan.KhovanovTQFTOver
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Submodule

/-!
# Lasagna algebras of `gl₂` Khovanov–Rozansky homology

Over a ring `k`, the Khovanov–Rozansky homology `KhR₂` is the functorial homology made of `gl₂`
foams.  It is, up to renormalisation, the Khovanov homology of the mirror image: for a framed
oriented link `L` of writhe `w` its part of bidegree `(h, q)` is `Kh^{h, -q-w}(-L)`, and a cobordism
acts, up to a sign, by the map that Bar-Natan's theory gives to its mirror image.  The unknot has
the Frobenius algebra `k[X]/(X²)`, whose element `X` is a dot.  We record these properties as a
predicate on lasagna algebras.

A plane diagram `D`, shown by a link `L` in `ℝ³`, stands for the mirror image: the framed link in
question is `L.mirror`, with the vertical framing, seen in the 3-sphere.  Its writhe is minus that
of `D`.

## Main definitions

* `Lasagna.khRTwoPart so D p`, `Lasagna.khRTwoPartOver k so D p`: `Kh^{h, -q-w}(D)`, the value in
  the bidegree `p = (h, q)`, over the integers and over `k`.
* `Lasagna.IsVerticalMirror K L`: the framed link `K` is the mirror of `L`, vertically framed.
* `Lasagna.Diagram.IsShellOf`, `Lasagna.Diagram.IsUprightShellOf`: cobordisms in a shell, mirrored
  or not.
* `Lasagna.Diagram.HasDots`, `Lasagna.Diagram.IsSplit`: surfaces with dots, and two balls with split
  surfaces.
* `Lasagna.Theory.IsKhRTwo A`: `A` is a lasagna algebra of `gl₂` Khovanov–Rozansky homology.
-/

open BarNatan CategoryTheory
open scoped Manifold ContDiff DirectSum TensorProduct
open Metric

noncomputable section

namespace Lasagna

/-- Khovanov's field theory with the degrees forgotten, as used for the homology of diagrams. -/
abbrev khFunctor : Cob3l 0 ⥤ ModuleCat.{0} ℤ :=
  khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier

/-- Orders of the states of all diagrams, needed to write their brackets down. -/
abbrev StateOrders : Type :=
  ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)

/-- The Khovanov homology in homological degree `h` of the diagram `D`, all quantum degrees
together. -/
abbrev khTotal (so : StateOrders) (D : OrientedTangleDiagram []) (h : ℤ) : ModuleCat.{0} ℤ :=
  (homology khFunctor h).obj ⟨(toKob 0).obj (khovanovBracket D Fin.instLinearOrder (so D))⟩

/-- The Khovanov group that is the bidegree `(h, q)` part of `gl₂` Khovanov–Rozansky homology of
the framed mirror image of the diagram `D`: it is `H^{h, -q-w}(D)`, where `w`, the writhe of the
mirror image, is the number of negative crossings of `D` less the number of positive ones.

See more: ren-willis-khovanov-homology-exotic p.15
Convention: the framed link is given by a diagram `D` of its mirror image, the framing being the blackboard one, so its writhe is minus that of `D`; integral homology, to be tensored with the coefficients. -/
def khRTwoPart (so : StateOrders) (D : OrientedTangleDiagram []) (p : ℤ × ℤ) :
    Submodule ℤ (khTotal so D p.1) :=
  khovanovHomologyPart D Fin.instLinearOrder (so D) p.1
    (-p.2 - ((D.numNegative : ℤ) - D.numPositive))

/-- The oriented framed link `K` of the 3-sphere is **the mirror image of the link `L` of `ℝ³`
with the vertical framing**: its directions are those of `(x, y, z) ↦ (x, y, -z)` applied to `L`
and carried to the sphere, and its framing vectors are the images of the vertical unit vector.

See more: ren-willis-khovanov-homology-exotic p.15
Convention: the mirror is the reflection in the plane of projection; the blackboard framing is given by the unit vector along the axis of projection, as in `Knot.FramedLink.IsBlackboard`; `ℝ³` lies in the sphere by inverse stereographic projection. -/
def IsVerticalMirror {n : ℕ} (K : SphereLink)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v =
    ⟨L.mirror.toSphere i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.mirror.toSphere i) t (1 : ℝ)⟩} ∧
  K.framing = {v | ∃ i t, v = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
    ⟨L.mirror i t, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩}

/-- The point of the shell `1/2 ≤ ‖v‖ ≤ 1` for the point `x` at height `t`: radius `(1 + t)/2`
over the mirror image of `x`. -/
def shellPoint (q : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  ((1 + q.2) / 2) • (Knot.stereoInv (Knot.mirrorMap q.1) : EuclideanSpace ℝ (Fin 4))

/-- A one-ball diagram is the mirror image of the cobordism `S` put in the shell
`1/2 ≤ ‖v‖ ≤ 1`, by `shellPoint`.  On the components with boundary the orientation and, up to
homotopy at the ends, the framing are fixed by the two links; closed components may carry either
orientation, which changes the maps of Khovanov homology by a sign at most. -/
def Diagram.IsShellOf {K K' : SphereLink} (D : Diagram (fun _ : Unit => K) K') {m m' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} (S : Knot.LinkCobordism L L') : Prop :=
  (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun p = (1 / 2 : ℝ) • p) ∧
    D.surface.carrier = shellPoint '' S.surface

/-- A one-ball diagram is the cobordism `S` itself, not mirrored, put in the shell
`1/2 ≤ ‖v‖ ≤ 1` with its orientation.  A cobordism is oriented by (direction of the link, upwards)
at both ends and the surface of a diagram by (outwards, direction of the link), so a positive pair
of vectors of the diagram comes from a pair that is positive for `S` after reversing it. -/
def Diagram.IsUprightShellOf {K K' : SphereLink} (D : Diagram (fun _ : Unit => K) K') {m m' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} (S : Knot.LinkCobordism L L') : Prop :=
  let r := fun q : EuclideanSpace ℝ (Fin 3) × ℝ => shellPoint (Knot.mirrorMap q.1, q.2)
  (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun p = (1 / 2 : ℝ) • p) ∧
    D.surface.carrier = r '' S.surface ∧
    ∀ q ∈ S.surface, ∀ u v,
      ((⟨r q, fderiv ℝ r q u⟩, ⟨r q, fderiv ℝ r q v⟩) :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ D.surface.frames →
        0 < Knot.wedge (S.coframe q) v u

/-- The bidegree of the homology of `gl₂` foams in which the link of the drawn link `X`, vertically
framed, has its part of bidegree `p = (h, q)`: it is `(h, q + w)`, with `w` the writhe. -/
def foamDegree (X : FoamCat.DrawnLink) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1, p.2 + ∑ c, X.diagram.crossingSign c)

/-- The centre of the ball `b` of a split diagram, `(±1/2, 0, 0, 0)`. -/
def splitCentre (b : Bool) : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single (0 : Fin 4) (if b then (1 / 2 : ℝ) else -(1 / 2))

/-- The open hemisphere of the unit sphere on the side `b` of the hyperplane `x₀ = 0`: the side
of the centre `splitCentre b`. -/
def InSplitHemisphere (b : Bool) (p : EuclideanSpace ℝ (Fin 4)) : Prop :=
  0 < inner ℝ (splitCentre b) p

/-- The segment that continues the radius of the ball `b` of a split diagram at `p` as far as the
outer sphere. -/
def splitRay (b : Bool) (p : EuclideanSpace ℝ (Fin 4)) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ‖x‖ ≤ 1 ∧ ∃ t : ℝ, 1 / 4 ≤ t ∧ x = splitCentre b + t • p}

/-- A diagram is **split**: two balls of radius `1/4` about `(±1/2, 0, 0, 0)`, each with a link
in the open hemisphere away from the other ball, and for surface the segments that continue the
radii at the points of the links as far as the outer sphere.  So the hyperplane `x₀ = 0` separates
the two links and their products, and the output link is their split union, as for the boundary
connected sum of two balls. -/
def Diagram.IsSplit {L : Bool → SphereLink} {T : SphereLink} (D : Diagram L T) : Prop :=
  (∀ b, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (D.ball b).toFun p = splitCentre b + (1 / 4 : ℝ) • p) ∧
  (∀ b, ∀ p ∈ (L b).carrier, InSplitHemisphere b p) ∧
  D.surface.carrier = {x | ∃ b, ∃ p ∈ (L b).carrier, x ∈ splitRay b p}

/-- The flat disc of the unit ball of `ℝ⁴` that the unknot bounds. -/
def dotDisc : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ‖x‖ ≤ 1 ∧ x 2 = 0 ∧ x 3 = 0}

/-- The diagram is the surface `S` **with dots**, one at each ball: the ball meets `S` in the image
of the flat disc, and the surface of the diagram is what the open balls leave of `S`. -/
def Diagram.HasDots {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} (D : Diagram L T)
    (S : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  (∀ i, (D.ball i).toFun '' closedBall 0 1 ∩ S = (D.ball i).toFun '' dotDisc) ∧
    D.surface.carrier = S \ ⋃ i, (D.ball i).toFun '' Metric.ball 0 1

/-- Khovanov's field theory over `k` with the degrees forgotten. -/
abbrev khFunctorOver (k : Type) [CommRing k] : Cob3l 0 ⥤ ModuleCat.{0} k :=
  khovanovTQFTOver k ⋙ inducedFunctor GradedModuleCatB.carrier

/-- The Khovanov homology over `k` in homological degree `h` of the diagram `D`, all quantum
degrees together. -/
abbrev khTotalOver (k : Type) [CommRing k] (so : StateOrders) (D : OrientedTangleDiagram [])
    (h : ℤ) : ModuleCat.{0} k :=
  (homology (khFunctorOver k) h).obj
    ⟨(toKob 0).obj (khovanovBracket D Fin.instLinearOrder (so D))⟩

/-- The module over `k` that is the part of bidegree `p = (h, q)` of `gl₂` Khovanov–Rozansky
homology of the framed mirror image of the diagram `D`: the Khovanov homology `H^{h, -q-w}(D)` over
`k`, where `w`, the writhe of the mirror image, is the number of negative crossings of `D` less the
number of positive ones.  For `k` flat over the integers it is `khRTwoPart` tensored with `k`. -/
abbrev khRTwoPartOver (k : Type) [CommRing k] (so : StateOrders) (D : OrientedTangleDiagram [])
    (p : ℤ × ℤ) : Submodule k (khTotalOver k so D p.1) :=
  khovanovHomologyPartOver k D Fin.instLinearOrder (so D) p.1
    (-p.2 - ((D.numNegative : ℤ) - D.numPositive))

namespace Theory

/-- The multiplication of a two-ball diagram on all bidegrees together. -/
def totalEvaluate {k : Type} [CommRing k] {N : ℕ} (A : Theory.{0} k N) {L : Bool → SphereLink}
    {T : SphereLink}
    (D : Diagram L T) :
    (⨁ d : Bool → ℤ × ℤ, ⨂[k] b, A.space (L b) (d b)) →ₗ[k] ⨁ q : ℤ × ℤ, A.space T q :=
  DirectSum.toModule k _ _ fun d =>
    (DirectSum.lof k (ℤ × ℤ) (fun q => A.space T q) (D.surface.degree N d)).comp
      (PiTensorProduct.lift (A.evaluate D d))

variable {k : Type} [CommRing k] (A : Theory.{0} k 2)

/-- Isomorphisms of `A` with the `gl₂` homology of foams: the link of a drawn link `X`, which is the
mirror image of its mirror image, has with the vertical framing in bidegree `p` the homology of the
diagram in bidegree `foamDegree X p`. -/
abbrev FoamReading : Type :=
  ∀ (X : FoamCat.DrawnLink) (K : SphereLink), IsVerticalMirror K X.link.mirror → ∀ p : ℤ × ℤ,
    A.space K p ≃ₗ[k] FoamCat.KhR.part 2 k X.diagram (foamDegree X p)

/-- Isomorphisms of `A` with Khovanov homology: on the mirror image, vertically framed, of the link
of a diagram `D` it has in bidegree `p` the module `khRTwoPartOver k so D p`. -/
abbrev KhovanovReading (so : StateOrders) : Type :=
  ∀ (D : OrientedTangleDiagram []) (F : Knot.Frame D.toCode), D.IsPlaneRecord F →
    ∀ K : SphereLink, IsVerticalMirror K F.link → ∀ p : ℤ × ℤ,
      A.space K p ≃ₗ[k] khRTwoPartOver k so D p

variable {A} {so : StateOrders}

/-- Under the isomorphisms `e` a cobordism put in a shell acts by the map of every movie of foams
that presents it, with no scalar or sign left free. -/
def FoamReading.IsFunctorial (e : A.FoamReading) : Prop :=
  ∀ (X Y : FoamCat.DrawnLink) (K K' : SphereLink) (hK : IsVerticalMirror K X.link.mirror)
    (hK' : IsVerticalMirror K' Y.link.mirror) (S : Knot.LinkCobordism X.link Y.link)
    (f : FoamCat.KhR 2 k X.diagram →ₗ[k] FoamCat.KhR 2 k Y.diagram)
    (E : Diagram (fun _ : Unit => K) K'),
    E.IsUprightShellOf S → FoamCat.IsMovieMap 2 k X Y S f → ∀ (p : ℤ × ℤ) (x : A.space K p),
      (e Y K' hK' _ (A.evaluate E (fun _ => p) fun _ => x)).1 = f (e X K hK p x).1

/-- Under the isomorphisms `e` the diagram made in a shell from the mirror image of a cobordism
acts, up to a sign, by the map of every movie that presents the cobordism. -/
def KhovanovReading.IsFunctorial (e : A.KhovanovReading so) : Prop :=
  ∀ (D D' : OrientedTangleDiagram []) (F : Knot.Frame D.toCode) (F' : Knot.Frame D'.toCode)
    (hF : D.IsPlaneRecord F) (hF' : D'.IsPlaneRecord F') (K K' : SphereLink)
    (hK : IsVerticalMirror K F.link) (hK' : IsVerticalMirror K' F'.link)
    (S S' : Knot.LinkCobordism F.link F'.link) (m : Movie D D')
    (J : List (Σ Z : Σ P : _root_.Diagram.PD, P.Orientation, Knot.Frame Z))
    (E : Diagram (fun _ : Unit => K) K'),
    m.HasPlaneFrames J → m.toKnot.Represents F J F' S' → S'.IsotopicB S → E.IsShellOf S →
    ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ p (x : A.space K p),
      DirectSum.of (fun h => khTotalOver k so D' h) (E.surface.degree 2 fun _ => p).1
          (e D' F' hF' K' hK' _ (A.evaluate E (fun _ => p) fun _ => x)).val =
        s • DirectSum.of (fun h => khTotalOver k so D' h) p.1
          ((m.homologyMap (khFunctorOver k) so p.1).hom (e D F hF K hK p x).val)

/-- The isomorphism `v` reads the homology of the unknot `U` as **the Frobenius algebra**
`V = k[X]/(X²)`: the elements `1` and `X` have the bidegrees `(0, -1)` and `(0, 1)`, the flat disc
with two dots, framed along `e₂`, gives the product of their labels, and a round sphere with one dot
the counit of its label, as a multiple of the value of the empty surface. -/
def IsFrobeniusReading {U : SphereLink}
    (v : KhovanovB.frobeniusAlgebra k ≃ₗ[k] ⨁ p : ℤ × ℤ, A.space U p) : Prop :=
  let lab (p : ℤ × ℤ) (x : A.space U p) := v.symm (DirectSum.of (fun p => A.space U p) p x)
  (∃ x, lab (0, -1) x = 1) ∧ (∃ x, lab (0, 1) x = DualNumber.eps) ∧
  (∀ E : Diagram (fun _ : Bool => U) U, E.HasDots dotDisc →
    (∀ n ∈ E.surface.normal, ∃ a : ℝ, 0 < a ∧ n.snd = EuclideanSpace.single 2 a) →
    ∀ (d : Bool → ℤ × ℤ) (x : ∀ b, A.space U (d b)),
      lab _ (A.evaluate E d x) = lab _ (x false) * lab _ (x true)) ∧
  ∀ (O : SphereLink) (E : Diagram (fun _ : Unit => U) O)
    (Z : Diagram (fun e : Empty => (e.elim : SphereLink)) O),
    E.HasDots {x | ‖x‖ = 1 / 2 ∧ x 3 = 0} → Z.surface.carrier = ∅ → ∀ p (x : A.space U p),
      DirectSum.of (fun q => A.space O q) _ (A.evaluate E (fun _ => p) fun _ => x) =
        Coalgebra.counit (R := k) (lab p x) •
          DirectSum.of (fun q => A.space O q) _ (A.evaluate Z (fun e => e.elim) fun e => e.elim)

/-- The lasagna algebra `A` over the commutative ring `k` is **`gl₂` Khovanov–Rozansky homology
`KhR₂`**.

* It is the functorial homology of `gl₂` foams: on the link of a drawn link of writhe `w`, framed
  vertically, it has in bidegree `(h, q)` the foam homology of the diagram in bidegree `(h, q + w)`,
  by chosen isomorphisms, and under these a cobordism put in a shell acts by the map of every movie
  that presents it, with no sign left free.
* It is Khovanov homology renormalised: on the mirror image, vertically framed, of the link of every
  diagram `D` it has, in bidegree `(h, q)`, the Khovanov homology `H^{h, -q-w}(D)` over `k`, by
  chosen isomorphisms, and under these the diagram made in a shell from the mirror image of a
  cobordism acts, up to a sign, by the map of any movie that presents the cobordism.
* The homology of the round unknot with framing `0` is the Frobenius algebra `V = k[X]/(X²)`, with
  `X` of quantum degree `2` above that of `1`: its product and counit are those of a disc with two
  dots and of a sphere with one.  A dot on a surface is an input ball labelled by `X`.
* It is monoidal: the map of a split diagram is an isomorphism from the tensor product of the
  homologies of its two links to that of their split union, if the former are projective modules,
  so always over a field.

The first two are asked of links and cobordisms over plane diagrams; the axioms of a lasagna
algebra carry them to the others.  Their isomorphisms are not asked to be the same.  The
comultiplication of `V` is not mentioned, as the product and the counit determine it.  Such an
algebra exists over every field of characteristic zero.

See more: ren-willis-khovanov-homology-exotic p.15
See more: mww-invariants-4-manifolds p.24
See more: mww-invariants-4-manifolds p.26
See more: ren-willis-khovanov-homology-exotic p.11
Convention: given by its properties: foam homology, maps exact; formula, functoriality up to sign and Frobenius algebra (product and counit, which fix Δ) of p.15; monoidality, stated on p.11 (maps of split diagrams, not named Künneth's; if projective); exists in char 0; dots: balls labelled `X`. -/
def IsKhRTwo (A : Theory.{0} k 2) : Prop :=
  (∃ e : A.FoamReading, e.IsFunctorial) ∧
  (∀ so : StateOrders, ∃ e : A.KhovanovReading so, e.IsFunctorial) ∧
  (∀ U : SphereLink, IsVerticalMirror U Knot.unknot →
    ∃ v : KhovanovB.frobeniusAlgebra k ≃ₗ[k] ⨁ p : ℤ × ℤ, A.space U p, IsFrobeniusReading v) ∧
  ∀ (L : Bool → SphereLink) (T : SphereLink) (E : Diagram L T), E.IsSplit →
    (∀ b p, Module.Projective k (A.space (L b) p)) → Function.Bijective (A.totalEvaluate E)

end Theory

end Lasagna

end
