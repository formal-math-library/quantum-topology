/-
Lasagna algebras: homology of links in 3-spheres with maps of lasagna diagrams; lasagna fillings.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Lasagna.Filling
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Sum.Order
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Lasagna algebras and lasagna fillings

A lasagna algebra, with the gradings of `gl_N` Khovanov–Rozansky homology, gives a bigraded module
to every oriented framed link in `S³`, naturally in orientation-preserving diffeomorphisms, and a
multilinear map of bidegree `(0, (1 - N) χ(Σ))` to every lasagna diagram with surface `Σ`.  The
maps depend on the surface only up to isotopy rel boundary and are natural in diffeomorphisms of
the diagrams, a radial surface gives the identity, and inserting one diagram into another gives
the composition of the maps.  Labels are multiplied as elements of bigraded modules: the balls of
a diagram come in an order, and an exchange of two of them costs the sign `(-1)^(h h')` of the
homological degrees `h`, `h'` of their labels.

A lasagna filling of a 4-manifold with a link in its boundary consists of disjoint balls, of a
framed oriented surface outside them and of a homogeneous label of each ball in a lasagna algebra.
If no algebra is chosen it has no labels and is a skein.

## Main definitions

* `Lasagna.koszulSign e d`: the sign of renumbering labels of bidegrees `d` along `e`.
* `Lasagna.optionOrder ι`, `Lasagna.sumOrder ι ι'`: the orders of balls in which a diagram is
  inserted into the first ball.
* `Lasagna.Surface.degree N S d`: the bidegree `∑ dᵢ + (0, (1 - N) χ(S))`.
* `Lasagna.Diagram.IsRadial D`: `D` is a product in a radial shell.
* `Lasagna.Diagram.IsIsotopicRel D D'`: the surfaces are isotopic rel boundary.
* `Lasagna.Theory R N`: lasagna algebras over `R` with these gradings.
* `Lasagna.Theory.homogeneous A K`: the homogeneous elements of the module of the link `K`.
* `Lasagna.Filling o bd L R N A`: lasagna fillings with boundary link `bd`, input links `L i` and
  labels in the lasagna algebra `A` over `R`; `Lasagna.Filling o bd L`: those without labels, the
  skeins.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric

noncomputable section

namespace Lasagna

universe u v w

variable {ι ι' : Type}

/-- The Koszul sign of renumbering labels of bidegrees `d` along `e`: the product, over the pairs
of labels whose order `e` reverses, of `(-1)^(h h')`, where `h` and `h'` are their homological
degrees.  It is the sign by which the symmetry of the tensor product of bigraded modules permutes
homogeneous vectors. -/
def koszulSign [Fintype ι] [LinearOrder ι] [LinearOrder ι'] (e : ι ≃ ι') (d : ι → ℤ × ℤ) : ℤˣ :=
  ∏ i, ∏ j, if i < j ∧ e j < e i then (-1) ^ ((d i).1 * (d j).1) else 1

/-- The order of `Option ι` in which `none` comes first. -/
abbrev optionOrder (ι : Type) [LinearOrder ι] : LinearOrder (Option ι) :=
  WithBot.linearOrder

/-- The order of `ι ⊕ ι'` in which the elements of `ι` come first. -/
abbrev sumOrder (ι ι' : Type) [LinearOrder ι] [LinearOrder ι'] : LinearOrder (ι ⊕ ι') :=
  Sum.Lex.linearOrder

/-- The bidegree of a surface between balls whose `i`-th label has bidegree `d i`: the sum of
the `d i`, moved in quantum degree by `(1 - N) χ` of the surface. -/
def Surface.degree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] [Fintype ι] (N : ℕ) (S : Surface I W)
    (d : ι → ℤ × ℤ) : ℤ × ℤ :=
  ∑ i, d i + (0, (1 - (N : ℤ)) * AlgebraicTopology.eulerCharacteristic S.carrier)

/-- The diagram is radial over the link `K`: one ball, of radius `r < 1` about the origin, and the
surface made of the segments `t • p`, `r ≤ t ≤ 1`, over the points `p` of `K`, framed by the
field of `K` scaled along them. A diagram in any 4-ball is such a diagram in coordinates exactly
when its surface is a link times an interval, as in the source:
`Lasagna.BallDiagram.isRadial_iff_exists_isReading`. Every framed link has one over the ball of any
radius `r < 1`: `Lasagna.Diagram.exists_isRadial`.

See more: mww-invariants-4-manifolds p.28
Convention: the cylinder `K × [r, 1]` in the collar of the ball of radius `r`, parametrised by scaling; the framing, which the page leaves implicit, is scaled with it. -/
def Diagram.IsRadial {K : SphereLink} (D : Diagram (fun _ : Unit => K) K) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun p = r • p) ∧
    D.surface.carrier =
      {x | ∃ p ∈ K.carrier, ∃ t ∈ Set.Icc r 1, x = t • (p : EuclideanSpace ℝ (Fin 4))} ∧
    D.surface.normal = {x | ∃ v ∈ K.framing, ∃ t ∈ Set.Icc r 1, x =
      tangentMap (𝓡 4) (𝓡 4) (fun q : EuclideanSpace ℝ (Fin 4) => t • q)
        (tangentMap (𝓡 3) (𝓡 4) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : _)) v)}

/-- The diagrams `D` and `D'`, with the same balls, are isotopic rel boundary: a smooth isotopy of
`ℝ⁴` that starts at the identity and fixes the boundary spheres pointwise ends carrying the
surface of `D` to that of `D'` with its orientation, and the framing that it carries along is
homotopic to that of `D'` through fields nowhere tangent to the surface, fixed on its boundary. -/
def Diagram.IsIsotopicRel [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    (D D' : Diagram L T) : Prop :=
  (∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (D.ball i).toFun p = (D'.ball i).toFun p) ∧
  ∃ (F : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4))
    (H : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
    ContDiff ℝ ∞ (fun x : ℝ × EuclideanSpace ℝ (Fin 4) => F x.1 x.2) ∧
    (∀ x, F 0 x = x) ∧
    (∀ t, ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      F t p = p ∧ ∀ i, F t ((D.ball i).sphereMap p) = (D.ball i).sphereMap p) ∧
    F 1 '' D.surface.carrier = D'.surface.carrier ∧
    Prod.map (tangentMap (𝓡 4) (𝓡 4) (F 1)) (tangentMap (𝓡 4) (𝓡 4) (F 1)) ''
      D.surface.frames = D'.surface.frames ∧
    ContinuousOn (fun x : ℝ × EuclideanSpace ℝ (Fin 4) => H x.1 x.2)
      (Set.Icc 0 1 ×ˢ D'.surface.carrier) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ D'.surface.frames,
      H t p.1.proj ∉ Submodule.span ℝ ({p.1.snd, p.2.snd} : Set (EuclideanSpace ℝ (Fin 4)))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ D'.surface.boundary, H t x = H 0 x) ∧
    tangentMap (𝓡 4) (𝓡 4) (F 1) '' D.surface.normal =
      (fun x => (⟨x, H 0 x⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) ''
        D'.surface.carrier ∧
    D'.surface.normal =
      (fun x => (⟨x, H 1 x⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) ''
        D'.surface.carrier

/-- A lasagna algebra over the commutative ring `R` with the gradings of `gl_N`
Khovanov–Rozansky homology. Its skein module of the 4-ball is the homology that it started from
(`Lasagna.skeinModule_unitBall_eq_linkHomology_of_algebra`). It extends to the links in all oriented
3-spheres and the diagrams in all 4-balls (`Lasagna.Theory.extension`), uniquely up to a unique
isomorphism (`Lasagna.SphereAlgebra.Extension.existsUnique_isIsomorphism`). Conversely, every
lasagna algebra of the links in all 3-spheres extends its restriction to the standard one
(`Lasagna.SphereAlgebra.restrictExtension`).

Convention: links live in the standard sphere with its diffeomorphisms, any oriented 3-sphere being diffeomorphic to it; the bidegree rule is that of `gl_N` homology; the tensor product of labels is of bigraded modules, so balls are ordered and an exchange costs `(-1)^(h h')` (p. 24); `N = 0` by the same rule. 

* `space K p` is the part of bidegree `p` (homological, quantum) of the module of the oriented
  framed link `K` of the standard 3-sphere.
* An orientation-preserving diffeomorphism of the sphere that carries `K` to `K'` gives an
  isomorphism preserving bidegrees, functorially.
* A lasagna diagram with surface `Σ` and an order of its balls gives a multilinear map, from
  labels of bidegrees `d i` to bidegree `∑ d i + (0, (1 - N) χ(Σ))`.
* Surfaces that are isotopic rel boundary, framings included, give equal maps.
* These maps commute with orientation-preserving diffeomorphisms of the unit ball that carry one
  diagram to another, up to the Koszul sign of the renumbering of the balls; in particular
  reordering the balls of one diagram costs that sign.
* A radial diagram gives the identity, so a mapping cylinder gives the isomorphism of its
diffeomorphism (`Lasagna.Theory.evaluate_eq_transport`).
* Inserting a diagram into the first ball of another gives the composite map, the balls of the
  inserted diagram coming first.

See more: mww-invariants-4-manifolds p.25
See more: mww-invariants-4-manifolds p.22 -/
structure Theory (R : Type w) [CommRing R] (N : ℕ) where
  /-- The part of a bidegree of the module of a link. -/
  space : SphereLink → ℤ × ℤ → ModuleCat.{v} R
  /-- The isomorphism of a diffeomorphism of the sphere. -/
  transport : ∀ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g →
    ∀ K K' : SphereLink, K.IsMappedTo g K' → ∀ p, space K p ≃ₗ[R] space K' p
  /-- The identity gives the identity. -/
  transport_refl' : ∀ h K hK p (x : space K p),
    transport (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) h K K hK p x = x
  /-- A composite gives the composite. -/
  transport_trans' : ∀ g g' hg hg' hgg' K K' K'' hK hK' hK'' p (x : space K p),
    transport (g.trans g') hgg' K K'' hK'' p x =
      transport g' hg' K' K'' hK' p (transport g hg K K' hK p x)
  /-- The map of a diagram. -/
  evaluate : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Diagram L T) (d : ι → ℤ × ℤ),
    MultilinearMap R (fun i => space (L i) (d i)) (space T (D.surface.degree N d))
  /-- Surfaces isotopic rel boundary give equal maps. -/
  evaluate_isotopic' : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink}
    {T : SphereLink} (D D' : Diagram L T), D.IsIsotopicRel D' → ∀ (d : ι → ℤ × ℤ) (v : ∀ i, space (L i) (d i)),
    DirectSum.of (fun p => space T p) (D'.surface.degree N d) (evaluate D' d v) =
      DirectSum.of (fun p => space T p) (D.surface.degree N d) (evaluate D d v)
  /-- The maps commute with diffeomorphisms of diagrams, up to the sign of renumbering. -/
  evaluate_natural' : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] [LinearOrder ι] [LinearOrder ι']
    {L : ι → SphereLink} {L' : ι' → SphereLink} {T T' : SphereLink} (D : Diagram L T)
    (D' : Diagram L' T')
    (f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)) (e : ι ≃ ι')
    (g : ι → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (g₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hG : IsCarriedTo f e g D.ball L D.surface D'.ball L' D'.surface)
    (_ : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (_ : f '' closedBall 0 1 = closedBall 0 1)
    (_ : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, f p = g₀ p)
    (hg₀ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g₀)
    (hT : T.IsMappedTo g₀ T') (d : ι → ℤ × ℤ) (d' : ι' → ℤ × ℤ)
    (v : ∀ i, space (L i) (d i)) (v' : ∀ i, space (L' i) (d' i))
    (_ : ∀ i, DirectSum.of (fun p => space (L' (e i)) p) (d' (e i)) (v' (e i)) =
      DirectSum.of (fun p => space (L' (e i)) p) (d i)
        (transport (g i) (hG.2.2.2.2.2.1 i) (L i) (L' (e i)) (hG.2.2.2.2.2.2 i) (d i) (v i))),
    DirectSum.of (fun p => space T' p) (D'.surface.degree N d') (evaluate D' d' v') =
      (koszulSign e d : ℤ) • DirectSum.of (fun p => space T' p) (D.surface.degree N d)
        (transport g₀ hg₀ T T' hT _ (evaluate D d v))
  /-- A radial diagram gives the identity. -/
  evaluate_radial' : ∀ {K : SphereLink} (D : Diagram (fun _ : Unit => K) K), D.IsRadial →
    ∀ (p : ℤ × ℤ) (x : space K p),
      DirectSum.of (fun q => space K q) (D.surface.degree N fun _ => p)
          (evaluate D (fun _ => p) fun _ => x) =
        DirectSum.of (fun q => space K q) p x
  /-- Inserting a diagram into the first ball gives the composite. -/
  evaluate_comp' : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [LinearOrder ι₁] [LinearOrder ι₂]
    {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink} {K T : SphereLink} (D₁ : Diagram L₁ K)
    (D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T) (D : Diagram (Sum.elim L₁ L₂) T)
    (_ : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)
    (d₁ : ι₁ → ℤ × ℤ) (d₂ : ι₂ → ℤ × ℤ)
    (v₁ : ∀ i, space (L₁ i) (d₁ i)) (v₂ : ∀ i, space (L₂ i) (d₂ i)),
    letI := sumOrder ι₁ ι₂
    letI := optionOrder ι₂
    DirectSum.of (fun q => space T q) (D.surface.degree N (Sum.elim d₁ d₂))
        (evaluate D (Sum.elim d₁ d₂) fun i => match i with
          | .inl j => v₁ j
          | .inr j => v₂ j) =
      DirectSum.of (fun q => space T q)
        (D₂.surface.degree N fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂)
        (evaluate D₂ (fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂) fun i => match i with
          | none => evaluate D₁ d₁ v₁
          | some j => v₂ j)

/-- The homogeneous elements of the module of the link `K`: at most one component is not zero. -/
def Theory.homogeneous {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) (K : SphereLink) :
    Set (∀ p : ℤ × ℤ, A.space K p) :=
  {x | ∃ p, ∀ q ≠ p, x q = 0}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W]

/-- A **lasagna filling** of `(W, bd)` with input links `L i` and labels in the lasagna algebra `A`:

Convention: sources differ: labels in `KhR` (mww) or any `Z` (Ren–Willis p.12); `A` is any lasagna algebra, like `KhR`; default none: a skein (p.11). Balls have positive parametrisations (not theirs; the module forgets them): links in `S³`; `bd` is `∂Σ` outward normal first, inputs minus; `W` has any dimension.

* finitely many disjoint balls in the interior of `W`;
* a framed oriented surface properly embedded outside the balls, which meets `∂W` transversely in
  the framed link `bd` of `∂W` and the sphere of the `i`-th ball transversely in `L i`, and has no
  other boundary;
* for each ball a label, a homogeneous element of the bigraded module of `L i`.

The sources label with Khovanov–Rozansky homology, one of the algebras `A`, or with any theory like
it.  Here one may also choose no algebra, which is the default: the filling then has no labels and is
a *skein*, that is, balls and a surface.

The balls of the sources have no parametrisations; here each has one that keeps the orientation, by
which its input link is a link in `S³`, and the skein lasagna module forgets it:
`Lasagna.Filling.exists_labelEquiv`.  The number of balls and the input links are arguments, not
data.  `W` may have any dimension; it is four as soon as there is a ball.

See more: mww-invariants-4-manifolds p.28
See more: sullivan-zhang-kirby-belts-categorified p.22
See more: ren-willis-khovanov-homology-exotic p.11 -/
structure Filling (o : Manifold.Orientation I W) (bd : OrientedFramedLink I W) [Finite ι]
    (L : ι → SphereLink) (R : Type := ℤ) [CommRing R] (N : ℕ := 0)
    (A : Option (Theory.{0} R N) := none) where
  /-- The balls. -/
  ball : ι → Ball o
  /-- The surface. -/
  surface : Surface I W
  /-- Different balls are disjoint. -/
  disjoint' : Pairwise fun i j => Disjoint (ball i).image (ball j).image
  /-- The surface meets each ball in the image of its link only. -/
  inter_image' : ∀ i, surface.carrier ∩ (ball i).image = (ball i).sphereMap '' (L i).carrier
  /-- The surface crosses each sphere along its link. -/
  crosses' : ∀ i, surface.Crosses (ball i) (L i)
  /-- The surface meets the boundary of `W` in `bd`. -/
  inter_boundary' : surface.carrier ∩ I.boundary W = bd.carrier
  /-- At `bd`, (some vector pointing out of `W`, the direction of `bd`) is positive. -/
  crosses_boundary' : ∀ v ∈ bd.tangents, ∃ a : E,
    -a ∈ interior (posTangentConeAt (Set.range I) (extChartAt I v.proj v.proj)) ∧
    ((⟨v.proj, a⟩ : TangentBundle I W), v) ∈ surface.frames
  /-- The framing of the surface restricts to that of `bd`, which is tangent to `∂W`. -/
  framing_boundary' :
    bd.framing ⊆ {v ∈ surface.normal | v.2 ∈ Manifold.boundaryTangentSpace I v.1}
  /-- The surface has no boundary apart from the links. -/
  boundary_eq' : surface.boundary = bd.carrier ∪ ⋃ i, (ball i).sphereMap '' (L i).carrier
  /-- The labels of the balls, if an algebra is chosen. -/
  label : A.elim Unit fun A => ∀ i, A.homogeneous (L i) := by exact ()

namespace Filling

variable {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W} [Finite ι] [Finite ι']
  {L : ι → SphereLink}

/-- The filling with its balls renamed along a bijection. -/
def reindex (F : Filling o bd L) (e : ι' ≃ ι) : Filling o bd fun i => L (e i) where
  ball i := F.ball (e i)
  surface := F.surface
  disjoint' _ _ h := F.disjoint' (e.injective.ne h)
  inter_image' i := F.inter_image' (e i)
  crosses' i := F.crosses' (e i)
  inter_boundary' := F.inter_boundary'
  crosses_boundary' := F.crosses_boundary'
  framing_boundary' := F.framing_boundary'
  boundary_eq' := F.boundary_eq'.trans (congrArg (bd.carrier ∪ ·)
    (e.surjective.iUnion_comp fun i => (F.ball i).sphereMap '' (L i).carrier).symm)

end Filling

end Lasagna

end
