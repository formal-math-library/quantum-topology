/-
Khovanov–Rozansky homology of an arbitrary link, and the maps of cobordisms.
-/
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Knot.IsotopyTrack

/-!
# Khovanov–Rozansky homology of links

The homology of a link of `ℝ³` is bigraded: in each bidegree it is made of the families of classes
of that bidegree, one for every drawn link with an isotopy from the given one, that the maps of
movies carry to one another.  A framing of the link, the blackboard framing of a picture, moves the
quantum degree by `N - 1` times its writhe.

## Main definitions

* `FoamCat.LinkPicture L`: a drawn link with the track of an isotopy from `L` to it.
* `FoamCat.LinkKhR N k L`: the bigraded homology of `L`, compatible families over its pictures;
  `FoamCat.LinkKhR N k L F` is that of `L` with the blackboard framing of the picture `F`.
* `FoamCat.LinkKhR.eval`, `FoamCat.LinkKhR.part`: the value of a class at a picture and the
  classes of one bidegree.
* `FoamCat.IsKhRMap N k S g`: `g` agrees with the maps of all movies presenting `S`.
-/

open GlFoam Knot
open scoped Manifold ContDiff DirectSum

namespace FoamCat

variable {n n' : ℕ}

/-- A picture of the link `L`: a link of `ℝ³` drawn with ordered crossings and an isomorphism to it
from `L` in the category of links and cobordisms, the track of an isotopy.

See more: clark-morrison-walker-functoriality p.10
See more: clark-morrison-walker-functoriality p.9
Convention: an object in general position (a drawn link, crossings ordered) with an isomorphism from `L`, as the equivalence with all links needs; not the category, whose morphisms are the cobordisms of `IsMovieMap`. Links are tangles without ends; the framing is the blackboard one of the diagram. -/
structure LinkPicture
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) where
  /-- The drawn link. -/
  target : DrawnLink
  /-- The track. -/
  track : LinkCobordism L target.link
  /-- It is the track of an isotopy. -/
  isTrack : ∃ (L₀ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (φ : Link.Isotopy L₀ L₁),
    track.IsTrackOf φ

variable (N : ℕ) (k : Type) [CommRing k]

/-- The bidegree in `GlFoam.DrawnDiagram.specialHomology` of the classes of bidegree `p` of a link:
for a link with the blackboard framing of the picture `F` that of the summand of `KhR` of bidegree
`p` at `F`, and `p` for a link without framing. -/
noncomputable abbrev LinkKhR.degree
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (F : Option (LinkPicture L)) (p : ℤ × ℤ) : ℤ × ℤ :=
  match F with
  | none => p
  | some F => (p.1, p.2 + KhR.shift N F.target.diagram)

/-- The families of classes of bidegree `p`, one at each picture of the link, that every movie
presenting the cobordism between two pictures carries into one another. -/
noncomputable def LinkKhR.family
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (p : ℤ × ℤ)
    (F : Option (LinkPicture L) := none) :
    Submodule k (∀ P : LinkPicture L,
      (P.target.diagram.specialHomology N ℤ k (degree N F p).1 (degree N F p).2 : Type)) where
  carrier := {x | ∀ (P Q : LinkPicture L) (S : LinkCobordism P.target.link Q.target.link)
    (f : KhR N k P.target.diagram →ₗ[k] KhR N k Q.target.diagram),
    IsMovieMap N k P.target Q.target S f → (P.track.stack S).IsotopicB Q.track →
    f (KhR.of N k _ _ _ (x P)) = KhR.of N k _ _ _ (x Q)}
  add_mem' hx hy P Q S f h h' := by
    rw [Pi.add_apply, map_add, map_add, hx P Q S f h h', hy P Q S f h h', Pi.add_apply, map_add]
  zero_mem' P Q S f _ _ := by simp
  smul_mem' c x hx P Q S f h h' := by
    rw [Pi.smul_apply, map_smul, map_smul, hx P Q S f h h', Pi.smul_apply, map_smul]

/-- The Khovanov–Rozansky homology of a link of `ℝ³` with the blackboard framing of the picture `F`,
or without framing, a bigraded module: in each bidegree the families of classes of that bidegree,
one at each picture of the link, that the maps of movies presenting the cobordisms between pictures
carry into one another.

See more: mww-invariants-4-manifolds p.12
See more: mww-invariants-4-manifolds p.11
Convention: a framing of L is given by a picture F that has it as blackboard framing; by default L has no framing and the degrees are Khovanov–Rozansky's, those of `KhR.part`. The group is the limit over all pictures; that evaluation at each is bijective is functoriality, stated where used and not built in. -/
def LinkKhR (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Option (LinkPicture L) := none) : Type :=
  ⨁ p : ℤ × ℤ, ↥(LinkKhR.family N k L p F)

section instances

set_option maxSynthPendingDepth 3

/-- The homology of a link is a group. -/
noncomputable instance LinkKhR.instAddCommGroup
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Option (LinkPicture L)) : AddCommGroup (LinkKhR N k L F) :=
  inferInstanceAs (AddCommGroup (⨁ p : ℤ × ℤ, ↥(LinkKhR.family N k L p F)))

/-- The homology of a link is a module. -/
noncomputable instance LinkKhR.instModule
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Option (LinkPicture L)) : Module k (LinkKhR N k L F) :=
  inferInstanceAs (Module k (⨁ p : ℤ × ℤ, ↥(LinkKhR.family N k L p F)))

end instances

namespace LinkKhR

variable {N k}

/-- The value of a class at a picture, in the homology of that diagram of the link.  A class of
bidegree `(i, j)` has its value in `KhR.part` of bidegree `(i, j)`, whichever the picture; counted as
the source counts it at a picture of writhe `w`, in the summands of `KhR`, the value has bidegree
`(i, j - (N - 1) w)`.  That evaluation is bijective is functoriality, which is not built in.

See more: mww-invariants-4-manifolds p.12
See more: mww-invariants-4-manifolds p.11
Convention: the link has no framing (source: framed), so bidegrees are those of `LinkKhR.part`. -/
noncomputable def eval {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (P : LinkPicture L) : LinkKhR N k L →ₗ[k] KhR N k P.target.diagram :=
  DirectSum.toModule k (ℤ × ℤ) _ fun p =>
    (KhR.of N k _ p.1 p.2).comp ((LinearMap.proj P).comp (family N k L p).subtype)

/-- The classes of bidegree `(i, j)`, homological and quantum, of a link with the blackboard framing
of the picture `F` or without framing.

See more: mww-invariants-4-manifolds p.12
See more: mww-invariants-4-manifolds p.11
Convention: for a framing given by a picture F, so that the value at F has the source's bidegree. By default the link has no framing and q is Khovanov–Rozansky's, as for `KhR.part`; the source's framed degree at a picture of writhe w is then j - (N-1)w. So a value has one bidegree at every picture. -/
noncomputable def part (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : ℤ × ℤ) (F : Option (LinkPicture L) := none) : Submodule k (LinkKhR N k L F) :=
  LinearMap.range (DirectSum.lof k (ℤ × ℤ) (fun p => ↥(family N k L p F)) p)

end LinkKhR

/-- The linear map `g` is the map of the link cobordism `S`: for every picture of each end and
every movie between the two pictures that presents `S` seen through them, the map of the movie
agrees with `g`.

See more: mww-invariants-4-manifolds p.12
See more: mww-invariants-4-manifolds p.11
Convention: the links have no framing (source: framed); all presenting movies are quantified over, with no scalar or sign left free; existence and uniqueness of the map is functoriality, not part of the definition. -/
def IsKhRMap {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
    (S : LinkCobordism L L') (g : LinkKhR N k L →ₗ[k] LinkKhR N k L') : Prop :=
  ∀ (x : LinkKhR N k L) (P : LinkPicture L) (Q : LinkPicture L')
    (S₁ : LinkCobordism P.target.link Q.target.link)
    (f : KhR N k P.target.diagram →ₗ[k] KhR N k Q.target.diagram),
    IsMovieMap N k P.target Q.target S₁ f →
    (P.track.stack S₁).IsotopicB (S.stack Q.track) →
    f (LinkKhR.eval P x) = LinkKhR.eval Q (g x)

end FoamCat
