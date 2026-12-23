import Canon.Bordism.Higher.BoundaryTheory
import Canon.Bordism.Higher.Framed
import Canon.HigherCat.DwyerKan

/-!
# Boundary theories of a framed field theory

A framed field theory of dimension `n + 1` is a symmetric monoidal functor `F` on the framed
bordisms.  A boundary theory for `F` is an extension of `F` to the framed bordisms with boundary
theory, a symmetric monoidal functor on them whose composite with the inclusion of the framed
bordisms is `F` up to equivalence of symmetric monoidal functors.  The framed bordisms with
boundary theory are the framed bordisms whose boundary may have a coloured part, on which the
framing is constrained.  At a point of the coloured boundary the first `n` vectors of the frame
are tangent to the coloured boundary and the last vector points into the bordism, so that the
coloured boundary is framed in one rank less.

The framed bordisms with boundary theory are given inside the bordisms with coloured boundary
and the structure of a framing (`HigherBord.PBordStrBdryGamma` for a point and the trivial
bundle with fibre `ℝ^(n+1)`): the part in the closed half-space of `ℝ^∞` of a framed bordism
that crosses the bounding hyperplane transversally.  A tangent vector at a point of the coloured
boundary is tangent to the coloured boundary when its first coordinate in `ℝ^∞` vanishes, and it
points inward when that coordinate is positive; the constraint on the framing says that the
last coordinate of the image of a tangent vector under the framing has the sign of the first
coordinate of the vector in `ℝ^∞`.

## Main definitions

* `HigherBord.GraphInf.IsInwardFramed G`: the constraint on the framing along the hyperplane.
* `HigherBord.PBordFrBdryGamma n d`: the `Γ`-object of framed bordisms of dimension `n + 1` with
  boundary theory, with its map `forget` to the bordisms with coloured boundary.
* `HigherBord.PBordFrBdryGamma.inclusion n d`: the inclusion of the framed bordisms.
* `HigherBord.IsFramedBoundaryTheory Zb Z`: the symmetric monoidal functor `Zb` on the framed
  bordisms with boundary theory is a boundary theory for the framed field theory `Z`.
-/

namespace HigherBord

open CategoryTheory Opposite Bundle Simplicial

noncomputable section

section Tuples

variable {n d l l' m m' : ℕ} {k k' : Fin d → ℕ}

/-- The last coordinate of the frame component of a triple of the graph space of framed
bordisms of dimension `n + 1`: the triple consists of a point, a vector and the image of the
vector in `ℝ^(n+1)` under the framing. -/
def GraphInf.lastCoord
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d l) : ℝ :=
  (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) (Fin.last n)

/-- The subset `G` of the graph space, thought of as the graph of a framed bordism of dimension
`n + 1` with coloured boundary, is framed along the hyperplane of `ℝ^∞` as a bordism with
boundary theory: for every triple of `G` whose point lies on the hyperplane, the last
coordinate of the image of its vector under the framing has the sign of the first coordinate of
the vector in `ℝ^∞`.

The tangent vectors of the coloured boundary are those whose first coordinate in `ℝ^∞`
vanishes, and the framing sends them to the vectors of `ℝ^(n+1)` with vanishing last
coordinate: the first `n` vectors of the frame are tangent to the coloured boundary.  The
vectors that point into the bordism are those whose first coordinate in `ℝ^∞` is positive, and
the framing sends them to the vectors with positive last coordinate: the last vector of the
frame points inward. -/
def GraphInf.IsInwardFramed
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d l)) : Prop :=
  ∀ z ∈ G, z.1.1.1 0 = 0 → SignType.sign (GraphInf.lastCoord z) = SignType.sign (z.1.2.1 0)

/-- An `l`-simplex of the level `k` of the space of `m`-tuples of disjoint framed bordisms of
dimension `n + 1` with boundary theory: such a simplex of the bordisms with coloured boundary
and the structure of a framing, every graph of which is framed along the hyperplane as a
bordism with boundary theory (`GraphInf.IsInwardFramed`). -/
def StableFrBdryTuple (n d m : ℕ) (k : Fin d → ℕ) (l : ℕ) : Type :=
  {p : StableBdryTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l //
    ∀ β, GraphInf.IsInwardFramed (p.1.2 β)}

namespace StableFrBdryTuple

/-- The spatial structure map: that of the bordisms with coloured boundary; the preimages of
the graphs are framed along the hyperplane as before. -/
def spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : StableFrBdryTuple n d m k l) :
    StableFrBdryTuple n d m k l' :=
  ⟨p.1.spatial f, fun β z hz h0 => p.2 β (GraphInf.map f z) hz h0⟩

/-- The simplicial structure map: that of the bordisms with coloured boundary; the parts of the
graphs over smaller boxes are framed along the hyperplane as before. -/
def reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableFrBdryTuple n d m k l) : StableFrBdryTuple n d m k' l :=
  ⟨p.1.reindex g, fun β z hz h0 => p.2 β z hz.1 h0⟩

/-- The action of a map of pointed sets: that of the bordisms with coloured boundary; the
unions of the graphs are framed along the hyperplane as their members are. -/
def gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : StableFrBdryTuple n d m k l) :
    StableFrBdryTuple n d m' k l :=
  ⟨p.1.gamma f, fun j z hz h0 => by
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
    obtain ⟨-, hz'⟩ := Set.mem_iUnion.1 hβ
    exact p.2 β z hz' h0⟩

end StableFrBdryTuple

/-- A tuple of disjoint framed bordisms as a tuple of framed bordisms with boundary theory and
empty coloured boundary: its image among the bordisms with coloured boundary
(`StableStrTuple.toBdry`), which has no point on the hyperplane. -/
def StableStrTuple.toFrBdry
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l) :
    StableFrBdryTuple n d m k l :=
  ⟨p.toBdry, fun β _ hz h0 =>
    absurd h0 (Set.disjoint_left.1 (GraphInf.disjoint_shift_wall (p.1.2 β)) hz)⟩

end Tuples

/-- The `d`-uple simplicial space of `m`-tuples of pairwise disjoint framed bordisms of
dimension `n + 1` with boundary theory, with common intervals; its structure maps are those of
the bordisms with coloured boundary. -/
def PBordFrBdryTuples (n d m : ℕ) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => StableFrBdryTuple n d m (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (StableFrBdryTuple.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext p : 3
        exact Subtype.ext (StableBdryTuple.spatial_id p.1)
      map_comp := fun f g => by
        ext p : 3
        exact Subtype.ext
          (StableBdryTuple.spatial_comp g.unop.toOrderHom f.unop.toOrderHom p.1) }
  map g :=
    { app := fun L => TypeCat.ofHom (StableFrBdryTuple.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext p : 3
        exact Subtype.ext (StableBdryTuple.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) p.1).symm }
  map_id K := by
    ext L p : 4
    exact Subtype.ext (StableBdryTuple.reindex_id p.1)
  map_comp g h := by
    ext L p : 4
    exact Subtype.ext (StableBdryTuple.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) p.1).symm

/-- The `Γ`-object of framed bordisms of dimension `n + 1` with boundary theory, embedded in
`ℝ^∞ × ℝ^d`: the framed bordisms whose boundary may have a coloured part, along which the first
`n` vectors of the frame are tangent to the coloured boundary and the last vector of the frame
points inward.  It is the part of the `Γ`-object of bordisms with coloured boundary and the
structure of a framing, the trivial bundle with fibre `ℝ^(n+1)` over a point
(`PBordStrBdryGamma`), that consists of the tuples whose graphs are framed along the hyperplane
in this way (`GraphInf.IsInwardFramed`); the structure maps are the restrictions. -/
def PBordFrBdryGamma (n d : ℕ) :
    HigherCat.SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj m := PBordFrBdryTuples n d m
  map f :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (StableFrBdryTuple.gamma f.hom.toFun)
          naturality := fun L L' e => by
            ext p : 3
            exact Subtype.ext
              (StableBdryTuple.gamma_spatial f.hom.toFun e.unop.toOrderHom p.1) }
      naturality := fun K K' g => by
        ext L p : 4
        exact Subtype.ext
          (StableBdryTuple.gamma_reindex f.hom.toFun (fun i => (g.unop i).toOrderHom) p.1) }
  map_id m := by
    ext K L p : 6
    exact Subtype.ext (StableBdryTuple.gamma_id p.1)
  map_comp f g := by
    ext K L p : 6
    exact Subtype.ext
      (StableBdryTuple.gamma_comp f.hom.toFun g.hom.toFun g.hom.map_point p.1)

/-- The map from the framed bordisms with boundary theory to the bordisms with coloured
boundary and the structure of a framing, which forgets the constraint on the framing along the
coloured boundary. -/
def PBordFrBdryGamma.forget (n d : ℕ) :
    PBordFrBdryGamma n d ⟶
      PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom Subtype.val
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The inclusion of the framed bordisms of dimension `n + 1` among the framed bordisms with
boundary theory, as those with empty coloured boundary: the inclusion among the bordisms with
coloured boundary (`PBordStrBdryGamma.inclusion`), which moves every framed bordism off the
hyperplane into the half-space, so that the constraint on the framing is empty. -/
def PBordFrBdryGamma.inclusion (n d : ℕ) : PBordFrGamma (n + 1) d ⟶ PBordFrBdryGamma n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom StableStrTuple.toFrBdry
          naturality := fun L L' f => by
            ext p : 3
            exact Subtype.ext (StableStrTuple.toBdry_spatial f.unop.toOrderHom p) }
      naturality := fun K K' g => by
        ext L p : 4
        exact Subtype.ext (StableStrTuple.toBdry_reindex (fun i => (g.unop i).toOrderHom) p) }
  naturality m m' f := by
    ext K L p : 6
    exact Subtype.ext (StableStrTuple.toBdry_gamma f.hom.toFun p)

open HigherCat HigherCat.NUpleSimplicialSpace

/-- The symmetric monoidal functor `Zb` on the framed bordisms with boundary theory is a
**boundary theory** for the framed field theory `Z` of dimension `n + 1`, both with values in
`B`: `Zb` extends `Z` along the inclusion of the framed bordisms among the framed bordisms with
boundary theory.  That is, the composite of `Zb` with the inclusion
`PBordFrBdryGamma.inclusion`, which regards a framed bordism as one with empty coloured
boundary, is `Z` up to equivalence of symmetric monoidal functors.  In the model of the source this
is the condition `F̃ ∘ ι ≃ F`: the bordisms here are weakly equivalent to Lurie's framed manifolds
with boundary and cut points, described near their points, without a collar or a continuation beyond
the boundary (`HigherBord.CutData.hasBoundary_iff`), with his inclusion `ι` of the closed ones
(`HigherBord.exists_span_cutBord_inclusion`), and `Zb` is a boundary theory for `Z` if and only if
the corresponding functor `F̃` restricts to `F` along `ι`
(`HigherBord.isFramedBoundaryTheory_iff_cutBord`).

Convention: framed bordisms of dimension n + 1 in d directions (the source: n + 1 = d = 3), in the model of Calaque and Scheimbauer; on the coloured boundary the last frame vector points inward, the others are tangent; functors are homotopy coherent maps of Γ-objects, and F̃ ∘ ι = F is read up to equivalence. 

The composite is the restriction of the homotopy coherent map `Zb` of `Γ`-objects along the
inclusion (`symmMonoidalFun.precomp`), and it is equivalent to `Z` as an object
(`HigherCat.IsEquivalentObj`) of the n-uple simplicial space of symmetric monoidal functors
from the framed bordisms to `B`: the two are isomorphic in its homotopy category.

The framed bordisms with boundary theory are the framed bordisms whose boundary may have a
coloured part, on which the first `n` vectors of the frame are tangent to the coloured boundary
and the last vector of the frame points inward (`PBordFrBdryGamma`).

The last frame vector points inward, so that a boundary theory is a 1-morphism from the unit to
`Z(+)` (`HigherBord.isFramedBoundaryTheory_iff_isEquivalentObj`). In Lurie's description by
manifolds with singularities, here those whose link is a point, `Zb` extends `Z` as well: these
bordisms are equivalent to the bordisms with coloured boundary, compatibly with the inclusions of
the framed bordisms (`HigherBord.exists_isFramedBoundaryTheory_iff`).

See more: freed-teleman-gapped-boundary-3d p.7 -/
def IsFramedBoundaryTheory {n d : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (Zb : (symmMonoidalFun (PBordFrBdryGamma n d) B).Obj)
    (Z : (symmMonoidalFun (PBordFrGamma (n + 1) d) B).Obj) : Prop :=
  IsEquivalentObj (symmMonoidalFun (PBordFrGamma (n + 1) d) B)
    (objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusion n d) B) Zb) Z

end

end HigherBord
