import Canon.Bordism.Higher.Comparison

/-!
# Closed manifolds and bordisms among the looped bordisms

The bordisms cut along `1 + l` directions, looped `l` times at the empty bordism, are again cut
along one direction. An object of theirs is a cell of the space of bordisms with a fibre over the
midpoint of its interval in the last direction, and an arrow is a cell with a slab between its two
midpoints. This file reads fibres and slabs off them for every `l`, and says when a functor out of
`nCob` undoes this. For `l = 0` nothing is looped, and the slabs are those of the bordisms cut along
one direction.

## Main definitions

* `HigherBord.LoopedBord k l`: the looped bordisms, with `HigherBord.LoopedBord.objCell` and
  `HigherBord.LoopedBord.arrowCell` the cells under their objects and arrows.
* `HigherBord.LoopedBord.HasSlabClass a i i' f`: the class `f` is that of the slab of the arrow `a`
  between the midpoints of its intervals, or an identity if its two intervals are one.
* `HigherBord.SendsToEmbeddedCopies k l E H`: the functor `E` sends closed manifolds and bordisms
  to their embedded copies, as seen by `H`.

## Main results

* `HigherBord.LoopedBord.hasSlabClass_iff_isSlabClass`: the case `l = 0`.
-/

open CategoryTheory Opposite Simplicial HigherCat
open scoped Manifold ContDiff

namespace HigherBord

variable {k l : ℕ}

/-- The bordisms cut along `1 + l` directions, looped `l` times at the empty bordism: the value
at `⟨1⟩` of the `l`-fold looping of their `Γ`-object. -/
noncomputable abbrev LoopedBord (k l : ℕ) : NUpleSimplicialSpace.{0} (0 + 1) :=
  (loopGamma l (PBordGamma (1 + k) (1 + l)) (PBordGamma.empty (1 + k) (1 + l) 0)).obj (1 : ℕ)

namespace LoopedBord

/-- The cell of the space of bordisms under an object of the looped bordisms. -/
noncomputable abbrev objCell (x : (LoopedBord k l).Obj) :=
  (NUpleSimplicialSpace.iteratedLooping.toCell l ((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ))
    (gammaBase (PBordGamma (1 + k) (1 + l)) (PBordGamma.empty (1 + k) (1 + l) 0) (1 : ℕ))
    (zeroIndex 1)).app (op ⦋0⦌) x

/-- The cell of the space of bordisms under an arrow of the looped bordisms. -/
noncomputable abbrev arrowCell (a : ((LoopedBord k l).zeroSlice _⦋1⦌) _⦋0⦌) :=
  (NUpleSimplicialSpace.iteratedLooping.toCell l ((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ))
    (gammaBase (PBordGamma (1 + k) (1 + l)) (PBordGamma.empty (1 + k) (1 + l) 0) (1 : ℕ))
    ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) a

/-- The slab of an arrow `a` of the looped bordisms, as a relation between `a`, manifolds `M`, `N`
embedded by `i`, `i'` as the fibres over the midpoints of its two intervals in the last direction,
and a class `f` from `M` to `N`. If these midpoints differ, `f` is the class of the part of the cell
under `a` between them, a bordism whose ends `i` and `i'` embed. If they coincide, `M` and `N` are
the one fibre under two names, and `f` is the class of the cylinder of a diffeomorphism `φ : M ≃ N`
with `i' ∘ φ = i`. -/
def HasSlabClass (a : ((LoopedBord k l).zeroSlice _⦋1⦌) _⦋0⦌)
    {M N : Unoriented.BordismB.ClosedManifold k} (i : M.carrier → TotalInf (1 + l) 0)
    (i' : N.carrier → TotalInf (1 + l) 0) (f : M ⟶ N) : Prop :=
  (PBordGamma.midpoint (arrowCell a) (Fin.addNat 0 l) 0 ≠
      PBordGamma.midpoint (arrowCell a) (Fin.addNat 0 l) (Fin.last _) →
    ∃ (W : Unoriented.BordismB M N) (J : W.carrier → TotalInf (1 + l) 0),
      PBordGamma.IsEmbeddedBordism (arrowCell a) (Fin.addNat 0 l)
          (PBordGamma.midpoint (arrowCell a) (Fin.addNat 0 l) 0)
          (PBordGamma.midpoint (arrowCell a) (Fin.addNat 0 l) (Fin.last _)) W J ∧
        J ∘ W.inEnd = i ∧ J ∘ W.outEnd = i' ∧ f = Unoriented.BordismB.Hom.mk W) ∧
  (PBordGamma.midpoint (arrowCell a) (Fin.addNat 0 l) 0 =
      PBordGamma.midpoint (arrowCell a) (Fin.addNat 0 l) (Fin.last _) →
    PBordGamma.IsEmbeddedClosedManifold (arrowCell a) M i ∧
      ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ N.carrier,
        i' ∘ φ = i ∧ f = Unoriented.BordismB.Hom.mk (Unoriented.BordismB.ofDiffeo φ))

/-- Where nothing is looped, an arrow is a bordism cut along one direction, and its slab is the one
that the functor to `nCob` reads off. -/
theorem hasSlabClass_iff_isSlabClass {a : ((LoopedBord k 0).zeroSlice _⦋1⦌) _⦋0⦌}
    {M N : Unoriented.BordismB.ClosedManifold k} {i : M.carrier → TotalInf (1 + 0) 0}
    {i' : N.carrier → TotalInf (1 + 0) 0} {f : M ⟶ N} :
    HasSlabClass a i i' f ↔ OneBord.IsSlabClass a i i' f :=
  Iff.rfl

end LoopedBord

variable (k l) in
variable {C : Type*} [Category C] (E : Unoriented.BordismB.ClosedManifold k ⥤ C)
  (H : hoCat (LoopedBord k l) ⥤ C) in
/-- The functor `E` on the bordism category sends closed manifolds and classes of bordisms to
their embedded copies, as seen by the functor `H` on the homotopy category of the bordisms cut
along `1 + l` directions and looped `l` times: for every embedding of a closed manifold `M` as the
fibre of the cell under an object `x` there is an isomorphism from the image of `M` under `E` to
the image of `x` under `H`, and these isomorphisms carry the image under `E` of the class of the
slab of an arrow to the image of that arrow under `H`. Every manifold and every bordism is so
embedded, so this fixes `E` up to isomorphism; it says that reading off fibres and slabs is
undone by `E`. -/
def SendsToEmbeddedCopies : Prop :=
  ∃ η : ∀ (M : Unoriented.BordismB.ClosedManifold k) (x : (LoopedBord k l).Obj)
      (j : M.carrier → TotalInf (1 + l) 0),
      PBordGamma.IsEmbeddedClosedManifold (LoopedBord.objCell x) M j →
        (E.obj M ≅ H.obj (hoCat.mk x)),
    ∀ (M N : Unoriented.BordismB.ClosedManifold k) (f : M ⟶ N)
      (x x' : (LoopedBord k l).Obj) (a : ((LoopedBord k l).zeroSlice _⦋1⦌) _⦋0⦌)
      (hs : edgeSource _ a = NUpleSimplicialSpace.objZero _ x)
      (ht : edgeTarget _ a = NUpleSimplicialSpace.objZero _ x')
      (j : M.carrier → TotalInf (1 + l) 0) (j' : N.carrier → TotalInf (1 + l) 0) hM hN,
      LoopedBord.HasSlabClass a j j' f →
        E.map f ≫ (η N x' j' hN).hom = (η M x j hM).hom ≫ H.map (hoCat.homOfEdge a hs ht)

end HigherBord
