import Canon.Bordism.Higher.BordGamma
import Canon.Bordism.Higher.EmptyBordism
import Canon.Bordism.Unoriented.Category
import Canon.Bordism.Unoriented.Ends
import Canon.Bordism.Unoriented.Monoidal
import Canon.FurtherTheory.HomotopyFunctor
import Canon.FurtherTheory.LoopingMorphism
import Canon.HigherCat.HoCat
import Canon.HigherCat.HoMonoidal
import Canon.HigherCat.LoopGamma
import Canon.HigherCat.SymmMonoidalFunctor

/-!
# Closed manifolds and bordisms as morphisms of the bordism categories

A closed `k`-manifold is an object of the `(∞, 1)`-category of `(1 + k)`-dimensional bordisms,
and a bordism between two closed `k`-manifolds is a morphism between them. More generally, in
the `(∞, 1 + l)`-category of `(1 + k)`-dimensional bordisms a closed `k`-manifold is an
`l`-morphism from the empty manifold to itself, and a bordism is a `(1 + l)`-morphism. In the
model of Calaque and Scheimbauer such morphisms are submanifolds of `ℝ^∞ × ℝ^(1+l)` cut by
intervals in the last direction. The closed manifold that such a submanifold is, is its fibre over
the midpoint of a cutting interval, and the bordism that it is, is its part over the slab between
a point of the first cutting interval and a point of the last one. This file says when an abstract
closed manifold or bordism is embedded in this way, and when a functor on the homotopy category of
the bordisms cut along one direction reads closed manifolds and bordisms off in this way. It also
says, for `n = 1 + k`, when a functor from `nCob` to the homotopy category of the
`(∞, 1)`-category of `n`-dimensional bordisms is the symmetric monoidal equivalence that is inverse
to reading off fibres and slabs, and when a second functor continues it, by the morphism from
bordisms to looped bordisms, to the comparison map into the homotopy category of the `k`-fold
looping of the `(∞, n)`-category of bordisms.

## Main definitions

* `HigherBord.PBordGamma.IsEmbeddedClosedManifold p M j`: the closed manifold `M` is, through
  `j`, the fibre of the vertex `p` over the midpoint of its first interval in the last direction.
* `HigherBord.PBordGamma.IsEmbeddedBordism q i u v W J`: the bordism `W` is, through `J`, the part
  of the vertex `q` between two cutting points `u < v` of the direction `i`, with the fibres over
  `u` and `v` as its ends.
* `HigherBord.OneBord k`: the `(1 + k)`-dimensional bordisms cut along one direction.
* `HigherBord.OneBord.IsSlabClass a i i' f`: the class `f` is that of the slab of the arrow `a`
  between the midpoints of its intervals, or an identity if its two intervals are one.
* `HigherBord.IsMidpointFibreFunctor k F`: the functor `F` sends objects of the bordisms cut along
  one direction to their fibres and arrows to their slabs.
* `HigherBord.FactorsThroughFibres k E H`: reading off fibres and slabs, followed by `E`, is `H`.
* `HigherBord.IsBordismEquivalence A ha E`: `E` is the symmetric monoidal equivalence from `nCob`
  to the homotopy category of a bordism `(∞, 1)`-category `A` that is inverse to reading off
  fibres and slabs.
* `HigherBord.IsBordismComparison A ha B hb E G`: `E` followed by `G` is the comparison map from
  `nCob` through the homotopy category of `A` to that of the `k`-fold looping of a bordism
  `(∞, n)`-category `B`.
-/

open CategoryTheory Opposite Simplicial HigherCat
open scoped Manifold ContDiff

namespace HigherBord

/-- The midpoint of the `j`-th interval in the direction `i` of a vertex `p` of a level of the
space of tuples of disjoint bordisms. -/
noncomputable def PBordGamma.midpoint {n d m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ}
    (p : (((PBordGamma n d).obj m).obj K) _⦋0⦌) (i : Fin d) (j : Fin ((K.unop i).len + 1)) : ℝ :=
  ((PBordGamma.intervals p i).a j (ExtSimplex.vertex 0) +
    (PBordGamma.intervals p i).b j (ExtSimplex.vertex 0)) / 2

/-- The `j`-th of the specified intervals of a vertex `p` in the direction `i`, whose points are the
cutting points: the part of `[a_j, b_j]` inside the box of `p`, that is strictly between the left
end of the first interval and the right end of the last one. -/
def PBordGamma.cutInterval {n d m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ}
    (p : (((PBordGamma n d).obj m).obj K) _⦋0⦌) (i : Fin d) (j : Fin ((K.unop i).len + 1)) :
    Set ℝ :=
  Set.Icc ((PBordGamma.intervals p i).a j (ExtSimplex.vertex 0))
      ((PBordGamma.intervals p i).b j (ExtSimplex.vertex 0)) ∩
    Set.Ioo ((PBordGamma.intervals p i).a 0 (ExtSimplex.vertex 0))
      ((PBordGamma.intervals p i).b (Fin.last _) (ExtSimplex.vertex 0))

variable {k l : ℕ}

/-- The closed `k`-manifold `M` is embedded by `j` as the fibre of the vertex `p` of a level of
the space of `(1 + k)`-dimensional bordisms, cut along `1 + l` directions, over the midpoint of
its first interval in the last direction: for some `r` the map `j` is a smooth injective map
with injective differentials from `M` to `ℝ^r × ℝ^(1+l)`, followed by the inclusion into
`ℝ^∞ × ℝ^(1+l)`, and its image is the set of points of the manifold of `p` whose last coordinate
is that midpoint. For `l = 0` and a vertex of the level `0`, an object of the bordisms cut along
one direction, this says that `p` is `M`. For a vertex of the level `(1, …, 1, 0)` whose sources
and targets in the first `l` directions are empty, it says that `p` is `M`, regarded as an
`l`-morphism from the empty manifold to itself. These are exactly the smooth embeddings of Mathlib
with this image (`HigherBord.PBordGamma.isEmbeddedClosedManifold_iff_exists_isSmoothEmbedding`).
Every object of the bordisms cut along one direction has exactly one such manifold, up to
diffeomorphism (`HigherBord.OneBord.exists_isEmbeddedClosedManifold`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.67
Convention: the source reads off a closed manifold from an object of the bordisms cut along one direction, as the fibre over the midpoint of its interval; here an abstract closed manifold is compared with that fibre through an embedding `j`, which is data; any number of directions and any level are allowed. -/
def PBordGamma.IsEmbeddedClosedManifold {K : (Fin (1 + l) → SimplexCategory)ᵒᵖ}
    (p : (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).obj K) _⦋0⦌)
    (M : Unoriented.BordismB.ClosedManifold k) (j : M.carrier → TotalInf (1 + l) 0) : Prop :=
  ∃ (r : ℕ) (j' : M.carrier → (Fin r → ℝ) × (Fin (1 + l) → ℝ)),
    ContMDiff (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) ∞ j' ∧ Function.Injective j' ∧
    (∀ x, Function.Injective (mfderiv (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) j' x)) ∧
    (∀ x, j x = Total.toInf ((j' x).1, (j' x).2, ExtSimplex.vertex 0)) ∧
    Set.range j = PBordGamma.total p 0 ∩
      {y | y.2.1 (Fin.addNat 0 l) = PBordGamma.midpoint p (Fin.addNat 0 l) 0}

/-- The bordism `W` from `M` to `N`, of dimension `k + 1`, is embedded by `J` as the part of the
vertex `q` of a level of the space of `(1 + k)`-dimensional bordisms, cut along `d` directions,
between two cutting points `u < v` of the direction `i`: `u` lies in the `j`-th of the specified
intervals of this direction and `v` in the `j'`-th, for some `j ≤ j'`. `J` is, for some `r`, a
smooth injective immersion into `ℝ^r × ℝ^d ⊆ ℝ^∞ × ℝ^d`; its image is the preimage of `[u, v]` under
the `i`-th coordinate, the set of all points of the manifold of `q` whose `i`-th coordinate lies in
`[u, v]`; the incoming end of `W` is the fibre over `u` and the outgoing end the fibre over `v`.
For bordisms cut along one direction every two such cuts have a bordism between them, unique up to
diffeomorphisms that respect both ends (`HigherBord.PBordGamma.exists_isEmbeddedBordism`), and other
cuts inside the same two intervals give the same bordism
(`HigherBord.PBordGamma.IsEmbeddedBordism.exists_slab_embedding`).

Convention: the preimage of the interval from u to v in one direction i, as a bordism of closed manifolds: ends its fibres over the two cuts. The cuts are arguments, any points of the intervals: thirds on p.67; midpoints (p.47) give the ends that F has there. J is data. Any number of directions; p.67 has one. 

For the last direction and cuts in its first and its last interval `W` is, equivalently, the part of
the vertex in a box of cuts of all directions, with the parts over the cuts of this direction as its
ends: `FurtherTheory.isEmbeddedBordism_iff`. Cuts at thirds of the intervals and cuts at their
midpoints give the same class of bordisms: `HigherBord.OneBord.isSlabClass_iff_thirds`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.37
See more: calaque-scheimbauer-infinity-n-cobordisms p.47
See more: calaque-scheimbauer-infinity-n-cobordisms p.67 -/
def PBordGamma.IsEmbeddedBordism {k d : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ}
    (q : (((PBordGamma (1 + k) d).obj (1 : ℕ)).obj K) _⦋0⦌) (i : Fin d) (u v : ℝ)
    {M N : Unoriented.BordismB.ClosedManifold k} (W : Unoriented.BordismB M N)
    (J : W.carrier → TotalInf d 0) : Prop :=
  (u < v ∧ ∃ j j', j ≤ j' ∧ u ∈ PBordGamma.cutInterval q i j ∧ v ∈ PBordGamma.cutInterval q i j') ∧
    ∃ (r : ℕ) (J' : W.carrier → (Fin r → ℝ) × (Fin d → ℝ)),
      ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin d → ℝ)) ∞ J' ∧ Function.Injective J' ∧
      (∀ x, Function.Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin d → ℝ)) J' x)) ∧
      (∀ x, J x = Total.toInf ((J' x).1, (J' x).2, ExtSimplex.vertex 0)) ∧
      Set.range J = PBordGamma.total q 0 ∩ {y | u ≤ y.2.1 i ∧ y.2.1 i ≤ v} ∧
      Set.range (J ∘ W.inEnd) = PBordGamma.total q 0 ∩ {y | y.2.1 i = u} ∧
      Set.range (J ∘ W.outEnd) = PBordGamma.total q 0 ∩ {y | y.2.1 i = v}

/-- The `(1 + k)`-dimensional bordisms cut along one direction, as a simplicial space: the value at
`⟨1⟩` of their `Γ`-object. -/
noncomputable abbrev OneBord (k : ℕ) : NUpleSimplicialSpace.{0} (0 + 1) :=
  (PBordGamma (1 + k) 1).obj (1 : ℕ)

/-- The value on the arrow `a` of the functor that compares bordisms with `nCob`, as a relation
between `a`, manifolds `M`, `N` embedded by `i`, `i'` as the fibres over the midpoints of its two
intervals, and a class `f` from `M` to `N`. It is the value in the source, the class of the slab
between thirds whose ends the Morse lemma identifies with these fibres
(`HigherBord.OneBord.isSlabClass_iff_thirds`). If these midpoints differ, `f` is the class of the
slab between them, a bordism whose ends `i` and `i'` embed. If they coincide then `a` has one
interval and is a degeneracy, and the functor gives an identity. Fibres are manifolds only up to
diffeomorphism, so then `M` and `N` are the one fibre, which `i` embeds, under two names, and `f` is
the class of the cylinder of a diffeomorphism `φ : M ≃ N` with `i' ∘ φ = i`. For `M = N` and
`i = i'` this says that `f` is the identity. The functor so defined is the source's, which cuts the
slab at thirds of the intervals (`HigherBord.isMidpointFibreFunctor_iff_thirds`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.67
Convention: the source's F on a morphism, as a relation on fibres up to diffeomorphism. Two intervals: the slab cut at midpoints, not thirds plus flow. One interval: a degeneracy, to which F gives an identity, the cylinder of φ with i' ∘ φ = i. -/
def OneBord.IsSlabClass (a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌)
    {M N : Unoriented.BordismB.ClosedManifold k} (i : M.carrier → TotalInf 1 0)
    (i' : N.carrier → TotalInf 1 0) (f : M ⟶ N) : Prop :=
  (PBordGamma.midpoint a 0 0 ≠ PBordGamma.midpoint a 0 (Fin.last _) →
    ∃ (W : Unoriented.BordismB M N) (J : W.carrier → TotalInf 1 0),
      PBordGamma.IsEmbeddedBordism a 0 (PBordGamma.midpoint a 0 0)
          (PBordGamma.midpoint a 0 (Fin.last _)) W J ∧
        J ∘ W.inEnd = i ∧ J ∘ W.outEnd = i' ∧ f = Unoriented.BordismB.Hom.mk W) ∧
  (PBordGamma.midpoint a 0 0 = PBordGamma.midpoint a 0 (Fin.last _) →
    PBordGamma.IsEmbeddedClosedManifold (l := 0) a M i ∧
      ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ N.carrier,
        i' ∘ φ = i ∧ f = Unoriented.BordismB.Hom.mk (Unoriented.BordismB.ofDiffeo φ))

/-- The object of the bordisms that a point of the space of ends of their arrows is: the
space of ends is the space of objects, written as the level `0` of the direction of the arrows. -/
noncomputable def OneBord.endObj (p : ((OneBord k).zeroSlice _⦋0⦌) _⦋0⦌) : (OneBord k).Obj :=
  ((OneBord k).map (show zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) from
    fun _ => SimplexCategory.const _ _ 0).op).app (op ⦋0⦌) p

/-- A point of the space of ends is the object that it is, in the level `0`. -/
theorem OneBord.objZero_endObj (p : ((OneBord k).zeroSlice _⦋0⦌) _⦋0⦌) :
    NUpleSimplicialSpace.objZero _ (OneBord.endObj p) = p := by
  have h : toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ≫
      (show zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) from
        fun _ => SimplexCategory.const _ _ 0) = 𝟙 _ :=
    funext (Fin.cases (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) fun j => j.elim0)
  have h' := (OneBord k).map_comp
    (show zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) from
      fun _ => SimplexCategory.const _ _ 0).op
    (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
  rw [← op_comp, h, op_id, (OneBord k).map_id] at h'
  exact (congrArg (fun φ => φ.app (op ⦋0⦌) p) h').symm

/-- The object that the image of an object in the level `0` is, is that object. -/
theorem OneBord.endObj_objZero (x : (OneBord k).Obj) :
    OneBord.endObj (NUpleSimplicialSpace.objZero _ x) = x := by
  have h : (show zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) from
      fun _ => SimplexCategory.const _ _ 0) ≫ toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) =
        𝟙 _ :=
    funext fun _ => Subsingleton.elim _ _
  have h' := (OneBord k).map_comp (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
    (show zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) from
      fun _ => SimplexCategory.const _ _ 0).op
  rw [← op_comp, h, op_id, (OneBord k).map_id] at h'
  exact (congrArg (fun φ => φ.app (op ⦋0⦌) x) h').symm

/-- The object at which an arrow of the bordisms starts, its face `d₁`. -/
noncomputable def OneBord.source (a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌) : (OneBord k).Obj :=
  OneBord.endObj (edgeSource _ a)

/-- The object at which an arrow of the bordisms ends, its face `d₀`. -/
noncomputable def OneBord.target (a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌) : (OneBord k).Obj :=
  OneBord.endObj (edgeTarget _ a)

/-- The morphism of the homotopy category that a vertex of the space of arrows of the bordisms
represents, from its source to its target. -/
noncomputable def OneBord.arrowClass (a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌) :
    hoCat.mk (OneBord.source a) ⟶ hoCat.mk (OneBord.target a) :=
  hoCat.homOfEdge a (OneBord.objZero_endObj _).symm (OneBord.objZero_endObj _).symm

/-- The functor `F` that compares the homotopy category of the bordisms cut along one direction with
`nCob`, the bordism category of closed `k`-manifolds for `n = 1 + k`, given by its values. They are
those of the source, which takes slabs between thirds whose ends the Morse lemma identifies with the
fibres over the midpoints (`HigherBord.isMidpointFibreFunctor_iff_thirds`). For some embeddings
`j x`, each object `x` goes to a closed manifold `F x` that `j x` embeds as the fibre of `x` over
the midpoint of its interval, and every vertex `a` of the space of arrows has its class, a morphism
from its source to its target, sent to the class of a slab of `a` between the midpoints of its two
intervals, a bordism between the values at that source and target whose ends are embedded by the two
embeddings chosen there.

See more: standard textbooks
See more: calaque-scheimbauer-infinity-n-cobordisms p.67
Convention: the source's F by its values: F x embedded as the fibre, every 1-simplex (vertex of the space of arrows, representing morphisms) sent to its slab's class, cut at midpoints, not thirds plus flow; no height gives an identity. Values are up to diffeomorphism.

No vertex is left out, and as `F` is a functor and takes one value on each class, vertices with one
class have slabs of one class and composites go to glued slabs. A vertex whose two midpoints
coincide is a degeneracy and has the class of an identity, so its value is an identity because `F`
is a functor. Such a functor exists in every dimension (`isMidpointFibreFunctor_edgeValues`), and
any two are isomorphic (`IsMidpointFibreFunctor.nonempty_iso`). -/
def IsMidpointFibreFunctor (k : ℕ)
    (F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k) : Prop :=
  ∃ j : ∀ x : (OneBord k).Obj, (F.obj (hoCat.mk x)).carrier → TotalInf 1 0,
    (∀ x, PBordGamma.IsEmbeddedClosedManifold (l := 0) x (F.obj (hoCat.mk x)) (j x)) ∧
    ∀ a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌,
      OneBord.IsSlabClass a (j (OneBord.source a)) (j (OneBord.target a))
        (F.map (OneBord.arrowClass a))

/-- The objects at the ends of an arrow may be given under any names: the class of an arrow from
`x` to `x'` goes to a slab between the manifolds at `x` and `x'`. -/
theorem IsMidpointFibreFunctor.exists_slab {k : ℕ}
    {F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k}
    (h : IsMidpointFibreFunctor k F) :
    ∃ j : ∀ x : (OneBord k).Obj, (F.obj (hoCat.mk x)).carrier → TotalInf 1 0,
      (∀ x, PBordGamma.IsEmbeddedClosedManifold (l := 0) x (F.obj (hoCat.mk x)) (j x)) ∧
      ∀ (x x' : (OneBord k).Obj) (a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌)
        (hs : edgeSource _ a = NUpleSimplicialSpace.objZero _ x)
        (ht : edgeTarget _ a = NUpleSimplicialSpace.objZero _ x'),
        OneBord.IsSlabClass a (j x) (j x') (F.map (hoCat.homOfEdge a hs ht)) := by
  obtain ⟨j, hj, hslab⟩ := h
  refine ⟨j, hj, fun x x' a hs ht => ?_⟩
  obtain rfl : OneBord.source a = x :=
    (congrArg OneBord.endObj hs).trans (OneBord.endObj_objZero x)
  obtain rfl : OneBord.target a = x' :=
    (congrArg OneBord.endObj ht).trans (OneBord.endObj_objZero x')
  exact hslab a

/-- The functor `H` on the homotopy category of the bordisms cut along one direction is reading off
fibres and slabs, followed by the functor `E`: for some functor `F` that sends objects to their
midpoint fibres and arrows to their slabs, `F` followed by `E` is naturally isomorphic to `H`. -/
def FactorsThroughFibres (k : ℕ) {C : Type*} [Category C]
    (E : Unoriented.BordismB.ClosedManifold k ⥤ C) (H : hoCat (OneBord k) ⥤ C) : Prop :=
  ∃ F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k,
    IsMidpointFibreFunctor k F ∧ Nonempty (F ⋙ E ≅ H)

/-- The functor `F` between symmetric monoidal categories is an equivalence of categories and
admits the structure of a symmetric monoidal functor. -/
def IsSymmetricMonoidalEquivalence {C D : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [Category D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) :
    Prop :=
  F.IsEquivalence ∧ Nonempty F.Braided

/-- The functor `E` from `nCob`, `n = 1 + k`, to the homotopy category of a bordism
`(∞, 1)`-category `A` is the equivalence of symmetric monoidal categories between the two: it is
an equivalence of categories, it is symmetric monoidal for disjoint union and for the structure
that `A` gives its homotopy category, and it is inverse to reading manifolds and bordisms off as
fibres and slabs: for a functor `F` that sends the bordisms cut along one direction to their
midpoint fibres and slabs, `F` followed by `E` is, up to a natural isomorphism, the functor of
homotopy categories under the map from these bordisms to their completion `A`. As `A` is not looped,
it is written as its `0`-fold looping at the image `a` of the empty bordism. Every `A` has such a
functor, and only one up to isomorphism (`HigherBord.exists_isBordismEquivalence_iff`); a functor
with the last property has the others (`HigherBord.isBordismEquivalence_iff_factorsThroughFibres`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.67
See more: calaque-scheimbauer-infinity-n-cobordisms p.66
Convention: the equivalence of p.67 as a property of E : nCob → h1(A), an inverse of the source's F followed by completion: F followed by E is the completion on homotopy categories, up to a natural isomorphism, so E is fixed up to iso. Monoidal: admits such a structure. A: any BordGamma term. -/
def IsBordismEquivalence {k : ℕ} (A : BordGamma (1 + k) (1 + 0)) {a : (A.obj.obj (0 : ℕ)).Obj}
    (ha : ((A.incl.app (0 : ℕ)).app (op fun _ : Fin (1 + 0) => ⦋0⦌)).app (op ⦋0⦌)
      (PBordGamma.empty (1 + k) (1 + 0) 0) = a)
    (E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))) :
    Prop :=
  (∃ hA : IsSymmetricMonoidal (loopGamma 0 A.obj a),
      let _ := (hoSymmMonoidal hA).1
      let _ := (hoSymmMonoidal hA).2
      IsSymmetricMonoidalEquivalence E) ∧
    FactorsThroughFibres k E (hoCat.map ((loopGammaMap 0 A.incl ha).app (1 : ℕ)))

end HigherBord

/-- The functor `G` on homotopy categories is the one that a morphism of symmetric monoidal
`(∞, 1)`-categories with the property `p` induces. -/
def FurtherNotions.BordismComparison.IsInducedByMorphism
    {A T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} (p : SymmMonoidalFunctor A T → Prop)
    (G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))) : Prop :=
  ∃ Φ, p Φ ∧ FurtherTheory.IsHomotopyFunctor Φ G

namespace HigherBord

/-- The pair `E`, `G` is the map from `nCob`, `n = 1 + k`, to the homotopy category of the
`(n - 1)`-fold looping of the bordism `(∞, n)`-category, by its two factors: `E` is the symmetric
monoidal equivalence with the homotopy category of a bordism `(∞, 1)`-category `A`, and `G`, from
there to that of the `k`-fold looping of a bordism `(∞, n)`-category `B` at the image `b` of the
empty bordism, is the functor that the morphism of symmetric monoidal `(∞, 1)`-categories from `A`
to this looping induces on homotopy categories. This fixes both functors up to isomorphism, as
`HigherBord.exists_isBordismComparison_iff` says: `G` is the functor with which closed manifolds and
bordisms go to their embedded copies among the looped bordisms
(`HigherBord.isBordismComparison_iff_sendsToEmbeddedCopies`). There is such a pair for all bordism
categories `A` and `B`, both functors are symmetric monoidal, and with a looped field theory they
give an ordinary one (`HigherBord.exists_isBordismComparison_braided_proved`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.72
See more: calaque-scheimbauer-infinity-n-cobordisms p.53
Convention: Remark 10.2's map (d = 1) as its factors (E, G) on h1: E Section 8's equivalence, G h1 of Cor. 7.7's morphism, so on bordisms an inverse of Thm 7.4's u, then completion. Its values on embedded copies follow and fix G. Target up to weak equivalence. Monoidal: admits a structure. -/
def IsBordismComparison {k : ℕ} (A : BordGamma (1 + k) (1 + 0)) {a : (A.obj.obj (0 : ℕ)).Obj}
    (ha : FurtherTheory.emptyObj A = a) (B : BordGamma (1 + k) (1 + k))
    {b : (B.obj.obj (0 : ℕ)).Obj} (hb : FurtherTheory.emptyObj B = b)
    (E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))
    (G : hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)) ⥤ hoCat ((loopGamma k B.obj b).obj (1 : ℕ))) :
    Prop :=
  IsBordismEquivalence A ha E ∧
    FurtherNotions.BordismComparison.IsInducedByMorphism
      (FurtherTheory.IsLoopingMorphism (d := 1) A B hb) G

end HigherBord
