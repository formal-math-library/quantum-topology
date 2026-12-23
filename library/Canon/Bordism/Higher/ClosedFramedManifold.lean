import Canon.Bordism.Higher.BordFrGamma
import Canon.Bordism.Higher.Framed
import Canon.HigherCat.Extension
import Canon.HigherCat.NFoldLooping
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Closed framed manifolds as top-dimensional morphisms of the framed bordism category

A closed `n`-manifold with a framing, a trivialisation of its tangent bundle, is an `n`-morphism
of the framed bordism `n`-category from the empty bordism to itself, in every direction.  In the
model of Calaque and Scheimbauer such a morphism is a compact `n`-dimensional submanifold of
`ℝ^r × ℝ^n` lying, in each of the `n` directions, strictly between the two intervals that mark
its source and its target, with a continuous family of linear isomorphisms from its tangent
spaces onto `ℝ^n`.  This file says when an abstract closed framed manifold is the one given by
such a morphism, and when an object of the `n`-fold looping of the framed bordism
category, an `n`-morphism from the unit to itself, is such a closed framed manifold: it lies in
the path component of the image of a loop of the framed bordisms themselves whose cell is such a
morphism.  The framed bordism category is a completion of the framed bordisms; their levels are
not Kan complexes, so it is a completion of a `Γ`-object that receives a levelwise weak homotopy
equivalence from them, and it receives a map from the framed bordisms.

## Main definitions

* `HigherBord.PBordFrGamma.IsClosedFramedManifold p M F`: the vertex `p` of a level of the
  framed bordisms, which has to be the level `(1, …, 1)`, is the closed manifold `M`, embedded
  between the intervals, with the framing `F`.
* `HigherBord.PBordFrGamma.IsClosedFramedLoop k γ M F`: the object `γ` of the `n`-fold
  looping of the framed bordism category, given with its map `k` from the framed bordisms, is
  the closed manifold `M` with the framing `F`.
-/

universe w

open CategoryTheory Opposite Bundle HigherCat
open scoped Manifold ContDiff Simplicial

namespace HigherBord

/-- The vertex `p` of a level `K` of the value at `⟨1⟩` of the `Γ`-object of framed
`n`-dimensional bordisms is the closed `n`-manifold `M` with the framing `F`, a family of linear
isomorphisms `F x` from `ℝ^n` onto the tangent spaces of `M`.  The level `K` is `(1, …, 1)`, so
that `p` is one `n`-morphism of the framed bordism category; the map `(x, v) ↦ F x v` from
`M × ℝ^n` to the tangent bundle of `M` is continuous; and there are a number `r` and a smooth
injective map `j : M → ℝ^r × ℝ^n` with injective differentials such that

* the manifold of `p`, which is the set of points of `ℝ^∞ × ℝ^n` under the graph of `p`, is the
  image of `j`;
* in each of the `n` directions, every point of the image lies strictly between the right end
  of the first interval of `p` and the left end of the last one, so that the source and the
  target of `p` in each direction are empty;
* the framing of `p` is `F`: for every point `x` of `M` and every vector `v` of `ℝ^n`, the
  framing of `p` sends the image of `F x v` under the differential of `j` to `v`, which is to
  say that these two and the point `j x` form a triple of the graph of `p`.

See more: lurie-classification-tft-cobordism-hypothesis p.14
See more: lurie-classification-tft-cobordism-hypothesis p.89
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: M is an abstract closed manifold, tied to the bordism by an embedding j, so M with its framing matters only up to diffeomorphism; a framing is a continuous family of isomorphisms from ℝ^n onto the tangent spaces, the inverses of the source's; it holds only at the level (1, …, 1). -/
def PBordFrGamma.IsClosedFramedManifold {n : ℕ} [NeZero n] {K : Fin n → SimplexCategory}
    (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M]
    (F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x) : Prop :=
  (∀ i, (K i).len = 1) ∧
  (Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
    (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ n) M)) ∧
  ∃ (r : ℕ) (j : M → (Fin r → ℝ) × (Fin n → ℝ)),
    ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j ∧ Function.Injective j ∧
    (∀ x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x)) ∧
    GraphInf.support (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 0) =
      Set.range (fun x => Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0)) ∧
    (∀ x i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (j x).2 i ∧
      (j x).2 i < (p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
    ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)),
      ((Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0),
          (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v)).1,
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v)).2)),
          (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))) ∈ p.1.2 0

/-- The object `γ` of the `n`-fold looping of a `Γ`-object `B` under the framed
`n`-dimensional bordisms, by a map `k`, is the image of a loop of the framed bordisms whose cell
is the closed `n`-manifold `M` with the framing `F`: some loop `γ₀` at an object `e` of the value
at `⟨0⟩` of the framed bordisms, an empty tuple, which `k` sends to the base object `b`, has
such a cell and is sent to `γ` by the map of `n`-fold loopings that `k` induces.  So the paths
of `γ` from the faces of its cell to `b` come from paths of framed bordisms as well. -/
def PBordFrGamma.IsLoopImage {n : ℕ} [NeZero n]
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B)
    {b : (B.obj (0 : ℕ)).Obj}
    (γ : ((nFoldLoopGamma n (B ⋙ NUpleSimplicialSpace.extensionFunctor n) b).obj (1 : ℕ)).Obj)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M]
    (F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x) : Prop :=
  ∃ (e : NUpleSimplicialSpace.Obj.{w} (n := n)
        ((PBordFrGamma n n ⋙
          (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0}).obj (0 : ℕ)))
    (h : ((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e = b)
    (γ₀ : ((nFoldLoopGamma n
      ((PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0}) ⋙
        NUpleSimplicialSpace.extensionFunctor n) e).obj (1 : ℕ)).Obj),
    PBordFrGamma.IsClosedFramedManifold
        (ULift.down ((NUpleSimplicialSpace.iteratedLooping.toCell n _ _
          (fun _ => ⦋0⦌)).app (op ⦋0⦌) γ₀)) M F ∧
      NUpleSimplicialSpace.objMap
        ((nFoldLoopGammaMap n
          (Functor.whiskerRight k (NUpleSimplicialSpace.extensionFunctor n)) h).app (1 : ℕ))
        γ₀ = γ

/-- The object `γ` of the `n`-fold looping of a `Γ`-object `B` under the framed bordisms, by a
map `k`, is the closed `n`-manifold `M` with the framing `F` up to paths: it lies in the path
component of a loop that is the image of a loop of the framed bordisms whose cell is `M` with
`F`.  The objects of a looping are `n`-morphisms, and the paths between them their
identifications. -/
def PBordFrGamma.IsLoopUpToPaths {n : ℕ} [NeZero n]
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B)
    {b : (B.obj (0 : ℕ)).Obj}
    (γ : ((nFoldLoopGamma n (B ⋙ NUpleSimplicialSpace.extensionFunctor n) b).obj (1 : ℕ)).Obj)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M]
    (F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x) : Prop :=
  ∃ γ', PBordFrGamma.IsLoopImage k γ' M F ∧ SSet.π₀.mk γ = SSet.π₀.mk γ'

/-- The object `γ` of the `n`-fold looping of the framed bordism category is the closed
`n`-manifold `M` with the framing `F`, an `n`-morphism from the unit to itself.  The framed
bordism category is given with its map: `k` exhibits `B` as `Bord^fr_n`, that is, as a completion,
value by value, of a replacement of the framed bordisms by a levelwise weakly equivalent
`Γ`-object.  The looping is that of `B` extended by a constant last direction, at the object `b`
of `B⟨0⟩`, and `γ` is an object of its value at `⟨1⟩`; it is the closed framed manifold when it
lies in the path component of the image under `k` of a loop of framed bordisms whose cell is `M`
with `F`.  So the notion does not see which point of its component `γ` is, and it is carried by
maps of framed bordism categories under the bordisms, forwards and backwards.  For a map `k`
that is not such a completion no loop is a closed framed manifold.  That a category of framed
bordisms exists is a theorem: that the bordisms form an `n`-fold Segal space is Calaque and
Scheimbauer's, and the existence of `Bord^fr_n` is a clause of the corollary stated with this
notion, `HigherBord.exists_fieldTheory_of_isDeltaAlg`; given one, every closed manifold with a
continuous framing is some loop at the image of every empty tuple, and its loops form one
component.

See more: lurie-classification-tft-cobordism-hypothesis p.89
See more: calaque-scheimbauer-infinity-n-cobordisms p.18
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: k is any map exhibiting Bord^fr_n, unique up to equivalence; that one exists is a theorem (Calaque–Scheimbauer, part of Lurie's corollary), so examples hold for each k. Loops sit at the image of an empty tuple, a unit, up to paths: in the component of the image of a bordism loop over M. -/
def PBordFrGamma.IsClosedFramedLoop {n : ℕ} [NeZero n]
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B)
    {b : (B.obj (0 : ℕ)).Obj}
    (γ : ((nFoldLoopGamma n (B ⋙ NUpleSimplicialSpace.extensionFunctor n) b).obj (1 : ℕ)).Obj)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M]
    (F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x) : Prop :=
  IsFramedBordismCategory k ∧ PBordFrGamma.IsLoopUpToPaths k γ M F

end HigherBord

