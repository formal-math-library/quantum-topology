/-
The layers of the tower of bordism categories: bordisms that are empty over their intervals in some
directions, and their hybrid completions.
-/
import Canon.Bordism.Higher.Stable
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.Hybrid

/-!
# The layers of the tower of bordism categories

Cut along `k` further directions, the `n`-dimensional bordisms that are empty over all their
intervals in these directions form a `(d + k)`-uple simplicial space with essentially a single object,
a single morphism, and so on up to a single `(k-1)`-morphism.  Its completion in the other `d` directions is
the `k`-th layer of the tower of Calaque and Scheimbauer, which makes the bordism `(∞, d)`-category
symmetric monoidal.

## Main definitions

* `FurtherTheorems.MonoidalTower.emptyPBord n d k`: the bordisms that are empty over their intervals in
  the first `k` directions.
* `FurtherTheorems.MonoidalTower.IsHybridCompletion k c`: the map `c` is a `k`-hybrid completion.
* `FurtherTheorems.MonoidalTower.BordLayer n d k`: the `k`-th layer of the tower.
-/

universe u

open CategoryTheory HigherCat HigherBord

namespace FurtherTheorems.MonoidalTower

variable {d k : ℕ}

/-- The functor that puts the entries of `l` in front of a multi-index. -/
def prependFunctor (l : Fin k → SimplexCategory) :
    (Fin d → SimplexCategory) ⥤ (Fin (d + k) → SimplexCategory) :=
  Functor.pi' fun i =>
    if h : (i : ℕ) < k then (Functor.const _).obj (l ⟨i, h⟩)
    else Pi.eval (fun _ : Fin d => SimplexCategory) (i.subNat k (not_lt.1 h))

/-- A map `c : X ⟶ Y` of `(d + k)`-uple simplicial spaces exhibits `Y` as the **`k`-hybrid
completion** of `X`: `X` is a `(d + k)`-fold Segal space, discrete in its first `k` directions, `Y`
is a `k`-hybrid one, and at all values of the first `k` indices the map `c` is a completion of the
`d`-fold Segal space in the last `d` indices.

See more: calaque-scheimbauer-infinity-n-cobordisms p.16
See more: calaque-scheimbauer-infinity-n-cobordisms p.14
Convention: a property of the completion map, since completions are fixed only up to equivalence. -/
def IsHybridCompletion (k : ℕ) {X Y : NUpleSimplicialSpace.{u} (d + k)} (c : X ⟶ Y) : Prop :=
  (IsNFoldSegal X ∧ ∀ j : Fin (d + k), (j : ℕ) < k → SatisfiesSC X j) ∧ IsHybrid k Y ∧
    ∀ l : Fin k → SimplexCategory, IsCompletion (Functor.whiskerLeft (prependFunctor l).op c)

/-- The bordisms without points over their intervals in the first `k` directions. -/
def emptyOverFirst (n d k : ℕ) (K : (Fin (d + k) → SimplexCategory)ᵒᵖ) :
    ((PBord n (d + k)).obj K).Subcomplex where
  obj _ := {p | ∀ x ∈ PBord.total p, ∀ i : Fin (d + k), (i : ℕ) < k → ∀ j,
    x.2.1 i ∉ Set.Icc ((PBord.intervals p i).a j x.2.2) ((PBord.intervals p i).b j x.2.2)}
  map f _ hp x hx := hp (TotalInf.map f.unop.toOrderHom x) hx

/-- The `(d + k)`-uple simplicial space of the `n`-dimensional bordisms cut along `d + k` directions
that are **empty over all their intervals in the first `k` directions**.

See more: calaque-scheimbauer-infinity-n-cobordisms p.52
See more: calaque-scheimbauer-infinity-n-cobordisms p.27
See more: calaque-scheimbauer-infinity-n-cobordisms p.54
Convention: a strict fibre, its points as on p.54: no manifold over any new interval (Definition 3.28, as we read it, asks this over products of them only, which in our formalisation does not suffice for `k ≥ 2`). With one interval in a new direction only the empty bordism is left, where the source puts a point. -/
def emptyPBord (n d k : ℕ) : NUpleSimplicialSpace.{0} (d + k) where
  obj K := emptyOverFirst n d k K
  map {K K'} g := SSet.Subcomplex.lift ((emptyOverFirst n d k K).ι ≫ (PBord n (d + k)).map g) (by
    rintro L _ ⟨p, rfl⟩ x hx i hi j
    exact p.2 x hx.1 i hi _)
  map_id K := by
    ext L p
    exact Subtype.ext (congrArg (fun f => f.app L p.1) ((PBord n (d + k)).map_id K))
  map_comp g h := by
    ext L p
    exact Subtype.ext (congrArg (fun f => f.app L p.1) ((PBord n (d + k)).map_comp g h))

/-- The **`k`-th layer of the tower of bordism categories**: the `k`-hybrid completion of the
bordisms cut along `d + k` directions that are empty over their intervals in the first `k`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.53
See more: calaque-scheimbauer-infinity-n-cobordisms p.52
Convention: as for `BordGamma`, the completion is fixed only up to equivalence and the levels of the spaces of bordisms are not Kan complexes, so a term is any hybrid completion of any levelwise weakly equivalent replacement; the case k = 0 is the completion of all bordisms cut along d directions. -/
structure BordLayer (n d k : ℕ) where
  /-- The `(d + k)`-uple simplicial space. -/
  obj : NUpleSimplicialSpace.{0} (d + k)
  /-- The map from the bordisms. -/
  incl : emptyPBord n d k ⟶ obj
  /-- The map is a weak homotopy equivalence at every level followed by a `k`-hybrid completion. -/
  isCompletion : ∃ (P : NUpleSimplicialSpace.{0} (d + k)) (j : emptyPBord n d k ⟶ P) (c : P ⟶ obj),
    j ≫ c = incl ∧ (∀ K, IsWeakEquivalence (j.app K)) ∧ IsHybridCompletion k c

end FurtherTheorems.MonoidalTower
