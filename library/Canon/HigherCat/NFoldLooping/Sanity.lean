import Canon.HigherCat.NFoldLooping
import Canon.HigherCat.Truncation
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.DeloopGamma
import Canon.Lemmas.HigherCat.NFoldLoopingMonoidal
import Canon.Lemmas.HigherCat.PathHom
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Sums.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Tests of the n-fold looping

The `n`-fold looping of a `Γ`-object of (n+1)-uple simplicial spaces is tied here to the
`k`-fold looping of `Canon.HigherCat.LoopGamma`: it is that looping taken `n` times, with one
direction left, of the `Γ`-object with its directions renumbered, and its value at `⟨m⟩` is the
`n`-fold iterated looping of the value at `⟨m⟩`.  For `n = 0`, `1` and `2`, where the number of
directions `n + 1` is the numeral `1 + n`, no renumbering is needed, and looping zero times
changes nothing.  For every `n` the cells under the points of the looping lie at the multi-indices
`(1, …, 1, k)` of the values of the `Γ`-object, the entries `1` filling the first `n` places, so
that the first `n` directions are looped and the last one remains; the maps of the looping and
the induced maps cover the given maps on these cells, and the induced maps respect identities
and composites.  For a `Γ`-object with discrete levels that is constant in the last of two
directions, the objects of the looping are the arrows in the first direction from the base
object to itself: the endomorphisms of an object, for the nerve of a category, and the tuples of
elements of a commutative monoid, for the monoid regarded as a symmetric monoidal category with
one object, where the maps of the looping add the entries of the tuples.  The map of loopings
induced by a homomorphism of monoids, regarded as a functor between categories with one object,
is the homomorphism on the objects of the loopings; so it is injective on objects exactly when
the homomorphism is injective, which would fail if the last direction, where the nerves are
constant, were looped instead of the first.

The `n`-fold looping of a symmetric monoidal (n+1)-fold Segal space is again a symmetric monoidal
Segal space, as for the `Γ`-object of the bar construction of a commutative monoid; complete
values, and more generally hybrid values, have complete, respectively hybrid, loopings, and a
map of `Γ`-objects that is a completion map at `⟨m⟩` induces a completion map of the values of
the loopings at `⟨m⟩`.  The one-fold looping of a constant `Γ`-object on a Kan complex is, up
to levelwise weak homotopy equivalence, its space of loops.  The base object matters only through its path component: loopings at two base objects in one path
component of the space of objects of the value at `⟨0⟩` are joined by a span of levelwise weak
homotopy equivalences, in particular any two loopings of a symmetric monoidal fold Segal space,
whereas for the disjoint union of the group `ℤˣ` and a point the loopings at the two objects
have two objects and one object.
-/

namespace HigherCat.NFoldLoopingSanity

universe v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### The looping of a `Γ`-object, taken `n` times -/

/-- The `n`-fold looping is the looping of `Canon.HigherCat.LoopGamma` taken `n` times, with one
direction left, once the `n + 1` directions are renumbered as `1 + n`. -/
theorem nFoldLoopGamma_eq_loopGamma (n : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (A.obj (0 : ℕ)).Obj) :
    nFoldLoopGamma n A e = loopGamma n (A ⋙ renumberFunctor n) e :=
  rfl

/-- The value at `⟨m⟩` of the `n`-fold looping is the `n`-fold iterated looping of the value
`A⟨m⟩`, with its directions renumbered, at the image of the base object under the unique
morphism from `⟨0⟩` to `⟨m⟩`. -/
theorem nFoldLoopGamma_obj (n : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) :
    (nFoldLoopGamma n A e).obj m =
      iteratedLooping n ((renumberFunctor n).obj (A.obj m))
        (objMap ((renumberFunctor n).map (A.map (SegalGamma.unitHom m))) e) :=
  rfl

/-- The map induced on `n`-fold loopings is the induced map of `Canon.HigherCat.LoopGamma`
with one direction left. -/
theorem nFoldLoopGammaMap_eq_loopGammaMap (n : ℕ)
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (Z : A ⟶ A')
    {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e') :
    nFoldLoopGammaMap n Z h = loopGammaMap n (Functor.whiskerRight Z (renumberFunctor n)) h :=
  rfl

/-! ### Few directions -/

/-- Looping zero times changes nothing: the `0`-fold looping of a `Γ`-object of simplicial
spaces is the `Γ`-object itself. -/
theorem nFoldLoopGamma_zero (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1))
    (e : (A.obj (0 : ℕ)).Obj) : nFoldLoopGamma 0 A e = A :=
  rfl

/-- For a `Γ`-object of 2-uple simplicial spaces the `1`-fold looping is the looping of
`Canon.HigherCat.LoopGamma` with one direction left. -/
theorem nFoldLoopGamma_one (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1))
    (e : (A.obj (0 : ℕ)).Obj) : nFoldLoopGamma 1 A e = loopGamma 1 A e :=
  rfl

/-- For a `Γ`-object of 3-uple simplicial spaces the `2`-fold looping is the twofold looping of
`Canon.HigherCat.LoopGamma` with one direction left. -/
theorem nFoldLoopGamma_two (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (2 + 1))
    (e : (A.obj (0 : ℕ)).Obj) : nFoldLoopGamma 2 A e = loopGamma (n := 1) 2 A e :=
  rfl

/-- The value at `⟨1⟩` of the `1`-fold looping is the space of arrows of the value at `⟨1⟩`
from the image of the base object to itself. -/
theorem nFoldLoopGamma_one_obj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1))
    (e : (A.obj (0 : ℕ)).Obj) :
    (nFoldLoopGamma 1 A e).obj (1 : ℕ) =
      (A.obj (1 : ℕ)).homSpace (objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e)
        (objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e) :=
  rfl

/-- The map induced on `0`-fold loopings is the map itself. -/
theorem nFoldLoopGammaMap_zero {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (Z : A ⟶ A') {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (0 + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e') :
    nFoldLoopGammaMap 0 Z h = Z :=
  rfl

/-- For `Γ`-objects of 2-uple simplicial spaces the map induced on `1`-fold loopings is the
induced map of `Canon.HigherCat.LoopGamma`. -/
theorem nFoldLoopGammaMap_one {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}
    (Z : A ⟶ A') {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (1 + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e') :
    nFoldLoopGammaMap 1 Z h = loopGammaMap 1 Z h :=
  rfl

/-- For `Γ`-objects of 3-uple simplicial spaces the map induced on `2`-fold loopings is the
induced map of `Canon.HigherCat.LoopGamma`. -/
theorem nFoldLoopGammaMap_two {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (2 + 1)}
    (Z : A ⟶ A') {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (2 + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e') :
    nFoldLoopGammaMap 2 Z h = loopGammaMap (n := 1) 2 Z h :=
  rfl

/-! ### The directions that are looped -/

/-- The entries of the multi-index `(1, …, 1, K)` with `k` entries `1` in front of a
multi-index `K` of length one: the first `k` are `⦋1⦌`, the last is the entry of `K`. -/
theorem loopIndex_apply (k : ℕ) (K : Fin 1 → SimplexCategory) (j : Fin (1 + k)) :
    loopIndex k K j = if j.val < k then ⦋1⦌ else K 0 := by
  induction k with
  | zero =>
    have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hj
    rfl
  | succ k ih =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · show (⦋1⦌ : SimplexCategory) = _
      simp
    · show loopIndex k K j' = _
      rw [ih j']
      simp

/-- Under the `n`-fold looping with one direction left, the multi-index of the cells over the
level `k` is `(1, …, 1, k)`, with `n` entries `1` at the first `n` places. -/
theorem loopIndex_cast (n : ℕ) (K : Fin 1 → SimplexCategory) :
    (fun j : Fin (n + 1) => loopIndex n K (Fin.cast (Nat.add_comm n 1) j)) =
      Fin.snoc (fun _ : Fin n => ⦋1⦌) (K 0) := by
  funext j
  rw [loopIndex_apply]
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp
  · simp

/-- The first `n` directions are looped and the last one remains: the level `K` of the value at
`⟨m⟩` of the `n`-fold looping of `A` maps, by the cell map, to the level of the renumbered
`A⟨m⟩` at the multi-index `(1, …, 1, K)`, and that level is the level of `A⟨m⟩` itself at the
multi-index whose first `n` entries are `⦋1⦌` and whose last entry is the entry of `K`. -/
theorem renumberFunctor_obj_loopIndex (n : ℕ) (X : NUpleSimplicialSpace.{u} (n + 1))
    (K : Fin 1 → SimplexCategory) :
    ((renumberFunctor n).obj X).obj (op (loopIndex n K)) =
      X.obj (op (Fin.snoc (fun _ : Fin n => ⦋1⦌) (K 0))) :=
  congrArg (fun L : Fin (n + 1) → SimplexCategory => X.obj (op L)) (loopIndex_cast n K)

/-! ### The cells under the points of the looping -/

/-- A map of multi-simplicial spaces commutes with the identifications of levels at equal
multi-indices. -/
theorem app_comp_eqToHom {k : ℕ} {X Y : NUpleSimplicialSpace.{u} k} (f : X ⟶ Y)
    {L L' : Fin k → SimplexCategory} (h : L = L') (hX : X.obj (op L) = X.obj (op L'))
    (hY : Y.obj (op L) = Y.obj (op L')) :
    f.app (op L) ≫ eqToHom hY = eqToHom hX ≫ f.app (op L') := by
  subst h
  simp

/-- The cell under a point is natural in the space: the map induced on iterated loopings by a
map `f` covers `f` on the cells. -/
theorem toCell_naturality :
    ∀ (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)} (f : X ⟶ Y) {x : X.Obj}
      {y : Y.Obj} (h : objMap f x = y) (K : Fin n → SimplexCategory),
      (iteratedLoopingMap k f h).app (op K) ≫ iteratedLooping.toCell k Y y K =
        iteratedLooping.toCell k X x K ≫ f.app (op (loopIndex k K))
  | 0, _, _, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, _, _, _, f, _, _, h, K => by
      have ih := toCell_naturality k (homSpaceMapOfEq f h h) (objMap_homSpaceMapOfEq_idHom f h) K
      have hfst : (homSpaceMapOfEq f h h).app (op (loopIndex k K)) ≫ hoPullback.fst _ _ =
          hoPullback.fst _ _ ≫ f.app (op (loopIndex (k + 1) K)) := by
        dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
        exact hoPullback.map_fst _ _ _ _ _
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hoPullback.fst _ _) ih).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hfst).trans
          (Category.assoc _ _ _).symm)))

variable {n : ℕ}

/-- The cell under a point of the `n`-fold looping of a `Γ`-object `A`: the map from the level
`k` of the value at `⟨m⟩` of the looping to the level `(1, …, 1, k)` of `A⟨m⟩`. -/
noncomputable def cell (n : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) (K : Fin 1 → SimplexCategory) :
    ((nFoldLoopGamma n A e).obj m).obj (op K) ⟶
      (A.obj m).obj (op (Fin.snoc (fun _ : Fin n => ⦋1⦌) (K 0))) :=
  iteratedLooping.toCell n ((A ⋙ renumberFunctor n).obj m)
      (gammaBase (A ⋙ renumberFunctor n) e m) K ≫
    eqToHom (renumberFunctor_obj_loopIndex n (A.obj m) K)

/-- The maps of the `n`-fold looping of a `Γ`-object `A` cover the maps of `A` on the cells. -/
theorem map_app_comp_cell (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (A.obj (0 : ℕ)).Obj) {m m' : SegalGamma} (f : m ⟶ m') (K : Fin 1 → SimplexCategory) :
    ((nFoldLoopGamma n A e).map f).app (op K) ≫ cell n A e m' K =
      cell n A e m K ≫ (A.map f).app (op (Fin.snoc (fun _ : Fin n => ⦋1⦌) (K 0))) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ eqToHom (renumberFunctor_obj_loopIndex n (A.obj m') K))
      (toCell_naturality n ((A ⋙ renumberFunctor n).map f)
        (objMap_map_gammaBase (A ⋙ renumberFunctor n) e f) K)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (app_comp_eqToHom (A.map f) (loopIndex_cast n K) _ _)).trans
          (Category.assoc _ _ _).symm)))

/-- The map of `n`-fold loopings induced by a map `Z` of `Γ`-objects covers `Z` on the cells. -/
theorem nFoldLoopGammaMap_app_comp_cell {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (Z : A ⟶ A') {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e')
    (m : SegalGamma) (K : Fin 1 → SimplexCategory) :
    ((nFoldLoopGammaMap n Z h).app m).app (op K) ≫ cell n A' e' m K =
      cell n A e m K ≫ (Z.app m).app (op (Fin.snoc (fun _ : Fin n => ⦋1⦌) (K 0))) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ eqToHom (renumberFunctor_obj_loopIndex n (A'.obj m) K))
      (toCell_naturality n ((Functor.whiskerRight Z (renumberFunctor n)).app m)
        (objMap_app_gammaBase_of_eq (Functor.whiskerRight Z (renumberFunctor n)) h m) K)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (app_comp_eqToHom (Z.app m) (loopIndex_cast n K) _ _)).trans
          (Category.assoc _ _ _).symm)))

/-- The map induced by `Z` on the `n`-fold loopings at an object `e` and at the image of `e`
under `Z`, the base object of its target, covers `Z` on the cells. -/
theorem nFoldLoopGammaMap_rfl_app_comp_cell {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (Z : A ⟶ A') (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) (K : Fin 1 → SimplexCategory) :
    ((nFoldLoopGammaMap n Z (e := e) (e' := objMap (Z.app (0 : ℕ)) e) rfl).app m).app (op K) ≫
        cell n A' (objMap (Z.app (0 : ℕ)) e) m K =
      cell n A e m K ≫ (Z.app m).app (op (Fin.snoc (fun _ : Fin n => ⦋1⦌) (K 0))) :=
  nFoldLoopGammaMap_app_comp_cell Z rfl m K

/-! ### The induced map is functorial -/

/-- The identity map of a `Γ`-object induces the identity map of its `n`-fold looping. -/
theorem nFoldLoopGammaMap_id (n : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (A.obj (0 : ℕ)).Obj) : nFoldLoopGammaMap n (𝟙 A) (e := e) rfl = 𝟙 _ := by
  ext m : 2
  exact iteratedLoopingMap_id n _ _ _

/-- The map of `n`-fold loopings induced by a composite is the composite of the induced maps. -/
theorem nFoldLoopGammaMap_comp {A A' A'' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (Z : A ⟶ A') (Z' : A' ⟶ A'') {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    {e'' : (A''.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e')
    (h' : ((Z'.app (0 : ℕ)).app (op fun _ : Fin (n + 1) => ⦋0⦌)).app (op ⦋0⦌) e' = e'')
    (h'' : (((Z ≫ Z').app (0 : ℕ)).app (op fun _ : Fin (n + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e'') :
    nFoldLoopGammaMap n (Z ≫ Z') h'' = nFoldLoopGammaMap n Z h ≫ nFoldLoopGammaMap n Z' h' := by
  apply NatTrans.ext
  funext m
  exact (iteratedLoopingMap_congr n ((renumberFunctor n).map_comp (Z.app m) (Z'.app m)) _
    (by
      rw [objMap, NatTrans.comp_app, NatTrans.comp_app]
      exact (congrArg _ (objMap_app_gammaBase_of_eq
        (Functor.whiskerRight Z (renumberFunctor n)) h m)).trans
        (objMap_app_gammaBase_of_eq (Functor.whiskerRight Z' (renumberFunctor n)) h' m))).trans
    (iteratedLoopingMap_comp n _ _ _ _ _)

/-- The induced map does not depend on the proof that the base object is sent to the base
object, and it is unchanged when the image of the base object is renamed. -/
theorem nFoldLoopGammaMap_eq (n : ℕ) {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (Z : A ⟶ A') {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e') :
    HEq (nFoldLoopGammaMap n Z h) (nFoldLoopGammaMap n Z (e := e) rfl) := by
  subst h
  rfl

/-! ### One looping of a `Γ`-object with discrete levels that is constant in the last direction -/

section Discrete

variable (G : SegalGamma ⥤ SSet.{u}) (e : (G.obj (0 : ℕ)) _⦋0⦌)

/-- The image in `G⟨m⟩` of a vertex `e` of `G⟨0⟩`, for a functor `G` from `Γ` to simplicial
sets, under the unique morphism from `⟨0⟩` to `⟨m⟩`. -/
abbrev baseVertex (m : SegalGamma) : (G.obj m) _⦋0⦌ :=
  (G.map (SegalGamma.unitHom m)).app (op ⦋0⦌) e

/-- A functor `G` from `Γ` to simplicial sets gives a `Γ`-object of 2-uple simplicial spaces
whose level `(k, l)` at `⟨m⟩` is the discrete space on the `k`-simplices of `G⟨m⟩`: it is
constant in the last direction. The objects of the value at `⟨m⟩` of its looping at a vertex `e`
of `G⟨0⟩` are the edges of `G⟨m⟩` from the image of `e` to itself: the arrows in the first
direction. -/
noncomputable def loopObjEquiv (m : SegalGamma) :
    ((nFoldLoopGamma 1 ((G ⋙ discreteSpace) ⋙ extensionFunctor 1) e).obj m).Obj ≃
      (G.obj m).Edge (baseVertex G e m) (baseVertex G e m) :=
  show ((discreteSpace.obj (G.obj m)).homSpace (baseVertex G e m) (baseVertex G e m)).Obj ≃ _
    from discreteSpace.homObjEquiv (G.obj m) (baseVertex G e m) (baseVertex G e m)

/-- The cell under an object of the looping is the underlying edge of the arrow, a point of the
level `(1, 0)`. -/
theorem cell_app_eq_edge (m : SegalGamma)
    (u : ((nFoldLoopGamma 1 ((G ⋙ discreteSpace) ⋙ extensionFunctor 1) e).obj m).Obj) :
    (cell 1 ((G ⋙ discreteSpace) ⋙ extensionFunctor 1) e m (zeroIndex 1)).app (op ⦋0⦌) u =
      (loopObjEquiv G e m u).edge :=
  rfl

/-- A morphism `f` of `Γ` acts on the objects of the looping as the map `G f` acts on edges. -/
theorem loopObjEquiv_map {m m' : SegalGamma} (f : m ⟶ m')
    (u : ((nFoldLoopGamma 1 ((G ⋙ discreteSpace) ⋙ extensionFunctor 1) e).obj m).Obj) :
    (loopObjEquiv G e m' (objMap
        ((nFoldLoopGamma 1 ((G ⋙ discreteSpace) ⋙ extensionFunctor 1) e).map f) u)).edge =
      (G.map f).app (op ⦋1⦌) (loopObjEquiv G e m u).edge :=
  (cell_app_eq_edge G e m' _).symm.trans
    ((congrArg (fun t => t.app (op ⦋0⦌) u)
      (map_app_comp_cell ((G ⋙ discreteSpace) ⋙ extensionFunctor 1) e f (zeroIndex 1))).trans
      (congrArg ((G.map f).app (op ⦋1⦌)) (cell_app_eq_edge G e m u)))

/-- The map of loopings induced by a map `φ` of functors from `Γ` to simplicial sets acts on the
objects of the loopings as `φ` acts on edges. -/
theorem loopObjEquiv_nFoldLoopGammaMap {G G' : SegalGamma ⥤ SSet.{u}} (φ : G ⟶ G')
    {e : (G.obj (0 : ℕ)) _⦋0⦌} {e' : (G'.obj (0 : ℕ)) _⦋0⦌}
    (h : (φ.app (0 : ℕ)).app (op ⦋0⦌) e = e') (m : SegalGamma)
    (u : ((nFoldLoopGamma 1 ((G ⋙ discreteSpace) ⋙ extensionFunctor 1) e).obj m).Obj) :
    (loopObjEquiv G' e' m (objMap ((nFoldLoopGammaMap 1
        (Functor.whiskerRight (Functor.whiskerRight φ discreteSpace) (extensionFunctor 1))
        (e := e) (e' := e') h).app m) u)).edge =
      (φ.app m).app (op ⦋1⦌) (loopObjEquiv G e m u).edge :=
  (cell_app_eq_edge G' e' m _).symm.trans
    ((congrArg (fun t => t.app (op ⦋0⦌) u)
      (nFoldLoopGammaMap_app_comp_cell
        (Functor.whiskerRight (Functor.whiskerRight φ discreteSpace) (extensionFunctor 1))
        (e := e) (e' := e') h m (zeroIndex 1))).trans
      (congrArg ((φ.app m).app (op ⦋1⦌)) (cell_app_eq_edge G e m u)))

end Discrete

/-! ### The nerve of a category, constant in the last direction -/

section Nerve

variable {C : Type u} [Category.{v} C]

/-- For the constant `Γ`-object on the nerve of a category, regarded as a 2-uple simplicial
space that is constant in the last direction, the objects of the looping at an object `x` are
the endomorphisms of `x`. -/
noncomputable def loopNerveEquiv (x : C) (m : SegalGamma) :
    ((nFoldLoopGamma 1
      (((Functor.const SegalGamma).obj (nerve C) ⋙ discreteSpace) ⋙ extensionFunctor 1)
      (nerveEquiv.symm x)).obj m).Obj ≃ (x ⟶ x) :=
  (loopObjEquiv ((Functor.const SegalGamma).obj (nerve C)) (nerveEquiv.symm x) m).trans
    nerve.homEquiv

/-- The looping at `x` has as many objects as `x` has endomorphisms. -/
theorem card_obj_nFoldLoopGamma_one_nerve (x : C) (m : SegalGamma) :
    Nat.card ((nFoldLoopGamma 1
      (((Functor.const SegalGamma).obj (nerve C) ⋙ discreteSpace) ⋙ extensionFunctor 1)
      (nerveEquiv.symm x)).obj m).Obj = Nat.card (x ⟶ x) :=
  Nat.card_congr (loopNerveEquiv x m)

/-- The looping in the first direction of the nerve of the group `ℤˣ`, a category with one
object, made constant in a second direction, has exactly two objects: the two elements of the
group. Looping in the second direction instead would give one object only. -/
theorem card_obj_nFoldLoopGamma_one_nerve_units (m : SegalGamma) :
    Nat.card ((nFoldLoopGamma 1
      (((Functor.const SegalGamma).obj (nerve (SingleObj ℤˣ)) ⋙ discreteSpace) ⋙
        extensionFunctor 1)
      (nerveEquiv.symm (SingleObj.star ℤˣ))).obj m).Obj = 2 :=
  (card_obj_nFoldLoopGamma_one_nerve (SingleObj.star ℤˣ) m).trans
    ((Nat.card_eq_fintype_card (α := ℤˣ)).trans Fintype.card_units_int)

/-- In the nerve of the order `0 < 1` the looping at `0` has exactly one object, although the
nerve has three arrows: the arrow from `0` to `1` and the identity of `1` are not arrows from
`0` to `0`. -/
theorem card_obj_nFoldLoopGamma_one_nerve_fin_two (m : SegalGamma) :
    Nat.card ((nFoldLoopGamma 1
      (((Functor.const SegalGamma).obj (nerve (Fin 2)) ⋙ discreteSpace) ⋙ extensionFunctor 1)
      (nerveEquiv.symm 0)).obj m).Obj = 1 :=
  (card_obj_nFoldLoopGamma_one_nerve (0 : Fin 2) m).trans
    (Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨𝟙 0⟩⟩)

end Nerve

/-! ### A commutative monoid as a symmetric monoidal category, constant in the last direction -/

section Deloop

variable (M : Type u) [AddCommMonoid M] {N : Type u} [AddCommMonoid N]

/-- The functor from `Γ` to simplicial sets of a commutative monoid `M` regarded as a symmetric
monoidal category with one object: its value at `⟨m⟩` is the nerve of the category with one
object whose endomorphisms are the `m`-tuples of elements of `M`. -/
abbrev deloopNerve : SegalGamma ⥤ SSet.{u} :=
  gammaMon.obj (AddCommMonCat.of M) ⋙ MonCat.toCat ⋙ nerveFunctor

/-- Two edges of the nerve of a monoid, regarded as a category with one object, that are the
same simplex are the same element of the monoid. -/
theorem homEquiv_eq_of_edge_eq {S : Type u} [Monoid S] {x y x' y' : (nerve (SingleObj S)) _⦋0⦌}
    (E : (nerve (SingleObj S)).Edge x y) (E' : (nerve (SingleObj S)).Edge x' y')
    (h : E.edge = E'.edge) : (show S from nerve.homEquiv E) = (show S from nerve.homEquiv E') := by
  have hx : x = x' := E.src_eq.symm.trans ((congrArg _ h).trans E'.src_eq)
  have hy : y = y' := E.tgt_eq.symm.trans ((congrArg _ h).trans E'.tgt_eq)
  subst hx hy
  rw [SSet.Edge.ext h]

/-- A commutative monoid `M`, regarded as a symmetric monoidal category with one object and made
constant in a second direction, is a symmetric monoidal 2-fold Segal space with only identity
2-morphisms. The objects of the value at `⟨m⟩` of its looping are the `m`-tuples of elements of
`M`: the looping is the monoid itself, as a symmetric monoidal category with only identity
morphisms. -/
noncomputable def loopDeloopEquiv
    (e : ((deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1).obj (0 : ℕ)).Obj) (m : ℕ) :
    ((nFoldLoopGamma 1 (deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1) e).obj m).Obj ≃
      (Fin m → M) :=
  (loopObjEquiv (deloopNerve M) e m).trans
    (nerve.homEquiv.trans (Equiv.refl (Multiplicative (Fin m → M))))

/-- The looping of a finite commutative monoid regarded as a symmetric monoidal category with
one object has, in its value at `⟨m⟩`, as many objects as there are `m`-tuples of elements. -/
theorem card_obj_nFoldLoopGamma_one_deloop [Finite M]
    (e : ((deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1).obj (0 : ℕ)).Obj) (m : ℕ) :
    Nat.card ((nFoldLoopGamma 1 (deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1)
      e).obj m).Obj = Nat.card M ^ m :=
  (Nat.card_congr (loopDeloopEquiv M e m)).trans (by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin])

/-- A morphism `f` of `Γ` acts on the objects of the looping by pushing tuples forward along
`f`: the entry at `j` of the image is the sum of the entries over the fibre of `f` at `j`. -/
theorem loopDeloopEquiv_map
    (e : ((deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1).obj (0 : ℕ)).Obj)
    {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (u : ((nFoldLoopGamma 1 (deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1)
      e).obj m).Obj) :
    loopDeloopEquiv M e k (objMap
        ((nFoldLoopGamma 1 (deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1) e).map f)
        u) =
      gammaPush f.hom.toFun (loopDeloopEquiv M e m u) :=
  (homEquiv_eq_of_edge_eq _ ((loopObjEquiv (deloopNerve M) e m u).map ((deloopNerve M).map f))
    (loopObjEquiv_map (deloopNerve M) e f u)).trans
    (homEquiv_map_nerveMap (SingleObj.mapHom (Multiplicative (Fin m → M))
      (Multiplicative (Fin k → M)) (gammaPushHom f.hom.toFun))
      (loopObjEquiv (deloopNerve M) e m u))

/-- The fold map `⟨2⟩ ⟶ ⟨1⟩` adds the two entries of a pair: the symmetric monoidal structure of
the looping is the addition of the monoid. -/
theorem loopDeloopEquiv_map_fold
    (e : ((deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1).obj (0 : ℕ)).Obj)
    (u : ((nFoldLoopGamma 1 (deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1)
      e).obj (2 : ℕ)).Obj) :
    loopDeloopEquiv M e 1 (objMap
        ((nFoldLoopGamma 1 (deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1) e).map
          SegalGamma.fold) u) =
      fun _ => loopDeloopEquiv M e 2 u 0 + loopDeloopEquiv M e 2 u 1 := by
  rw [loopDeloopEquiv_map]
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [gammaPush, Fin.sum_univ_two, SegalGamma.fold]

/-- The Segal morphism `γ_β` picks the entry number `β` of a tuple: the objects of the value at
`⟨m⟩` of the looping are the `m`-tuples of objects of its value at `⟨1⟩`. -/
theorem loopDeloopEquiv_map_segalMorphism
    (e : ((deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1).obj (0 : ℕ)).Obj)
    (m : ℕ) (β : Fin m)
    (u : ((nFoldLoopGamma 1 (deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1)
      e).obj m).Obj) :
    loopDeloopEquiv M e 1 (objMap
        ((nFoldLoopGamma 1 (deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1) e).map
          (SegalGamma.segalMorphism m β)) u) =
      fun _ => loopDeloopEquiv M e m u β := by
  rw [loopDeloopEquiv_map]
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp only [gammaPush, SegalGamma.segalMorphism]
  rw [Finset.sum_eq_single β]
  · simp
  · intro b _ hb
    have : ¬ (b : ℕ) = β := fun h => hb (Fin.ext h)
    simp [this]
  · intro h0
    exact absurd (Finset.mem_univ β) h0

variable {M}

/-- The map of loopings induced by a homomorphism `φ` of commutative monoids, regarded as a
symmetric monoidal functor between categories with one object, acts on the objects of the
loopings by applying `φ` to every entry of a tuple. -/
theorem loopDeloopEquiv_nFoldLoopGammaMap (φ : M →+ N)
    {e : ((deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1).obj (0 : ℕ)).Obj}
    {e' : ((deloopGamma.obj (AddCommMonCat.of N) ⋙ extensionFunctor 1).obj (0 : ℕ)).Obj}
    (h : (((Functor.whiskerRight (deloopGamma.map (AddCommMonCat.ofHom φ))
      (extensionFunctor 1)).app (0 : ℕ)).app (op fun _ : Fin (1 + 1) => ⦋0⦌)).app (op ⦋0⦌) e =
        e') (m : ℕ)
    (u : ((nFoldLoopGamma 1 (deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1)
      e).obj m).Obj) :
    loopDeloopEquiv N e' m (objMap ((nFoldLoopGammaMap 1
        (Functor.whiskerRight (deloopGamma.map (AddCommMonCat.ofHom φ)) (extensionFunctor 1))
        h).app m) u) =
      φ ∘ loopDeloopEquiv M e m u :=
  (homEquiv_eq_of_edge_eq _ ((loopObjEquiv (deloopNerve M) e m u).map
      ((Functor.whiskerRight (gammaMon.map (AddCommMonCat.ofHom φ))
        (MonCat.toCat ⋙ nerveFunctor)).app m))
    (loopObjEquiv_nFoldLoopGammaMap
      (Functor.whiskerRight (gammaMon.map (AddCommMonCat.ofHom φ))
        (MonCat.toCat ⋙ nerveFunctor)) h m u)).trans
    (homEquiv_map_nerveMap (SingleObj.mapHom (Multiplicative (Fin m → M))
      (Multiplicative (Fin m → N)) (AddMonoidHom.toMultiplicative (φ.compLeft (Fin m))))
      (loopObjEquiv (deloopNerve M) e m u))

/-- The map of loopings induced by a homomorphism `φ` of commutative monoids into a finite one
has, in its component at `⟨m⟩`, as many objects in its image as there are `m`-tuples of values
of `φ`. -/
theorem card_range_objMap_nFoldLoopGammaMap_deloop [Finite N] (φ : M →+ N)
    {e : ((deloopGamma.obj (AddCommMonCat.of M) ⋙ extensionFunctor 1).obj (0 : ℕ)).Obj}
    {e' : ((deloopGamma.obj (AddCommMonCat.of N) ⋙ extensionFunctor 1).obj (0 : ℕ)).Obj}
    (h : (((Functor.whiskerRight (deloopGamma.map (AddCommMonCat.ofHom φ))
      (extensionFunctor 1)).app (0 : ℕ)).app (op fun _ : Fin (1 + 1) => ⦋0⦌)).app (op ⦋0⦌) e =
        e') (m : ℕ) :
    Nat.card (Set.range (objMap ((nFoldLoopGammaMap 1
        (Functor.whiskerRight (deloopGamma.map (AddCommMonCat.ofHom φ)) (extensionFunctor 1))
        h).app m))) = Nat.card (Set.range φ) ^ m := by
  have key : loopDeloopEquiv N e' m '' Set.range (objMap ((nFoldLoopGammaMap 1
      (Functor.whiskerRight (deloopGamma.map (AddCommMonCat.ofHom φ)) (extensionFunctor 1))
      h).app m)) = Set.univ.pi fun _ : Fin m => Set.range φ := by
    rw [← Set.range_piMap fun _ : Fin m => φ]
    ext s
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨loopDeloopEquiv M e m u, (loopDeloopEquiv_nFoldLoopGammaMap φ h m u).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨_, ⟨(loopDeloopEquiv M e m).symm t, rfl⟩, ?_⟩
      rw [loopDeloopEquiv_nFoldLoopGammaMap, Equiv.apply_symm_apply]
      rfl
  rw [← Nat.card_image_of_injective (loopDeloopEquiv N e' m).injective, key,
    Nat.card_congr (Equiv.Set.univPi fun _ : Fin m => Set.range φ), Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]

end Deloop

/-! ### The maps of loopings induced by homomorphisms of monoids -/

section NerveMap

variable (G H : Type u) [Monoid G] [Monoid H]

/-- The map of loopings induced by a homomorphism `φ` of monoids, regarded as a functor between
categories with one object whose nerves are made constant in the last direction, acts on the
objects of the loopings, the elements of the monoids, as `φ`. -/
theorem homEquiv_loopObjEquiv_nFoldLoopGammaMap_nerve (φ : G →* H) (m : SegalGamma)
    (u : ((nFoldLoopGamma 1
      (((Functor.const SegalGamma).obj (nerve (SingleObj G)) ⋙ discreteSpace) ⋙
        extensionFunctor 1) (nerveEquiv.symm (SingleObj.star G))).obj m).Obj) :
    (show H from nerve.homEquiv
        (loopObjEquiv ((Functor.const SegalGamma).obj (nerve (SingleObj H))) _ m
          (objMap ((nFoldLoopGammaMap 1
            (Functor.whiskerRight (Functor.whiskerRight
              ((Functor.const SegalGamma).map (nerveMap (SingleObj.mapHom G H φ))) discreteSpace)
              (extensionFunctor 1))
            (e := nerveEquiv.symm (SingleObj.star G)) rfl).app m) u))) =
      φ (show G from nerve.homEquiv
        (loopObjEquiv ((Functor.const SegalGamma).obj (nerve (SingleObj G))) _ m u)) :=
  (homEquiv_eq_of_edge_eq _ ((loopObjEquiv ((Functor.const SegalGamma).obj (nerve (SingleObj G)))
      _ m u).map (nerveMap (SingleObj.mapHom G H φ)))
    (loopObjEquiv_nFoldLoopGammaMap
      ((Functor.const SegalGamma).map (nerveMap (SingleObj.mapHom G H φ))) rfl m u)).trans
    (homEquiv_map_nerveMap (SingleObj.mapHom G H φ) _)

/-- The map of loopings induced by a homomorphism `φ` of monoids, regarded as a functor between
categories with one object whose nerves are made constant in the last direction, is injective
on objects exactly when `φ` is injective: the objects of the loopings are the arrows in the
first direction, the elements of the monoids, and the induced map is `φ` on them. -/
theorem injective_objMap_nFoldLoopGammaMap_nerve_iff (φ : G →* H) (m : SegalGamma) :
    Function.Injective (objMap ((nFoldLoopGammaMap 1
      (Functor.whiskerRight (Functor.whiskerRight
        ((Functor.const SegalGamma).map (nerveMap (SingleObj.mapHom G H φ))) discreteSpace)
        (extensionFunctor 1))
      (e := nerveEquiv.symm (SingleObj.star G)) rfl).app m)) ↔ Function.Injective φ := by
  let a := (loopObjEquiv ((Functor.const SegalGamma).obj (nerve (SingleObj G)))
    (nerveEquiv.symm (SingleObj.star G)) m).trans nerve.homEquiv
  let b := (loopObjEquiv ((Functor.const SegalGamma).obj (nerve (SingleObj H)))
    ((nerveMap (SingleObj.mapHom G H φ)).app (op ⦋0⦌) (nerveEquiv.symm (SingleObj.star G)))
    m).trans nerve.homEquiv
  have key : ∀ u, b (objMap ((nFoldLoopGammaMap 1
      (Functor.whiskerRight (Functor.whiskerRight
        ((Functor.const SegalGamma).map (nerveMap (SingleObj.mapHom G H φ))) discreteSpace)
        (extensionFunctor 1))
      (e := nerveEquiv.symm (SingleObj.star G)) rfl).app m) u) = φ (a u) :=
    fun u => homEquiv_loopObjEquiv_nFoldLoopGammaMap_nerve G H φ m u
  constructor
  · intro hF x y hxy
    have hu := key (a.symm x)
    have hv := key (a.symm y)
    rw [Equiv.apply_symm_apply] at hu hv
    exact a.symm.injective (hF (b.injective (hu.trans (hxy.trans hv.symm))))
  · intro hφ u v huv
    exact a.injective (hφ ((key u).symm.trans ((congrArg b huv).trans (key v))))

end NerveMap

/-! ### The looping of a symmetric monoidal fold Segal space -/

section Monoidal

/-- Looping respects the Segal maps. Let `A` be a functor from `Γ` to (n+1)-uple simplicial
spaces with Kan levels. If in every level the map from `A⟨m⟩` to the `m`-fold product of `A⟨1⟩`
induced by the `m` Segal morphisms is a weak homotopy equivalence, then so is, in every level,
the corresponding map of the `n`-fold looping of `A` at any object of `A⟨0⟩`. -/
theorem isWeakEquivalence_pi_lift_nFoldLoopGamma_map_segalMorphism
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (e : (A.obj (0 : ℕ)).Obj)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) (m : ℕ)
    (h : ∀ M, IsWeakEquivalence
      (Limits.Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app M))
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Limits.Pi.lift fun β : Fin m =>
      ((nFoldLoopGamma n A e).map (SegalGamma.segalMorphism m β)).app K) :=
  isWeakEquivalence_pi_lift_iteratedLoopingMap_app n
    (fun β => (A ⋙ renumberFunctor n).map (SegalGamma.segalMorphism m β))
    (fun _ => objMap_map_gammaBase (A ⋙ renumberFunctor n) e _)
    (fun _ => kA _ _) (fun _ _ => kA _ _) (fun _ => h _) K

/-- The looping of a symmetric monoidal fold Segal space is symmetric monoidal (Example 3.10 of
Calaque and Scheimbauer): the `n`-fold looping of a symmetric monoidal (n+1)-fold Segal space
`A`, at the images of any object `e` of `A⟨0⟩`, is a symmetric monoidal Segal space. Its values
are Segal spaces and its Segal maps are levelwise weak homotopy equivalences. -/
theorem isSymmetricMonoidal_nFoldLoopGamma {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hA : IsSymmetricMonoidal A) (e : (A.obj (0 : ℕ)).Obj) :
    IsSymmetricMonoidal (nFoldLoopGamma n A e) :=
  hA.nFoldLoopGamma e

/-- A real example: the `n`-fold looping of the `Γ`-object of the (n+1)-fold bar construction of
a commutative monoid, a symmetric monoidal (n+1)-fold Segal space, is a symmetric monoidal Segal
space. -/
theorem isSymmetricMonoidal_nFoldLoopGamma_bar (M : Type u) [AddCommMonoid M] (n : ℕ)
    (e : (((barGamma (n + 1)).obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj) :
    IsSymmetricMonoidal (nFoldLoopGamma n ((barGamma (n + 1)).obj (AddCommMonCat.of M)) e) :=
  (isSymmetricMonoidal_barGamma M).nFoldLoopGamma e

/-- Remark 2.18 of Calaque and Scheimbauer for the `n`-fold looping: if a value `A⟨m⟩` is an
m'-hybrid (n+1)-fold Segal space, then the value at `⟨m⟩` of the `n`-fold looping of `A` is an
(m'-n)-hybrid Segal space. -/
theorem isHybrid_nFoldLoopGamma_obj {m' : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) (hA : IsHybrid m' (A.obj m)) :
    IsHybrid (m' - n) ((nFoldLoopGamma n A e).obj m) :=
  IsHybrid.nFoldLoopGamma_obj A e m hA

/-- Looping keeps completeness: if a value `A⟨m⟩` is a complete (n+1)-fold Segal space, then the
value at `⟨m⟩` of the `n`-fold looping of `A` is a complete Segal space. -/
theorem isCompleteNFoldSegal_nFoldLoopGamma_obj
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (e : (A.obj (0 : ℕ)).Obj)
    (m : SegalGamma) (hA : IsCompleteNFoldSegal (A.obj m)) :
    IsCompleteNFoldSegal ((nFoldLoopGamma n A e).obj m) := by
  have h := IsHybrid.nFoldLoopGamma_obj (m' := 0) A e m
    ⟨hA.1, hA.2.1, fun i _ => hA.2.2 i, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  exact ⟨h.1, h.2.1, fun i => h.2.2.1 i (by omega)⟩

end Monoidal

/-! ### Looping and completion -/

section Completion

/-- Looping commutes with completion (compare Lemma 2.22 of Calaque and Scheimbauer): if the
component at `⟨m⟩` of a map `Z` of `Γ`-objects exhibits `A'⟨m⟩` as a completion of `A⟨m⟩`, then
the component at `⟨m⟩` of the map that `Z` induces on `n`-fold loopings exhibits the value of
the looping of `A'` as a completion of the value of the looping of `A`: the first value is a
Segal space, the second a complete Segal space, and the map is a Dwyer–Kan equivalence. -/
theorem isCompletion_nFoldLoopGammaMap_app {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (Z : A ⟶ A') {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e')
    (m : SegalGamma) (hZ : IsCompletion (Z.app m)) :
    IsCompletion (X := (nFoldLoopGamma n A e).obj m) (Y := (nFoldLoopGamma n A' e').obj m)
      ((nFoldLoopGammaMap n Z h).app m) :=
  hZ.nFoldLoopGammaMap_app Z h m

end Completion

/-! ### The looping of a space -/

section Space

/-- Example 2.19 of Calaque and Scheimbauer for the one-fold looping: every value of the looping
of the constant `Γ`-object on a Kan complex `S`, viewed as a constant diagram in two
directions, is the space of loops of `S` at the base point `x`, the homotopy fibre product of
the point `x` with itself. There is a map from the constant diagram on that space to the value
at `⟨m⟩` that is a weak homotopy equivalence in every level. -/
theorem exists_isWeakEquivalence_loops_to_nFoldLoopGamma_one_const_obj (S : SSet.{u})
    [SSet.KanComplex S] (x : S _⦋0⦌) (m : SegalGamma) :
    ∃ φ : NUpleSimplicialSpace.const 1
          (hoPullback (SSet.const x : Δ[0] ⟶ S) (SSet.const x : Δ[0] ⟶ S)) ⟶
        (nFoldLoopGamma 1 ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const (1 + 1) S))
          x).obj m,
      ∀ k : Fin 1 → SimplexCategory, IsWeakEquivalence (φ.app (op k)) :=
  ⟨pathToHomSpaceConst 1 S x x, fun k => isWeakEquivalence_pathToHomSpaceConst_app 1 S x x (op k)⟩

end Space

/-! ### The choice of the base object -/

section Choice

/-- The `n`-fold looping does not depend on the base object within its path component. Let `A`
be a functor from `Γ` to (n+1)-uple simplicial spaces with Kan levels, and let `e`, `e'` be two
objects of `A⟨0⟩` in the same path component of the space of objects. Then the `n`-fold
loopings of `A` at `e` and at `e'` are joined by a span of maps of functors out of `Γ` that are
weak homotopy equivalences in every level of every value. -/
theorem exists_nFoldLoopGamma_span_of_π₀_mk_eq
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) {e e' : (A.obj (0 : ℕ)).Obj}
    (h : SSet.π₀.mk e = SSet.π₀.mk e') :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) (p : B ⟶ nFoldLoopGamma n A e)
      (q : B ⟶ nFoldLoopGamma n A e'),
      (∀ m K, IsWeakEquivalence ((p.app m).app K)) ∧
        ∀ m K, IsWeakEquivalence ((q.app m).app K) :=
  exists_nFoldLoopGamma_span A kA h

/-- Different choices of the unit give equivalent loopings (Example 3.10 of Calaque and
Scheimbauer): for a symmetric monoidal (n+1)-fold Segal space `A`, the `n`-fold loopings of `A`
at any two objects `e`, `e'` of `A⟨0⟩` are joined by a span of maps of functors out of `Γ` that
are weak homotopy equivalences in every level of every value. -/
theorem exists_nFoldLoopGamma_span_of_isSymmetricMonoidal
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidal A)
    (e e' : (A.obj (0 : ℕ)).Obj) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) (p : B ⟶ nFoldLoopGamma n A e)
      (q : B ⟶ nFoldLoopGamma n A e'),
      (∀ m K, IsWeakEquivalence ((p.app m).app K)) ∧
        ∀ m K, IsWeakEquivalence ((q.app m).app K) :=
  exists_nFoldLoopGamma_span A (fun m M => (hA.1 m).1.kanComplex_obj (Fin.last _) M.unop)
    (hA.π₀_mk_obj_zero_eq e e')

/-- The base object matters outside its path component: for the constant `Γ`-object on the
nerve of the disjoint union of the group `ℤˣ` and a point, made constant in a second direction,
the looping at the object of the group has two objects in every value. -/
theorem card_obj_nFoldLoopGamma_one_nerve_sum_inl (m : SegalGamma) :
    Nat.card ((nFoldLoopGamma 1
      (((Functor.const SegalGamma).obj (nerve (SingleObj ℤˣ ⊕ Discrete PUnit.{1})) ⋙
        discreteSpace) ⋙ extensionFunctor 1)
      (nerveEquiv.symm (Sum.inl (SingleObj.star ℤˣ)))).obj m).Obj = 2 :=
  (card_obj_nFoldLoopGamma_one_nerve (C := SingleObj ℤˣ ⊕ Discrete PUnit.{1})
    (Sum.inl (SingleObj.star ℤˣ)) m).trans
    ((Nat.card_congr (Equiv.ulift (α := ℤˣ))).trans
      ((Nat.card_eq_fintype_card (α := ℤˣ)).trans Fintype.card_units_int))

/-- The base object matters outside its path component: for the same `Γ`-object the looping at
the point has one object in every value, against two at the object of the group. -/
theorem card_obj_nFoldLoopGamma_one_nerve_sum_inr (m : SegalGamma) :
    Nat.card ((nFoldLoopGamma 1
      (((Functor.const SegalGamma).obj (nerve (SingleObj ℤˣ ⊕ Discrete PUnit.{1})) ⋙
        discreteSpace) ⋙ extensionFunctor 1)
      (nerveEquiv.symm (Sum.inr (Discrete.mk PUnit.unit)))).obj m).Obj = 1 :=
  (card_obj_nFoldLoopGamma_one_nerve (C := SingleObj ℤˣ ⊕ Discrete PUnit.{1})
    (Sum.inr (Discrete.mk PUnit.unit)) m).trans
    (Nat.card_eq_one_iff_unique.2
      ⟨(inferInstance : Subsingleton
          (ULift.{0} ((Discrete.mk PUnit.unit : Discrete PUnit.{1}) ⟶ Discrete.mk PUnit.unit))),
        ⟨𝟙 _⟩⟩)

end Choice

end HigherCat.NFoldLoopingSanity
