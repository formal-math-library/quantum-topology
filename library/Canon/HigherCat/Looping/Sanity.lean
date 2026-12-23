import Canon.HigherCat.Looping
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.LoopingCell
import Canon.Lemmas.HigherCat.LoopingHybrid
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.PathHom
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Sums.Basic
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Tests for iterated loopings
-/

namespace HigherCat

namespace LoopingSanity

universe v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### The recursion -/

/-- Looping no times returns the space. -/
theorem iteratedLooping_zero {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (x : X.Obj) :
    iteratedLooping 0 (n := n) X x = X :=
  rfl

/-- Looping once gives the space of arrows from the base object to itself. -/
theorem iteratedLooping_one {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) :
    iteratedLooping 1 X x = X.homSpace x x :=
  rfl

/-- Looping twice gives the arrows from the identity arrow of the base object to itself, in the
space of arrows from the base object to itself. -/
theorem iteratedLooping_two {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2)) (x : X.Obj) :
    iteratedLooping 2 X x = (X.homSpace x x).homSpace (X.idHom x) (X.idHom x) :=
  rfl

/-- A multi-simplicial space with any number of directions and an object in it. -/
abbrev PointedSpace : Type (u + 1) :=
  Σ n : ℕ, Σ X : NUpleSimplicialSpace.{u} n, X.Obj

/-- One looping of a pointed space: the space of arrows from the base object to itself, pointed
by the identity arrow. A space without directions is left as it is. -/
noncomputable def loopOnce : PointedSpace.{u} → PointedSpace.{u}
  | ⟨0, X, x⟩ => ⟨0, X, x⟩
  | ⟨n + 1, X, x⟩ => ⟨n, X.homSpace x x, X.idHom x⟩

/-- The base object of the iterated looping: the iterated identity arrow of the base object. -/
noncomputable def iteratedIdHom :
    (k : ℕ) → {n : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) → (x : X.Obj) →
      (iteratedLooping k X x).Obj
  | 0, _, _, x => x
  | k + 1, _, X, x => iteratedIdHom k (X.homSpace x x) (X.idHom x)

/-- The `k`-fold looping, with the iterated identity as base object, is the `k`-th iterate of
the looping of pointed spaces. -/
theorem sigma_iteratedLooping :
    ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k)) (x : X.Obj),
      (⟨n, iteratedLooping k X x, iteratedIdHom k X x⟩ : PointedSpace.{u}) =
        loopOnce^[k] ⟨n + k, X, x⟩
  | 0, _, _, _ => rfl
  | k + 1, _, X, x => sigma_iteratedLooping k (X.homSpace x x) (X.idHom x)

/-- The `(k+1)`-fold looping is the looping of the `k`-fold looping at its base object: if the
`k`-fold looping of `X` at `x` is the space `Y` pointed by `y`, then the `(k+1)`-fold looping is
the space of arrows from `y` to `y` in `Y`, pointed by the identity arrow of `y`. -/
theorem sigma_iteratedLooping_succ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + (k + 1)))
    (x : X.Obj) (Y : NUpleSimplicialSpace.{u} (n + 1)) (y : Y.Obj)
    (h : loopOnce^[k] (⟨n + (k + 1), X, x⟩ : PointedSpace.{u}) = ⟨n + 1, Y, y⟩) :
    (⟨n, iteratedLooping (k + 1) X x, iteratedIdHom (k + 1) X x⟩ : PointedSpace.{u}) =
      ⟨n, Y.homSpace y y, Y.idHom y⟩ := by
  rw [sigma_iteratedLooping (k + 1) X x]
  exact (Function.iterate_succ_apply' loopOnce k _).trans (congrArg loopOnce h)

/-! ### One looping: arrows from the base object to itself -/

section Once

variable {n : ℕ}

/-- The objects of the looping of `X` at `x` are the arrows from `x` to `x`: the identity
bijection. -/
def loopingObjEquiv (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) :
    (iteratedLooping 1 X x).Obj ≃ (X.homSpace x x).Obj :=
  Equiv.refl _

/-- The base object of the looping at `x` is the identity arrow of `x`. -/
theorem loopingObjEquiv_iteratedIdHom (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) :
    loopingObjEquiv X x (iteratedIdHom 1 X x) = X.idHom x :=
  rfl

end Once

/-! ### The looping of the nerve of a category -/

section Nerve

variable {C : Type u} [Category.{v} C]

/-- The bijection between the objects of the looping of the nerve of a category at an object `x`
and the endomorphisms of `x`. -/
noncomputable def loopingNerveEquiv (x : C) :
    (iteratedLooping 1 (n := 0) (discreteSpace.obj (nerve C)) (nerveEquiv.symm x)).Obj ≃
      (x ⟶ x) :=
  (loopingObjEquiv (n := 0) (discreteSpace.obj (nerve C)) (nerveEquiv.symm x)).trans
    (discreteSpace.nerveHomEquiv x x)

/-- The base object of the looping of the nerve of a category at `x` is the identity of `x`. -/
theorem loopingNerveEquiv_iteratedIdHom (x : C) :
    loopingNerveEquiv x
        (iteratedIdHom 1 (n := 0) (discreteSpace.obj (nerve C)) (nerveEquiv.symm x)) = 𝟙 x :=
  (congrArg (discreteSpace.nerveHomEquiv x x)
    (loopingObjEquiv_iteratedIdHom (n := 0) (discreteSpace.obj (nerve C))
      (nerveEquiv.symm x))).trans (discreteSpace.nerveHomEquiv_idHom x)

/-- The looping of the nerve of a category at an object `x` has as many objects as `x` has
endomorphisms. -/
theorem card_obj_looping_nerve (x : C) :
    Nat.card (iteratedLooping 1 (n := 0) (discreteSpace.obj (nerve C)) (nerveEquiv.symm x)).Obj =
      Nat.card (x ⟶ x) :=
  Nat.card_congr (loopingNerveEquiv x)

/-- The looping of the nerve of the group `ℤˣ`, a category with one object, has exactly two
objects. -/
theorem card_obj_looping_nerve_units :
    Nat.card (iteratedLooping 1 (n := 0) (discreteSpace.obj (nerve (SingleObj ℤˣ)))
      (nerveEquiv.symm (SingleObj.star ℤˣ))).Obj = 2 :=
  (card_obj_looping_nerve (SingleObj.star ℤˣ)).trans
    ((Nat.card_eq_fintype_card (α := ℤˣ)).trans Fintype.card_units_int)

/-- In the nerve of the order `0 < 1` the looping at `0` has exactly one object, although the
nerve has three arrows: the arrow from `0` to `1` and the identity of `1` are not arrows from
`0` to `0`. -/
theorem card_obj_looping_nerve_fin_two :
    Nat.card (iteratedLooping 1 (n := 0) (discreteSpace.obj (nerve (Fin 2)))
      (nerveEquiv.symm 0)).Obj = 1 :=
  (card_obj_looping_nerve (0 : Fin 2)).trans
    (Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨𝟙 0⟩⟩)

/-- The base object matters: in the disjoint union of the group `ℤˣ` and a point, the looping at
the object of the group has two objects. -/
theorem card_obj_looping_nerve_sum_inl :
    Nat.card (iteratedLooping 1 (n := 0)
      (discreteSpace.obj (nerve (SingleObj ℤˣ ⊕ Discrete PUnit.{1})))
      (nerveEquiv.symm (Sum.inl (SingleObj.star ℤˣ)))).Obj = 2 :=
  (card_obj_looping_nerve (C := SingleObj ℤˣ ⊕ Discrete PUnit.{1})
    (Sum.inl (SingleObj.star ℤˣ))).trans
    ((Nat.card_congr (Equiv.ulift (α := ℤˣ))).trans
      ((Nat.card_eq_fintype_card (α := ℤˣ)).trans Fintype.card_units_int))

/-- The base object matters: in the disjoint union of the group `ℤˣ` and a point, the looping at
the point has one object. -/
theorem card_obj_looping_nerve_sum_inr :
    Nat.card (iteratedLooping 1 (n := 0)
      (discreteSpace.obj (nerve (SingleObj ℤˣ ⊕ Discrete PUnit.{1})))
      (nerveEquiv.symm (Sum.inr (Discrete.mk PUnit.unit)))).Obj = 1 :=
  (card_obj_looping_nerve (C := SingleObj ℤˣ ⊕ Discrete PUnit.{1})
    (Sum.inr (Discrete.mk PUnit.unit))).trans
    (Nat.card_eq_one_iff_unique.2
      ⟨(inferInstance : Subsingleton
          (ULift.{0} ((Discrete.mk PUnit.unit : Discrete PUnit.{1}) ⟶ Discrete.mk PUnit.unit))),
        ⟨𝟙 _⟩⟩)

end Nerve

/-! ### The cell under a point of a looping -/

section Cell

variable {C : Type u} [Category.{v} C]

/-- Under a point of the space itself lies that point. -/
theorem toCell_zero {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (x : X.Obj)
    (K : Fin n → SimplexCategory) : iteratedLooping.toCell 0 (n := n) X x K = 𝟙 _ :=
  rfl

/-- The cell under an object of the looping of a simplicial set with discrete levels is the
underlying edge of the arrow. -/
theorem toCell_discreteSpace (N : SSet.{u}) (x : N _⦋0⦌)
    (u : (iteratedLooping 1 (n := 0) (discreteSpace.obj N) x).Obj) :
    (iteratedLooping.toCell 1 (n := 0) (discreteSpace.obj N) x (zeroIndex 0)).app (op ⦋0⦌) u =
      discreteSpace.homEdge N x x (loopingObjEquiv (n := 0) (discreteSpace.obj N) x u) :=
  rfl

/-- The cell under an object of the looping of the nerve of a category at `x` is the
corresponding endomorphism of `x`, as a chain of one morphism. -/
theorem toCell_nerve (x : C)
    (u : (iteratedLooping 1 (n := 0) (discreteSpace.obj (nerve C)) (nerveEquiv.symm x)).Obj) :
    (iteratedLooping.toCell 1 (n := 0) (discreteSpace.obj (nerve C)) (nerveEquiv.symm x)
      (zeroIndex 0)).app (op ⦋0⦌) u = ComposableArrows.mk₁ (loopingNerveEquiv x u) :=
  (toCell_discreteSpace (nerve C) (nerveEquiv.symm x) u).trans
    (congrArg SSet.Edge.edge (discreteSpace.homObjEquiv_eq_edgeMk
      (loopingObjEquiv (n := 0) (discreteSpace.obj (nerve C)) (nerveEquiv.symm x) u)))

/-- The cell under the base object of the looping of the nerve of a category at `x` is the
identity of `x`. -/
theorem toCell_nerve_iteratedIdHom (x : C) :
    (iteratedLooping.toCell 1 (n := 0) (discreteSpace.obj (nerve C)) (nerveEquiv.symm x)
      (zeroIndex 0)).app (op ⦋0⦌)
        (iteratedIdHom 1 (n := 0) (discreteSpace.obj (nerve C)) (nerveEquiv.symm x)) =
      ComposableArrows.mk₁ (𝟙 x) :=
  (toCell_nerve x _).trans (congrArg ComposableArrows.mk₁ (loopingNerveEquiv_iteratedIdHom x))

/-- Two objects of the looping of the nerve of a category with the same cell are equal: passing
to the cell forgets only the paths of the homotopy fibre, which are constant here. -/
theorem toCell_nerve_injective (x : C) :
    Function.Injective fun u : (iteratedLooping 1 (n := 0) (discreteSpace.obj (nerve C))
        (nerveEquiv.symm x)).Obj =>
      (iteratedLooping.toCell 1 (n := 0) (discreteSpace.obj (nerve C)) (nerveEquiv.symm x)
        (zeroIndex 0)).app (op ⦋0⦌) u := by
  intro u v h
  have h' : ComposableArrows.mk₁ (loopingNerveEquiv x u) =
      ComposableArrows.mk₁ (loopingNerveEquiv x v) :=
    (toCell_nerve x u).symm.trans (h.trans (toCell_nerve x v))
  have e : nerve.edgeMk (loopingNerveEquiv x u) = nerve.edgeMk (loopingNerveEquiv x v) :=
    SSet.Edge.ext h'
  apply (loopingNerveEquiv x).injective
  rw [← nerve.homEquiv_edgeMk (loopingNerveEquiv x u), e, nerve.homEquiv_edgeMk]

end Cell

/-! ### Iterated loopings of spaces with discrete levels: the bar construction -/

section Iterated

/-- Two points of an iterated looping of a space whose levels have only constant paths that lie
over the same cell are equal: passing to the cell forgets only constant paths. -/
theorem toCell_app_injective :
    ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k)),
      (∀ K, HasConstantPaths (X.obj K)) → ∀ (x : X.Obj) (K : Fin n → SimplexCategory),
        Function.Injective ((iteratedLooping.toCell k X x K).app (op ⦋0⦌))
  | 0, _, _, _, _, _ => fun _ _ h => h
  | k + 1, _, X, hX, x, K => by
      have h₁ := toCell_app_injective k (X.homSpace x x) (hasConstantPaths_homSpace X hX x x)
        (X.idHom x) K
      have h₂ : Function.Injective ((hoPullback.fst _ _ :
          (X.homSpace x x).obj (op (loopIndex k K)) ⟶ _).app (op ⦋0⦌)) :=
        hoPullback.fst_app_injective ((hX _).tensor (hX _)) _ _
      exact h₂.comp h₁

/-- Every cell is the cell under a point of the iterated looping, in a space whose levels have
only constant paths and have a single vertex as soon as one of the first `k` entries of the
multi-index, those of the directions that are looped, is `0`. -/
theorem toCell_app_surjective :
    ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k)),
      (∀ K, HasConstantPaths (X.obj K)) →
      (∀ M : Fin (n + k) → SimplexCategory, (∃ i : Fin (n + k), (i : ℕ) < k ∧ (M i).len = 0) →
        Subsingleton ((X.obj (op M)) _⦋0⦌)) →
      ∀ (x : X.Obj) (K : Fin n → SimplexCategory),
        Function.Surjective ((iteratedLooping.toCell k X x K).app (op ⦋0⦌))
  | 0, _, _, _, _, _, _ => fun c => ⟨c, rfl⟩
  | k + 1, n, X, hX, hS, x, K => by
      intro c
      have hS' : ∀ M : Fin (n + k) → SimplexCategory,
          (∃ i : Fin (n + k), (i : ℕ) < k ∧ (M i).len = 0) →
          Subsingleton (((X.homSpace x x).obj (op M)) _⦋0⦌) := by
        rintro M ⟨i, hik, hi⟩
        have hs : Subsingleton ((X.obj (op ((consFunctor (n + k)).obj (⦋1⦌, M)))) _⦋0⦌) :=
          hS _ ⟨i.succ, Nat.succ_lt_succ hik, hi⟩
        have hinj : Function.Injective ((hoPullback.fst _ _ :
            (X.homSpace x x).obj (op M) ⟶ _).app (op ⦋0⦌)) :=
          hoPullback.fst_app_injective ((hX _).tensor (hX _)) _ _
        exact ⟨fun a b => hinj (hs.elim _ _)⟩
      have hs₀ : Subsingleton
          ((X.obj (op ((consFunctor (n + k)).obj (⦋0⦌, loopIndex k K)))) _⦋0⦌) :=
        hS _ ⟨0, Nat.succ_pos k, rfl⟩
      obtain ⟨p, hp⟩ := hoPullback.exists_fst_app_eq
        ((CartesianMonoidalCategory.lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (loopIndex k K)))
        ((CartesianMonoidalCategory.lift (X.objPoint x) (X.objPoint x)).app
          (op (loopIndex k K))) c
        (Prod.ext (hs₀.elim _ _) (hs₀.elim _ _))
      obtain ⟨u, hu⟩ := toCell_app_surjective k (X.homSpace x x)
        (hasConstantPaths_homSpace X hX x x) hS' (X.idHom x) K p
      exact ⟨u, (congrArg _ hu).trans hp⟩

/-- The looping of a set, regarded as a simplicial space that is constant with discrete levels,
has exactly one object: in a discrete space the only path from a point to itself is the constant
one. -/
theorem card_obj_looping_const_discrete (S : Type u) (x : S) :
    Nat.card (iteratedLooping 1 (n := 0) (NUpleSimplicialSpace.const (0 + 1) (discrete.obj S))
      x).Obj = 1 := by
  have hX : ∀ K, HasConstantPaths
      ((NUpleSimplicialSpace.const (0 + 1) (discrete.obj S)).obj K) :=
    fun _ => hasConstantPaths_discrete S
  have hcell : ∀ u : (iteratedLooping 1 (n := 0)
      (NUpleSimplicialSpace.const (0 + 1) (discrete.obj S)) x).Obj,
      (iteratedLooping.toCell 1 (n := 0) (NUpleSimplicialSpace.const (0 + 1) (discrete.obj S))
        x (zeroIndex 0)).app (op ⦋0⦌) u = x := by
    intro u
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) u)
      (((hasConstantPaths_discrete S).tensor (hasConstantPaths_discrete S)).hoPullback_condition
        ((CartesianMonoidalCategory.lift
          ((NUpleSimplicialSpace.const (0 + 1) (discrete.obj S)).curry.map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ((NUpleSimplicialSpace.const (0 + 1) (discrete.obj S)).curry.map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 0)))
        ((CartesianMonoidalCategory.lift
          ((NUpleSimplicialSpace.const (0 + 1) (discrete.obj S)).objPoint x)
          ((NUpleSimplicialSpace.const (0 + 1) (discrete.obj S)).objPoint x)).app
            (op (zeroIndex 0))))
    exact congrArg Prod.fst h
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun u v => ?_⟩,
    ⟨iteratedIdHom 1 (n := 0) (NUpleSimplicialSpace.const (0 + 1) (discrete.obj S)) x⟩⟩
  exact toCell_app_injective 1 (n := 0) _ hX x (zeroIndex 0) ((hcell u).trans (hcell v).symm)

end Iterated

section Bar

variable (A : Type u) [AddCommMonoid A]

/-- Putting `k` entries `⦋1⦌` in front of a multi-index all of whose entries are `⦋1⦌` gives the
multi-index all of whose entries are `⦋1⦌`. -/
theorem loopIndex_eq_one :
    ∀ (k : ℕ) {n : ℕ} (K : Fin n → SimplexCategory), (∀ j, K j = ⦋1⦌) →
      loopIndex k K = fun _ => ⦋1⦌
  | 0, _, _, hK => funext hK
  | k + 1, _, K, hK => by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact congrFun (loopIndex_eq_one k K hK) j

/-- The entries of a multi-index are still entries after putting `k` entries in front of it. -/
theorem exists_loopIndex_eq :
    ∀ (k : ℕ) {n : ℕ} (K : Fin n → SimplexCategory) (j : Fin n),
      ∃ i : Fin (n + k), loopIndex k K i = K j
  | 0, _, _, j => ⟨j, rfl⟩
  | k + 1, _, K, j => by
      obtain ⟨i, hi⟩ := exists_loopIndex_eq k K j
      exact ⟨i.succ, hi⟩

/-- On a grid with one cell the box functions are determined by their value on the pair of
opposite corners, and every element is such a value. -/
theorem barSet_corner_bijective {k : ℕ} {m : Fin k → SimplexCategory} (hm : m = fun _ => ⦋1⦌) :
    Function.Bijective
      fun f : (barSet k A).obj (op m) => f.1 (fun _ => 0) (fun _ => Fin.last _) := by
  subst hm
  exact (barSet.cubeEquiv A).bijective

/-- The cell under a vertex is a bijection from the vertices of each level `K` of the `k`-fold
looping of the `(n + k)`-fold bar construction of a commutative monoid onto the level
`(1, …, 1, K)` of the bar construction. -/
theorem toCell_app_bijective_bar (k : ℕ) {n : ℕ} (x : (bar (n + k) A).Obj)
    (K : Fin n → SimplexCategory) :
    Function.Bijective ((iteratedLooping.toCell k (bar (n + k) A) x K).app (op ⦋0⦌)) :=
  ⟨toCell_app_injective k (bar (n + k) A) (fun _ => hasConstantPaths_discrete _) x K,
    toCell_app_surjective k (bar (n + k) A) (fun _ => hasConstantPaths_discrete _)
      (fun _ ⟨_, _, hi⟩ => ⟨fun a b => (barSet.eq_zero_of_len_eq_zero hi a).trans
        (barSet.eq_zero_of_len_eq_zero hi b).symm⟩) x K⟩

/-- The label of an object of the `k`-fold looping of the `k`-fold bar construction of a
commutative monoid: the label of the cell under it, its value on the pair of opposite corners of
the cube. -/
noncomputable def barLoopingLabel (k : ℕ) (x : (bar (0 + k) A).Obj)
    (u : (iteratedLooping k (n := 0) (bar (0 + k) A) x).Obj) : A :=
  (show (barSet (0 + k) A).obj (op (loopIndex k (zeroIndex 0))) from
    (iteratedLooping.toCell k (n := 0) (bar (0 + k) A) x (zeroIndex 0)).app (op ⦋0⦌) u).1
    (fun _ => 0) (fun _ => Fin.last _)

/-- The `k`-fold looping of the `k`-fold bar construction of a commutative monoid `A` is `A`:
its objects correspond to the elements of `A` by their labels. -/
theorem barLoopingLabel_bijective (k : ℕ) (x : (bar (0 + k) A).Obj) :
    Function.Bijective (barLoopingLabel A k x) :=
  (barSet_corner_bijective A (loopIndex_eq_one k (zeroIndex 0) fun j => j.elim0)).comp
    (toCell_app_bijective_bar A k x (zeroIndex 0))

/-- The `k`-fold looping of the `k`-fold bar construction of a finite commutative monoid has as
many objects as the monoid has elements. -/
theorem card_obj_looping_bar (k : ℕ) (x : (bar (0 + k) A).Obj) :
    Nat.card (iteratedLooping k (n := 0) (bar (0 + k) A) x).Obj = Nat.card A :=
  Nat.card_eq_of_bijective _ (barLoopingLabel_bijective A k x)

/-- The `2`-fold looping of the `2`-fold bar construction of the cyclic group of order `3` has
exactly three objects. -/
theorem card_obj_looping_two_bar_zmod_three (x : (bar (0 + 2) (ZMod 3)).Obj) :
    Nat.card (iteratedLooping 2 (n := 0) (bar (0 + 2) (ZMod 3)) x).Obj = 3 :=
  (card_obj_looping_bar (ZMod 3) 2 x).trans (Nat.card_zmod 3)

/-- With one direction left, the `k`-fold looping of the `(1 + k)`-fold bar construction of a
commutative monoid has exactly one object. -/
theorem card_obj_looping_bar_succ (k : ℕ) (x : (bar (1 + k) A).Obj) :
    Nat.card (iteratedLooping k (n := 1) (bar (1 + k) A) x).Obj = 1 := by
  obtain ⟨i, hi⟩ := exists_loopIndex_eq k (zeroIndex 1) 0
  have hlen : (loopIndex k (zeroIndex 1) i).len = 0 := by
    rw [hi]
  refine (Nat.card_eq_of_bijective _ (toCell_app_bijective_bar A k x (zeroIndex 1))).trans ?_
  exact Nat.card_eq_one_iff_unique.2
    ⟨⟨fun a b => (barSet.eq_zero_of_len_eq_zero hlen a).trans
      (barSet.eq_zero_of_len_eq_zero hlen b).symm⟩, ⟨barSet.zero A _⟩⟩

/-- With one direction left, the `k`-fold looping of the `(1 + k)`-fold bar construction of a
commutative monoid has as many arrows, the vertices of its level `(1)`, as the monoid has
elements: looping the `(1 + k)`-fold bar construction `k` times gives the bar construction. -/
theorem card_arrows_looping_bar_succ (k : ℕ) (x : (bar (1 + k) A).Obj) :
    Nat.card (((iteratedLooping k (n := 1) (bar (1 + k) A) x).obj (op fun _ => ⦋1⦌)) _⦋0⦌) =
      Nat.card A :=
  (Nat.card_eq_of_bijective _ (toCell_app_bijective_bar A k x fun _ => ⦋1⦌)).trans
    (Nat.card_eq_of_bijective _
      (barSet_corner_bijective A (loopIndex_eq_one k (fun _ : Fin 1 => ⦋1⦌) fun _ => rfl)))

end Bar

/-! ### The direction of the looping -/

section Direction

variable {C : Type u} [Category.{v} C]

/-- The cell under a vertex of the level `K` of the looping of `(a, b) ↦ N_a`, a simplicial set
`N` with discrete levels placed in the first direction and extended by a constant second
direction, is an edge of `N` from the base vertex to itself. -/
theorem toCell_extension_ends (N : SSet.{u}) (x : N _⦋0⦌) (K : Fin 1 → SimplexCategory)
    (u : ((iteratedLooping 1 (n := 1) (discreteSpace.obj N).extension x).obj (op K)) _⦋0⦌) :
    N.δ 1 ((iteratedLooping.toCell 1 (n := 1) (discreteSpace.obj N).extension x K).app
        (op ⦋0⦌) u) = x ∧
      N.δ 0 ((iteratedLooping.toCell 1 (n := 1) (discreteSpace.obj N).extension x K).app
        (op ⦋0⦌) u) = x := by
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) u)
    (((hasConstantPaths_discrete _).tensor (hasConstantPaths_discrete _)).hoPullback_condition
      ((CartesianMonoidalCategory.lift
        ((discreteSpace.obj N).extension.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((discreteSpace.obj N).extension.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
          (op K))
      ((CartesianMonoidalCategory.lift
        ((discreteSpace.obj N).extension.objPoint x)
        ((discreteSpace.obj N).extension.objPoint x)).app (op K)))
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
  have hx : N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := by
    rw [SimplexCategory.const_eq_id]
    simp
  constructor
  · have h₁ : N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
        ((iteratedLooping.toCell 1 (n := 1) (discreteSpace.obj N).extension x K).app
          (op ⦋0⦌) u) = N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x := congrArg Prod.fst h
    rw [e₁, hx] at h₁
    exact h₁
  · have h₀ : N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
        ((iteratedLooping.toCell 1 (n := 1) (discreteSpace.obj N).extension x K).app
          (op ⦋0⦌) u) = N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x := congrArg Prod.snd h
    rw [e₀, hx] at h₀
    exact h₀

/-- The vertices of every level `K` of the looping of `(a, b) ↦ N_a` correspond to the edges of
`N` from the base vertex to itself, by the cells under them. -/
noncomputable def loopingExtensionEquiv (N : SSet.{u}) (x : N _⦋0⦌)
    (K : Fin 1 → SimplexCategory) :
    ((iteratedLooping 1 (n := 1) (discreteSpace.obj N).extension x).obj (op K)) _⦋0⦌ ≃
      N.Edge x x :=
  Equiv.ofBijective
    (fun u => SSet.Edge.mk _ (toCell_extension_ends N x K u).1 (toCell_extension_ends N x K u).2)
    ⟨fun u v h => toCell_app_injective 1 (n := 1) (discreteSpace.obj N).extension
        (fun _ => hasConstantPaths_discrete _) x K (congrArg SSet.Edge.edge h),
      fun e => by
        have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
        have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
        have hx : N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := by
          rw [SimplexCategory.const_eq_id]
          simp
        have h₁ : N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge =
            N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x := by
          rw [e₁, hx]
          exact e.src_eq
        have h₀ : N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge =
            N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x := by
          rw [e₀, hx]
          exact e.tgt_eq
        obtain ⟨p, hp⟩ := hoPullback.exists_fst_app_eq
          ((CartesianMonoidalCategory.lift
            ((discreteSpace.obj N).extension.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            ((discreteSpace.obj N).extension.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
              (op K))
          ((CartesianMonoidalCategory.lift
            ((discreteSpace.obj N).extension.objPoint x)
            ((discreteSpace.obj N).extension.objPoint x)).app (op K)) e.edge
          (Prod.ext h₁ h₀)
        exact ⟨p, SSet.Edge.ext hp⟩⟩

/-- The edge of a vertex of a level of the looping of `(a, b) ↦ N_a` is the cell under it, in the
level `(1, K)`. -/
theorem loopingExtensionEquiv_edge (N : SSet.{u}) (x : N _⦋0⦌) (K : Fin 1 → SimplexCategory)
    (u : ((iteratedLooping 1 (n := 1) (discreteSpace.obj N).extension x).obj (op K)) _⦋0⦌) :
    (loopingExtensionEquiv N x K u).edge =
      (iteratedLooping.toCell 1 (n := 1) (discreteSpace.obj N).extension x K).app (op ⦋0⦌) u :=
  rfl

/-- The looping goes in the first direction: for `(a, b) ↦ N(C)_a`, the nerve of a category
placed in the first direction, the vertices of every level of the looping at an object `x`
correspond to the endomorphisms of `x`. -/
noncomputable def loopingExtensionNerveEquiv (x : C) (K : Fin 1 → SimplexCategory) :
    ((iteratedLooping 1 (n := 1) (discreteSpace.obj (nerve C)).extension
      (nerveEquiv.symm x)).obj (op K)) _⦋0⦌ ≃ (x ⟶ x) :=
  (loopingExtensionEquiv (nerve C) (nerveEquiv.symm x) K).trans nerve.homEquiv

/-- For the nerve of a category placed in the first direction, the cell under a vertex of the
level `K` of the looping is the corresponding endomorphism, a chain of one morphism in the level
`(1, K)`. -/
theorem toCell_extension_nerve (x : C) (K : Fin 1 → SimplexCategory)
    (u : ((iteratedLooping 1 (n := 1) (discreteSpace.obj (nerve C)).extension
      (nerveEquiv.symm x)).obj (op K)) _⦋0⦌) :
    (iteratedLooping.toCell 1 (n := 1) (discreteSpace.obj (nerve C)).extension
      (nerveEquiv.symm x) K).app (op ⦋0⦌) u =
      ComposableArrows.mk₁ (loopingExtensionNerveEquiv x K u) := by
  have h : nerve.edgeMk (loopingExtensionNerveEquiv x K u) =
      loopingExtensionEquiv (nerve C) (nerveEquiv.symm x) K u :=
    nerve.homEquiv.injective (nerve.homEquiv_edgeMk _)
  exact (congrArg SSet.Edge.edge h).symm

/-- For the group `ℤˣ` placed in the first direction, every level of the looping has exactly
two vertices. -/
theorem card_looping_extension_nerve_units (K : Fin 1 → SimplexCategory) :
    Nat.card (((iteratedLooping 1 (n := 1) (discreteSpace.obj (nerve (SingleObj ℤˣ))).extension
      (nerveEquiv.symm (SingleObj.star ℤˣ))).obj (op K)) _⦋0⦌) = 2 :=
  (Nat.card_congr (loopingExtensionNerveEquiv (SingleObj.star ℤˣ) K)).trans
    ((Nat.card_eq_fintype_card (α := ℤˣ)).trans Fintype.card_units_int)

/-- The second direction is not looped: for `(a, b) ↦ N_b`, a simplicial set with discrete
levels placed in the second direction and constant in the first, every level of the looping has
exactly one vertex, whatever the edges of `N`. -/
theorem card_looping_vertical (N : SSet.{u}) (x : N _⦋0⦌) (K : Fin 1 → SimplexCategory) :
    Nat.card (((iteratedLooping 1 (n := 1) (vertical (N ⋙ discrete)) x).obj (op K)) _⦋0⦌) =
      1 := by
  have hX : ∀ M, HasConstantPaths ((vertical (N ⋙ discrete)).obj M) :=
    fun _ => hasConstantPaths_discrete _
  have hcell : ∀ u : ((iteratedLooping 1 (n := 1) (vertical (N ⋙ discrete)) x).obj (op K)) _⦋0⦌,
      (iteratedLooping.toCell 1 (n := 1) (vertical (N ⋙ discrete)) x K).app (op ⦋0⦌) u =
        N.map ((K 0).const ⦋0⦌ 0).op x := by
    intro u
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) u)
      (((hasConstantPaths_discrete _).tensor (hasConstantPaths_discrete _)).hoPullback_condition
        ((CartesianMonoidalCategory.lift
          ((vertical (N ⋙ discrete)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ((vertical (N ⋙ discrete)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op K))
        ((CartesianMonoidalCategory.lift
          ((vertical (N ⋙ discrete)).objPoint x)
          ((vertical (N ⋙ discrete)).objPoint x)).app (op K)))
    have hid : ∀ c : N.obj (op (K 0)), N.map (𝟙 (K 0)).op c = c := fun c => by
      rw [op_id, N.map_id]
      rfl
    exact (hid _).symm.trans (congrArg Prod.fst h)
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun u v => ?_⟩,
    ⟨((iteratedLooping 1 (n := 1) (vertical (N ⋙ discrete)) x).map (toZero K).op).app (op ⦋0⦌)
      (iteratedIdHom 1 (n := 1) (vertical (N ⋙ discrete)) x)⟩⟩
  exact toCell_app_injective 1 (n := 1) _ hX x K ((hcell u).trans (hcell v).symm)

/-- In particular the group `ℤˣ` placed in the second direction has a looping with one object,
against two when it is placed in the first direction. -/
theorem card_obj_looping_vertical_nerve_units :
    Nat.card (iteratedLooping 1 (n := 1) (vertical (nerve (SingleObj ℤˣ) ⋙ discrete))
      (nerveEquiv.symm (SingleObj.star ℤˣ))).Obj = 1 :=
  card_looping_vertical (nerve (SingleObj ℤˣ)) (nerveEquiv.symm (SingleObj.star ℤˣ))
    (zeroIndex 1)

end Direction

/-! ### Loopings of fold Segal spaces -/

/-- The looping of a fold Segal space is a fold Segal space, "the (n-1)-fold Segal space" of
Definition 2.20 of the source: the `k`-fold looping of an (n+k)-fold Segal space at an object is
an n-fold Segal space. -/
theorem isNFoldSegal_iteratedLooping (k : ℕ) {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)}
    (hX : IsNFoldSegal X) (x : X.Obj) : IsNFoldSegal (iteratedLooping k X x) :=
  IsNFoldSegal.iteratedLooping k hX x

/-- Remark 2.18 of the source, for loopings: the `k`-fold looping of an m-hybrid (n+k)-fold
Segal space at an object is an (m-k)-hybrid n-fold Segal space. In particular the loopings of a
complete fold Segal space, the case `m = 0`, are complete. -/
theorem isHybrid_iteratedLooping (k : ℕ) {n m : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)}
    (hX : IsHybrid m X) (x : X.Obj) : IsHybrid (m - k) (iteratedLooping k X x) :=
  IsHybrid.iteratedLooping k hX x

/-- The loopings of the iterated bar construction of a commutative monoid are an example: the
`k`-fold looping of the (n+k)-fold bar construction is m-hybrid for every `m ≥ n`. -/
theorem isHybrid_iteratedLooping_bar (A : Type u) [AddCommMonoid A] (k : ℕ) {n m : ℕ}
    (hm : n ≤ m) (x : (bar (n + k) A).Obj) :
    IsHybrid m (iteratedLooping k (bar (n + k) A) x) := by
  have h : IsHybrid (m + k) (bar (n + k) A) :=
    ⟨bar_isNFoldSegal A, bar_kanComplex A, fun i hi => absurd i.2 (by omega),
      fun j _ => SatisfiesSC.of_iso fun y => ⟨PUnit, ⟨bar_freeze_iso A j y⟩⟩⟩
  have h' := IsHybrid.iteratedLooping k h x
  rwa [Nat.add_sub_cancel] at h'

/-! ### The looping of a space -/

/-- Example 2.19 of the source, for loopings: for a Kan complex `K`, viewed as the constant
diagram in `n + 1` directions, the looping at a vertex `x` is the space of loops of `K` at `x`,
the homotopy fibre product of the point `x` with itself. There is a map from the constant
diagram on that space to the looping that is a weak homotopy equivalence in every level; the
cell under the image of a loop is the point `x`, the loop being remembered by the path of the
homotopy fibre. -/
theorem exists_isWeakEquivalence_loops_to_looping_const (n : ℕ) (K : SSet.{u})
    [SSet.KanComplex K] (x : K _⦋0⦌) :
    ∃ φ : NUpleSimplicialSpace.const n
          (hoPullback (SSet.const x : Δ[0] ⟶ K) (SSet.const x : Δ[0] ⟶ K)) ⟶
        iteratedLooping 1 (NUpleSimplicialSpace.const (n + 1) K) x,
      ∀ k : Fin n → SimplexCategory, IsWeakEquivalence (φ.app (op k)) ∧
        φ.app (op k) ≫ iteratedLooping.toCell 1 (NUpleSimplicialSpace.const (n + 1) K) x k =
          SSet.const x :=
  ⟨pathToHomSpaceConst n K x x, fun k =>
    ⟨isWeakEquivalence_pathToHomSpaceConst_app n K x x (op k),
      (congrArg ((pathToHomSpaceConst n K x x).app (op k) ≫ ·) (Category.id_comp _)).trans
        ((pathToDiagonalFibre_fst (SSet.const x) (SSet.const x)).trans (SSet.comp_const _ _))⟩⟩

/-! ### The looping of a connected space -/

/-- Remark 3.16 of the source, for iterated loopings: if the levels of `X` are Kan complexes and
`X` is `j`-connected for every `j < k`, so that the levels `X_{1, …, 1, 0, •}` with fewer than
`k` entries `1` are weakly contractible, then the cell map from each level `K` of the `k`-fold
looping of `X` at any object to the level `X_{1, …, 1, K}` with `k` entries `1` is a weak
homotopy equivalence: such an `X` is a `k`-fold delooping of the space of its levels
`X_{1, …, 1, •}`. -/
theorem isWeakEquivalence_toCell_of_isJConnected (k : ℕ) {n : ℕ}
    (X : NUpleSimplicialSpace.{u} (n + k)) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (hX : ∀ j < k, IsJConnected j X) (x : X.Obj) (K : Fin n → SimplexCategory) :
    IsWeakEquivalence (iteratedLooping.toCell k X x K) := by
  refine isWeakEquivalence_toCell k X x kX (fun L i hi h0 h1 => ?_) K
  have e : (freezeFunctor i fun _ => ⦋1⦌).obj L = L := by
    funext a
    rw [freezeFunctor_obj_apply]
    split
    · rename_i ha
      exact (h1 a ha).symm
    · split
      · rename_i ha
        rw [ha, h0]
      · rfl
  have h := hX i hi i rfl L
  rwa [e] at h

/-- The iterated bar construction of a commutative monoid is an example: its levels with a `0`
are points, and the cell map from each level of its `k`-fold looping to the level
`(1, …, 1, K)` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_toCell_bar (A : Type u) [AddCommMonoid A] (k : ℕ) {n : ℕ}
    (x : (bar (n + k) A).Obj) (K : Fin n → SimplexCategory) :
    IsWeakEquivalence (iteratedLooping.toCell k (bar (n + k) A) x K) :=
  isWeakEquivalence_toCell k (bar (n + k) A) x (fun M => bar_kanComplex A M.unop)
    (fun _ i _ h0 _ => isWeakEquivalence_toUnit_bar A (i := i) (congrArg SimplexCategory.len h0)) K

/-- Connectedness is needed: the constant simplicial space on the discrete space with two points
has two objects, its looping at either of them has a single object, and the cell map to the
level `1`, which has two components, is not a weak homotopy equivalence. -/
theorem not_isWeakEquivalence_toCell_const_bool (x : ULift.{u} Bool) :
    ¬ IsWeakEquivalence (iteratedLooping.toCell 1 (n := 0)
      (NUpleSimplicialSpace.const (0 + 1) (discrete.obj (ULift.{u} Bool))) x (zeroIndex 0)) := by
  intro h
  have hs := h.bijective_mapπ₀.2
  obtain ⟨c₁, h₁⟩ := hs (SSet.π₀.mk (X := discrete.obj (ULift.{u} Bool)) ⟨true⟩)
  obtain ⟨c₂, h₂⟩ := hs (SSet.π₀.mk (X := discrete.obj (ULift.{u} Bool)) ⟨false⟩)
  obtain ⟨u₁, rfl⟩ := SSet.π₀.mk_surjective c₁
  obtain ⟨u₂, rfl⟩ := SSet.π₀.mk_surjective c₂
  have hu : u₁ = u₂ :=
    (Nat.card_eq_one_iff_unique.1
      (card_obj_looping_const_discrete (ULift.{u} Bool) x)).1.elim u₁ u₂
  subst hu
  have e := congrArg (π₀DiscreteEquiv (ULift.{u} Bool)) (h₁.symm.trans h₂)
  rw [π₀DiscreteEquiv_mk, π₀DiscreteEquiv_mk] at e
  exact Bool.noConfusion (congrArg ULift.down e)

/-! ### The choice of the base object -/

/-- The looping does not depend on the base object within its path component: if the levels of
`X` are Kan complexes and two objects `x`, `y` lie in the same path component of the space of
objects, the `k`-fold loopings of `X` at `x` and at `y` are joined by a span of maps that are
weak homotopy equivalences in every level. -/
theorem exists_iteratedLooping_span_of_π₀_mk_eq (k : ℕ) {n : ℕ}
    (X : NUpleSimplicialSpace.{u} (n + k)) (kX : ∀ M, SSet.KanComplex (X.obj M)) {x y : X.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    ∃ (B : NUpleSimplicialSpace.{u} n) (p : B ⟶ iteratedLooping k X x)
      (q : B ⟶ iteratedLooping k X y),
      (∀ K, IsWeakEquivalence (p.app K)) ∧ ∀ K, IsWeakEquivalence (q.app K) := by
  obtain ⟨B, p, q, hp, hq⟩ :=
    exists_loopGamma_span k ((Functor.const SegalGamma).obj X) (fun _ => kX) h
  exact ⟨B.obj (0 : ℕ), p.app (0 : ℕ), q.app (0 : ℕ), hp _, hq _⟩

open MonoidalCategory CartesianMonoidalCategory in
/-- Remark 3.15 of the source: the looping of a connected space does not depend on the choice of
the object. If the levels of `X` are Kan complexes and `X` is `0`-connected, the `k`-fold
loopings of `X` at any two objects are joined by a span of maps that are weak homotopy
equivalences in every level. -/
theorem exists_iteratedLooping_span_of_isJConnected (k : ℕ) {n : ℕ}
    (X : NUpleSimplicialSpace.{u} (n + (k + 1))) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (hX : IsJConnected 0 X) (x y : X.Obj) :
    ∃ (B : NUpleSimplicialSpace.{u} n) (p : B ⟶ iteratedLooping (k + 1) X x)
      (q : B ⟶ iteratedLooping (k + 1) X y),
      (∀ K, IsWeakEquivalence (p.app K)) ∧ ∀ K, IsWeakEquivalence (q.app K) := by
  refine exists_iteratedLooping_span_of_π₀_mk_eq (k + 1) X kX ?_
  have e : (freezeFunctor (0 : Fin (n + (k + 1))) fun _ => ⦋1⦌).obj (zeroIndex _) =
      zeroIndex _ := by
    funext a
    rw [freezeFunctor_obj_apply]
    split
    · rename_i ha
      exact absurd ha (Fin.not_lt_zero a)
    · split <;> rfl
  have h := hX 0 rfl (zeroIndex _)
  rw [e] at h
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) :=
    Limits.isIso_of_isTerminal isTerminalTensorUnit SSet.stdSimplex.isTerminalObj₀ _
  have h' := (h.comp (isWeakEquivalence_of_isIso
    (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})))).bijective_mapπ₀
  have := subsingleton_π₀_stdSimplex_zero.{u}
  exact h'.injective (Subsingleton.elim _ _)

end LoopingSanity

end HigherCat
