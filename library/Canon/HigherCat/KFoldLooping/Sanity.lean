import Canon.HigherCat.KFoldLooping
import Canon.HigherCat.Looping.Sanity

/-!
# Tests for the k-fold iterated looping

* Looping no times returns the space, looping once is the looping, and looping twice takes the
  arrows from the identity arrow of the base object to itself inside the looping.
* The `(k + 1)`-fold looping is the looping of the `k`-fold looping at its base object, the
  iterated identity: the recursion of the source.
* The `k`-fold looping is the iterated looping `iteratedLooping`.
* The `k`-fold looping of the `k`-fold delooping of a commutative monoid `A` has the elements
  of `A` as objects: three for the double delooping of the cyclic group of order `3`. With one
  direction left it has a single object and `A` as arrows.
* One looping of the nerve of a category at an object has its endomorphisms as objects.
* The `k`-fold looping of an (n+k)-fold Segal space is an n-fold Segal space, complete if the
  space is; it depends only on the path component of the base object.
-/

namespace HigherCat

namespace KFoldLoopingSanity

universe v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### The recursion -/

/-- Looping no times returns the space. -/
theorem kFoldLooping_zero {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (x : X.Obj) :
    kFoldLooping 0 (n := n) X x = X :=
  rfl

/-- Looping once is the looping. -/
theorem kFoldLooping_one {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) :
    kFoldLooping 1 X x = X.looping x :=
  rfl

/-- Looping twice gives the arrows from the identity arrow of the base object to itself, in the
space of arrows from the base object to itself. -/
theorem kFoldLooping_two {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2)) (x : X.Obj) :
    kFoldLooping 2 X x = (X.homSpace x x).homSpace (X.idHom x) (X.idHom x) :=
  rfl

/-- The `k`-fold looping is the iterated looping `iteratedLooping`. -/
theorem kFoldLooping_eq_iteratedLooping :
    ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k)) (x : X.Obj),
      kFoldLooping k X x = iteratedLooping k X x
  | 0, _, _, _ => rfl
  | k + 1, _, X, x => kFoldLooping_eq_iteratedLooping k (X.homSpace x x) (X.idHom x)

/-- The base object of the `k`-fold looping: the iterated identity arrow of the base object. -/
noncomputable def kFoldLoopingBase :
    (k : ℕ) → {n : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) → (x : X.Obj) →
      (kFoldLooping k X x).Obj
  | 0, _, _, x => x
  | k + 1, _, X, x => kFoldLoopingBase k (X.looping x) (X.idHom x)

/-- One looping of a pointed space: the looping at the base object, pointed by the identity
arrow. A space without directions is left as it is. -/
noncomputable def loopOnce : LoopingSanity.PointedSpace.{u} → LoopingSanity.PointedSpace.{u}
  | ⟨0, X, x⟩ => ⟨0, X, x⟩
  | ⟨n + 1, X, x⟩ => ⟨n, X.looping x, X.idHom x⟩

/-- The `k`-fold looping, with the iterated identity as base object, is the `k`-th iterate of
the looping of pointed spaces. -/
theorem sigma_kFoldLooping :
    ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k)) (x : X.Obj),
      (⟨n, kFoldLooping k X x, kFoldLoopingBase k X x⟩ : LoopingSanity.PointedSpace.{u}) =
        loopOnce^[k] ⟨n + k, X, x⟩
  | 0, _, _, _ => rfl
  | k + 1, _, X, x => sigma_kFoldLooping k (X.looping x) (X.idHom x)

/-- The recursion of the source: the `(k + 1)`-fold looping is the looping of the `k`-fold
looping at its base object. If the `k`-fold looping of `X` at `x` is the space `Y` with base
object `y`, then the `(k + 1)`-fold looping of `X` at `x` is the looping of `Y` at `y`, with
base object the identity arrow of `y`. -/
theorem sigma_kFoldLooping_succ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + (k + 1)))
    (x : X.Obj) (Y : NUpleSimplicialSpace.{u} (n + 1)) (y : Y.Obj)
    (h : loopOnce^[k] (⟨n + (k + 1), X, x⟩ : LoopingSanity.PointedSpace.{u}) = ⟨n + 1, Y, y⟩) :
    (⟨n, kFoldLooping (k + 1) X x, kFoldLoopingBase (k + 1) X x⟩ :
        LoopingSanity.PointedSpace.{u}) = ⟨n, Y.looping y, Y.idHom y⟩ := by
  rw [sigma_kFoldLooping (k + 1) X x]
  exact (Function.iterate_succ_apply' loopOnce k _).trans (congrArg loopOnce h)

/-! ### One looping of the nerve of a category -/

/-- One looping of the nerve of the group `ℤˣ`, a category with one object, has exactly two
objects. -/
theorem card_obj_kFoldLooping_one_nerve_units :
    Nat.card (kFoldLooping 1 (n := 0) (discreteSpace.obj (nerve (SingleObj ℤˣ)))
      (nerveEquiv.symm (SingleObj.star ℤˣ))).Obj = 2 :=
  LoopingSanity.card_obj_looping_nerve_units

/-- In the nerve of the order `0 < 1` one looping at `0` has exactly one object, although the
nerve has three arrows. -/
theorem card_obj_kFoldLooping_one_nerve_fin_two :
    Nat.card (kFoldLooping 1 (n := 0) (discreteSpace.obj (nerve (Fin 2)))
      (nerveEquiv.symm 0)).Obj = 1 :=
  LoopingSanity.card_obj_looping_nerve_fin_two

/-! ### Iterated loopings of iterated deloopings -/

section Bar

variable (A : Type u) [AddCommMonoid A]

/-- The `k`-fold looping of the `k`-fold bar construction of a finite commutative monoid, its
`k`-fold delooping, has as many objects as the monoid has elements. -/
theorem card_obj_kFoldLooping_bar (k : ℕ) (x : (bar (0 + k) A).Obj) :
    Nat.card (kFoldLooping k (n := 0) (bar (0 + k) A) x).Obj = Nat.card A := by
  rw [kFoldLooping_eq_iteratedLooping]
  exact LoopingSanity.card_obj_looping_bar A k x

/-- The `2`-fold looping of the `2`-fold bar construction of the cyclic group of order `3` has
exactly three objects. -/
theorem card_obj_kFoldLooping_two_bar_zmod_three (x : (bar (0 + 2) (ZMod 3)).Obj) :
    Nat.card (kFoldLooping 2 (n := 0) (bar (0 + 2) (ZMod 3)) x).Obj = 3 :=
  LoopingSanity.card_obj_looping_two_bar_zmod_three x

/-- With one direction left, the `k`-fold looping of the `(1 + k)`-fold bar construction of a
commutative monoid has exactly one object. -/
theorem card_obj_kFoldLooping_bar_succ (k : ℕ) (x : (bar (1 + k) A).Obj) :
    Nat.card (kFoldLooping k (n := 1) (bar (1 + k) A) x).Obj = 1 := by
  rw [kFoldLooping_eq_iteratedLooping]
  exact LoopingSanity.card_obj_looping_bar_succ A k x

/-- With one direction left, the `k`-fold looping of the `(1 + k)`-fold bar construction of a
commutative monoid has as many arrows, the vertices of its level `(1)`, as the monoid has
elements. -/
theorem card_arrows_kFoldLooping_bar_succ (k : ℕ) (x : (bar (1 + k) A).Obj) :
    Nat.card (((kFoldLooping k (n := 1) (bar (1 + k) A) x).obj (op fun _ => ⦋1⦌)) _⦋0⦌) =
      Nat.card A := by
  rw [kFoldLooping_eq_iteratedLooping]
  exact LoopingSanity.card_arrows_looping_bar_succ A k x

end Bar

/-! ### Iterated loopings of fold Segal spaces -/

section Segal

variable {n : ℕ}

/-- The `k`-fold looping of an (n+k)-fold Segal space at an object is an n-fold Segal space. -/
theorem isNFoldSegal_kFoldLooping (k : ℕ) {X : NUpleSimplicialSpace.{u} (n + k)}
    (hX : IsNFoldSegal X) (x : X.Obj) : IsNFoldSegal (kFoldLooping k X x) := by
  rw [kFoldLooping_eq_iteratedLooping]
  exact LoopingSanity.isNFoldSegal_iteratedLooping k hX x

/-- The `k`-fold looping of an m-hybrid (n+k)-fold Segal space at an object is an (m-k)-hybrid
n-fold Segal space; for `m = 0`, the loopings of a complete fold Segal space are complete. -/
theorem isHybrid_kFoldLooping (k : ℕ) {m : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)}
    (hX : IsHybrid m X) (x : X.Obj) : IsHybrid (m - k) (kFoldLooping k X x) := by
  rw [kFoldLooping_eq_iteratedLooping]
  exact LoopingSanity.isHybrid_iteratedLooping k hX x

/-- The `k`-fold looping depends only on the path component of the base object: if the levels
of `X` are Kan complexes and two objects `x`, `y` lie in the same path component of the space
of objects, the `k`-fold loopings of `X` at `x` and at `y` are joined by a span of maps that are
weak homotopy equivalences in every level. -/
theorem exists_kFoldLooping_span_of_π₀_mk_eq (k : ℕ) (X : NUpleSimplicialSpace.{u} (n + k))
    (kX : ∀ M, SSet.KanComplex (X.obj M)) {x y : X.Obj} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    ∃ (B : NUpleSimplicialSpace.{u} n) (p : B ⟶ kFoldLooping k X x)
      (q : B ⟶ kFoldLooping k X y),
      (∀ K, IsWeakEquivalence (p.app K)) ∧ ∀ K, IsWeakEquivalence (q.app K) := by
  rw [kFoldLooping_eq_iteratedLooping, kFoldLooping_eq_iteratedLooping]
  exact LoopingSanity.exists_iteratedLooping_span_of_π₀_mk_eq k X kX h

end Segal

end KFoldLoopingSanity

end HigherCat
