import Canon.HigherCat.NUple
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests of n-uple simplicial spaces

The index functors of `Canon.HigherCat.NUple` are tested on their values, the diagrams on
constant ones, and the objects of a diagram on the constant diagram of the simplicial interval,
which has exactly two objects, on the constant diagram of the empty simplicial set, which has
none, and on the nerve of a category, whose objects are those of the category. The objects are
not changed by a constant new direction, they are those of the level `0` after the first
direction is split off and those of the level `0` of a slice at `(0, …, 0)`, and the degeneracy
maps to the other levels are injective on them.

A diagram that is not constant is `intervalInDirection i`, the simplicial interval put in one
direction `i`: its level at a multi-index `k` is the set of `k i`-simplices of the interval, as a
discrete simplicial set. Its level `(0, …, 0)` has two vertices and its level `(1, …, 1)` has
three, its two face maps between these levels are different, and it has two objects.

The number of directions is tested in the two lowest cases: a diagram with no direction is
constant, and every simplicial space is the slice of a diagram with one direction. Splitting off
the first direction is tested on its levels, and it is shown to identify (n+1)-uple simplicial
spaces with simplicial objects in n-uple simplicial spaces: the functor `curryFunctor n` doing
it is an equivalence of categories.

An n-uple category whose directions are all different is the external product of the nerves of
`n` categories: a point of its level `k` consists of `k i` composable arrows in each direction `i`.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### Index functors -/

section Index

variable {n : ℕ}

/-- Every morphism from a multi-index to the zero multi-index is the canonical one. -/
theorem eq_toZero (k : Fin n → SimplexCategory) (f : k ⟶ zeroIndex n) : f = toZero k :=
  funext fun _ => Subsingleton.elim _ _

/-- The slice functor puts the variable simplex at the chosen place. -/
theorem sliceFunctor_obj_self (i : Fin n) (k : Fin n → SimplexCategory) (a : SimplexCategory) :
    (sliceFunctor i k).obj a i = a := by
  simp [sliceFunctor, Functor.pi']

/-- The slice functor keeps the fixed multi-index at the other places. -/
theorem sliceFunctor_obj_of_ne (i j : Fin n) (h : j ≠ i) (k : Fin n → SimplexCategory)
    (a : SimplexCategory) : (sliceFunctor i k).obj a j = k j := by
  simp [sliceFunctor, Functor.pi', h]

/-- Freezing at place `i` keeps the fixed entries before `i`. -/
theorem freezeFunctor_obj_of_lt (i j : Fin n) (h : j < i) (k l : Fin n → SimplexCategory) :
    (freezeFunctor i k).obj l j = k j := by
  simp [freezeFunctor, Functor.pi', h]

/-- Freezing at place `i` puts `⦋0⦌` at place `i`. -/
theorem freezeFunctor_obj_self (i : Fin n) (k l : Fin n → SimplexCategory) :
    (freezeFunctor i k).obj l i = ⦋0⦌ := by
  simp [freezeFunctor, Functor.pi']

/-- Freezing at place `i` keeps the variable entries after `i`. -/
theorem freezeFunctor_obj_of_gt (i j : Fin n) (h : i < j) (k l : Fin n → SimplexCategory) :
    (freezeFunctor i k).obj l j = l j := by
  simp [freezeFunctor, Functor.pi', h.not_gt, h.ne']

/-- With three directions, freezing the middle one at fixed entries `⦋2⦌` and variable entries
`⦋5⦌` gives the multi-index `(2, 0, 5)`. -/
theorem freezeFunctor_len_example :
    ((freezeFunctor (1 : Fin 3) fun _ => ⦋2⦌).obj (fun _ => ⦋5⦌) 0).len = 2 ∧
    ((freezeFunctor (1 : Fin 3) fun _ => ⦋2⦌).obj (fun _ => ⦋5⦌) 1).len = 0 ∧
    ((freezeFunctor (1 : Fin 3) fun _ => ⦋2⦌).obj (fun _ => ⦋5⦌) 2).len = 5 :=
  ⟨rfl, rfl, rfl⟩

/-- The entries after place `i` are replaced by `⦋0⦌`. -/
theorem zeroAfter_of_lt (i j : Fin n) (h : i < j) (k : Fin n → SimplexCategory) :
    zeroAfter i k j = ⦋0⦌ := by
  simp [zeroAfter, h]

/-- The entries up to place `i` are kept. -/
theorem zeroAfter_of_le (i j : Fin n) (h : j ≤ i) (k : Fin n → SimplexCategory) :
    zeroAfter i k j = k j := by
  simp [zeroAfter, h.not_gt]

/-- With three directions, cutting the multi-index `(4, 4, 4)` after the middle place gives
`(4, 4, 0)`. -/
theorem zeroAfter_len_example :
    (zeroAfter (1 : Fin 3) (fun _ => ⦋4⦌) 0).len = 4 ∧
    (zeroAfter (1 : Fin 3) (fun _ => ⦋4⦌) 1).len = 4 ∧
    (zeroAfter (1 : Fin 3) (fun _ => ⦋4⦌) 2).len = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Forgetting the last entry keeps the earlier ones. -/
theorem initFunctor_obj (k : Fin (n + 1) → SimplexCategory) (j : Fin n) :
    (initFunctor n).obj k j = k j.castSucc :=
  rfl

/-- The simplex put in front of a multi-index is its entry at place `0`. -/
theorem consFunctor_obj_zero (a : SimplexCategory) (k : Fin n → SimplexCategory) :
    (consFunctor n).obj (a, k) 0 = a :=
  rfl

/-- Putting a simplex in front shifts the other entries by one place. -/
theorem consFunctor_obj_succ (a : SimplexCategory) (k : Fin n → SimplexCategory) (j : Fin n) :
    (consFunctor n).obj (a, k) j.succ = k j :=
  rfl

end Index

/-! ### Diagrams -/

section Diagrams

variable {n : ℕ}

/-- Every level of a constant diagram is the given simplicial set. -/
theorem const_obj (K : SSet.{u}) (k : Fin n → SimplexCategory) : (const n K).obj (op k) = K :=
  rfl

/-- Every structure map of a constant diagram is the identity. -/
theorem const_map (K : SSet.{u}) {k l : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ l) :
    (const n K).map f = 𝟙 K :=
  rfl

/-- A 0-uple simplicial space is a single space: there is one multi-index of length zero and
one morphism of such multi-indices, so that every diagram is constant. -/
theorem exists_eq_const_zero (X : NUpleSimplicialSpace.{u} 0) :
    ∃ K : SSet.{u}, X = const 0 K := by
  have hk : ∀ k : (Fin 0 → SimplexCategory)ᵒᵖ, k = op (zeroIndex 0) := fun k =>
    Opposite.unop_injective (Subsingleton.elim _ _)
  refine ⟨X.obj (op (zeroIndex 0)), CategoryTheory.Functor.ext (fun k => by rw [hk k]; rfl) ?_⟩
  intro k l f
  obtain rfl := hk k
  obtain rfl := hk l
  have hf : f = 𝟙 _ := Quiver.Hom.unop_inj (funext fun i => i.elim0)
  subst hf
  simp

/-- The slices of a constant diagram are constant simplicial spaces. -/
theorem slice_const (K : SSet.{u}) (i : Fin n) (k : Fin n → SimplexCategory) :
    (const n K).slice i k = (Functor.const SimplexCategoryᵒᵖ).obj K :=
  rfl

/-- The level `a` of the slice in direction `i` is the level of the diagram at the multi-index
`k` with `a` put at place `i`. -/
theorem slice_obj (X : NUpleSimplicialSpace.{u} n) (i : Fin n) (k : Fin n → SimplexCategory)
    (a : SimplexCategory) :
    (X.slice i k).obj (op a) = X.obj (op (Function.update k i a)) := by
  have h : (sliceFunctor i k).obj a = Function.update k i a := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [sliceFunctor_obj_self, Function.update_self]
    · rw [sliceFunctor_obj_of_ne _ _ hj, Function.update_of_ne hj]
  exact congrArg (fun t => X.obj (op t)) h

/-- One direction: every simplicial space is the slice of a 1-uple simplicial space, the one
that reads the only index. -/
theorem exists_slice_eq (Y : SimplicialObject SSet.{u}) :
    ∃ X : NUpleSimplicialSpace.{u} 1, X.slice 0 (zeroIndex 1) = Y :=
  ⟨(Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ Y, rfl⟩

/-- The extension of a constant diagram is constant. -/
theorem extension_const (K : SSet.{u}) : (const n K).extension = const (n + 1) K :=
  rfl

/-- The level of the extension at a multi-index is the level of the diagram at the multi-index
without its last entry. -/
theorem extension_obj (X : NUpleSimplicialSpace.{u} n) (k : Fin (n + 1) → SimplexCategory) :
    X.extension.obj (op k) = X.obj (op fun j => k j.castSucc) :=
  rfl

/-- Splitting off the first index: the level at `a` of the simplicial object `X.curry` is the
diagram whose level at `k` is the level of `X` at the multi-index `(a, k)`. -/
theorem curry_obj_obj (X : NUpleSimplicialSpace.{u} (n + 1)) (a : SimplexCategory)
    (k : Fin n → SimplexCategory) :
    (X.curry.obj (op a)).obj (op k) = X.obj (op (Fin.cons a k)) := by
  refine congrArg (fun j => X.obj (op j)) (funext fun j => ?_)
  exact Fin.cases rfl (fun j => rfl) j

/-- The simplicial interval has exactly three edges: the two constant ones and the edge from `0`
to `1`. -/
theorem card_interval_edges : Nat.card ((Δ[1] : SSet.{u}) _⦋1⦌) = 3 := by
  let e : (Fin 2 →o Fin 2) ≃ {p : Fin 2 × Fin 2 // p.1 ≤ p.2} :=
    { toFun := fun f => ⟨(f 0, f 1), f.monotone (by decide)⟩
      invFun := fun p => ⟨![p.1.1, p.1.2], by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact p.2
        · exact absurd hab (by decide)
        · exact le_rfl⟩
      left_inv := fun f => by
        ext a
        fin_cases a <;> rfl
      right_inv := fun p => rfl }
  rw [Nat.card_congr (SSet.stdSimplex.objEquiv.trans
    (SimplexCategory.homEquivOrderHom.trans e)), Nat.card_eq_fintype_card]
  decide

/-- The simplicial interval put in the direction `i`, with discrete levels: the n-uple simplicial
space whose level at a multi-index `k` is the set of `k i`-simplices of the interval. Its
structure maps in the direction `i` are those of the interval, and those in the other directions
are identities. -/
def intervalInDirection (i : Fin n) : NUpleSimplicialSpace.{u} n :=
  (Pi.eval (fun _ : Fin n => SimplexCategory) i).op ⋙ (Δ[1] : SSet.{u}) ⋙
    SimplicialObject.const (Type u)

/-- The levels of the interval put in one direction are not all the same: the level `(0, …, 0)`
has two vertices, the end points of the interval, and the level `(1, …, 1)` has three, the edges
of the interval. -/
theorem card_levels_intervalInDirection (i : Fin n) :
    Nat.card (((intervalInDirection.{u} i).obj (op fun _ => ⦋0⦌)) _⦋0⦌) = 2 ∧
      Nat.card (((intervalInDirection.{u} i).obj (op fun _ => ⦋1⦌)) _⦋0⦌) = 3 := by
  refine ⟨?_, card_interval_edges⟩
  change Nat.card ((Δ[1] : SSet.{u}) _⦋0⦌) = 2
  rw [Nat.card_congr SSet.stdSimplex.obj₀Equiv, Nat.card_fin]

/-- The two face maps of the interval put in one direction, from the level `(1, …, 1)` to the
level `(0, …, 0)`, are different: they send the edge from `0` to `1` to its two end points. -/
theorem map_δ_ne_intervalInDirection (i : Fin n) :
    (intervalInDirection.{u} i).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 0 : zeroIndex n ⟶ fun _ => ⦋1⦌)) ≠
      (intervalInDirection.{u} i).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 : zeroIndex n ⟶ fun _ => ⦋1⦌)) := by
  intro h
  have h' := congrArg (fun φ => (φ.app (op ⦋0⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) h
  have h'' := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ => x 0) h'
  have h₃ : (1 : Fin 2) = 0 := h''
  exact absurd h₃ (by decide)

end Diagrams

/-! ### Splitting off the first index -/

section Curry

variable {n : ℕ}

/-- Putting a simplex in front of a multi-index gives the multi-index with that first entry. -/
theorem consFunctor_obj (a : SimplexCategory) (k : Fin n → SimplexCategory) :
    (consFunctor n).obj (a, k) = Fin.cons a k := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- Putting a simplex in front of a multi-index is an equivalence of categories; the inverse
splits a multi-index into its first entry and the rest. -/
def consEquivalence (n : ℕ) :
    SimplexCategory × (Fin n → SimplexCategory) ≌ (Fin (n + 1) → SimplexCategory) :=
  CategoryTheory.Equivalence.mk (consFunctor n)
    (Functor.prod' (Pi.eval _ 0) (Functor.pi' fun j => Pi.eval _ j.succ))
    (NatIso.ofComponents fun _ => Iso.refl _)
    (NatIso.ofComponents
      (fun k => Pi.isoMk fun i => Fin.cases (Iso.refl _) (fun _ => Iso.refl _) i)
      (fun {k l} f => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (Category.comp_id (f 0)).trans (Category.id_comp (f 0)).symm
        · exact (Category.comp_id (f j.succ)).trans (Category.id_comp (f j.succ)).symm))

/-- Splitting off the first index, as a functor from (n+1)-uple simplicial spaces to simplicial
objects in n-uple simplicial spaces. -/
def curryFunctor (n : ℕ) :
    NUpleSimplicialSpace.{u} (n + 1) ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n) :=
  (Functor.whiskeringLeft _ _ _).obj
    ((prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor _).op) ⋙ Functor.curry

/-- On objects the functor splitting off the first index is `NUpleSimplicialSpace.curry`. -/
theorem curryFunctor_obj (X : NUpleSimplicialSpace.{u} (n + 1)) :
    (curryFunctor n).obj X = X.curry :=
  rfl

/-- Splitting off the first index identifies (n+1)-uple simplicial spaces with simplicial objects
in n-uple simplicial spaces: it is an equivalence of categories. -/
theorem isEquivalence_curryFunctor (n : ℕ) : (curryFunctor.{u} n).IsEquivalence := by
  have h₁ : (consFunctor n).IsEquivalence := (consEquivalence n).isEquivalence_functor
  have h₂ : ((prodOpEquiv SimplexCategory (D := Fin n → SimplexCategory)).inverse ⋙
      (consFunctor n).op).IsEquivalence := inferInstance
  have h₃ : (Functor.curry (C := SimplexCategoryᵒᵖ) (D := (Fin n → SimplexCategory)ᵒᵖ)
      (E := SSet.{u})).IsEquivalence := Functor.currying.isEquivalence_inverse
  unfold curryFunctor
  infer_instance

end Curry

/-! ### Objects -/

section Objects

variable {n : ℕ}

/-- The objects of a constant diagram are the vertices of the given simplicial set. -/
theorem obj_const (K : SSet.{u}) :
    NUpleSimplicialSpace.Obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj K) = K _⦋0⦌ :=
  rfl

/-- The constant diagram on the simplicial interval has exactly two objects, the two end
points of the interval. -/
theorem card_obj_const_interval :
    Nat.card (NUpleSimplicialSpace.Obj
      ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[1] : SSet.{u}))) = 2 := by
  rw [obj_const, Nat.card_congr SSet.stdSimplex.obj₀Equiv, Nat.card_fin]

/-- The constant diagram on a point has exactly one object. -/
theorem card_obj_const_point :
    Nat.card (NUpleSimplicialSpace.Obj
      ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}))) = 1 := by
  rw [obj_const, Nat.card_congr SSet.stdSimplex.obj₀Equiv, Nat.card_fin]

/-- The interval put in one direction has exactly two objects, the end points of the interval,
although its level `(1, …, 1)` has three vertices: the objects are read at the multi-index
`(0, …, 0)`. -/
theorem card_obj_intervalInDirection (i : Fin n) :
    Nat.card (intervalInDirection.{u} i).Obj = 2 :=
  (card_levels_intervalInDirection i).1

/-- The objects of the nerve of a category, regarded as a simplicial space with discrete levels
and one direction, are the objects of the category. -/
theorem nonempty_obj_nerve_equiv (C : Type u) [Category.{u} C] :
    Nonempty (NUpleSimplicialSpace.Obj ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙
      nerve C ⋙ SimplicialObject.const (Type u)) ≃ C) :=
  ⟨nerveEquiv⟩

/-- The constant diagram on the empty simplicial set has no object. -/
theorem isEmpty_obj_const_empty :
    IsEmpty (NUpleSimplicialSpace.Obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      ((SimplicialObject.const (Type u)).obj PEmpty))) :=
  ⟨fun x => PEmpty.elim x⟩

/-- Extending a diagram by a constant direction does not change its objects. -/
theorem obj_extension (X : NUpleSimplicialSpace.{u} n) :
    NUpleSimplicialSpace.Obj X.extension = NUpleSimplicialSpace.Obj X :=
  rfl

/-- The objects of an (n+1)-uple simplicial space are the objects of its level `0` in the first
direction. -/
theorem obj_curry_zero (X : NUpleSimplicialSpace.{u} (n + 1)) :
    NUpleSimplicialSpace.Obj (X.curry.obj (op ⦋0⦌)) = NUpleSimplicialSpace.Obj X := by
  refine congrArg (fun j => (X.obj (op j)) _⦋0⦌) (funext fun j => ?_)
  exact Fin.cases rfl (fun j => rfl) j

/-- The objects of a diagram are the vertices of the level `0` of its slice at the multi-index
`(0, …, 0)`, in any direction. -/
theorem obj_slice_zero (X : NUpleSimplicialSpace.{u} n) (i : Fin n) :
    ((X.slice i (zeroIndex n)).obj (op ⦋0⦌)) _⦋0⦌ = NUpleSimplicialSpace.Obj X := by
  rw [slice_obj]
  refine congrArg (fun j => (X.obj (op j)) _⦋0⦌) ?_
  exact Function.update_eq_self i (zeroIndex n)

/-- Every object has its identity cell at every level, and different objects have different
ones: the degeneracy map from the level `(0, …, 0)` to the level `k` is injective on objects. -/
theorem eq_of_map_toZero_eq (X : NUpleSimplicialSpace.{u} n) (k : Fin n → SimplexCategory)
    (x y : NUpleSimplicialSpace.Obj X)
    (hxy : (X.map (toZero k).op).app (op ⦋0⦌) x = (X.map (toZero k).op).app (op ⦋0⦌) y) :
    x = y := by
  let s : zeroIndex n ⟶ k := fun i => (⦋0⦌ : SimplexCategory).const (k i) 0
  have hs : s ≫ toZero k = 𝟙 (zeroIndex n) := funext fun _ => Subsingleton.elim _ _
  have h : X.map (toZero k).op ≫ X.map s.op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, hs, op_id, X.map_id]
  have hx := congrArg (fun φ => φ.app (op ⦋0⦌) x) h
  have hy := congrArg (fun φ => φ.app (op ⦋0⦌) y) h
  simp only [NatTrans.comp_app, NatTrans.id_app] at hx hy
  have h2 := congrArg ((X.map s.op).app (op ⦋0⦌)) hxy
  exact hx.symm.trans (h2.trans hy)

end Objects

end HigherCat

/-! ### Products of categories, with one direction for each factor -/

namespace ComplementaryLemmas.NUpleSpace

universe u

open CategoryTheory Simplicial Opposite HigherCat

variable {n : ℕ}

/-- The external product of `n` simplicial sets, with discrete levels: its level at a multi-index
`k` is the set of families of a `k i`-simplex of each factor `K i`. For the nerves of `n`
categories this is the n-uple category whose arrows in the direction `i` are those of the `i`-th
category. -/
def externalProduct (K : Fin n → SSet.{u}) : NUpleSimplicialSpace.{u} n where
  obj k := (SimplicialObject.const (Type u)).obj (∀ i, (K i).obj (op (k.unop i)))
  map f := (SimplicialObject.const (Type u)).map (↾ fun x i => (K i).map (f.unop i).op (x i))
  map_id k := by
    ext; simp
  map_comp f g := by
    ext; simp

/-- Composition goes in `n` directions: a point of the level `k` of the external product of the
nerves of `n` categories consists of `k i` composable arrows in each direction `i`. -/
theorem nonempty_externalProduct_nerve_equiv (C : Fin n → Type u) [∀ i, Category.{u} (C i)]
    (k : Fin n → SimplexCategory) :
    Nonempty (((externalProduct fun i => nerve (C i)).obj (op k)) _⦋0⦌ ≃
      ∀ i, ComposableArrows (C i) (k i).len) :=
  ⟨Equiv.refl _⟩

/-- The objects of the external product of the nerves of `n` categories are the families of an
object of each. -/
theorem nonempty_obj_externalProduct_nerve_equiv (C : Fin n → Type u)
    [∀ i, Category.{u} (C i)] :
    Nonempty ((externalProduct fun i => nerve (C i)).Obj ≃ ∀ i, C i) :=
  ⟨Equiv.piCongrRight fun _ => nerveEquiv⟩

/-- The square, the external product of two intervals, has four objects, six arrows in each of the
two directions, three above each of the two end points, and nine squares. -/
theorem card_levels_square :
    Nat.card (externalProduct fun _ : Fin 2 => (Δ[1] : SSet.{u})).Obj = 4 ∧
      Nat.card (((externalProduct fun _ : Fin 2 => (Δ[1] : SSet.{u})).obj
        (op ![⦋1⦌, ⦋0⦌])) _⦋0⦌) = 6 ∧
      Nat.card (((externalProduct fun _ : Fin 2 => (Δ[1] : SSet.{u})).obj
        (op ![⦋0⦌, ⦋1⦌])) _⦋0⦌) = 6 ∧
      Nat.card (((externalProduct fun _ : Fin 2 => (Δ[1] : SSet.{u})).obj
        (op ![⦋1⦌, ⦋1⦌])) _⦋0⦌) = 9 := by
  have h₀ : Nat.card ((Δ[1] : SSet.{u}) _⦋0⦌) = 2 := by
    rw [Nat.card_congr SSet.stdSimplex.obj₀Equiv, Nat.card_fin]
  have h₁ := card_interval_edges.{u}
  have key (k : Fin 2 → SimplexCategory) :
      Nat.card (((externalProduct fun _ : Fin 2 => (Δ[1] : SSet.{u})).obj (op k)) _⦋0⦌) =
        Nat.card ((Δ[1] : SSet.{u}).obj (op (k 0))) *
          Nat.card ((Δ[1] : SSet.{u}).obj (op (k 1))) :=
    (Nat.card_pi (β := fun i => (Δ[1] : SSet.{u}).obj (op (k i)))).trans (Fin.prod_univ_two _)
  refine ⟨(key _).trans ?_, (key _).trans ?_, (key _).trans ?_, (key _).trans ?_⟩ <;>
    simp [h₀, h₁]

end ComplementaryLemmas.NUpleSpace
