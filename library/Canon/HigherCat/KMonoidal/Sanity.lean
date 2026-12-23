import Canon.HigherCat.KMonoidal
import Canon.HigherCat.Adjoints
import Canon.HigherCat.Hybrid.Sanity
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.KMonoidalLevel
import Canon.Lemmas.HigherCat.LoopingCell
import Canon.Lemmas.HigherCat.MonoidNerve
import Canon.Lemmas.HigherCat.OrderedBar
import Canon.Lemmas.Tangle.Higher.EmptyLevel
import Canon.Tangle.Higher.Tang

/-!
# Tests for connected and k-monoidal Segal spaces

The k-fold bar construction of a commutative monoid is the basic example: it is k-monoidal, and
its underlying space, the level `(1, …, 1)`, is the monoid. A diagram with two objects is not
connected. Connectedness can be given by a base point, and every point then serves.
Connectivity goes down, and a k-monoidal Segal space is l-monoidal for `l ≤ k`. When the levels in
the discrete directions are sets, a k-monoidal Segal space has only one `j`-morphism for `j < k`; a
space with several objects and a contractible choice between them is k-monoidal as well.
The level `X_{1, •, …, •}` of a (k+1)-monoidal Segal space, its loop object, is k-monoidal,
and the level `X_{1, …, 1, •}` of a k-monoidal Segal space is its `k`-fold looping at any object.
The `j`-morphisms of a k-monoidal Segal space with `j < k` have adjoints for free, so that it
has adjoints exactly when its `j`-morphisms with `j ≥ k` do.

A partially ordered commutative monoid `P` is a symmetric monoidal category. Its ordered bar
construction is a k-monoidal complete Segal space for every `k`, whose underlying Segal space is
the nerve of `P`; it is not k-connected, hence not (k+1)-monoidal, unless `P` is trivial.

The framed tangles of codimension `e`, cut along all coordinates, are `j`-connected for
`j < e`: below the codimension there is only the empty tangle.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

variable {n : ℕ}

/-! ### Connectivity in terms of multi-indices -/

/-- `j`-connectedness read off the multi-indices: the weakly contractible levels are those at
the multi-indices with a `0` at place `j` and `1` at every earlier place; the later entries are
arbitrary. -/
theorem isJConnected_iff (j : ℕ) (X : NUpleSimplicialSpace.{u} n) :
    IsJConnected j X ↔ ∀ i : Fin n, (i : ℕ) = j → ∀ m : Fin n → SimplexCategory,
      m i = ⦋0⦌ → (∀ a : Fin n, a < i → m a = ⦋1⦌) →
        IsWeakEquivalence (toUnit (X.obj (op m))) := by
  constructor
  · intro h i hi m h0 h1
    have e : (freezeFunctor i fun _ => ⦋1⦌).obj m = m := by
      funext a
      rw [freezeFunctor_obj_apply]
      split
      · rename_i ha
        exact (h1 a ha).symm
      · split
        · rename_i ha
          rw [ha, h0]
        · rfl
    have := h i hi m
    rwa [e] at this
  · intro h i hi k
    refine h i hi _ ?_ fun a ha => ?_
    · rw [freezeFunctor_obj_apply, if_neg (lt_irrefl i), if_pos rfl]
    · rw [freezeFunctor_obj_apply, if_pos ha]

/-- A connected n-uple simplicial space has a weakly contractible space of objects. -/
theorem IsJConnected.isWeakEquivalence_toUnit_obj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsJConnected 0 X) : IsWeakEquivalence (toUnit (X.obj (op (zeroIndex (n + 1))))) :=
  (isJConnected_iff 0 X).1 h 0 rfl _ rfl fun a ha => absurd ha (Fin.not_lt_zero a)

/-- Connectedness does not depend on a base point. Every point `x` of the level `(0, …, 0)` of a
connected n-uple simplicial space, carried into a level `X_{0, k_1, …, k_{n-1}}` by the
degeneracy map, is a weak homotopy equivalence from the point to that level. -/
theorem IsJConnected.isWeakEquivalence_point_comp_map {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsJConnected 0 X) (x : Δ[0] ⟶ X.obj (op fun _ => ⦋0⦌))
    {k : Fin (n + 1) → SimplexCategory} (f : k ⟶ fun _ => ⦋0⦌) (hk : k 0 = ⦋0⦌) :
    IsWeakEquivalence (x ≫ X.map f.op) := by
  have hk' : IsWeakEquivalence (toUnit (X.obj (op k))) :=
    (isJConnected_iff 0 X).1 h 0 rfl k hk fun a ha => absurd ha (Fin.not_lt_zero a)
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  have h0 : IsWeakEquivalence (toUnit (Δ[0] : SSet.{u})) := isWeakEquivalence_of_isIso _
  have e : toUnit (Δ[0] : SSet.{u}) = (x ≫ X.map f.op) ≫ toUnit (X.obj (op k)) :=
    toUnit_unique _ _
  rw [e] at h0
  exact hk'.of_comp_right h0

/-- Connectedness in the pointed form of the source: an n-uple simplicial space is connected
exactly when some point `x` of its level `(0, …, 0)` gives weak homotopy equivalences from the
point to all the levels `X_{0, k_1, …, k_{n-1}}`. -/
theorem isJConnected_zero_iff_exists_point (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsJConnected 0 X ↔ ∃ x : Δ[0] ⟶ X.obj (op fun _ => ⦋0⦌),
      ∀ (k : Fin (n + 1) → SimplexCategory) (f : k ⟶ fun _ => ⦋0⦌), k 0 = ⦋0⦌ →
        IsWeakEquivalence (x ≫ X.map f.op) := by
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  have h0 : IsWeakEquivalence (toUnit (Δ[0] : SSet.{u})) := isWeakEquivalence_of_isIso _
  constructor
  · intro h
    obtain ⟨c, -⟩ := h.isWeakEquivalence_toUnit_obj.bijective_mapπ₀.2
      (SSet.π₀.mk ((toUnit (Δ[0] : SSet.{u})).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
    obtain ⟨v, -⟩ := SSet.π₀.mk_surjective c
    exact ⟨SSet.yonedaEquiv.symm v, fun k f hk =>
      h.isWeakEquivalence_point_comp_map _ f hk⟩
  · rintro ⟨x, hx⟩
    refine (isJConnected_iff 0 X).2 fun i hi m hm _ => ?_
    obtain rfl : i = 0 := Fin.ext hi
    have h1 := hx m (toZero m) hm
    have e : toUnit (Δ[0] : SSet.{u}) = (x ≫ X.map (toZero m).op) ≫ toUnit (X.obj (op m)) :=
      toUnit_unique _ _
    rw [e] at h0
    exact h1.of_comp_left h0

/-- Beyond the number of directions the condition is empty. -/
theorem isJConnected_of_le (X : NUpleSimplicialSpace.{u} n) {j : ℕ} (h : n ≤ j) :
    IsJConnected j X := fun i hi => absurd i.2 (by omega)

/-! ### The bar construction -/

/-- The k-fold bar construction of a commutative monoid is `j`-connected for every `j`: all its
levels with an index `0` are points. -/
theorem isJConnected_bar {k : ℕ} (A : Type u) [AddCommMonoid A] (j : ℕ) :
    IsJConnected j (bar k A) := fun i _ x =>
  isWeakEquivalence_toUnit_bar A (freezeFunctor_len_self i _ x)

/-- The k-fold bar construction of a commutative monoid `A` is a k-monoidal Segal space: the
k-fold delooping of the discrete space `A`. All its places are discrete, so it is m-hybrid
for every `m`. -/
theorem isKMonoidal_bar {k : ℕ} (A : Type u) [AddCommMonoid A] (m : ℕ) :
    IsKMonoidal k m (bar k A) :=
  ⟨⟨bar_isNFoldSegal A, bar_kanComplex A, fun i hi => absurd i.2 (by omega),
    fun j _ => SatisfiesSC.of_iso fun x => ⟨PUnit, ⟨bar_freeze_iso A j x⟩⟩⟩,
    fun j _ => isJConnected_bar A j⟩

/-- The space underlying the k-fold delooping `bar k A`, its level `(1, …, 1)`, is weakly
contractible only if `A` has at most one element: being k-monoidal does not make a Segal space
trivial. -/
theorem isWeakEquivalence_toUnit_bar_cube_iff_subsingleton {k : ℕ} (A : Type u)
    [AddCommMonoid A] :
    IsWeakEquivalence (toUnit ((bar k A).obj (op fun _ => ⦋1⦌))) ↔ Subsingleton A :=
  isWeakEquivalence_toUnit_bar_cube_iff A

/-- Every commutative monoid `A` is the space underlying a k-monoidal Segal space, for every
`k`: there is a k-monoidal m-hybrid k-fold Segal space whose level `(1, …, 1)` is the discrete
space `A`. -/
theorem exists_isKMonoidal_obj_iso_discrete (k m : ℕ) (A : Type u) [AddCommMonoid A] :
    ∃ X : NUpleSimplicialSpace.{u} k, IsKMonoidal k m X ∧
      Nonempty (X.obj (op fun _ => ⦋1⦌) ≅ discrete.obj A) :=
  ⟨bar k A, isKMonoidal_bar A m, ⟨discrete.mapIso (Equiv.toIso (barSet.cubeEquiv A))⟩⟩

/-- The bar construction with an extra constant direction is not connected in that direction,
unless the monoid is trivial: its level `(1, …, 1, 0)` is the monoid. -/
theorem not_isJConnected_extension_bar {k : ℕ} (A : Type u) [AddCommMonoid A] [Nontrivial A] :
    ¬ IsJConnected k (bar k A).extension := by
  intro h
  have h1 := h (Fin.last k) rfl (zeroIndex (k + 1))
  have e : (initFunctor k).obj ((freezeFunctor (Fin.last k) fun _ => ⦋1⦌).obj (zeroIndex (k + 1)))
      = fun _ => ⦋1⦌ := by
    funext a
    show (freezeFunctor (Fin.last k) fun _ => ⦋1⦌).obj (zeroIndex (k + 1)) a.castSucc = ⦋1⦌
    rw [freezeFunctor_obj_apply, if_pos (Fin.castSucc_lt_last a)]
  have h2 : IsWeakEquivalence (toUnit ((bar k A).obj (op fun _ => ⦋1⦌))) := by
    rw [← e]
    exact h1
  exact not_subsingleton A ((isWeakEquivalence_toUnit_bar_cube_iff A).1 h2)

/-! ### A diagram with two objects -/

/-- A constant diagram at a two-point space is not connected: it has two objects. -/
theorem not_isJConnected_const_bool :
    ¬ IsJConnected 0 (NUpleSimplicialSpace.const (n + 1) (discrete.obj (ULift.{u} Bool))) := by
  intro h
  obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff (ULift.{u} Bool)).1
    (h 0 rfl (zeroIndex (n + 1)))
  have := (u.uniq ⟨true⟩).trans (u.uniq ⟨false⟩).symm
  simp at this

/-- A constant diagram at a two-point space is not k-monoidal for `k = 1`. -/
theorem not_isKMonoidal_const_bool (m : ℕ) :
    ¬ IsKMonoidal 1 m (NUpleSimplicialSpace.const (n + 1) (discrete.obj (ULift.{u} Bool))) :=
  fun h => not_isJConnected_const_bool (h.2 0 rfl)

/-! ### Connectivity goes down -/

/-- An n-fold Segal space that is `j`-connected is `i`-connected for every `i ≤ j`. -/
theorem IsJConnected.of_le {X : NUpleSimplicialSpace.{u} n} (hX : IsNFoldSegal X) {i j : ℕ}
    (h : IsJConnected j X) (hij : i ≤ j) (hj : j < n) : IsJConnected i X := by
  intro i' hi' x
  -- the level `(1, …, 1, 0, …, 0)` with `j` ones is weakly contractible
  have hq := h ⟨j, hj⟩ rfl (zeroIndex n)
  -- the level with `i` ones is a retract of it
  have hp : IsWeakEquivalence (toUnit (X.obj (op
      ((freezeFunctor i' fun _ => ⦋1⦌).obj (zeroIndex n))))) := by
    refine isWeakEquivalence_toUnit_of_index_retract X (fun a => ?_) hq
    rw [freezeFunctor_obj_apply, freezeFunctor_obj_apply]
    by_cases ha : a < i'
    · left
      have ha' : a < (⟨j, hj⟩ : Fin n) := by
        have : (a : ℕ) < i' := ha
        show (a : ℕ) < j
        omega
      rw [if_pos ha, if_pos ha']
    · right
      rw [if_neg ha]
      split <;> rfl
  -- and the levels behind the `0` are weakly equivalent to it
  exact (isWeakEquivalence_toUnit_iff (hX.2 i' (fun _ => ⦋1⦌) x)).1 hp

/-- For an n-fold Segal space, `j`-connectedness is a condition on a single space: the level
`(1, …, 1, 0, …, 0)` with `j` ones, the space of `j`-morphisms, is weakly contractible. In this
sense a `j`-connected n-fold Segal space has only one `j`-morphism. -/
theorem isJConnected_iff_cell {X : NUpleSimplicialSpace.{u} n} (hX : IsNFoldSegal X) {j : ℕ}
    (hj : j < n) :
    IsJConnected j X ↔ IsWeakEquivalence (toUnit
      (X.obj (op fun a : Fin n => if (a : ℕ) < j then ⦋1⦌ else ⦋0⦌))) := by
  have e : (freezeFunctor (⟨j, hj⟩ : Fin n) fun _ => ⦋1⦌).obj (zeroIndex n) =
      fun a : Fin n => if (a : ℕ) < j then ⦋1⦌ else ⦋0⦌ := by
    funext a
    rw [freezeFunctor_obj_apply]
    by_cases ha : a < (⟨j, hj⟩ : Fin n)
    · rw [if_pos ha, if_pos (show (a : ℕ) < j from ha)]
    · rw [if_neg ha, if_neg (show ¬ (a : ℕ) < j from ha)]
      split <;> rfl
  constructor
  · intro h
    have := h ⟨j, hj⟩ rfl (zeroIndex n)
    rwa [e] at this
  · intro h i hi x
    obtain rfl : i = ⟨j, hj⟩ := Fin.ext hi
    rw [← e] at h
    exact (isWeakEquivalence_toUnit_iff (hX.2 _ (fun _ => ⦋1⦌) x)).1 h

/-- A k-monoidal m-hybrid Segal space is l-monoidal (m+k-l)-hybrid for every `l ≤ k`. -/
theorem IsKMonoidal.of_le {X : NUpleSimplicialSpace.{u} n} {k m l : ℕ} (h : IsKMonoidal k m X)
    (hl : l ≤ k) (hk : k ≤ n) : IsKMonoidal l (m + k - l) X := by
  have e : m + k - l + l = m + k := by omega
  refine ⟨e.symm ▸ h.1, fun j hj => ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact (h.2 k' rfl).of_le h.1.1 (by omega) (by omega)

/-- With no delooping and no discrete direction, k-monoidal means complete. -/
theorem isKMonoidal_zero_iff (X : NUpleSimplicialSpace.{u} n) :
    IsKMonoidal 0 0 X ↔ IsHybrid 0 X :=
  ⟨fun h => h.1, fun h => ⟨h, fun j hj => absurd hj (Nat.succ_ne_zero j)⟩⟩

/-- With more delooping directions than `X` has directions, which the source does not consider,
there is no place to be connected at, and k-monoidal m-hybrid means (m+k)-hybrid. -/
theorem isKMonoidal_iff_of_lt {k : ℕ} (m : ℕ) (h : n < k) (X : NUpleSimplicialSpace.{u} n) :
    IsKMonoidal k m X ↔ IsKMonoidal 0 (m + k) X :=
  ⟨fun hX => ⟨hX.1, fun j hj => absurd hj (Nat.succ_ne_zero j)⟩,
    fun hX => ⟨hX.1, fun j hj i hi => absurd i.2 (by omega)⟩⟩

/-- A monoidal m-hybrid Segal space, the case `k = 1`: an (m+1)-hybrid Segal space that is
connected. -/
theorem isKMonoidal_one_iff (m : ℕ) (X : NUpleSimplicialSpace.{u} n) :
    IsKMonoidal 1 m X ↔ IsKMonoidal 0 (m + 1) X ∧ IsJConnected 0 X :=
  ⟨fun h => ⟨⟨h.1, fun j hj => absurd hj (Nat.succ_ne_zero j)⟩, h.2 0 rfl⟩,
    fun h => ⟨h.1.1, fun j hj => by
      obtain rfl : j = 0 := by omega
      exact h.2⟩⟩

/-! ### Behind a `0` there is only a point -/

/-- In a k-monoidal Segal space with at least `k` directions, every level behind a `0` at a
place `i < k`, with entries `1` before it, is weakly contractible: up to contractible choice
there is a single object, a single 1-morphism, and so on up to a single (k-1)-morphism. -/
theorem IsKMonoidal.isWeakEquivalence_toUnit_freeze {X : NUpleSimplicialSpace.{u} n} {k m : ℕ}
    (h : IsKMonoidal k m X) (hk : k ≤ n) (i : Fin n) (hi : (i : ℕ) < k)
    (x : Fin n → SimplexCategory) :
    IsWeakEquivalence (toUnit (X.obj (op ((freezeFunctor i fun _ => ⦋1⦌).obj x)))) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact (h.2 k' rfl).of_le h.1.1 (by omega) (by omega) i rfl x

/-- The definition in the words of the source, when the levels with an entry `0` at the first `m + k`
places are sets. For `k ≤ n` such an n-uple simplicial space is k-monoidal m-hybrid exactly when it
is an n-fold Segal space with Kan levels, complete at the places after the first `m + k`, for which
the diagrams behind a `0` at the first `m + k` places are constant diagrams at sets, and those behind
a `0` at a place `i < k` with entries `1` before it are constant diagrams at the point. -/
theorem isKMonoidal_iff_iso_const {k : ℕ} (hk : k ≤ n) (m : ℕ) {X : NUpleSimplicialSpace.{u} n}
    (hd : ∀ (K : Fin n → SimplexCategory) (j : Fin n), (j : ℕ) < m + k → K j = ⦋0⦌ →
      ∃ S : Type u, Nonempty (X.obj (op K) ≅ discrete.obj S)) :
    IsKMonoidal k m X ↔ IsNFoldSegal X ∧ (∀ K, SSet.KanComplex (X.obj K)) ∧
      (∀ i : Fin n, m + k ≤ (i : ℕ) → SatisfiesCSS X i) ∧
      (∀ j : Fin n, (j : ℕ) < m + k → ∀ x : Fin n → SimplexCategory, ∃ S : Type u,
        Nonempty ((freezeFunctor j x).op ⋙ X ≅ NUpleSimplicialSpace.const n (discrete.obj S))) ∧
      ∀ i : Fin n, (i : ℕ) < k → Nonempty ((freezeFunctor i fun _ => ⦋1⦌).op ⋙ X ≅
        NUpleSimplicialSpace.const n (discrete.obj PUnit)) := by
  constructor
  · intro h
    obtain ⟨hS, hK, hC, hX⟩ := (isHybrid_iff_iso_const_discrete (m + k) fun j hj x y =>
      hd _ j hj (by rw [freezeFunctor_obj_apply, if_neg (lt_irrefl j), if_pos rfl])).1 h.1
    refine ⟨hS, hK, hC, hX, fun i hi => ?_⟩
    obtain ⟨S, ⟨e⟩⟩ := hX i (by omega) fun _ => ⦋1⦌
    obtain ⟨_⟩ := (isWeakEquivalence_toUnit_discrete_iff S).1 ((isWeakEquivalence_toUnit_iff
      (isWeakEquivalence_of_isIso (e.hom.app (op (zeroIndex n))))).1
        (h.isWeakEquivalence_toUnit_freeze hk i hi (zeroIndex n)))
    exact ⟨e ≪≫ (Functor.const _).mapIso (discrete.mapIso (Equiv.ofUnique S PUnit).toIso)⟩
  · rintro ⟨hS, hK, hC, hX, hp⟩
    refine ⟨⟨hS, fun _ => hK _, hC, fun j hj => SatisfiesSC.of_iso (hX j hj)⟩, ?_⟩
    rintro j hj i rfl x
    obtain ⟨e⟩ := hp i (by omega)
    exact (isWeakEquivalence_toUnit_iff (isWeakEquivalence_of_isIso (e.hom.app (op x)))).2
      ((isWeakEquivalence_toUnit_discrete_iff PUnit).2 ⟨inferInstance⟩)

/-- One object up to a contractible choice. The constant diagram at the nerve of the codiscrete
category on a nonempty type `T` is k-monoidal for every `k`, since the nerve is a contractible Kan
complex, although its space of objects has a point for every element of `T`. -/
theorem isKMonoidal_const_nerve_codiscrete (T : Type u) [Nonempty T] (k m : ℕ) :
    IsKMonoidal k m (NUpleSimplicialSpace.const n (nerve (Codiscrete T))) := by
  obtain ⟨t⟩ := ‹Nonempty T›
  refine ⟨isHybrid_const_nerve_codiscrete T t _ n, fun j _ i _ x => ?_⟩
  change IsWeakEquivalence (toUnit (nerve (Codiscrete T)))
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  rw [toUnit_unique (toUnit (nerve (Codiscrete T)))
    (SSet.stdSimplex.isTerminalObj₀.from (nerve (Codiscrete T)) ≫ toUnit Δ[0])]
  exact (isWeakEquivalence_of_contraction _ _ (nerveCodiscreteContraction T t _)).comp
    (isWeakEquivalence_of_isIso _)

/-- A monoidal Segal space is a weak monoid: for all `a` and `b` the map from the level
`(a + b, k_1, …)` to the product of the levels `(a, k_1, …)` and `(b, k_1, …)`, given by the front
face and the back face in the first direction, is a weak homotopy equivalence. -/
theorem IsKMonoidal.isWeakEquivalence_lift_subinterval {X : NUpleSimplicialSpace.{u} (n + 1)}
    {m : ℕ} (h : IsKMonoidal 1 m X) (k : Fin (n + 1) → SimplexCategory) (a b : ℕ) :
    IsWeakEquivalence (lift
      ((X.slice 0 k).map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op)
      ((X.slice 0 k).map (SimplexCategory.subinterval (n := a + b) a b le_rfl).op)) := by
  have hidx : (sliceFunctor (0 : Fin (n + 1)) k).obj ⦋0⦌ =
      (freezeFunctor (0 : Fin (n + 1)) fun _ => ⦋1⦌).obj k := by
    funext j
    rw [freezeFunctor_obj_apply, if_neg (Fin.not_lt_zero j)]
    show (if j = 0 then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (k j)).obj ⦋0⦌
      = _
    split <;> rfl
  have h0 : IsWeakEquivalence (toUnit ((X.slice 0 k) _⦋0⦌)) := by
    show IsWeakEquivalence (toUnit (X.obj (op ((sliceFunctor (0 : Fin (n + 1)) k).obj ⦋0⦌))))
    rw [hidx]
    exact h.isWeakEquivalence_toUnit_freeze (Nat.succ_pos n) 0 Nat.zero_lt_one k
  have hK : ∀ j : SimplexCategory, SSet.KanComplex ((X.slice 0 k).obj (op j)) :=
    fun j => h.1.2.1 _
  have := hK ⦋a⦌
  have := hK ⦋b⦌
  have := hK ⦋0⦌
  exact isWeakEquivalence_lift_of_isHomotopyPullback_of_isWeakEquivalence_toUnit h0
    ((h.1.1.1 0 k).2 a b)

/-! ### The loop object -/

/-- The underlying space of a monoidal Segal space is the looping of its delooping (Definition
3.14 and Remark 3.16 of the source): if `X` is k-monoidal m-hybrid, the cell map from each level
`K` of the `k`-fold looping of `X` at any object to the level `X_{1, …, 1, K}` with `k` entries
`1` is a weak homotopy equivalence. -/
theorem IsKMonoidal.isWeakEquivalence_toCell {k m : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)}
    (h : IsKMonoidal k m X) (x : X.Obj) (K : Fin n → SimplexCategory) :
    IsWeakEquivalence (NUpleSimplicialSpace.iteratedLooping.toCell k X x K) := by
  refine NUpleSimplicialSpace.isWeakEquivalence_toCell k X x (fun M => h.1.2.1 M.unop)
    (fun L i hi h0 h1 => ?_) K
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hc : IsJConnected i X := (h.2 k' rfl).of_le h.1.1 (by omega) (by omega)
  exact (isJConnected_iff i X).1 hc i rfl L h0 h1

/-! ### Adjoints below the monoidal degree -/

/-- The multi-index of the `j`-morphisms of an n-uple simplicial space is the multi-index with
`j` entries `1` followed by entries `0`. -/
theorem cellIndexFunctor_obj_one_zero {j : ℕ} (hj : j < n) :
    (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌) =
      (freezeFunctor (⟨j, hj⟩ : Fin n) fun _ => ⦋1⦌).obj (zeroIndex n) := by
  funext i
  rw [freezeFunctor_obj_apply]
  show (if (i : ℕ) + 1 < j then (Functor.const (SimplexCategory × SimplexCategory)).obj ⦋1⦌
    else if (i : ℕ) + 1 = j then CategoryTheory.Prod.fst _ _
    else if (i : ℕ) = j then CategoryTheory.Prod.snd _ _
    else (Functor.const _).obj ⦋0⦌).obj (⦋1⦌, ⦋0⦌) = _
  by_cases h1 : (i : ℕ) + 1 < j
  · rw [if_pos h1, if_pos (show i < (⟨j, hj⟩ : Fin n) from by show (i : ℕ) < j; omega)]
    rfl
  · rw [if_neg h1]
    by_cases h2 : (i : ℕ) + 1 = j
    · rw [if_pos h2, if_pos (show i < (⟨j, hj⟩ : Fin n) from by show (i : ℕ) < j; omega)]
      rfl
    · rw [if_neg h2, if_neg (show ¬ i < (⟨j, hj⟩ : Fin n) from by
        show ¬ (i : ℕ) < j; omega)]
      by_cases h3 : (i : ℕ) = j
      · rw [if_pos h3, if_pos (Fin.ext h3)]
        rfl
      · rw [if_neg h3, if_neg (fun h => h3 (congrArg Fin.val h))]
        rfl

/-- In a k-monoidal Segal space the `j`-morphisms with `j < k` have adjoints for free: the space
of `j`-morphisms is weakly contractible, so every `j`-morphism is isomorphic to an identity,
and an identity is adjoint to itself. -/
theorem IsKMonoidal.admitsAdjoints_of_lt {X : NUpleSimplicialSpace.{u} n} {k m : ℕ}
    (h : IsKMonoidal k m X) (hk : k ≤ n) {j : ℕ} (hj : j < k) : AdmitsAdjoints j X := by
  have hjn : j < n := lt_of_lt_of_le hj hk
  have hK : SSet.KanComplex (((X.cells j) _⦋1⦌) _⦋0⦌) := h.1.2.1 _
  have hc : IsWeakEquivalence (toUnit (((X.cells j) _⦋1⦌) _⦋0⦌)) := by
    show IsWeakEquivalence (toUnit (X.obj (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))))
    rw [cellIndexFunctor_obj_one_zero hjn]
    exact h.isWeakEquivalence_toUnit_freeze hk ⟨j, hjn⟩ hj (zeroIndex n)
  intro f
  obtain ⟨u, hu, hs, ht⟩ := HoArrow.exists_isIso_of_isWeakEquivalence_toUnit hc f
    (degenerateSimplex (X.cells j) 1
      ((((X.cells j).δ (1 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌) f))
  have key : AdmitsAdjoints.IsAdjointPair (X.cells j) f f :=
    ⟨_, unitCounitCell_degenerateSimplex _,
      ⟨u, hu, hs, ht.trans (edgeOf_degenerateSimplex _ _ 1 2).symm⟩,
      ⟨u, hu, hs, ht.trans (edgeOf_degenerateSimplex _ _ 2 3).symm⟩⟩
  exact ⟨⟨f, key⟩, ⟨f, key⟩⟩

/-- For a k-monoidal Segal space, having adjoints is a condition on the `j`-morphisms with
`j ≥ k` only: for `j = k` these are the objects of the underlying Segal space, where adjoints
are duals, and for `j > k` they are its morphisms. -/
theorem IsKMonoidal.hasAdjoints_iff {X : NUpleSimplicialSpace.{u} n} {k m : ℕ}
    (h : IsKMonoidal k m X) (hk : k ≤ n) :
    HasAdjoints X ↔ ∀ j : ℕ, 0 < j → k ≤ j → j < n → AdmitsAdjoints j X :=
  ⟨fun hX j hj0 _ hjn => hX j hj0 hjn, fun hX j hj0 hjn =>
    (Nat.lt_or_ge j k).elim (fun hjk => h.admitsAdjoints_of_lt hk hjk)
      fun hkj => hX j hj0 hkj hjn⟩

/-! ### A monoid is a monoidal set -/

/-- The nerve of a monoid, with discrete levels, is a monoidal 0-hybrid Segal space with no
further direction: the delooping of the discrete space of elements of the monoid. -/
theorem isKMonoidal_nerve_singleObj (M : Type u) [Monoid M] :
    IsKMonoidal 1 0 (NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete)) := by
  refine ⟨⟨isNFoldSegal_ofSimplicial_nerve _, fun _ => discrete_kanComplex _,
    fun i hi => absurd i.2 (by omega), fun j _ k => ?_⟩, fun j _ i _ x => ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact SatisfiesSC.of_iso (fun k => ⟨_, ⟨ofSimplicialFreezeIso _ k⟩⟩) k
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (isWeakEquivalence_toUnit_discrete_iff _).2
      ⟨(nerveEquiv (C := SingleObj M)).unique⟩

/-- A diagram that is constant in its last direction is not monoidal in that direction: the bar
construction of a non-trivial monoid, extended by a constant direction, is not (k+1)-monoidal. -/
theorem not_isKMonoidal_extension_bar {k : ℕ} (A : Type u) [AddCommMonoid A] [Nontrivial A]
    (m : ℕ) : ¬ IsKMonoidal (k + 1) m (bar k A).extension :=
  fun h => not_isJConnected_extension_bar A (h.2 k rfl)

/-! ### A monoidal category: a partially ordered commutative monoid -/

/-- The ordered bar construction of a partially ordered commutative monoid `P`, such as the
natural numbers with addition, is a k-monoidal complete 1-fold Segal space in delooped form: a
k-hybrid (k+1)-fold Segal space that is (k-1)-connected. Its first `k` places are discrete and
its last direction, the nerve of the order, is complete. For `k = 1` this is the 1-hybrid 2-fold
Segal space of a monoidal category, here the category of the order with the addition as
tensor product. -/
theorem isKMonoidal_orderedBar {k : ℕ} (P : Type u) [AddCommMonoid P] [PartialOrder P]
    [IsOrderedAddMonoid P] : IsKMonoidal k 0 (orderedBar k P) := by
  refine ⟨⟨orderedBar_isNFoldSegal P, orderedBar_kanComplex P, fun i hi => ?_, fun j hj x => ?_⟩,
    fun j hj i hi x => ?_⟩
  · obtain rfl : i = Fin.last k := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    exact orderedBar_satisfiesCSS_last P
  · obtain ⟨i, rfl⟩ : ∃ i : Fin k, i.castSucc = j := ⟨⟨j, by omega⟩, rfl⟩
    exact SatisfiesSC.of_iso (fun x => ⟨PUnit, ⟨orderedBar_freeze_castSucc_iso P i x⟩⟩) x
  · obtain ⟨i', rfl⟩ : ∃ i' : Fin k, i'.castSucc = i := ⟨⟨i, by omega⟩, rfl⟩
    exact isWeakEquivalence_toUnit_orderedBar P (i := i') (freezeFunctor_len_self _ _ x)

/-- The Segal space underlying the k-monoidal ordered bar construction, made of its levels
`(1, …, 1, •)` with `k` ones, is the nerve of the partial order `P`. -/
theorem nonempty_orderedBar_slice_iso_nerve {k : ℕ} (P : Type u) [AddCommMonoid P]
    [PartialOrder P] :
    Nonempty ((orderedBar k P).slice (Fin.last k) (fun _ => ⦋1⦌) ≅ nerve P ⋙ discrete) :=
  ⟨orderedBarSliceCubeIso P⟩

/-- Every partially ordered commutative monoid `P` underlies a k-monoidal complete Segal space,
for every `k`: there is a k-monoidal 0-hybrid (k+1)-fold Segal space that is `j`-connected for
every `j < k` and whose levels `(1, …, 1, •)` form the nerve of `P`, with discrete levels. -/
theorem exists_isKMonoidal_slice_iso_nerve (k : ℕ) (P : Type u) [AddCommMonoid P]
    [PartialOrder P] [IsOrderedAddMonoid P] :
    ∃ X : NUpleSimplicialSpace.{u} (k + 1), IsKMonoidal k 0 X ∧
      (∀ j : ℕ, j < k → IsJConnected j X) ∧
      Nonempty (X.slice (Fin.last k) (fun _ => ⦋1⦌) ≅ nerve P ⋙ discrete) :=
  ⟨orderedBar k P, isKMonoidal_orderedBar P, fun j hj i hi x => by
    obtain ⟨i', rfl⟩ : ∃ i' : Fin k, i'.castSucc = i := ⟨⟨i, by omega⟩, rfl⟩
    exact isWeakEquivalence_toUnit_orderedBar P (i := i') (freezeFunctor_len_self _ _ x),
    ⟨orderedBarSliceCubeIso P⟩⟩

/-- The ordered bar construction of a non-trivial `P` is not k-connected: its level
`(1, …, 1, 0)` is the set of objects of the underlying category, the elements of `P`. -/
theorem not_isJConnected_orderedBar {k : ℕ} (P : Type u) [AddCommMonoid P] [PartialOrder P]
    [Nontrivial P] : ¬ IsJConnected k (orderedBar k P) := fun h =>
  not_subsingleton P (subsingleton_of_isWeakEquivalence_toUnit_orderedBar P
    (fun i => by rw [freezeFunctor_obj_apply, if_pos (Fin.castSucc_lt_last i)])
    (h (Fin.last k) rfl (zeroIndex (k + 1))))

/-- The ordered bar construction of a non-trivial `P` is k-monoidal but not (k+1)-monoidal: its
last direction is the category, not a delooping direction. -/
theorem not_isKMonoidal_succ_orderedBar {k : ℕ} (P : Type u) [AddCommMonoid P] [PartialOrder P]
    [Nontrivial P] (m : ℕ) : ¬ IsKMonoidal (k + 1) m (orderedBar k P) :=
  fun h => not_isJConnected_orderedBar P (h.2 k rfl)

/-! ### The framed tangles -/

/-- The framed tangles of codimension `e` are `j`-connected for every `j < e`: a level with a
single interval in one of the first `e` directions holds only the empty tangles, one for each
choice of the intervals. -/
theorem isJConnected_tang (r : ℕ) {e n j : ℕ} (h : j < e) :
    IsJConnected j (HigherTangle.Tang r e n) := fun i hi k =>
  HigherTangle.Tang.isWeakEquivalence_toUnit_of_len_eq_zero _ i (hi ▸ h)
    (by
      show ((freezeFunctor i fun _ => ⦋1⦌).obj k i).len = 0
      rw [freezeFunctor_obj_apply, if_neg (lt_irrefl i), if_pos rfl])

end HigherCat
