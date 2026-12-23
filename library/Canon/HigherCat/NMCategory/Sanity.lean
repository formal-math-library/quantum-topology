import Canon.HigherCat.HoInvertible.Sanity
import Canon.HigherCat.NCategory.Sanity
import Canon.HigherCat.NMCategory

/-!
# Tests of (n,m)-categories

* Form: nothing is asked of invertibility above the number of directions; the morphisms of
  dimension above `m + 1` are the morphisms of dimension above `m` of the spaces of arrows; an
  `(∞, m)`-category is an `(∞, N)`-category whose morphisms above `m` are invertible; for a
  finite `n` an (n,m)-category has `n` directions and is an n-category; an (n,n)-category is an
  n-category; the condition weakens as `m` grows; the arrows between two objects of an
  (n+1,m+1)-category form an (n,m)-category; an `(∞, 0)`-category without directions is a Kan
  complex, a (0,0)-category a homotopically discrete one.
* Examples: the nerve of a partially ordered set is a (1,1)-category; the nerve of a category,
  with discrete levels, is a (1,0)-category exactly when all its arrows are identities, so a
  set is one; a Kan complex, as a constant simplicial space, is an `(∞, 0)`-category.
* Non-examples: the nerve of `0 < 1` is a (1,1)-category and neither a (1,0)-category nor an
  `(∞, 0)`-category; the nerve of a non-trivial group is an `(∞, 0)`-category and not a
  (0,0)-category.
-/

namespace HigherCat

universe v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

variable {N : ℕ}

/-! ### The form of the definition -/

/-- Without a direction nothing is asked. -/
theorem areInvertibleAbove_zeroDirections (m : ℕ) (X : NUpleSimplicialSpace.{u} 0) :
    AreInvertibleAbove m X := by
  cases m with
  | zero => exact (Iff.of_eq (AreInvertibleAbove.eq_1 0 X)).2 trivial
  | succ m => exact (Iff.of_eq (AreInvertibleAbove.eq_1 (m + 1) X)).2 trivial

/-- For `m = 0` every arrow is invertible and the condition holds in all the spaces of arrows. -/
theorem areInvertibleAbove_zero_iff (X : NUpleSimplicialSpace.{u} (N + 1)) :
    AreInvertibleAbove 0 X ↔
      (∀ f : (X.zeroSlice _⦋1⦌) _⦋0⦌, IsHoInvertible X.zeroSlice f) ∧
        ∀ x y : X.Obj, AreInvertibleAbove 0 (X.homSpace x y) :=
  Iff.of_eq (AreInvertibleAbove.eq_2 N X)

/-- The morphisms of dimension above `m + 1` are the morphisms of dimension above `m` of the
spaces of arrows. -/
theorem areInvertibleAbove_succ_iff (m : ℕ) (X : NUpleSimplicialSpace.{u} (N + 1)) :
    AreInvertibleAbove (m + 1) X ↔ ∀ x y : X.Obj, AreInvertibleAbove m (X.homSpace x y) :=
  Iff.of_eq (AreInvertibleAbove.eq_3 m N X)

/-- Nothing is asked above the number of directions. -/
theorem areInvertibleAbove_of_le {m : ℕ} (h : N ≤ m) (X : NUpleSimplicialSpace.{u} N) :
    AreInvertibleAbove m X := by
  induction N generalizing m with
  | zero => exact areInvertibleAbove_zeroDirections m X
  | succ N ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact (areInvertibleAbove_succ_iff m X).2 fun x y => ih (by omega) _

/-- If the morphisms above dimension `m` are invertible, so are those above a larger one. -/
theorem AreInvertibleAbove.mono {m m' : ℕ} (h : m ≤ m') {X : NUpleSimplicialSpace.{u} N}
    (hX : AreInvertibleAbove m X) : AreInvertibleAbove m' X := by
  induction N generalizing m m' with
  | zero => exact areInvertibleAbove_zeroDirections m' X
  | succ N ih =>
    cases m' with
    | zero =>
      obtain rfl : m = 0 := by omega
      exact hX
    | succ m' =>
      refine (areInvertibleAbove_succ_iff m' X).2 fun x y => ?_
      cases m with
      | zero => exact ih (Nat.zero_le m') (((areInvertibleAbove_zero_iff X).1 hX).2 x y)
      | succ m => exact ih (by omega) ((areInvertibleAbove_succ_iff m X).1 hX x y)

/-! ### (n,m)-categories -/

/-- An `(∞, m)`-category is an `(∞, N)`-category whose morphisms of dimension above `m` are
invertible. -/
theorem isNMCategory_top_iff (m : ℕ) (X : NUpleSimplicialSpace.{u} N) :
    IsNMCategory ⊤ m X ↔ IsInftyNCategory X ∧ AreInvertibleAbove m X :=
  and_congr_left fun _ =>
    ⟨fun h => h.elim (fun h => h.2) fun h => absurd h.1 (ENat.top_ne_natCast N), fun h =>
      Or.inl ⟨rfl, h⟩⟩

/-- For a finite `n`, an (n,m)-category has `n` directions and is an n-category whose morphisms
of dimension above `m` are invertible. -/
theorem isNMCategory_natCast_iff (n m : ℕ) (X : NUpleSimplicialSpace.{u} N) :
    IsNMCategory n m X ↔ n = N ∧ IsNCategory X ∧ AreInvertibleAbove m X :=
  ⟨fun h => h.1.elim (fun h' => absurd h'.1 (ENat.natCast_ne_top n)) fun h' =>
      ⟨Nat.cast_inj.1 h'.1, h'.2, h.2⟩,
    fun h => ⟨Or.inr ⟨congrArg _ h.1, h.2.1⟩, h.2.2⟩⟩

/-- An (n,n)-category is an n-category. -/
theorem isNMCategory_self_iff (X : NUpleSimplicialSpace.{u} N) :
    IsNMCategory N N X ↔ IsNCategory X :=
  (isNMCategory_natCast_iff N N X).trans
    ⟨fun h => h.2.1, fun h => ⟨rfl, h, areInvertibleAbove_of_le le_rfl X⟩⟩

/-- An `(∞, N)`-category is an `(∞, m)`-category for every `m ≥ N`. -/
theorem isNMCategory_top_iff_of_le {m : ℕ} (h : N ≤ m) (X : NUpleSimplicialSpace.{u} N) :
    IsNMCategory ⊤ m X ↔ IsInftyNCategory X :=
  (isNMCategory_top_iff m X).trans ⟨fun h' => h'.1, fun h' => ⟨h', areInvertibleAbove_of_le h X⟩⟩

/-- An (n,m)-category is an (n,m')-category for every `m' ≥ m`. -/
theorem IsNMCategory.mono {n : ℕ∞} {m m' : ℕ} (h : m ≤ m') {X : NUpleSimplicialSpace.{u} N}
    (hX : IsNMCategory n m X) : IsNMCategory n m' X :=
  ⟨hX.1, hX.2.mono h⟩

/-- An (n,m)-category with `n` finite is an `(∞, m)`-category. -/
theorem IsNMCategory.top {n m : ℕ} {X : NUpleSimplicialSpace.{u} N} (hX : IsNMCategory n m X) :
    IsNMCategory ⊤ m X :=
  (isNMCategory_top_iff m X).2
    ⟨((isNMCategory_natCast_iff n m X).1 hX).2.1.isInftyNCategory,
      ((isNMCategory_natCast_iff n m X).1 hX).2.2⟩

/-- The arrows between two objects of an `(∞, m + 1)`-category form an `(∞, m)`-category. -/
theorem IsNMCategory.homSpace_top {m : ℕ} {X : NUpleSimplicialSpace.{u} (N + 1)}
    (hX : IsNMCategory ⊤ (m + 1) X) (x y : X.Obj) : IsNMCategory ⊤ m (X.homSpace x y) :=
  (isNMCategory_top_iff m _).2
    ⟨((isNMCategory_top_iff (m + 1) X).1 hX).1.homSpace x y,
      (areInvertibleAbove_succ_iff m X).1 ((isNMCategory_top_iff (m + 1) X).1 hX).2 x y⟩

/-- The arrows between two objects of an (n+1,m+1)-category form an (n,m)-category. -/
theorem IsNMCategory.homSpace {m : ℕ} {X : NUpleSimplicialSpace.{u} (N + 1)}
    (hX : IsNMCategory (N + 1 : ℕ) (m + 1) X) (x y : X.Obj) :
    IsNMCategory N m (X.homSpace x y) :=
  (isNMCategory_natCast_iff N m _).2
    ⟨rfl, ((isNMCategory_natCast_iff (N + 1) (m + 1) X).1 hX).2.1.homSpace x y,
      (areInvertibleAbove_succ_iff m X).1
        ((isNMCategory_natCast_iff (N + 1) (m + 1) X).1 hX).2.2 x y⟩

/-- An `(∞, 0)`-category without directions is a space: a Kan complex. -/
theorem isNMCategory_top_zero_iff_kanComplex (X : NUpleSimplicialSpace.{u} 0) :
    IsNMCategory ⊤ 0 X ↔ SSet.KanComplex (X.obj (op (zeroIndex 0))) :=
  (isNMCategory_top_iff_of_le le_rfl X).trans (isInftyNCategory_zero_iff X)

/-- A (0,0)-category is a set up to homotopy: a homotopically discrete Kan complex. -/
theorem isNMCategory_zero_zero_iff (X : NUpleSimplicialSpace.{u} 0) :
    IsNMCategory (0 : ℕ) 0 X ↔
      SSet.KanComplex (X.obj (op (zeroIndex 0))) ∧
        IsHomotopicallyDiscrete (X.obj (op (zeroIndex 0))) :=
  (isNMCategory_self_iff X).trans (isNCategory_zero_iff X)

/-- In this model an (n,m)-category with `n` finite has exactly `n` directions. -/
theorem not_isNMCategory_of_ne {n : ℕ} (h : n ≠ N) (m : ℕ) (X : NUpleSimplicialSpace.{u} N) :
    ¬ IsNMCategory n m X :=
  fun hX => h ((isNMCategory_natCast_iff n m X).1 hX).1

/-! ### Examples -/

/-- With one direction, the condition for `m = 0` says that every arrow is invertible. -/
theorem areInvertibleAbove_zero_ofSimplicial_iff (Z : SimplicialObject SSet.{u}) :
    AreInvertibleAbove 0 (ofSimplicial.obj Z) ↔ ∀ f : (Z _⦋1⦌) _⦋0⦌, IsHoInvertible Z f :=
  (areInvertibleAbove_zero_iff (ofSimplicial.obj Z)).trans
    ⟨fun h => h.1, fun h => ⟨h, fun _ _ => areInvertibleAbove_zeroDirections 0 _⟩⟩

/-- In the nerve of a category, with discrete levels, every arrow is invertible exactly when
every arrow of the category is an isomorphism. -/
theorem areInvertibleAbove_zero_nerve_iff (C : Type u) [Category.{v} C] :
    AreInvertibleAbove 0 (ofSimplicial.obj (nerve C ⋙ discrete)) ↔
      ∀ (a b : C) (f : a ⟶ b), IsIso f :=
  (areInvertibleAbove_zero_ofSimplicial_iff _).trans
    ⟨fun h _ _ f => (isHoInvertible_nerve_iff C f).1 (h _), fun h f =>
      (mem_hoInvertibles_obj_zero_iff _ f).1
        ((hoInvertibles_nerve_eq_top_iff C).2 h ▸ (trivial : f ∈ (⊤ : Set _)))⟩

/-- The nerve of a partially ordered set is a (1,1)-category. -/
theorem isNMCategory_one_one_nerve_of_partialOrder (P : Type u) [PartialOrder P] :
    IsNMCategory (1 : ℕ) 1 (ofSimplicial.obj (nerve P ⋙ discrete)) :=
  (isNMCategory_self_iff _).2 (isNCategory_nerve_of_partialOrder P)

/-- The nerve of a category, with discrete levels, is a (1,0)-category exactly when every arrow
of the category is an identity arrow: the category is a set. -/
theorem isNMCategory_one_zero_nerve_iff (C : Type u) [Category.{v} C] :
    IsNMCategory (1 : ℕ) 0 (ofSimplicial.obj (nerve C ⋙ discrete)) ↔
      ∀ (a b : C) (f : a ⟶ b), ∃ h : a = b, f = eqToHom h :=
  (isNMCategory_natCast_iff 1 0 _).trans
    ⟨fun h a b f => (isNCategory_nerve_iff C).1 h.2.1 a b f
        ((areInvertibleAbove_zero_nerve_iff C).1 h.2.2 a b f),
      fun h => ⟨rfl, (isNCategory_nerve_iff C).2 fun a b f _ => h a b f,
        (areInvertibleAbove_zero_nerve_iff C).2 fun _ _ f => by
          obtain ⟨rfl, rfl⟩ := h _ _ f
          exact inferInstance⟩⟩

/-- A set, as a category with identity arrows only, is a (1,0)-category. -/
theorem isNMCategory_one_zero_nerve_discrete (S : Type u) :
    IsNMCategory (1 : ℕ) 0 (ofSimplicial.obj (nerve (Discrete S) ⋙ discrete)) :=
  (isNMCategory_one_zero_nerve_iff (Discrete S)).2 fun _ _ f =>
    ⟨Discrete.ext (Discrete.eq_of_hom f), Subsingleton.elim _ _⟩

/-- A Kan complex, as a constant simplicial space, is an `(∞, 0)`-category with one direction:
its arrows are identity arrows. -/
theorem isNMCategory_top_zero_const_one_iff (K : SSet.{u}) :
    IsNMCategory ⊤ 0 (NUpleSimplicialSpace.const 1 K) ↔ SSet.KanComplex K :=
  (isNMCategory_top_iff 0 _).trans
    ⟨fun h => (isInftyNCategory_const_iff 1 K).1 h.1, fun h =>
      ⟨(isInftyNCategory_const_iff 1 K).2 h, (areInvertibleAbove_zero_iff _).2
        ⟨fun f => isHoInvertible_const_obj K f, fun _ _ => areInvertibleAbove_zeroDirections 0 _⟩⟩⟩

/-! ### Non-examples -/

/-- The nerve of the ordered set `0 < 1` is a (1,1)-category, and it is neither a (1,0)-category
nor an `(∞, 0)`-category: its arrow from `0` to `1` is not invertible. -/
theorem isNMCategory_nerve_fin_two :
    IsNMCategory (1 : ℕ) 1 (ofSimplicial.obj (nerve (Fin 2) ⋙ discrete)) ∧
      ¬ IsNMCategory (1 : ℕ) 0 (ofSimplicial.obj (nerve (Fin 2) ⋙ discrete)) ∧
        ¬ IsNMCategory ⊤ 0 (ofSimplicial.obj (nerve (Fin 2) ⋙ discrete)) :=
  ⟨isNMCategory_one_one_nerve_of_partialOrder (Fin 2),
    fun h => not_isHoInvertible_nerve_fin_two.1
      ((areInvertibleAbove_zero_ofSimplicial_iff _).1 h.2 _),
    fun h => not_isHoInvertible_nerve_fin_two.1
      ((areInvertibleAbove_zero_ofSimplicial_iff _).1 h.2 _)⟩

/-- Some (1,1)-category is not a (1,0)-category. -/
theorem exists_isNMCategory_one_one_and_not_one_zero :
    ∃ X : NUpleSimplicialSpace.{0} 1, IsNMCategory (1 : ℕ) 1 X ∧ ¬ IsNMCategory (1 : ℕ) 0 X :=
  ⟨_, isNMCategory_nerve_fin_two.1, isNMCategory_nerve_fin_two.2.1⟩

/-- The nerve of a non-trivial group is an `(∞, 0)`-category, a space, and not a
(0,0)-category: its loops are not trivial. -/
theorem isNMCategory_nerve_singleObj (G : Type u) [Group G] [Nontrivial G] :
    IsNMCategory ⊤ 0 (NUpleSimplicialSpace.const 0 (nerve (SingleObj G))) ∧
      ¬ IsNMCategory (0 : ℕ) 0 (NUpleSimplicialSpace.const 0 (nerve (SingleObj G))) :=
  ⟨(isNMCategory_top_iff_of_le le_rfl _).2
      (isInftyNCategory_and_not_isNCategory_nerve_singleObj G).1,
    fun h => (isInftyNCategory_and_not_isNCategory_nerve_singleObj G).2
      ((isNMCategory_self_iff _).1 h)⟩

/-- Some `(∞, 0)`-category without directions is not a (0,0)-category. -/
theorem exists_isNMCategory_top_zero_and_not_zero_zero :
    ∃ X : NUpleSimplicialSpace.{0} 0, IsNMCategory ⊤ 0 X ∧ ¬ IsNMCategory (0 : ℕ) 0 X :=
  ⟨_, (isNMCategory_nerve_singleObj (Multiplicative ℤ)).1,
    (isNMCategory_nerve_singleObj (Multiplicative ℤ)).2⟩

end HigherCat
