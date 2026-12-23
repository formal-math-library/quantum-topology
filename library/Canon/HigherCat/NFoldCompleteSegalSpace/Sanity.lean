import Canon.HigherCat.NFoldCompleteSegalSpace
import Canon.HigherCat.InftyCategory.Sanity
import Canon.HigherCat.NFold.Sanity
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.DiscreteDouble
import Canon.Lemmas.HigherCat.IsoNerve
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.HigherCat.OrderedBarComplete

/-!
# Tests of n-fold complete Segal spaces by iteration

* Form: without any direction an n-fold complete Segal space is a Kan complex; with one more
  direction it is a complete Segal object in the first direction whose levels are n-fold
  complete Segal spaces and whose level `0` is essentially constant; with one direction these
  are the complete Segal spaces.
* A model of `(∞, n)`-categories: an n-fold complete Segal space in the iterated sense is a
  complete n-fold Segal space, an `(∞, n)`-category of the library.
* Examples: a Kan complex, as a constant diagram, for every `n`; the nerve of a partially
  ordered set and the classification diagram of a category, with one direction; with two
  directions, a partially ordered set as a 2-category with only identity 2-morphisms, and the
  natural numbers as a 2-category with one object, the numbers as 1-morphisms and their order
  as 2-morphisms, whose level `1` is not essentially constant.
* Non-examples: the nerve of the category with two isomorphic objects is a Segal space and not
  complete; the diagram `(k, l) ↦ N(0 < 1)_l` is a complete Segal object in the first direction
  with complete Segal spaces as levels, and its level `0` is not essentially constant; the
  interval, as a constant diagram, has a level that is not a Kan complex.
-/

namespace HigherCat

universe v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

variable {n : ℕ}

/-! ### The form of the definition -/

/-- Without any direction an n-fold complete Segal space is a Kan complex. -/
theorem isNFoldCompleteSegalSpace_zero_iff (X : NUpleSimplicialSpace.{u} 0) :
    IsNFoldCompleteSegalSpace X ↔ SSet.KanComplex (X.obj (op (zeroIndex 0))) :=
  Iff.of_eq (IsNFoldCompleteSegalSpace.eq_1 X)

/-- The recursion: an (n+1)-uple simplicial space is an (n+1)-fold complete Segal space exactly
when it is a complete Segal space in its first direction for all later indices, each of its
levels in the first direction is an n-fold complete Segal space, and its level `0` is
essentially constant. -/
theorem isNFoldCompleteSegalSpace_succ_iff (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsNFoldCompleteSegalSpace X ↔
      (∀ k, IsCompleteSegalSpace (X.slice 0 k)) ∧
        (∀ m : SimplexCategory, IsNFoldCompleteSegalSpace (X.curry.obj (op m))) ∧
        IsEssentiallyConstant (X.curry.obj (op ⦋0⦌)) :=
  Iff.of_eq (IsNFoldCompleteSegalSpace.eq_2 n X)

/-- Every level in the first direction of an (n+1)-fold complete Segal space is an n-fold
complete Segal space. -/
theorem IsNFoldCompleteSegalSpace.curry_obj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsNFoldCompleteSegalSpace X) (m : SimplexCategory) :
    IsNFoldCompleteSegalSpace (X.curry.obj (op m)) :=
  ((isNFoldCompleteSegalSpace_succ_iff X).1 h).2.1 m

/-- Every level of an n-fold complete Segal space is a Kan complex. -/
theorem IsNFoldCompleteSegalSpace.kanComplex :
    ∀ {n : ℕ} {X : NUpleSimplicialSpace.{u} n}, IsNFoldCompleteSegalSpace X →
      ∀ k : Fin n → SimplexCategory, SSet.KanComplex (X.obj (op k))
  | 0, X, h, k => by
    obtain rfl : k = zeroIndex 0 := funext fun i => i.elim0
    exact (isNFoldCompleteSegalSpace_zero_iff X).1 h
  | n + 1, X, h, k => by
    have e : (consAt n (k 0)).obj (fun i => k i.succ) = k :=
      funext (Fin.cases rfl fun _ => rfl)
    exact e ▸ (h.curry_obj (k 0)).kanComplex fun i => k i.succ

/-- With one direction the n-fold complete Segal spaces are the complete Segal spaces. -/
theorem isNFoldCompleteSegalSpace_ofSimplicial_iff (Z : SimplicialObject SSet.{u}) :
    IsNFoldCompleteSegalSpace (ofSimplicial.obj Z) ↔ IsCompleteSegalSpace Z := by
  rw [isNFoldCompleteSegalSpace_succ_iff]
  constructor
  · rintro ⟨h, -, -⟩
    have h0 := h (zeroIndex 1)
    rwa [ofSimplicial_slice] at h0
  · intro h
    refine ⟨fun k => by rwa [ofSimplicial_slice], fun m =>
      (isNFoldCompleteSegalSpace_zero_iff _).2 (h.1.1 m.len), fun y => ?_⟩
    obtain rfl : y = zeroIndex 0 := funext fun i => i.elim0
    exact isWeakEquivalence_of_eq_id _ rfl (Z.map_id _)

/-! ### A model of `(∞, n)`-categories -/

/-- The functor putting a simplex in front of a multi-index, in its two forms. -/
theorem frontIndex_eq_consAt (a : SimplexCategory) : frontIndex (n := n) a = consAt n a :=
  Functor.pi_ext _ _ fun i => Fin.cases rfl (fun _ => rfl) i

/-- The level of an (n+1)-uple simplicial space at the first index `a`, in its two forms. -/
theorem curry_obj_eq_atFirstIndex (X : NUpleSimplicialSpace.{u} (n + 1)) (a : SimplexCategory) :
    X.curry.obj (op a) = atFirstIndex X a := by
  rw [NUpleSimplicialSpace.curry_obj, ← frontIndex_eq_consAt]
  rfl

/-- An n-fold complete Segal space in the iterated sense is a complete n-fold Segal space: it
satisfies the Segal condition in every direction, is essentially constant behind every `0`, and
is complete in every direction. -/
theorem IsNFoldCompleteSegalSpace.isCompleteNFoldSegal :
    ∀ {n : ℕ} {X : NUpleSimplicialSpace.{u} n}, IsNFoldCompleteSegalSpace X →
      IsCompleteNFoldSegal X
  | 0, X, h => (isCompleteNFoldSegal_zero_iff X).2 ((isNFoldCompleteSegalSpace_zero_iff X).1 h)
  | n + 1, X, h => by
    obtain ⟨h1, h2, h3⟩ := (isNFoldCompleteSegalSpace_succ_iff X).1 h
    simp only [curry_obj_eq_atFirstIndex] at h2 h3
    exact (isCompleteNFoldSegal_succ_iff_atFirstIndex X).2
      ⟨(isNFoldSegal_succ_iff X).2 ⟨fun k => (h1 k).1, fun a => (h2 a).isCompleteNFoldSegal.1, h3⟩,
        fun a => (h2 a).isCompleteNFoldSegal, h1 _⟩

/-- An n-fold complete Segal space in the iterated sense is an `(∞, n)`-category. -/
theorem IsNFoldCompleteSegalSpace.isInftyNCategory {X : NUpleSimplicialSpace.{u} n}
    (h : IsNFoldCompleteSegalSpace X) : IsInftyNCategory X :=
  h.isCompleteNFoldSegal

/-! ### Examples -/

/-- A simplicial set, as a constant diagram, is an n-fold complete Segal space exactly when it
is a Kan complex: a space is an `(∞, n)`-category all of whose morphisms are invertible. -/
theorem isNFoldCompleteSegalSpace_const_iff (n : ℕ) (K : SSet.{u}) :
    IsNFoldCompleteSegalSpace (NUpleSimplicialSpace.const n K) ↔ SSet.KanComplex K := by
  refine ⟨fun h => h.kanComplex (zeroIndex n), fun hK => ?_⟩
  induction n with
  | zero => exact (isNFoldCompleteSegalSpace_zero_iff _).2 hK
  | succ n ih =>
    exact (isNFoldCompleteSegalSpace_succ_iff _).2
      ⟨fun _ => (isCompleteSegalSpace_const_iff K).2 hK, fun _ => ih,
        fun _ => isWeakEquivalence_id K⟩

/-- The nerve of a partially ordered set is a 1-fold complete Segal space. -/
theorem isNFoldCompleteSegalSpace_nerve_of_partialOrder (P : Type u) [PartialOrder P] :
    IsNFoldCompleteSegalSpace (ofSimplicial.obj (nerve P ⋙ discrete)) :=
  (isNFoldCompleteSegalSpace_ofSimplicial_iff _).2
    (isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder P)

/-- The classification diagram of a category, whose level `k` is the nerve of the groupoid of
the chains of `k` arrows and their isomorphisms, is a 1-fold complete Segal space. -/
theorem isNFoldCompleteSegalSpace_isoNerve (C : Type u) [Category.{v} C] :
    IsNFoldCompleteSegalSpace (ofSimplicial.obj (isoNerve C)) :=
  (isNFoldCompleteSegalSpace_ofSimplicial_iff _).2 (isCompleteSegalSpace_isoNerve C)

/-- A partially ordered set, as a 2-category with only identity 2-morphisms, is a 2-fold
complete Segal space: the diagram `(k, l) ↦ N(P)_k`, constant in its second direction. -/
theorem isNFoldCompleteSegalSpace_extension_nerve_of_partialOrder (P : Type u)
    [PartialOrder P] :
    IsNFoldCompleteSegalSpace (ofSimplicial.obj (nerve P ⋙ discrete)).extension := by
  refine (isNFoldCompleteSegalSpace_succ_iff _).2 ⟨fun k => ?_, fun m => ?_, fun y => ?_⟩
  · rw [extension_slice_zero]
    exact isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder P
  · refine (isNFoldCompleteSegalSpace_succ_iff _).2 ⟨fun k => ?_, fun m' => ?_, fun y => ?_⟩
    · rw [NUpleSimplicialSpace.slice_curry_obj]
      exact (extension_slice_one _ _).symm ▸
        (isCompleteSegalSpace_const_iff _).2 (discrete_kanComplex _)
    · exact (isNFoldCompleteSegalSpace_zero_iff _).2 (discrete_kanComplex _)
    · exact isWeakEquivalence_of_eq_id _ rfl ((nerve P ⋙ discrete).map_id _)
  · exact isWeakEquivalence_of_eq_id _ rfl ((nerve P ⋙ discrete).map_id _)

/-- A 2-category with 2-morphisms that are not identities. The natural numbers form a
2-category with one object: the 1-morphisms are the natural numbers, composed by addition, and
there is one 2-morphism from `a` to `b` exactly when `a ≤ b`. Its double nerve, with discrete
levels, is a 2-fold complete Segal space, and its level `1` in the first direction, the nerve
of the order of the natural numbers, is not essentially constant: essential constancy is asked
of the level `0` alone. -/
theorem isNFoldCompleteSegalSpace_orderedBar_one_nat :
    IsNFoldCompleteSegalSpace (orderedBar 1 ℕ) ∧
      ¬ IsEssentiallyConstant ((orderedBar 1 ℕ).curry.obj (op ⦋1⦌)) := by
  constructor
  · obtain ⟨-, -, h0⟩ := (isNFoldSegal_succ_iff _).1 (orderedBar_isNFoldSegal (k := 1) ℕ)
    refine (isNFoldCompleteSegalSpace_succ_iff _).2 ⟨fun x => ?_, fun m => ?_, ?_⟩
    · exact orderedBar_slice_castSucc_isCompleteSegalSpace ℕ
        (fun a b h => (Nat.add_eq_zero_iff.1 h).1) 0 x
    · refine (isNFoldCompleteSegalSpace_succ_iff _).2 ⟨fun y => ?_, fun m' =>
        (isNFoldCompleteSegalSpace_zero_iff _).2 (orderedBar_kanComplex ℕ _), fun y => ?_⟩
      · rw [NUpleSimplicialSpace.slice_curry_obj]
        exact (orderedBar_slice_last (k := 1) ℕ _).symm ▸
          isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder _
      · obtain rfl : y = zeroIndex 0 := funext fun i => i.elim0
        have e : toZero (zeroIndex 0) = 𝟙 (zeroIndex 0) := funext fun i => i.elim0
        rw [e, op_id, CategoryTheory.Functor.map_id]
        exact isWeakEquivalence_id _
    · rw [curry_obj_eq_atFirstIndex]
      exact h0
  · intro h
    have hsurj := ((isEssentiallyConstant_comp_discrete_iff
      ((consAt 1 ⦋1⦌ ⋙ splitLast 1).op ⋙ orderedBarSet 1 ℕ)).1 h (fun _ => ⦋1⦌)).2
    have key : ∀ M : Fin 1 → SimplexCategory, M = (fun _ => ⦋1⦌) →
        ∃ a b : (barSet 1 ℕ).obj (op M), a ≤ b ∧ a ≠ b := by
      rintro _ rfl
      refine ⟨barSet.zero ℕ _, barSet.ofCube ℕ 1, fun p q => Nat.zero_le _, fun hab => ?_⟩
      have := congrArg (barSet.cubeEquiv (k := 1) ℕ) hab
      rw [show barSet.ofCube (k := 1) ℕ 1 = (barSet.cubeEquiv ℕ).symm 1 from rfl,
        Equiv.apply_symm_apply] at this
      exact absurd this (by decide)
    obtain ⟨a, b, hab, hne⟩ := key ((initFunctor 1).obj ((consAt 1 ⦋1⦌).obj fun _ => ⦋1⦌))
      (funext fun j => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rfl)
    obtain ⟨c, hc⟩ := hsurj (ComposableArrows.mk₁ (homOfLE hab))
    have h01 := congrArg (fun d : ComposableArrows _ 1 => d.obj 0) hc
    have h11 := congrArg (fun d : ComposableArrows _ 1 => d.obj 1) hc
    exact hne (h01.symm.trans h11)

/-! ### Non-examples -/

/-- Completeness: the nerve of the category with two objects and exactly one arrow between any
two of them is a Segal space and not a 1-fold complete Segal space, its two objects being
isomorphic and different. -/
theorem not_isNFoldCompleteSegalSpace_nerve_codiscrete_bool :
    IsSegalSpace (nerve (Codiscrete Bool) ⋙ discrete) ∧
      ¬ IsNFoldCompleteSegalSpace (ofSimplicial.obj (nerve (Codiscrete Bool) ⋙ discrete)) :=
  ⟨isSegalSpace_comp_discrete_of_isStrictSegal _, fun h =>
    not_isInftyNCategory_nerve_codiscrete_bool h.isInftyNCategory⟩

/-- Essential constancy of the level `0`: the diagram `(k, l) ↦ N(0 < 1)_l`, constant in its
first direction, is a complete Segal object in the first direction and all its levels are
1-fold complete Segal spaces; it is not a 2-fold complete Segal space, because its level `0`
still depends on the second index. -/
theorem not_isNFoldCompleteSegalSpace_vertical_nerve_fin_two :
    (∀ k, IsCompleteSegalSpace ((vertical (nerve (Fin 2) ⋙ discrete)).slice 0 k)) ∧
      (∀ m : SimplexCategory, IsNFoldCompleteSegalSpace
        ((vertical (nerve (Fin 2) ⋙ discrete)).curry.obj (op m))) ∧
      ¬ IsNFoldCompleteSegalSpace (vertical (nerve (Fin 2) ⋙ discrete)) := by
  refine ⟨fun k => ?_, fun m => ?_, fun h =>
    not_isInftyNCategory_vertical_nerve_fin_two h.isInftyNCategory⟩
  · rw [vertical_slice_zero]
    exact (isCompleteSegalSpace_const_iff _).2 (discrete_kanComplex _)
  · refine (isNFoldCompleteSegalSpace_succ_iff _).2 ⟨fun k => ?_, fun m' => ?_, fun y => ?_⟩
    · rw [NUpleSimplicialSpace.slice_curry_obj]
      exact (vertical_slice_one _ _).symm ▸
        isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder (Fin 2)
    · exact (isNFoldCompleteSegalSpace_zero_iff _).2 (discrete_kanComplex _)
    · obtain rfl : y = zeroIndex 0 := funext fun i => i.elim0
      exact isWeakEquivalence_of_eq_id _ rfl ((nerve (Fin 2) ⋙ discrete).map_id _)

/-- The levels are Kan complexes: the simplicial interval, as a constant diagram, is not an
n-fold complete Segal space, with any number of directions or none. -/
theorem not_isNFoldCompleteSegalSpace_const_stdSimplex_one (n : ℕ) :
    ¬ IsNFoldCompleteSegalSpace (NUpleSimplicialSpace.const n (Δ[1] : SSet.{u})) :=
  fun h => not_kanComplex_stdSimplex_one ((isNFoldCompleteSegalSpace_const_iff n _).1 h)

end HigherCat
