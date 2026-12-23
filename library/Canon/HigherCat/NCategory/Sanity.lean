import Canon.HigherCat.NCategory
import Canon.HigherCat.InftyCategory.Sanity
import Canon.HigherCat.SegalSpace.Sanity
import Canon.HigherCat.ZeroTruncated.Sanity
import Canon.Lemmas.ComplementaryLemmas.NCategory.DiscreteLevels
import Canon.Lemmas.HigherCat.ConstDiscreteHom
import Canon.Lemmas.HigherCat.DiscreteHomDiscrete
import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.LoopingHybrid
import Canon.Lemmas.HigherCat.MonoidNerveFibre
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Tests of n-categories

* Form: an n-category is an `(∞, n)`-category; a 0-category is a homotopically discrete Kan
  complex; a 1-category is an `(∞, 1)`-category all of whose objects are 0-truncated; a
  2-category is an `(∞, 2)`-category in which the 2-morphisms between two parallel 1-morphisms
  form a homotopically discrete space; the arrows between two objects of an (n+1)-category form
  an n-category; an n-uple simplicial space isomorphic to an n-category is one.
* Examples: a set is a 0-category and, as a constant diagram, an n-category for every `n`; an
  ordinary category is a 1-category, through its classification diagram; the nerve of a
  category, with discrete levels, is a 1-category exactly when the only isomorphisms of the
  category are identities, so the nerve of a partial order and the monoid of natural numbers,
  as a category with one object, are 1-categories; an `(∞, n)`-category with discrete levels is
  an n-category; the natural numbers, with addition and their order, are a 2-category with one
  object, in which a 2-morphism from `a` to `b` exists exactly when `a ≤ b`.
* Non-examples: the nerve of a non-trivial group is an `(∞, 0)`-category and not a 0-category;
  the suspension of that nerve, with two objects and the nerve as its space of arrows between
  them, is not a 1-category; the nerve of the category with two isomorphic objects has discrete
  spaces of arrows and is not a 1-category, not being complete; the interval, as a constant
  diagram, is no n-category.
-/

namespace HigherCat

universe v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace ZeroTruncatedSanity

variable {n : ℕ}

/-! ### The form of the definition -/

/-- An n-category is an `(∞, n)`-category. -/
theorem IsNCategory.isInftyNCategory {X : NUpleSimplicialSpace.{u} n} (h : IsNCategory X) :
    IsInftyNCategory X := by
  cases n with
  | zero => exact ((Iff.of_eq (IsNCategory.eq_1 X)).1 h).1
  | succ n => exact ((Iff.of_eq (IsNCategory.eq_2 n X)).1 h).1

/-- The arrows between two objects of an (n+1)-category form an n-category. -/
theorem IsNCategory.homSpace {X : NUpleSimplicialSpace.{u} (n + 1)} (h : IsNCategory X)
    (x y : X.Obj) : IsNCategory (X.homSpace x y) :=
  ((Iff.of_eq (IsNCategory.eq_2 n X)).1 h).2 x y

/-- A 0-category is a Kan complex that is homotopically discrete: each of its path components
is weakly contractible. -/
theorem isNCategory_zero_iff (X : NUpleSimplicialSpace.{u} 0) :
    IsNCategory X ↔
      SSet.KanComplex (X.obj (op (zeroIndex 0))) ∧
        IsHomotopicallyDiscrete (X.obj (op (zeroIndex 0))) :=
  (Iff.of_eq (IsNCategory.eq_1 X)).trans (and_congr (isInftyNCategory_zero_iff X) Iff.rfl)

/-- A 1-category is an `(∞, 1)`-category all of whose objects are 0-truncated: the arrows
between any two objects form a homotopically discrete space. -/
theorem isNCategory_one_iff (X : NUpleSimplicialSpace.{u} 1) :
    IsNCategory X ↔ IsInftyNCategory X ∧ ∀ x : X.Obj, IsZeroTruncated X x := by
  refine (Iff.of_eq (IsNCategory.eq_2 0 X)).trans (and_congr_right fun hX => ?_)
  constructor
  · intro h x
    exact ⟨hX.1, fun a => ((Iff.of_eq (IsNCategory.eq_1 _)).1 (h a x)).2⟩
  · intro h x y
    exact (Iff.of_eq (IsNCategory.eq_1 _)).2 ⟨hX.homSpace x y, (h y).2 x⟩

/-- A 2-category is an `(∞, 2)`-category in which the 2-morphisms between two parallel
1-morphisms form a homotopically discrete space. -/
theorem isNCategory_two_iff (X : NUpleSimplicialSpace.{u} 2) :
    IsNCategory X ↔
      IsInftyNCategory X ∧
        ∀ (x y : X.Obj) (f g : (X.homSpace x y).Obj),
          IsHomotopicallyDiscrete (((X.homSpace x y).homSpace f g).obj (op (zeroIndex 0))) := by
  refine (Iff.of_eq (IsNCategory.eq_2 1 X)).trans (and_congr_right fun hX => ?_)
  constructor
  · intro h x y f g
    exact ((Iff.of_eq (IsNCategory.eq_1 _)).1 ((h x y).homSpace f g)).2
  · intro h x y
    refine (Iff.of_eq (IsNCategory.eq_2 0 _)).2 ⟨hX.homSpace x y, fun f g => ?_⟩
    exact (Iff.of_eq (IsNCategory.eq_1 _)).2 ⟨(hX.homSpace x y).homSpace f g, h x y f g⟩

/-- An n-uple simplicial space isomorphic to an n-category is an n-category. -/
theorem IsNCategory.of_iso {X Y : NUpleSimplicialSpace.{u} n} (e : X ≅ Y)
    (h : IsNCategory X) : IsNCategory Y := by
  induction n with
  | zero =>
    exact (isNCategory_zero_iff Y).2
      ⟨(isInftyNCategory_zero_iff Y).1 (h.isInftyNCategory.of_iso e),
        (isHomotopicallyDiscrete_iff_of_iso (e.app (op (zeroIndex 0)))).1
          ((isNCategory_zero_iff X).1 h).2⟩
  | succ n ih =>
    refine (Iff.of_eq (IsNCategory.eq_2 n Y)).2 ⟨h.isInftyNCategory.of_iso e, fun x y => ?_⟩
    have hx : objMap e.hom (objMap e.inv x) = x :=
      congrArg (fun t : Y ⟶ Y => objMap t x) e.inv_hom_id
    have hy : objMap e.hom (objMap e.inv y) = y :=
      congrArg (fun t : Y ⟶ Y => objMap t y) e.inv_hom_id
    have := isIso_homSpaceMap e.hom (objMap e.inv x) (objMap e.inv y)
    have key := ih (asIso (homSpaceMap e.hom (objMap e.inv x) (objMap e.inv y)))
      (h.homSpace _ _)
    rwa [hx, hy] at key

/-! ### Examples -/

/-- A simplicial set, as a diagram without any direction, is a 0-category exactly when it is a
homotopically discrete Kan complex. -/
theorem isNCategory_const_zero_iff (K : SSet.{u}) :
    IsNCategory (NUpleSimplicialSpace.const 0 K) ↔
      SSet.KanComplex K ∧ IsHomotopicallyDiscrete K :=
  isNCategory_zero_iff _

/-- A set, as a discrete space, is a 0-category. -/
theorem isNCategory_const_zero_discrete (S : Type u) :
    IsNCategory (NUpleSimplicialSpace.const 0 (discrete.obj S)) :=
  (isNCategory_const_zero_iff _).2 ⟨inferInstance, isHomotopicallyDiscrete_discrete S⟩

/-- A set is an n-category for every `n`: the constant diagram on a discrete simplicial set,
in which the morphisms of every dimension are identities, is an n-category. -/
theorem isNCategory_const_discrete (n : ℕ) (S : Type u) :
    IsNCategory (NUpleSimplicialSpace.const n (discrete.obj S)) := by
  induction n generalizing S with
  | zero => exact isNCategory_const_zero_discrete S
  | succ n ih =>
    exact (Iff.of_eq (IsNCategory.eq_2 n _)).2
      ⟨(isInftyNCategory_const_iff (n + 1) _).2 inferInstance, fun x y =>
        (ih _).of_iso (homSpaceConstDiscreteIso n S x y).symm⟩

/-- An ordinary category is a 1-category: the classification diagram of a category `C`, whose
level `k` is the nerve of the groupoid of the chains of `k` arrows of `C` and their
isomorphisms, is a 1-category, whatever the isomorphisms of `C` are. -/
theorem isNCategory_isoNerve (C : Type u) [Category.{v} C] :
    IsNCategory (ofSimplicial.obj (isoNerve C)) := by
  have hX := (isInftyNCategory_ofSimplicial_iff _).2 (isCompleteSegalSpace_isoNerve C)
  refine (isNCategory_one_iff _).2 ⟨hX, ?_⟩
  have hs : Function.Surjective (objMap (ofSimplicial.map (isoNerveIncl C))) := by
    intro (w : ((isoNerve C) _⦋0⦌) _⦋0⦌)
    exact ⟨(w.obj 0).of, ComposableArrows.ext₀ rfl⟩
  intro z
  obtain ⟨z', rfl⟩ := hs z
  exact (isZeroTruncated_objMap_iff (ofSimplicial.map (isoNerveIncl C)) z'
    (isZeroTruncated_discreteSpace_nerve C z').1 hX.1 hs fun A =>
    (isWeakEquivalence_homSpaceMap_ofSimplicial_iff (isoNerveIncl C) A z').2
      (isWeakEquivalence_mapSpace_map_isoNerveIncl C A z')).2
        (isZeroTruncated_discreteSpace_nerve C z')

/-- The nerve of a category, with discrete levels, is a 1-category exactly when every
isomorphism of the category is an identity arrow, which is what completeness asks of a nerve
with discrete levels. -/
theorem isNCategory_nerve_iff (C : Type u) [Category.{v} C] :
    IsNCategory (ofSimplicial.obj (nerve C ⋙ discrete)) ↔
      ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h :=
  (isNCategory_one_iff _).trans
    ⟨fun h => (isInftyNCategory_nerve_iff C).1 h.1, fun h =>
      ⟨(isInftyNCategory_nerve_iff C).2 h, fun x =>
        isZeroTruncated_discreteSpace_nerve C x⟩⟩

/-- The nerve of a partially ordered set is a 1-category. -/
theorem isNCategory_nerve_of_partialOrder (P : Type u) [PartialOrder P] :
    IsNCategory (ofSimplicial.obj (nerve P ⋙ discrete)) :=
  (isNCategory_one_iff _).2 ⟨isInftyNCategory_nerve_of_partialOrder P, fun x =>
    isZeroTruncated_discreteSpace_nerve P x⟩

/-- The monoid of natural numbers under multiplication, as a category with one object, is a
1-category: its only invertible element is `1`. -/
theorem isNCategory_nerve_singleObj_nat :
    IsNCategory (ofSimplicial.obj (nerve (SingleObj ℕ) ⋙ discrete)) :=
  (isNCategory_one_iff _).2 ⟨discreteSpace.isCompleteNFoldSegal_nerve_singleObj_nat, fun x =>
    isZeroTruncated_discreteSpace_nerve (SingleObj ℕ) x⟩

/-- An `(∞, n)`-category whose levels are discrete simplicial sets is an n-category: the spaces
of arrows between two objects have discrete levels again, so in the end the n-morphisms between
two parallel (n-1)-morphisms form a set. -/
theorem isNCategory_of_discrete {X : NUpleSimplicialSpace.{u} n} (hX : IsInftyNCategory X)
    (hd : ∀ k, ∃ S : Type u, Nonempty (X.obj k ≅ discrete.obj S)) : IsNCategory X := by
  induction n with
  | zero =>
    obtain ⟨S, ⟨e⟩⟩ := hd (op (zeroIndex 0))
    exact (isNCategory_zero_iff X).2 ⟨(isInftyNCategory_zero_iff X).1 hX,
      (isHomotopicallyDiscrete_iff_of_iso e).2 (isHomotopicallyDiscrete_discrete S)⟩
  | succ n ih =>
    exact (Iff.of_eq (IsNCategory.eq_2 n X)).2 ⟨hX, fun x y =>
      ih (hX.homSpace x y) (ComplementaryLemmas.NCategory.exists_iso_discrete_homSpace hd x y)⟩

/-- The natural numbers, with addition and their order, are a 2-category with one object: its
arrows are the numbers, and in the category of arrows, whose morphisms are the path components of
the spaces of 2-morphisms, there is at most one morphism from `f` to `g`, and there is one exactly
when the number of `f` is at most that of `g`. -/
theorem isNCategory_monoidNerve_nat :
    let X := monoidFibre.space (Multiplicative ℕ)
    IsNCategory X ∧ Nonempty X.Obj ∧ Subsingleton X.Obj ∧ ∀ x y : X.Obj,
      ∃ v : ArrowCat X x y → ℕ, v.Surjective ∧ ∀ f g : ArrowCat X x y,
        Subsingleton (f ⟶ g) ∧ (Nonempty (f ⟶ g) ↔ v f ≤ v g) := by
  have hX : IsInftyNCategory (monoidFibre.space (Multiplicative ℕ)) :=
    isCompleteNFoldSegal_monoidNerveSet_comp_discrete
      (Multiplicative ℕ) (fun _ _ => le_antisymm) fun a ha => by
      obtain ⟨b, hb⟩ := ha.exists_right_inv
      exact (Nat.add_eq_zero_iff.1 (congrArg Multiplicative.toAdd hb)).1
  exact ⟨isNCategory_of_discrete hX fun _ => ⟨_, ⟨Iso.refl _⟩⟩,
    ⟨OrderHom.const _ (MonoidChain.ofList [] _)⟩,
    monoidNerveSet_subsingleton (Multiplicative ℕ) (zeroIndex 2) rfl, fun x y =>
      ⟨fun f => (monoidFibre.value f).toAdd,
        monoidFibre.exists_value_eq (M := Multiplicative ℕ) x y, fun f g =>
          ⟨monoidFibre.subsingleton_hom hX.1 f g, monoidFibre.nonempty_hom_iff_value hX.1 f g⟩⟩⟩

/-! ### Non-examples -/

/-- No morphisms above dimension `0`: the nerve of a non-trivial group is a Kan complex, an
`(∞, 0)`-category, and it is not a 0-category, because its loops are not trivial. -/
theorem isInftyNCategory_and_not_isNCategory_nerve_singleObj (G : Type u) [Group G]
    [Nontrivial G] :
    IsInftyNCategory (NUpleSimplicialSpace.const 0 (nerve (SingleObj G))) ∧
      ¬ IsNCategory (NUpleSimplicialSpace.const 0 (nerve (SingleObj G))) :=
  ⟨(isInftyNCategory_const_iff 0 _).2 inferInstance, fun h =>
    not_isHomotopicallyDiscrete_nerve_singleObj G ((isNCategory_const_zero_iff _).1 h).2⟩

/-- No morphisms above dimension `1`: the suspension of the nerve of a non-trivial group `G`
has two objects `0` and `1`, and its arrows from `0` to `1` form the nerve of `G`, which is
not homotopically discrete. So it is not a 1-category. -/
theorem not_isNCategory_suspension_nerve_singleObj (G : Type u) [Group G] [Nontrivial G] :
    ¬ IsNCategory (suspension.obj (NUpleSimplicialSpace.const 0 (nerve (SingleObj G)))) :=
  fun h => not_isZeroTruncated_suspensionPt_one_nerve_singleObj G
    (((isNCategory_one_iff _).1 h).2 _)

/-- Discrete spaces of arrows do not suffice: the nerve of the category with two objects and
exactly one arrow between any two of them is a Segal space whose spaces of arrows are discrete,
and it is not a 1-category, because it is not complete. -/
theorem not_isNCategory_nerve_codiscrete_bool :
    ¬ IsNCategory (ofSimplicial.obj (nerve (Codiscrete Bool) ⋙ discrete)) :=
  fun h => not_isInftyNCategory_nerve_codiscrete_bool h.isInftyNCategory

/-- The levels are Kan complexes: the simplicial interval, as a constant diagram, is not an
n-category. -/
theorem not_isNCategory_const_stdSimplex_one (n : ℕ) :
    ¬ IsNCategory (NUpleSimplicialSpace.const n (Δ[1] : SSet.{u})) :=
  fun h => not_isInftyNCategory_const_stdSimplex_one n h.isInftyNCategory

end HigherCat
