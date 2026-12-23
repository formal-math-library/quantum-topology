import Canon.HigherCat.KTuplyMonoidalNCategory
import Canon.HigherCat.EnMonoidal.Sanity
import Canon.HigherCat.KTuplyMonoidal.Sanity
import Canon.HigherCat.NCategory.Sanity
import Canon.HigherCat.SegalSpace.Sanity
import Canon.HigherCat.WeakEquivalence.Sanity
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.TerminalLevels
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Tests of k-tuply monoidal n-categories as algebras over the little k-disks

* Form: the carrier is an `(∞, n)`-category; the delooping has only one `j`-morphism for every
  `j < k`; for `k ≥ 1` its objects form a weakly contractible space, so that every object lies
  in the path component of the base object; the carrier has an object, the unit.
* The periodic table: a monoid is a 1-tuply monoidal 0-category; a commutative monoid is a
  k-tuply monoidal 0-category for every `k ≥ 1`; a partially ordered commutative monoid is a
  k-tuply monoidal 1-category for every `k ≥ 1`; a 0-tuply monoidal n-category is an n-category
  with a distinguished object and nothing more; a (k+2)-tuply monoidal 0-category is
  (k+1)-tuply monoidal.
* Non-examples: the empty set is a 0-category and not a k-tuply monoidal one for any `k`; the
  classifying space of the group with two elements is a pointed `(∞, 0)`-category and no
  0-tuply monoidal 0-category, its loops not being trivial; the interval is never a carrier.
* The structure is extra structure: the set with two elements carries two 1-tuply monoidal
  structures with deloopings that are not isomorphic.
* The monoidal products: in each collapsed direction the delooping is a Segal space with only
  one object up to homotopy, so that its level `a + b` is the product of its levels `a` and
  `b`, and all its arrows are arrows from one object to itself; the classes of these arrows
  form a monoid under composition. For the 1-tuply monoidal 0-category of a monoid this
  composition is the multiplication of the monoid.
* The Segal conditions in the collapsed directions are asked: the simplicial circle, which
  has one object and is not a Segal space, is not a delooping.
* Two monoidal products are commutative (Eckmann–Hilton): when a 2-tuply monoidal 0-category
  has a delooping with discrete levels whose first direction is the nerve of a monoid, the monoid
  is commutative; so the permutations of three letters with their composition are 1-tuply and
  not 2-tuply monoidal.
* The n-category and its delooping: the delooping determines the carrier up to one
  isomorphism, the notion passes to every n-uple simplicial space isomorphic to the carrier,
  and every delooping with a base object whose levels `(1, …, 1, •)` form an n-category is
  the delooping of a k-tuply monoidal n-category.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open NUpleSimplicialSpace

variable {n : ℕ}

/-! ### The form of the definition -/

/-- The n-category under a k-tuply monoidal n-category is an `(∞, n)`-category. -/
theorem KTuplyMonoidalNCategory.isInftyNCategory {k : ℕ} (C : KTuplyMonoidalNCategory.{u} k n) :
    IsInftyNCategory C.carrier :=
  C.isNCategory.isInftyNCategory

/-- The delooping of a k-tuply monoidal n-category has only one `j`-morphism for every `j < k`:
its levels `(1, …, 1, 0, •, …, •)` with `j` ones are weakly contractible. -/
theorem KTuplyMonoidalNCategory.isJConnected_delooping {k : ℕ}
    (C : KTuplyMonoidalNCategory.{u} k n) {j : ℕ} (hj : j < k) :
    IsJConnected j C.monoidal.delooping :=
  C.monoidal.isJConnected_delooping hj

/-- With at least one monoidal product the objects of the delooping form a weakly contractible
space. -/
theorem KTuplyMonoidalStructure.isWeakEquivalence_toUnit_obj_delooping {k : ℕ}
    {D : NUpleSimplicialSpace.{u} n} (S : KTuplyMonoidalStructure (k + 1) D) :
    IsWeakEquivalence (toUnit (S.delooping.obj (op (zeroIndex (k + 1 + n))))) :=
  (isJConnected_iff 0 S.delooping).1 (S.isJConnected_delooping (Nat.succ_pos k))
    ⟨0, by omega⟩ rfl (zeroIndex _) rfl fun a ha => absurd (Fin.lt_def.1 ha) (Nat.not_lt_zero _)

/-- With at least one monoidal product the delooping has an object. -/
theorem KTuplyMonoidalStructure.nonempty_obj_delooping {k : ℕ} {D : NUpleSimplicialSpace.{u} n}
    (S : KTuplyMonoidalStructure (k + 1) D) : Nonempty S.delooping.Obj := by
  obtain ⟨c, -⟩ := S.isWeakEquivalence_toUnit_obj_delooping.bijective_mapπ₀.2
    (SSet.π₀.mk ((toUnit (Δ[0] : SSet.{u})).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
  obtain ⟨v, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨v⟩

/-- The base object is no further choice when there is a monoidal product: for `k ≥ 1` every
object of the delooping lies in the path component of the base object. -/
theorem KTuplyMonoidalNCategory.π₀_mk_eq_base {k : ℕ} (C : KTuplyMonoidalNCategory.{u} (k + 1) n)
    (x : C.monoidal.delooping.Obj) : SSet.π₀.mk x = SSet.π₀.mk C.base := by
  have hsub : Subsingleton (SSet.π₀ (𝟙_ SSet.{u})) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    rw [(subsingleton_vertices_of_isTerminal isTerminalTensorUnit).elim a b]
  exact C.monoidal.isWeakEquivalence_toUnit_obj_delooping.bijective_mapπ₀.1 (hsub.elim _ _)

/-- The unit: the base object of the delooping gives an object of the n-category, its
degenerate k-morphism. For `k ≥ 1` this is the unit of the monoidal products, and for `k = 0`
the distinguished object. -/
theorem KTuplyMonoidalNCategory.nonempty_obj {k : ℕ} (C : KTuplyMonoidalNCategory.{u} k n) :
    Nonempty C.carrier.Obj :=
  ⟨(C.monoidal.shiftIso.hom.app (op (zeroIndex n))).app (op ⦋0⦌)
    ((C.monoidal.delooping.map
      (toZero ((shiftIndexFunctor k n).obj (zeroIndex n))).op).app (op ⦋0⦌) C.base)⟩

/-! ### The periodic table -/

/-- An n-category with a k-tuply monoidal structure, `k ≥ 1`, is a k-tuply monoidal
n-category. -/
theorem exists_kTuplyMonoidalNCategory_of_structure {k : ℕ} {D : NUpleSimplicialSpace.{u} n}
    (hD : IsNCategory D) (S : KTuplyMonoidalStructure (k + 1) D) :
    ∃ C : KTuplyMonoidalNCategory.{u} (k + 1) n,
      C.carrier = D ∧ C.monoidal.delooping = S.delooping := by
  obtain ⟨b⟩ := S.nonempty_obj_delooping
  exact ⟨⟨D, hD, S, b⟩, rfl, rfl⟩

/-- A monoid `M` is a 1-tuply monoidal 0-category: the set of its elements, with the nerve of
`M`, a category with one object, as delooping. -/
theorem exists_kTuplyMonoidalNCategory_one_of_monoid (M : Type u) [Monoid M] :
    ∃ C : KTuplyMonoidalNCategory.{u} 1 0,
      C.carrier = NUpleSimplicialSpace.const 0 (discrete.obj M) ∧
        C.monoidal.delooping = ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete) :=
  exists_kTuplyMonoidalNCategory_of_structure (isNCategory_const_zero_discrete M)
    (KTuplyMonoidalStructure.ofMonoid M)

/-- A commutative monoid `A` is a k-tuply monoidal 0-category for every `k ≥ 1`: the set of its
elements, with the k-fold bar construction of `A` as delooping. -/
theorem exists_kTuplyMonoidalNCategory_of_addCommMonoid (k : ℕ) (A : Type u) [AddCommMonoid A] :
    ∃ C : KTuplyMonoidalNCategory.{u} (k + 1) 0,
      C.carrier = NUpleSimplicialSpace.const 0 (discrete.obj A) ∧
        C.monoidal.delooping = bar (k + 1) A :=
  exists_kTuplyMonoidalNCategory_of_structure (isNCategory_const_zero_discrete A)
    (KTuplyMonoidalStructure.ofAddCommMonoid (k + 1) A)

/-- A partially ordered commutative monoid `P`, a symmetric monoidal category with at most one
morphism between two objects, is a k-tuply monoidal 1-category for every `k ≥ 1`: the nerve of
the order, with the ordered bar construction of `P` as delooping. -/
theorem exists_kTuplyMonoidalNCategory_of_ordered (k : ℕ) (P : Type u) [AddCommMonoid P]
    [PartialOrder P] [IsOrderedAddMonoid P] :
    ∃ C : KTuplyMonoidalNCategory.{u} (k + 1) 1,
      C.carrier = ofSimplicial.obj (nerve P ⋙ discrete) ∧
        C.monoidal.delooping = orderedBar (k + 1) P :=
  exists_kTuplyMonoidalNCategory_of_structure (isNCategory_nerve_of_partialOrder P)
    (KTuplyMonoidalStructure.ofOrdered (k + 1) P)

/-- The natural numbers with their order and addition are a monoidal category and a braided
monoidal category: a 1-tuply and a 2-tuply monoidal 1-category. -/
theorem exists_kTuplyMonoidalNCategory_nerve_nat :
    (∃ C : KTuplyMonoidalNCategory.{0} 1 1, C.carrier = ofSimplicial.obj (nerve ℕ ⋙ discrete)) ∧
      ∃ C : KTuplyMonoidalNCategory.{0} 2 1, C.carrier = ofSimplicial.obj (nerve ℕ ⋙ discrete) :=
  ⟨(exists_kTuplyMonoidalNCategory_of_ordered 0 ℕ).imp fun _ h => h.1,
    (exists_kTuplyMonoidalNCategory_of_ordered 1 ℕ).imp fun _ h => h.1⟩

/-- The multi-index `(0, …, 0)` shifted by no entry is the multi-index `(0, …, 0)`. -/
theorem shiftIndexFunctor_zero_obj_zeroIndex (n : ℕ) :
    (shiftIndexFunctor 0 n).obj (zeroIndex n) = zeroIndex (0 + n) := by
  funext i
  induction i using Fin.addCases with
  | left i => exact i.elim0
  | right j => exact shiftIndexFunctor_obj_natAdd 0 (zeroIndex n) j

/-- A 0-tuply monoidal n-category is an n-category with a distinguished object and nothing
more: an n-uple simplicial space is the carrier of one exactly when it is an n-category that
has an object. -/
theorem exists_kTuplyMonoidalNCategory_zero_iff (D : NUpleSimplicialSpace.{u} n) :
    (∃ C : KTuplyMonoidalNCategory.{u} 0 n, C.carrier = D) ↔
      IsNCategory D ∧ Nonempty D.Obj := by
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨C.isNCategory, C.nonempty_obj⟩
  · rintro ⟨hD, ⟨x⟩⟩
    obtain ⟨S⟩ := (nonempty_kTuplyMonoidalStructure_zero_iff D).2 hD.isInftyNCategory
    exact ⟨⟨D, hD, S, cast (congrArg (fun L => (S.delooping.obj (op L)) _⦋0⦌)
      (shiftIndexFunctor_zero_obj_zeroIndex n))
        ((S.shiftIso.inv.app (op (zeroIndex n))).app (op ⦋0⦌) x)⟩, rfl⟩

/-- A pointed set is a 0-tuply monoidal 0-category. -/
theorem exists_kTuplyMonoidalNCategory_zero_of_point (S : Type u) (s : S) :
    ∃ C : KTuplyMonoidalNCategory.{u} 0 0,
      C.carrier = NUpleSimplicialSpace.const 0 (discrete.obj S) :=
  (exists_kTuplyMonoidalNCategory_zero_iff _).2 ⟨isNCategory_const_zero_discrete S, ⟨s⟩⟩

/-- A (k+2)-tuply monoidal 0-category is (k+1)-tuply monoidal: one monoidal product is
forgotten. -/
theorem KTuplyMonoidalNCategory.exists_forget {k : ℕ} (C : KTuplyMonoidalNCategory.{u} (k + 2) 0) :
    ∃ C' : KTuplyMonoidalNCategory.{u} (k + 1) 0, C'.carrier = C.carrier :=
  (exists_kTuplyMonoidalNCategory_of_structure C.isNCategory C.monoidal.forget).imp fun _ h => h.1

/-! ### Non-examples -/

/-- The empty set is a 0-category, and it is not a k-tuply monoidal 0-category for any `k`:
for `k = 0` it has no distinguished object and for `k ≥ 1` no unit. -/
theorem not_exists_kTuplyMonoidalNCategory_empty (k : ℕ) :
    IsNCategory (NUpleSimplicialSpace.const 0 (discrete.obj PEmpty.{u + 1})) ∧
      ¬ ∃ C : KTuplyMonoidalNCategory.{u} k 0,
        C.carrier = NUpleSimplicialSpace.const 0 (discrete.obj PEmpty.{u + 1}) := by
  refine ⟨isNCategory_const_zero_discrete _, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨x⟩ := C.nonempty_obj
  rw [hC] at x
  exact PEmpty.elim x

/-- The n-morphisms form sets: the classifying space of the group with two elements is an
`(∞, 0)`-category with a point, a pointed space, and it carries a 0-tuply monoidal structure;
it is not the carrier of a 0-tuply monoidal 0-category, because its loops are not trivial. -/
theorem not_exists_kTuplyMonoidalNCategory_nerve_singleObj_zmod_two :
    Nonempty (KTuplyMonoidalStructure 0
        (NUpleSimplicialSpace.const 0 (nerve (SingleObj (Multiplicative (ZMod 2)))))) ∧
      Nonempty (NUpleSimplicialSpace.const 0 (nerve (SingleObj (Multiplicative (ZMod 2))))).Obj ∧
      ¬ ∃ C : KTuplyMonoidalNCategory.{0} 0 0,
        C.carrier = NUpleSimplicialSpace.const 0 (nerve (SingleObj (Multiplicative (ZMod 2)))) := by
  have h := isInftyNCategory_and_not_isNCategory_nerve_singleObj (Multiplicative (ZMod 2))
  refine ⟨(nonempty_kTuplyMonoidalStructure_zero_iff _).2 h.1,
    ⟨ComposableArrows.mk₀ (SingleObj.star (Multiplicative (ZMod 2)))⟩, ?_⟩
  rintro ⟨C, hC⟩
  exact h.2 (hC ▸ C.isNCategory)

/-- The simplicial interval, which is not a Kan complex, is not the carrier of a k-tuply
monoidal n-category for any `k` and `n`. -/
theorem not_exists_kTuplyMonoidalNCategory_const_stdSimplex (k n : ℕ) :
    ¬ ∃ C : KTuplyMonoidalNCategory.{u} k n,
      C.carrier = NUpleSimplicialSpace.const n (Δ[1] : SSet.{u}) := by
  rintro ⟨C, hC⟩
  exact not_isNCategory_const_stdSimplex_one n (hC ▸ C.isNCategory)

/-! ### The structure is extra structure -/

/-- A k-tuply monoidal n-category is an n-category with extra structure: the set with two
elements is the carrier of two 1-tuply monoidal 0-categories, by the addition and by the
multiplication modulo 2, whose deloopings are not isomorphic. -/
theorem exists_kTuplyMonoidalNCategory_isEmpty_iso :
    ∃ C C' : KTuplyMonoidalNCategory.{0} 1 0,
      C.carrier = NUpleSimplicialSpace.const 0 (discrete.obj (ZMod 2)) ∧
        C'.carrier = NUpleSimplicialSpace.const 0 (discrete.obj (ZMod 2)) ∧
          IsEmpty (C.monoidal.delooping ≅ C'.monoidal.delooping) := by
  obtain ⟨S, T, hST⟩ := exists_kTuplyMonoidalStructure_isEmpty_iso
  obtain ⟨C, hC, hCS⟩ :=
    exists_kTuplyMonoidalNCategory_of_structure (isNCategory_const_zero_discrete (ZMod 2)) S
  obtain ⟨C', hC', hCT⟩ :=
    exists_kTuplyMonoidalNCategory_of_structure (isNCategory_const_zero_discrete (ZMod 2)) T
  exact ⟨C, C', hC, hC', by rw [hCS, hCT]; exact hST⟩

/-! ### The monoidal products -/

/-- In each of its directions the delooping of a k-tuply monoidal n-category is a Segal space:
a category up to homotopy, whose arrows are composed through the level `2`. -/
theorem KTuplyMonoidalNCategory.isSegalSpace_slice_delooping {k : ℕ}
    (C : KTuplyMonoidalNCategory.{u} k n) (i : Fin (k + n))
    (K : Fin (k + n) → SimplexCategory) : IsSegalSpace (C.monoidal.delooping.slice i K) :=
  C.monoidal.isKMonoidal.1.1.1 i K

/-- A collapsed direction `i` of the delooping has only one object up to homotopy: at a
multi-index `K` with entries `1` before the place `i`, the space of objects of the Segal space
in the direction `i` is weakly contractible. -/
theorem KTuplyMonoidalNCategory.isWeakEquivalence_toUnit_slice_delooping {k : ℕ}
    (C : KTuplyMonoidalNCategory.{u} k n) (i : Fin (k + n)) (hi : (i : ℕ) < k)
    (K : Fin (k + n) → SimplexCategory) (hK : ∀ j, j < i → K j = ⦋1⦌) :
    IsWeakEquivalence (toUnit ((C.monoidal.delooping.slice i K) _⦋0⦌)) := by
  have hidx : (sliceFunctor i K).obj ⦋0⦌ = (freezeFunctor i fun _ => ⦋1⦌).obj K := by
    funext j
    rw [freezeFunctor_obj_apply]
    show (if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (K j)).obj ⦋0⦌
      = _
    by_cases hj : j < i
    · rw [if_pos hj, if_neg (ne_of_lt hj)]
      exact hK j hj
    · rw [if_neg hj]
      split <;> rfl
  show IsWeakEquivalence
    (toUnit (C.monoidal.delooping.obj (op ((sliceFunctor i K).obj ⦋0⦌))))
  rw [hidx]
  exact C.monoidal.isKMonoidal.isWeakEquivalence_toUnit_freeze (Nat.le_add_right k n) i hi K

/-- The Segal condition in the collapsed directions of the delooping: each of the `k`
collapsed directions carries a monoidal product. For a collapsed direction `i` and a
multi-index `K` with entries `1` before the place `i`, the map from the level of the delooping
with `a + b` at the place `i` to the product of its levels with `a` and with `b` there, given
by the front face and the back face, is a weak homotopy equivalence. For `a = b = 1` this
identifies the pairs of `i`-composable cells with pairs of cells, and the remaining face of the
level `2` is their product in the direction `i`. -/
theorem KTuplyMonoidalNCategory.isWeakEquivalence_lift_subinterval {k : ℕ}
    (C : KTuplyMonoidalNCategory.{u} k n) (i : Fin (k + n)) (hi : (i : ℕ) < k)
    (K : Fin (k + n) → SimplexCategory) (hK : ∀ j, j < i → K j = ⦋1⦌) (a b : ℕ) :
    IsWeakEquivalence (lift
      ((C.monoidal.delooping.slice i K).map
        (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op)
      ((C.monoidal.delooping.slice i K).map
        (SimplexCategory.subinterval (n := a + b) a b le_rfl).op)) := by
  have h := C.isSegalSpace_slice_delooping i K
  have := h.1 a
  have := h.1 b
  have := h.1 0
  exact isWeakEquivalence_lift_of_isHomotopyPullback_of_isWeakEquivalence_toUnit
    (C.isWeakEquivalence_toUnit_slice_delooping i hi K hK) (h.2 a b)

/-- In a collapsed direction every arrow of the delooping is, up to homotopy, an arrow from a
given object `x` to itself: the map from the space of arrows from `x` to `x` to the whole
level `1` is a weak homotopy equivalence. For one monoidal product and the multi-index
`(0, …, 0)` the level `1` is the space of objects of the n-category. -/
theorem KTuplyMonoidalNCategory.isWeakEquivalence_fst_mapSpace_slice_delooping {k : ℕ}
    (C : KTuplyMonoidalNCategory.{u} k n) (i : Fin (k + n)) (hi : (i : ℕ) < k)
    (K : Fin (k + n) → SimplexCategory) (hK : ∀ j, j < i → K j = ⦋1⦌)
    (x : ((C.monoidal.delooping.slice i K) _⦋0⦌) _⦋0⦌) :
    IsWeakEquivalence (hoPullback.fst _ _ :
      mapSpace (C.monoidal.delooping.slice i K) x x ⟶ (C.monoidal.delooping.slice i K) _⦋1⦌) := by
  have h := C.isSegalSpace_slice_delooping i K
  have h0 := C.isWeakEquivalence_toUnit_slice_delooping i hi K hK
  have := h.1 0
  have := h.1 1
  have := kanComplex_tensor ((C.monoidal.delooping.slice i K) _⦋0⦌)
    ((C.monoidal.delooping.slice i K) _⦋0⦌)
  have := kanComplex_stdSimplex_zero.{u}
  have h2 : IsWeakEquivalence (toUnit ((C.monoidal.delooping.slice i K) _⦋0⦌ ⊗
      (C.monoidal.delooping.slice i K) _⦋0⦌)) := by
    have e : toUnit ((C.monoidal.delooping.slice i K) _⦋0⦌ ⊗
        (C.monoidal.delooping.slice i K) _⦋0⦌) =
        (toUnit _ ⊗ₘ toUnit _) ≫ (λ_ (𝟙_ SSet.{u})).hom := toUnit_unique _ _
    rw [e]
    exact (isWeakEquivalence_tensorHom h0 h0).comp (isWeakEquivalence_of_isIso _)
  refine isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
    (IsWeakEquivalence.of_comp_right h2 ?_)
  rw [toUnit_unique (_ ≫ toUnit _) (toUnit (Δ[0] : SSet.{u}))]
  exact isWeakEquivalence_toUnit_stdSimplex_zero

/-- The monoidal product on classes. In each direction of the delooping of a k-tuply monoidal
n-category two classes of arrows from an object `x` to itself have exactly one composite. In
a collapsed direction these are the classes of all arrows, and the composition is the
monoidal product of that direction. -/
theorem KTuplyMonoidalNCategory.existsUnique_isComposite_slice_delooping {k : ℕ}
    (C : KTuplyMonoidalNCategory.{u} k n) (i : Fin (k + n))
    (K : Fin (k + n) → SimplexCategory) (x : ((C.monoidal.delooping.slice i K) _⦋0⦌) _⦋0⦌)
    (u v : SSet.π₀ (mapSpace (C.monoidal.delooping.slice i K) x x)) :
    ∃! w, IsComposite (C.monoidal.delooping.slice i K) u v w :=
  existsUnique_isComposite_of_isSegalSpace _ (C.isSegalSpace_slice_delooping i K) u v

/-- The monoidal product on classes is associative: if `p` is the composite of `u` and `v`,
`q` the composite of `p` and `w`, and `r` the composite of `v` and `w`, then `q` is the
composite of `u` and `r`. -/
theorem KTuplyMonoidalNCategory.isComposite_assoc_slice_delooping {k : ℕ}
    (C : KTuplyMonoidalNCategory.{u} k n) (i : Fin (k + n))
    (K : Fin (k + n) → SimplexCategory) {x : ((C.monoidal.delooping.slice i K) _⦋0⦌) _⦋0⦌}
    {u v w p q r : SSet.π₀ (mapSpace (C.monoidal.delooping.slice i K) x x)}
    (hp : IsComposite (C.monoidal.delooping.slice i K) u v p)
    (hq : IsComposite (C.monoidal.delooping.slice i K) p w q)
    (hr : IsComposite (C.monoidal.delooping.slice i K) v w r) :
    IsComposite (C.monoidal.delooping.slice i K) u r q :=
  isComposite_assoc_of_isSegalSpace _ (C.isSegalSpace_slice_delooping i K) hp hq hr

/-- The monoidal product on classes has a unit: the class of the identity arrow of `x` is a
unit on both sides. -/
theorem KTuplyMonoidalNCategory.isComposite_idPoint_slice_delooping {k : ℕ}
    (C : KTuplyMonoidalNCategory.{u} k n) (i : Fin (k + n))
    (K : Fin (k + n) → SimplexCategory) (x : ((C.monoidal.delooping.slice i K) _⦋0⦌) _⦋0⦌)
    (u : SSet.π₀ (mapSpace (C.monoidal.delooping.slice i K) x x)) :
    IsComposite (C.monoidal.delooping.slice i K)
        (SSet.π₀.mk (mapSpace.idPoint (C.monoidal.delooping.slice i K) x)) u u ∧
      IsComposite (C.monoidal.delooping.slice i K) u
        (SSet.π₀.mk (mapSpace.idPoint (C.monoidal.delooping.slice i K) x)) u :=
  ⟨isComposite_idPoint_left _ ((C.isSegalSpace_slice_delooping i K).1 0) u,
    isComposite_idPoint_right _ ((C.isSegalSpace_slice_delooping i K).1 0) u⟩

/-- The 1-tuply monoidal 0-category of a monoid `M`: the set of the elements of `M`, with the
nerve of `M`, a category with one object, as delooping, and the one object as base object. -/
def KTuplyMonoidalNCategory.ofMonoid (M : Type u) [Monoid M] : KTuplyMonoidalNCategory.{u} 1 0 where
  carrier := NUpleSimplicialSpace.const 0 (discrete.obj M)
  isNCategory := isNCategory_const_zero_discrete M
  monoidal := KTuplyMonoidalStructure.ofMonoid M
  base := ComposableArrows.mk₀ (SingleObj.star M)

/-- The monoidal product of the 1-tuply monoidal 0-category of a monoid `M` is the
multiplication of `M`: in its delooping the class of the arrow `c` is a composite of the
classes of the arrows `a` and `b` exactly when `c` is the product of `a` and `b` in `M`, the
composite `a ≫ b = b * a` of the category with one object. -/
theorem KTuplyMonoidalNCategory.isComposite_ofMonoid_iff (M : Type u) [Monoid M] (a b c : M) :
    IsComposite ((KTuplyMonoidalNCategory.ofMonoid M).monoidal.delooping.slice 0 (zeroIndex 1))
        (x := nerveEquiv.symm (SingleObj.star M)) (y := nerveEquiv.symm (SingleObj.star M))
        (z := nerveEquiv.symm (SingleObj.star M))
        (SSet.π₀.mk (mapSpace.ofEdge (nerve (SingleObj M) ⋙ discrete)
          (ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) a)))
        (SSet.π₀.mk (mapSpace.ofEdge (nerve (SingleObj M) ⋙ discrete)
          (ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) b)))
        (SSet.π₀.mk (mapSpace.ofEdge (nerve (SingleObj M) ⋙ discrete)
          (ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) c))) ↔
      b * a = c :=
  isComposite_nerve_iff (SingleObj M) (a := SingleObj.star M) (b := SingleObj.star M)
    (c := SingleObj.star M) a b c

/-! ### Two monoidal products are commutative -/

/-- The delooping of a 2-tuply monoidal 0-category with discrete levels is a monoid in each of its
two directions. -/
theorem KTuplyMonoidalNCategory.isIteratedMonoid_two_of_comp_discrete
    (C : KTuplyMonoidalNCategory.{u} 2 0) {D : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u}
    (hD : C.monoidal.delooping = D ⋙ discrete) :
    IsIteratedMonoid 2 (k := 0) (D ⋙ discrete) := by
  have h : IsKMonoidal 2 0 (D ⋙ discrete : NUpleSimplicialSpace.{u} (2 + 0)) :=
    hD ▸ C.monoidal.isKMonoidal
  have hseg : ∀ (i : Fin 2) (x : Fin 2 → SimplexCategory),
      IsSegalSpace (NUpleSimplicialSpace.slice (n := 2) (D ⋙ discrete) i x) := fun i x =>
    h.1.1.1 i x
  have sub : ∀ x : Fin 2 → SimplexCategory,
      IsWeakEquivalence (toUnit ((D ⋙ discrete).obj (op x))) → Subsingleton (D.obj (op x)) :=
    fun x hx => by
      obtain ⟨t⟩ := (isWeakEquivalence_toUnit_discrete_iff _).1 hx
      exact ⟨fun a b => (t.uniq a).trans (t.uniq b).symm⟩
  have hfr : ∀ (i : Fin 2) (x : Fin 2 → SimplexCategory), (∀ j, j < i → x j = ⦋1⦌) →
      x i = ⦋0⦌ → IsWeakEquivalence (toUnit ((D ⋙ discrete).obj (op x))) := fun i x hlt hi => by
    have e : (freezeFunctor i fun _ => ⦋1⦌).obj x = x := by
      funext j
      rw [freezeFunctor_obj_apply]
      split_ifs with h1 h2
      · exact (hlt j h1).symm
      · exact h2 ▸ hi.symm
      · rfl
    have := IsKMonoidal.isWeakEquivalence_toUnit_freeze h le_rfl i (by omega) x
    rwa [e] at this
  refine ⟨fun a => isCompleteNFoldSegal_prependIndexFunctor_comp (fun j => j.elim0)
    (fun j => j.elim0) (fun _ => discrete_kanComplex _) (fun j => j.elim0) a, fun i x hx => ?_,
    fun i x => hseg i x⟩
  have hx' : x i = ⦋0⦌ := hx
  fin_cases i
  · exact hfr 0 x (fun j hj => absurd hj (Fin.not_lt_zero j)) hx'
  · -- a row over `0` is strict Segal with one vertex and one edge
    have hS := hseg 0 (pairIndex ⦋0⦌ ⦋0⦌)
    have e : NUpleSimplicialSpace.slice (n := 2) (D ⋙ discrete) 0 (pairIndex ⦋0⦌ ⦋0⦌) =
        ((rowFunctor ⦋0⦌).op ⋙ D) ⋙ discrete := by
      show ((sliceFunctor (0 : Fin 2) (pairIndex ⦋0⦌ ⦋0⦌)).op ⋙ D) ⋙ discrete = _
      rw [sliceFunctor_zero_eq_rowFunctor]
      rfl
    rw [e] at hS
    have := (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal _).1 hS.2
    have w0 := hfr 0 (pairIndex ⦋0⦌ ⦋0⦌) (fun j hj => absurd hj (Fin.not_lt_zero j)) rfl
    have h0 : Subsingleton (D.obj (op (pairIndex ⦋0⦌ ⦋0⦌))) := sub _ w0
    have h1 : Subsingleton (D.obj (op (pairIndex ⦋1⦌ ⦋0⦌))) :=
      sub _ (hfr 1 _ (fun j hj => by fin_cases j <;> simp_all [pairIndex]) rfl)
    have ex : x = pairIndex (x 0) ⦋0⦌ := by
      funext j
      fin_cases j
      · rfl
      · exact hx'
    rw [ex]
    obtain ⟨t⟩ := (isWeakEquivalence_toUnit_discrete_iff _).1 w0
    let z : D.obj (op (pairIndex (x 0) ⦋0⦌)) :=
      D.map ((rowFunctor ⦋0⦌).map (SimplexCategory.const (x 0) ⦋0⦌ 0)).op t.default
    refine (isWeakEquivalence_toUnit_discrete_iff _).2 ⟨⟨⟨z⟩, fun a => ?_⟩⟩
    let S := @SSet.StrictSegal.ofIsStrictSegal ((rowFunctor ⦋0⦌).op ⋙ D) this
    exact (S.spineEquiv (x 0).len).injective
      (SSet.Path.ext (funext fun _ => h0.elim _ _) (funext fun _ => h1.elim _ _))

/-- **Eckmann–Hilton**: a 2-tuply monoidal 0-category is commutative. If its delooping has
discrete levels and its first direction, over the edge in the second, is the nerve of a monoid
`M`, then `M` is commutative. -/
theorem KTuplyMonoidalNCategory.mul_comm_of_iso_nerve {M : Type u} [Monoid M]
    (C : KTuplyMonoidalNCategory.{u} 2 0) {D : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u}
    (hD : C.monoidal.delooping = D ⋙ discrete)
    (φ : (sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ D ≅ nerve (SingleObj M)) (g g' : M) :
    g * g' = g' * g :=
  mul_comm_of_isIteratedMonoid_two (C.isIteratedMonoid_two_of_comp_discrete hD) φ g g'

/-- The permutations of three letters, which do not commute, are a 1-tuply monoidal 0-category
by their composition, and this product is not one of the two products of a 2-tuply monoidal
0-category with discrete levels. -/
theorem not_exists_kTuplyMonoidalNCategory_two_nerve_perm :
    Nonempty (KTuplyMonoidalNCategory.{0} 1 0) ∧
      ∀ (C : KTuplyMonoidalNCategory.{0} 2 0) (D : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type),
        C.monoidal.delooping = D ⋙ discrete →
          IsEmpty ((sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ D ≅
            nerve (SingleObj (Equiv.Perm (Fin 3)))) :=
  ⟨⟨KTuplyMonoidalNCategory.ofMonoid (Equiv.Perm (Fin 3))⟩, fun C _ hD =>
    ⟨fun φ => absurd (congrArg (fun e : Equiv.Perm (Fin 3) => e 0)
      (C.mul_comm_of_iso_nerve hD φ (Equiv.swap 0 1) (Equiv.swap 1 2))) (by decide)⟩⟩

/-! ### The Segal conditions in the collapsed directions are asked -/

/-- The simplices of dimension `a` of the simplicial circle: the monotone maps from
`{0, …, a}` to `{0, 1}` that start at `0`. -/
abbrev circleSimplex (a : ℕ) : Type := {p : Fin (a + 1) →o Fin 2 // p 0 = 0}

/-- The action of a monotone map `f` on the simplices of the simplicial circle: `p` goes to
`p ∘ f` when this map starts at `0`, and to the constant map otherwise. -/
def circleSimplex.act {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1)) (p : circleSimplex a) :
    circleSimplex b :=
  ⟨⟨fun x => if p.1 (f 0) = 0 then p.1 (f x) else 0, fun x y hxy => by
      dsimp only
      split
      · exact p.1.monotone (f.monotone hxy)
      · exact le_rfl⟩, by
    show (if p.1 (f 0) = 0 then p.1 (f 0) else 0) = 0
    split
    · assumption
    · rfl⟩

/-- The values of the action of a monotone map on a simplex of the simplicial circle. -/
theorem circleSimplex.act_apply {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1)) (p : circleSimplex a)
    (x : Fin (b + 1)) :
    (circleSimplex.act f p).1 x = if p.1 (f 0) = 0 then p.1 (f x) else 0 :=
  rfl

/-- The identity map acts trivially on the simplices of the simplicial circle. -/
theorem circleSimplex.act_id {a : ℕ} (p : circleSimplex a) :
    circleSimplex.act OrderHom.id p = p := by
  refine Subtype.ext (OrderHom.ext _ _ (funext fun x => ?_))
  rw [circleSimplex.act_apply]
  exact (if_pos p.2).trans rfl

/-- A composite of monotone maps acts on the simplices of the simplicial circle as the
composite of the actions. -/
theorem circleSimplex.act_comp {a b c : ℕ} (f : Fin (b + 1) →o Fin (a + 1))
    (g : Fin (c + 1) →o Fin (b + 1)) (p : circleSimplex a) :
    circleSimplex.act (f.comp g) p = circleSimplex.act g (circleSimplex.act f p) := by
  refine Subtype.ext (OrderHom.ext _ _ (funext fun x => ?_))
  simp only [circleSimplex.act_apply, OrderHom.comp_coe, Function.comp_apply]
  by_cases h : p.1 (f 0) = 0
  · simp only [h, if_true]
  · have h' : ¬ p.1 (f (g 0)) = 0 := fun h0 =>
      h (le_antisymm ((p.1.monotone (f.monotone (Fin.zero_le (g 0)))).trans (le_of_eq h0))
        (Fin.zero_le _))
    simp only [h, h', if_false, if_true]

/-- The simplicial circle: the simplicial set with one vertex, one edge that is not degenerate
and no other simplex that is not degenerate. A simplex of dimension `m` is a monotone map `p`
from `{0, …, m}` to `{0, 1}` with `p 0 = 0`; the constant map is the degenerate simplex on the
vertex. A simplicial operator `θ` sends `p` to `p ∘ θ` when this map starts at `0`, and to the
constant map otherwise: the two ends of the edge are the same vertex. -/
def circle : SSet.{0} where
  obj m := circleSimplex m.unop.len
  map θ := ↾circleSimplex.act θ.unop.toOrderHom
  map_id m := by
    ext : 2
    exact funext circleSimplex.act_id
  map_comp θ ψ := by
    ext : 2
    exact funext (circleSimplex.act_comp _ _)

/-- The vertex of the simplicial circle. -/
def circle.vertex : circle _⦋0⦌ := ⟨⟨fun _ => 0, monotone_const⟩, rfl⟩

/-- The simplicial circle has only one vertex. -/
theorem circle.eq_vertex (p : circle _⦋0⦌) : p = circle.vertex :=
  Subtype.ext (OrderHom.ext _ _ (funext fun x => by
    obtain rfl : x = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact p.2))

/-- The edge of the simplicial circle that is not degenerate. -/
def circle.edge : circle _⦋1⦌ := ⟨⟨fun x => x, fun _ _ h => h⟩, rfl⟩

/-- The simplicial circle is not strict Segal: its edge that is not degenerate starts and ends
at the vertex, and no simplex of dimension 2 has it both as front face and as back face. -/
theorem not_isStrictSegal_circle : ¬ circle.IsStrictSegal := by
  intro h
  obtain ⟨x, ⟨hx₁, hx₂⟩, -⟩ :=
    existsUnique_glue_of_strictSegal (SSet.StrictSegal.ofIsStrictSegal _) 1 1
      circle.edge circle.edge
      ((circle.eq_vertex _).trans (circle.eq_vertex _).symm)
  have h₁ : (if x.1 ((SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)).toOrderHom 0) = 0
      then x.1 ((SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)).toOrderHom 1) else 0)
      = (1 : Fin 2) := congrArg (fun w : circle _⦋1⦌ => w.1 1) hx₁
  have h₂ : (if x.1 ((SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl).toOrderHom 0) = 0
      then x.1 ((SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl).toOrderHom 1) else 0)
      = (1 : Fin 2) := congrArg (fun w : circle _⦋1⦌ => w.1 1) hx₂
  have e₁ : (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)).toOrderHom 1 =
      (SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl).toOrderHom 0 := rfl
  have h3 : x.1 ((SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)).toOrderHom 1) = 1 := by
    split at h₁
    · exact h₁
    · exact absurd h₁ (by decide)
  rw [← e₁, h3, if_neg (by decide)] at h₂
  exact absurd h₂ (by decide)

/-- The Segal conditions in the collapsed directions are asked of the delooping. The
simplicial circle, with discrete levels, has Kan complexes as levels and a single object, so
that it is connected; and it is not the delooping of a 1-tuply monoidal 0-category, because it
is not a Segal space: its 1-morphism that is not an identity has no composite with itself. -/
theorem not_exists_kTuplyMonoidalNCategory_delooping_eq_circle :
    (∀ K, SSet.KanComplex ((NUpleSimplicialSpace.ofSimplicial.obj (circle ⋙ discrete)).obj K)) ∧
      IsJConnected 0 (NUpleSimplicialSpace.ofSimplicial.obj (circle ⋙ discrete)) ∧
      ¬ ∃ C : KTuplyMonoidalNCategory.{0} 1 0,
        C.monoidal.delooping = NUpleSimplicialSpace.ofSimplicial.obj (circle ⋙ discrete) := by
  refine ⟨fun _ => discrete_kanComplex _, fun i _ _ => ?_, ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (isWeakEquivalence_toUnit_discrete_iff _).2 ⟨⟨⟨circle.vertex⟩, circle.eq_vertex⟩⟩
  · rintro ⟨C, hC⟩
    have h : IsKMonoidal 1 0 (NUpleSimplicialSpace.ofSimplicial.obj (circle ⋙ discrete)) :=
      hC ▸ C.monoidal.isKMonoidal
    exact not_isStrictSegal_circle
      ((forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal circle).1
        ((isNFoldSegal_ofSimplicial_iff _).1 h.1.1).2)

/-! ### The n-category and its delooping -/

/-- The carrier is no further datum: two k-tuply monoidal n-categories with the same delooping
have isomorphic carriers, by the one isomorphism that commutes with their identifications
with the levels `(1, …, 1, •)` of the delooping. -/
theorem KTuplyMonoidalNCategory.existsUnique_iso_carrier {k : ℕ}
    (C C' : KTuplyMonoidalNCategory.{u} k n)
    (h : C.monoidal.delooping = C'.monoidal.delooping) :
    ∃! e : C.carrier ≅ C'.carrier, C.monoidal.shiftIso.hom ≫ e.hom =
      eqToHom (congrArg (fun B => (shiftIndexFunctor k n).op ⋙ B) h) ≫
        C'.monoidal.shiftIso.hom := by
  refine ⟨C.monoidal.shiftIso.symm ≪≫
    eqToIso (congrArg (fun B => (shiftIndexFunctor k n).op ⋙ B) h) ≪≫ C'.monoidal.shiftIso,
    by simp, fun e he => ?_⟩
  ext1
  rw [← cancel_epi C.monoidal.shiftIso.hom, he]
  simp

/-- The identification of the n-category with the levels `(1, …, 1, •)` of the delooping by an
isomorphism loses nothing: a k-tuply monoidal n-category gives one, with the same delooping
and the same base object, on every n-uple simplicial space isomorphic to its carrier. -/
theorem KTuplyMonoidalNCategory.exists_of_iso {k : ℕ} (C : KTuplyMonoidalNCategory.{u} k n)
    {D : NUpleSimplicialSpace.{u} n} (e : C.carrier ≅ D) :
    ∃ C' : KTuplyMonoidalNCategory.{u} k n,
      C'.carrier = D ∧ C'.monoidal.delooping = C.monoidal.delooping :=
  ⟨⟨D, IsNCategory.of_iso e C.isNCategory,
    ⟨C.monoidal.delooping, C.monoidal.isKMonoidal, C.monoidal.shiftIso ≪≫ e⟩, C.base⟩, rfl, rfl⟩

/-- Every delooping is the delooping of a k-tuply monoidal n-category: a k-monoidal complete
n-fold Segal space in delooped form, with a base object, whose levels `(1, …, 1, •)` form an
n-category, is the delooping of the k-tuply monoidal n-category that has these levels as
carrier. -/
theorem exists_kTuplyMonoidalNCategory_of_delooping {k : ℕ}
    (B : NUpleSimplicialSpace.{u} (k + n)) (hB : IsKMonoidal k 0 B)
    (hD : IsNCategory ((shiftIndexFunctor k n).op ⋙ B)) (b : B.Obj) :
    ∃ C : KTuplyMonoidalNCategory.{u} k n,
      C.carrier = (shiftIndexFunctor k n).op ⋙ B ∧ C.monoidal.delooping = B :=
  ⟨⟨_, hD, ⟨B, hB, Iso.refl _⟩, b⟩, rfl, rfl⟩

end HigherCat
