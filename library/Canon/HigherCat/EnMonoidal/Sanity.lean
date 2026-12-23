import Canon.HigherCat.EnMonoidal
import Canon.Lemmas.HigherCat.StrictModel
import Canon.HigherCat.KTuplyMonoidal.Sanity
import Canon.Lemmas.HigherCat.BarCells
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.EckmannHilton
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.HoPullbackSegal
import Canon.Lemmas.HigherCat.HybridDiscrete
import Canon.Lemmas.HigherCat.PrependIndex
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.HigherCat.TensorComplete
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# Tests of `E_n`-monoidal `(∞, k)`-categories

* The re-indexing: putting `(1, …, 1)` in front of a multi-index is the shift of the k-tuply
  monoidal n-categories.
* `E_0`: with no monoid direction the condition is that of an `(∞, k)`-category; a pointed
  `(∞, k)`-category is an `E_0`-monoidal one, with itself underneath and its point as unit;
  every `E_0`-monoidal `(∞, k)`-category has an object, and the empty space is not one.
* The first columns of the periodic table: a commutative monoid is an `E_n`-monoidal
  `(∞, 0)`-category for every `n`, with its addition as product and its zero as unit in each
  direction; a partially ordered commutative monoid is an `E_n`-monoidal `(∞, 1)`-category for
  every `n`, with the nerve of the order underneath.
* The delooped form: up to levelwise weak equivalence an `E_n`-monoidal `(∞, k)`-category is an
  n-monoidal complete k-fold Segal space, and its `(∞, k)`-category is n-tuply monoidal; for
  `n = 1` the two forms agree. The `E_1`-monoidal sets are the nerves of monoids, and the structure
  remembers the product.
* `E_2`: the Eckmann–Hilton argument. The product of an `E_2`-monoidal set is commutative, so a
  monoid that is not commutative, such as the group of permutations of three letters, is
  `E_1`-monoidal and not `E_2`-monoidal.
* The product: in each monoid direction the level `a + b` is the product of the levels `a` and
  `b`, up to weak homotopy equivalence.
* Weak equivalences, not isomorphisms: a levelwise product of two monoids is a monoid, the
  constant diagram at a weakly contractible Kan complex is the trivial monoid, and so a monoid
  may be fattened; the space of objects of an `E_n`-monoidal `(∞, k)`-category with `n ≥ 1` is
  weakly contractible and need not be a point.
* What is not a monoid: the empty space, for `n ≥ 1`; a monoid extended by a constant direction,
  in that direction; a category with two objects; the simplicial interval, whose levels are not
  spaces; the double bar construction of a group read as a monoid in categories, whose levels
  are not complete; the diagonal of the double bar construction of the group with two elements,
  which has a unit and no product.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

variable {n k : ℕ}

/-! ### The re-indexing -/

/-- Putting `(1, …, 1)` in front of a multi-index is the shift of multi-indices. -/
theorem prependIndexFunctor_one_eq_shiftIndexFunctor (n k : ℕ) :
    prependIndexFunctor (fun _ : Fin n => ⦋1⦌) k = shiftIndexFunctor n k :=
  rfl

/-- With nothing to put in front, the multi-index is read back unchanged. -/
theorem prependIndexFunctor_comp_unshiftZeroFunctor (a : Fin 0 → SimplexCategory) (k : ℕ) :
    prependIndexFunctor a k ⋙ unshiftZeroFunctor k = 𝟭 _ := by
  obtain rfl : a = fun _ => ⦋1⦌ := funext fun i => i.elim0
  exact shiftIndexFunctor_zero_comp_unshiftZeroFunctor k

/-! ### The `(∞, k)`-category underneath -/

/-- The levels `(1, …, 1, •)` of an `E_n`-monoidal `(∞, k)`-category form an
`(∞, k)`-category. -/
theorem EnMonoidalCategory.isInftyNCategory_underlying (C : EnMonoidalCategory.{u} n k) :
    IsInftyNCategory C.underlying :=
  C.isIteratedMonoid.1 _

/-- For `n ≥ 1` the structure is its n-uple simplicial object: the field `unit` carries
nothing. -/
theorem EnMonoidalCategory.eq_of_carrier_eq {C D : EnMonoidalCategory.{u} (n + 1) k}
    (h : C.carrier = D.carrier) : C = D := by
  obtain ⟨Y, hY, c⟩ := C
  obtain ⟨Y', hY', d⟩ := D
  obtain rfl : Y = Y' := h
  obtain rfl : c = d := funext fun e => absurd e (Nat.succ_ne_zero n)
  rfl

/-! ### `E_0`: pointed `(∞, k)`-categories -/

/-- With no monoid direction the condition is that of an `(∞, k)`-category: an (0+k)-uple
simplicial space is a monoid in no direction exactly when, read as a k-uple simplicial space, it
is an `(∞, k)`-category. -/
theorem isIteratedMonoid_zero_iff (C : NUpleSimplicialSpace.{u} k) :
    IsIteratedMonoid 0 ((unshiftZeroFunctor k).op ⋙ C) ↔ IsInftyNCategory C := by
  have e : ∀ a : Fin 0 → SimplexCategory,
      (prependIndexFunctor a k).op ⋙ (unshiftZeroFunctor k).op ⋙ C = C := fun a => by
    show (prependIndexFunctor a k ⋙ unshiftZeroFunctor k).op ⋙ C = C
    rw [prependIndexFunctor_comp_unshiftZeroFunctor]
    rfl
  refine ⟨fun h => ?_, fun h => ⟨fun a => ?_, fun i => i.elim0, fun i => i.elim0⟩⟩
  · have := h.1 fun i => i.elim0
    rwa [e] at this
  · rw [e]
    exact h

/-- A pointed `(∞, k)`-category, an `(∞, k)`-category `C` with an object `x`, is an
`E_0`-monoidal `(∞, k)`-category. -/
def EnMonoidalCategory.ofPointed (C : NUpleSimplicialSpace.{u} k) (hC : IsInftyNCategory C)
    (x : C.Obj) : EnMonoidalCategory.{u} 0 k where
  carrier := (unshiftZeroFunctor k).op ⋙ C
  isIteratedMonoid := (isIteratedMonoid_zero_iff C).2 hC
  unit _ := x

/-- The `E_0`-monoidal `(∞, k)`-categories are the pointed `(∞, k)`-categories: a k-uple
simplicial space is the carrier of an `E_0`-monoidal `(∞, k)`-category exactly when it is an
`(∞, k)`-category and has an object. -/
theorem exists_enMonoidalCategory_zero_carrier_eq_iff (X : NUpleSimplicialSpace.{u} k) :
    (∃ C : EnMonoidalCategory.{u} 0 k, C.carrier = (unshiftZeroFunctor k).op ⋙ X) ↔
      IsInftyNCategory X ∧ Nonempty X.Obj := by
  constructor
  · rintro ⟨⟨Y, hY, c⟩, hC⟩
    obtain rfl : Y = (unshiftZeroFunctor k).op ⋙ X := hC
    exact ⟨(isIteratedMonoid_zero_iff X).1 hY, ⟨c rfl⟩⟩
  · rintro ⟨hX, ⟨x⟩⟩
    exact ⟨EnMonoidalCategory.ofPointed X hX x, rfl⟩

/-- The `(∞, k)`-category under the `E_0`-monoidal structure of a pointed `(∞, k)`-category is
the `(∞, k)`-category itself. -/
theorem EnMonoidalCategory.underlying_ofPointed (C : NUpleSimplicialSpace.{u} k)
    (hC : IsInftyNCategory C) (x : C.Obj) :
    (EnMonoidalCategory.ofPointed C hC x).underlying = C := by
  show (prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k ⋙ unshiftZeroFunctor k).op ⋙ C = C
  rw [prependIndexFunctor_comp_unshiftZeroFunctor]
  rfl

/-- The unit of the `E_0`-monoidal structure of a pointed `(∞, k)`-category is its point. -/
theorem EnMonoidalCategory.unit_ofPointed (C : NUpleSimplicialSpace.{u} k)
    (hC : IsInftyNCategory C) (x : C.Obj) :
    (EnMonoidalCategory.ofPointed C hC x).unit rfl = x :=
  rfl

/-- An `E_0`-monoidal `(∞, k)`-category has an object, its unit. -/
theorem EnMonoidalCategory.nonempty_obj (C : EnMonoidalCategory.{u} 0 k) :
    Nonempty C.carrier.Obj :=
  ⟨C.unit rfl⟩

/-- The empty space, an `(∞, 0)`-category without objects, is not `E_0`-monoidal: no
`E_0`-monoidal `(∞, 0)`-category has the empty space underneath. -/
theorem EnMonoidalCategory.underlying_zero_ne_empty (C : EnMonoidalCategory.{u} 0 0) :
    C.underlying ≠ NUpleSimplicialSpace.const 0 (discrete.obj PEmpty.{u + 1}) := by
  intro h
  let f : (prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) 0).obj (zeroIndex 0) ⟶ zeroIndex (0 + 0) :=
    fun i => i.elim0
  have v : (C.underlying.obj (op (zeroIndex 0))) _⦋0⦌ :=
    (C.carrier.map f.op).app (op ⦋0⦌) (C.unit rfl)
  rw [h] at v
  exact PEmpty.elim v

/-! ### Sets: commutative monoids -/

/-- The n-fold bar construction of a commutative monoid `A` is a monoid in sets in each of its
`n` directions. -/
theorem isIteratedMonoid_bar (n : ℕ) (A : Type u) [AddCommMonoid A] :
    IsIteratedMonoid n (k := 0) (bar n A) := by
  refine ⟨fun a => isCompleteNFoldSegal_prependIndexFunctor_comp (fun j => j.elim0)
    (fun j => j.elim0) (fun x => bar_kanComplex A x) (fun j => j.elim0) a, fun i x hx => ?_,
    fun i x => bar_isNUpleSegal A _ _⟩
  exact isWeakEquivalence_toUnit_bar A (i := Fin.castAdd 0 i) (by rw [hx])

/-- A commutative monoid `A` is an `E_n`-monoidal `(∞, 0)`-category for every `n`, by its n-fold
bar construction; for `n = 0` the unit is the zero of `A`. -/
def EnMonoidalCategory.ofAddCommMonoid (n : ℕ) (A : Type u) [AddCommMonoid A] :
    EnMonoidalCategory.{u} n 0 where
  carrier := bar n A
  isIteratedMonoid := isIteratedMonoid_bar n A
  unit _ := barSet.zero A _

/-- The n-fold bar construction of a commutative monoid is the carrier of an `E_n`-monoidal
`(∞, 0)`-category. -/
theorem exists_enMonoidalCategory_carrier_eq_bar (n : ℕ) (A : Type u) [AddCommMonoid A] :
    ∃ C : EnMonoidalCategory.{u} n 0, C.carrier = bar n A :=
  ⟨EnMonoidalCategory.ofAddCommMonoid n A, rfl⟩

/-- Every commutative monoid `A` underlies an `E_n`-monoidal `(∞, 0)`-category, for every `n`:
the set `A`, as a discrete space, is the level `(1, …, 1)` of its n-fold bar construction. -/
theorem exists_enMonoidalCategory_underlying_iso_discrete (n : ℕ) (A : Type u)
    [AddCommMonoid A] :
    ∃ C : EnMonoidalCategory.{u} n 0,
      Nonempty (C.underlying ≅ NUpleSimplicialSpace.const 0 (discrete.obj A)) :=
  ⟨EnMonoidalCategory.ofAddCommMonoid n A,
    ⟨(KTuplyMonoidalStructure.ofAddCommMonoid n A).shiftIso⟩⟩

/-- The product of a commutative monoid `A`, as an `E_n`-monoidal `(∞, 0)`-category, is its
addition, in each of the `n` directions: in a slice of the n-fold bar construction in direction
`i`, over the unit cube in the other directions, the label of the long edge of a 2-simplex is
the sum of the labels of its two short edges. -/
theorem bar_slice_δ_one_apply_eq_add (n : ℕ) (A : Type u) [AddCommMonoid A] (i : Fin n)
    (τ : ((sliceFunctor i fun _ => ⦋1⦌).op ⋙ barSet n A).obj (op ⦋1 + 1⦌)) :
    (((sliceFunctor i fun _ => ⦋1⦌).op ⋙ barSet n A).map (SimplexCategory.δ (1 : Fin 3)).op τ).1
        (GridVertex.low _) (GridVertex.high _) =
      (((sliceFunctor i fun _ => ⦋1⦌).op ⋙ barSet n A).map
          (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)).op τ).1
          (GridVertex.low _) (GridVertex.high _) +
        (((sliceFunctor i fun _ => ⦋1⦌).op ⋙ barSet n A).map
          (SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl).op τ).1
          (GridVertex.low _) (GridVertex.high _) :=
  barSet_slice_apply_δ_one i _ (fun _ _ => rfl) τ

/-- The unit of a commutative monoid `A`, as an `E_n`-monoidal `(∞, 0)`-category, is its zero,
in each of the `n` directions: a degenerate edge of a slice of the n-fold bar construction is
labelled by zero. -/
theorem bar_slice_σ_apply_eq_zero (n : ℕ) (A : Type u) [AddCommMonoid A] (i : Fin n)
    (v : ((sliceFunctor i fun _ => ⦋1⦌).op ⋙ barSet n A).obj (op ⦋0⦌)) :
    (((sliceFunctor i fun _ => ⦋1⦌).op ⋙ barSet n A).map (SimplexCategory.σ (0 : Fin 1)).op v).1
      (GridVertex.low _) (GridVertex.high _) = 0 :=
  barSet_slice_σ_apply i _ v _ _

/-! ### Categories: partially ordered commutative monoids -/

/-- The ordered n-fold bar construction of a partially ordered commutative monoid `P` is a
monoid in categories in each of its first `n` directions. -/
theorem isIteratedMonoid_orderedBar (n : ℕ) (P : Type u) [AddCommMonoid P] [PartialOrder P]
    [IsOrderedAddMonoid P] : IsIteratedMonoid n (k := 1) (orderedBar n P) := by
  have hj : ∀ j : Fin 1, Fin.natAdd n j = Fin.last n := fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  refine ⟨fun a => isCompleteNFoldSegal_prependIndexFunctor_comp
    (fun j x => orderedBar_isNUpleSegal P _ x) (fun j x => (orderedBar_isNFoldSegal P).2 _ x)
    (fun x => orderedBar_kanComplex P x)
    (fun j => by rw [hj]; exact orderedBar_satisfiesCSS_last P) a, fun i x hx => ?_,
    fun i x => orderedBar_isNUpleSegal P _ x⟩
  exact isWeakEquivalence_toUnit_orderedBar P (i := i) (by rw [show x i.castSucc = ⦋0⦌ from hx])

/-- A partially ordered commutative monoid `P`, a symmetric monoidal category with at most one
morphism between two objects, is an `E_n`-monoidal `(∞, 1)`-category for every `n`, by its
ordered n-fold bar construction; for `n = 0` the unit is the zero of `P`. -/
def EnMonoidalCategory.ofOrdered (n : ℕ) (P : Type u) [AddCommMonoid P] [PartialOrder P]
    [IsOrderedAddMonoid P] : EnMonoidalCategory.{u} n 1 where
  carrier := orderedBar n P
  isIteratedMonoid := isIteratedMonoid_orderedBar n P
  unit _ := (Functor.const _).obj (barSet.zero P _)

/-- The ordered n-fold bar construction of a partially ordered commutative monoid is the carrier
of an `E_n`-monoidal `(∞, 1)`-category. -/
theorem exists_enMonoidalCategory_carrier_eq_orderedBar (n : ℕ) (P : Type u) [AddCommMonoid P]
    [PartialOrder P] [IsOrderedAddMonoid P] :
    ∃ C : EnMonoidalCategory.{u} n 1, C.carrier = orderedBar n P :=
  ⟨EnMonoidalCategory.ofOrdered n P, rfl⟩

/-- Every partially ordered commutative monoid `P` underlies an `E_n`-monoidal
`(∞, 1)`-category, for every `n`: the nerve of the order of `P` is made of the levels
`(1, …, 1, •)` of its ordered n-fold bar construction. -/
theorem exists_enMonoidalCategory_underlying_iso_nerve (n : ℕ) (P : Type u)
    [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P] :
    ∃ C : EnMonoidalCategory.{u} n 1,
      Nonempty (C.underlying ≅ NUpleSimplicialSpace.ofSimplicial.obj (nerve P ⋙ discrete)) :=
  ⟨EnMonoidalCategory.ofOrdered n P, ⟨(KTuplyMonoidalStructure.ofOrdered n P).shiftIso⟩⟩

/-! ### Monoidal complete Segal spaces in delooped form -/

/-- A monoid in `(∞, k)`-categories in each of `n` directions is connected: it has a single object, a single
1-morphism, and so on up to a single (n-1)-morphism, up to contractible choice. -/
theorem IsIteratedMonoid.isJConnected {Y : NUpleSimplicialSpace.{u} (n + k)}
    (h : IsIteratedMonoid n Y) (j : ℕ) (hj : j + 1 = n) : IsJConnected j Y := by
  refine (isJConnected_iff j Y).2 fun i hi m hm _ => ?_
  induction i using Fin.addCases with
  | left i => exact h.2.1 i m hm
  | right i => exact absurd hi (by simp; omega)

/-- A monoid in `(∞, k)`-categories in each of `n` directions is an n-hybrid (n+k)-fold Segal space:
weakly discrete in its first `n` directions and complete in the others. -/
theorem IsIteratedMonoid.isHybrid {Y : NUpleSimplicialSpace.{u} (n + k)}
    (h : IsIteratedMonoid n Y) : IsHybrid (0 + n) Y := by
  obtain ⟨hA, hB, hC⟩ := h
  have hx : ∀ x : Fin (n + k) → SimplexCategory,
      (prependIndexFunctor (fun i => x (Fin.castAdd k i)) k).obj (fun j => x (Fin.natAdd n j)) =
        x := prependIndexFunctor_obj_comp
  have hW : ∀ {x y : Fin (n + k) → SimplexCategory} (f : x ⟶ y),
      IsWeakEquivalence (toUnit (Y.obj (op x))) → IsWeakEquivalence (toUnit (Y.obj (op y))) →
        IsWeakEquivalence (Y.map f.op) := by
    intro x y f h1 h2
    have e : toUnit (Y.obj (op y)) = Y.map f.op ≫ toUnit (Y.obj (op x)) := toUnit_unique _ _
    rw [e] at h2
    exact h1.of_comp_right h2
  have hF : ∀ (i : Fin n) (x L : Fin (n + k) → SimplexCategory),
      IsWeakEquivalence (toUnit (Y.obj (op ((freezeFunctor (Fin.castAdd k i) x).obj L)))) :=
    fun i x L => hB i _ (by rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl])
  have hK : ∀ x : Fin (n + k) → SimplexCategory, SSet.KanComplex (Y.obj (op x)) := fun x => by
    have := (hA (fun i => x (Fin.castAdd k i))).2.1 (fun j => x (Fin.natAdd n j))
    rw [← hx x]
    exact this
  refine ⟨⟨fun i x => ?_, fun i x => ?_⟩, hK, fun i hi => ?_, fun i hi => ?_⟩
  · induction i using Fin.addCases with
    | left i => exact hC i x
    | right j =>
      have := (hA (fun i => x (Fin.castAdd k i))).1.1 j (fun j => x (Fin.natAdd n j))
      rw [slice_prependIndexFunctor_comp, hx] at this
      exact this
  · induction i using Fin.addCases with
    | left i => exact fun L => hW _ (hF i x _) (hF i x _)
    | right j =>
      have := isEssentiallyConstant_freezeFunctor_natAdd (Y := Y) _ j _
        ((hA (fun i => x (Fin.castAdd k i))).1.2 j (fun j => x (Fin.natAdd n j)))
      rwa [hx] at this
  · induction i using Fin.addCases with
    | left i => exact absurd hi (by simp)
    | right j =>
      intro x
      have := (hA (fun i => x (Fin.castAdd k i))).2.2 j (fun j => x (Fin.natAdd n j))
      rw [slice_prependIndexFunctor_comp, ← zeroAfter_natAdd_prependIndexFunctor, hx] at this
      exact this
  · induction i using Fin.addCases with
    | left i =>
      refine (satisfiesSC_iff_isWeakEquivalence Y _).2 fun x =>
        ⟨⟨PUnit.{u + 1}, discreteHomEquiv.symm fun _ => PUnit.unit, ?_⟩,
          fun L => hW _ (hF i x _) (hF i x _)⟩
      refine IsWeakEquivalence.of_comp_right
        ((isWeakEquivalence_toUnit_discrete_iff PUnit.{u + 1}).2 ⟨inferInstance⟩) ?_
      rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
      exact hF i x _
    | right j => exact absurd hi (by simp)

/-- The carrier of an `E_n`-monoidal `(∞, k)`-category has a levelwise weak equivalence to an
n-monoidal complete k-fold Segal space in delooped form: an `(∞, n + k)`-category, discrete in its
first `n` directions, with a single object, a single 1-morphism, and so forth, up to a single
(n-1)-morphism. -/
theorem EnMonoidalCategory.exists_isKMonoidal (C : EnMonoidalCategory.{u} n k) :
    ∃ (Y : NUpleSimplicialSpace.{u} (n + k)) (φ : C.carrier ⟶ Y),
      (∀ K, IsWeakEquivalence (φ.app K)) ∧ IsKMonoidal n 0 Y :=
  exists_isKMonoidal_of_isHybrid C.isIteratedMonoid.isHybrid C.isIteratedMonoid.isJConnected

/-- The `(∞, k)`-category under an `E_n`-monoidal `(∞, k)`-category is n-tuply monoidal, up to a
levelwise weak equivalence, with a strict model of the carrier as delooping. -/
theorem EnMonoidalCategory.exists_kTuplyMonoidalStructure (C : EnMonoidalCategory.{u} n k) :
    ∃ (D : NUpleSimplicialSpace.{u} k) (φ : C.underlying ⟶ D),
      (∀ K, IsWeakEquivalence (φ.app K)) ∧ Nonempty (KTuplyMonoidalStructure n D) := by
  obtain ⟨Y, φ, hφ, hY⟩ := C.exists_isKMonoidal
  exact ⟨_, Functor.whiskerLeft (shiftIndexFunctor n k).op φ, fun _ => hφ _,
    ⟨⟨Y, hY, Iso.refl _⟩⟩⟩

/-! ### `E_1`: monoidal `(∞, k)`-categories -/

/-- For one direction the two forms agree up to weak equivalence: the monoids in
`(∞, k)`-categories are the connected 1-hybrid (k+1)-fold Segal spaces. -/
theorem isIteratedMonoid_one_iff (Y : NUpleSimplicialSpace.{u} (1 + k)) :
    IsIteratedMonoid 1 Y ↔ IsHybrid 1 Y ∧ IsJConnected 0 Y := by
  refine ⟨fun h => ⟨h.isHybrid, h.isJConnected 0 rfl⟩, fun ⟨hH, hJ⟩ => ?_⟩
  refine ⟨fun a => isCompleteNFoldSegal_prependIndexFunctor_comp (fun j x => hH.1.1 _ x)
    (fun j x => hH.1.2 _ x) hH.2.1
    (fun j => hH.2.2.1 _ (by simp)) a, fun i x hx => ?_, fun i x => hH.1.1 _ x⟩
  exact (isJConnected_iff 0 Y).1 hJ (Fin.castAdd k i) (by simp) x hx
    fun a ha => absurd (Fin.lt_def.1 ha) (by simp)

/-- A monoidal complete k-fold Segal space in delooped form, an `(∞, k + 1)`-category with one
object, is a monoid in `(∞, k)`-categories. -/
theorem isIteratedMonoid_one_of_isKMonoidal {Y : NUpleSimplicialSpace.{u} (1 + k)}
    (h : IsKMonoidal 1 0 Y) : IsIteratedMonoid 1 Y :=
  (isIteratedMonoid_one_iff Y).2 ⟨h.1, h.2 0 rfl⟩

/-- The monoids in sets: a simplicial set, with discrete levels, is an `E_1`-monoidal
`(∞, 0)`-category exactly when it is strict Segal and has a single vertex, that is, when it is
the nerve of a monoid. -/
theorem isIteratedMonoid_one_comp_discrete_iff (X : SSet.{u}) :
    IsIteratedMonoid 1 (k := 0) (NUpleSimplicialSpace.ofSimplicial.obj (X ⋙ discrete)) ↔
      X.IsStrictSegal ∧ Nonempty (Unique (X _⦋0⦌)) := by
  constructor
  · intro h
    have hS := h.2.2 0 (zeroIndex (1 + 0))
    rw [NUpleSimplicialSpace.ofSimplicial_slice] at hS
    exact ⟨(forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal X).1 hS.2,
      (isWeakEquivalence_toUnit_discrete_iff _).1 (h.2.1 0 (zeroIndex (1 + 0)) rfl)⟩
  · rintro ⟨hS, hU⟩
    refine ⟨fun a => ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun b => discrete_kanComplex _,
      fun i => i.elim0⟩, fun i x hx => ?_, fun i x => ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      show IsWeakEquivalence (toUnit (discrete.obj (X.obj (op (x (0 : Fin (1 + 0)))))))
      rw [show x (0 : Fin (1 + 0)) = ⦋0⦌ from hx]
      exact (isWeakEquivalence_toUnit_discrete_iff _).2 hU
    · rw [NUpleSimplicialSpace.ofSimplicial_slice]
      exact ⟨fun _ => discrete_kanComplex _,
        (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal X).2 hS⟩

/-- A monoid `M` is an `E_1`-monoidal `(∞, 0)`-category, by its nerve as a category with one
object. -/
theorem isIteratedMonoid_nerve_singleObj (M : Type u) [Monoid M] :
    IsIteratedMonoid 1 (k := 0)
      (NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete)) :=
  isIteratedMonoid_one_of_isKMonoidal (k := 0) (isKMonoidal_nerve_singleObj M)

/-- The carriers of the `E_1`-monoidal `(∞, k)`-categories are the connected 1-hybrid (k+1)-fold
Segal spaces. -/
theorem exists_enMonoidalCategory_one_carrier_eq_iff (Y : NUpleSimplicialSpace.{u} (1 + k)) :
    (∃ C : EnMonoidalCategory.{u} 1 k, C.carrier = Y) ↔ IsHybrid 1 Y ∧ IsJConnected 0 Y := by
  rw [← isIteratedMonoid_one_iff]
  constructor
  · rintro ⟨C, rfl⟩
    exact C.isIteratedMonoid
  · exact fun h => ⟨⟨Y, h, fun e => absurd e Nat.one_ne_zero⟩, rfl⟩

/-- The `E_1`-monoidal sets are the nerves of monoids: a simplicial set, with discrete levels,
is the carrier of an `E_1`-monoidal `(∞, 0)`-category exactly when it is strict Segal and has a
single vertex. -/
theorem exists_enMonoidalCategory_one_carrier_eq_comp_discrete_iff (X : SSet.{u}) :
    (∃ C : EnMonoidalCategory.{u} 1 0,
        C.carrier = NUpleSimplicialSpace.ofSimplicial.obj (X ⋙ discrete)) ↔
      X.IsStrictSegal ∧ Nonempty (Unique (X _⦋0⦌)) := by
  constructor
  · rintro ⟨⟨Y, hY, c⟩, hC⟩
    obtain rfl : Y = NUpleSimplicialSpace.ofSimplicial.obj (X ⋙ discrete) := hC
    exact (isIteratedMonoid_one_comp_discrete_iff X).1 hY
  · exact fun h => ⟨⟨_, (isIteratedMonoid_one_comp_discrete_iff X).2 h,
      fun e => absurd e Nat.one_ne_zero⟩, rfl⟩

/-- The nerve of a monoid `M`, as a category with one object, is the carrier of an
`E_1`-monoidal `(∞, 0)`-category. -/
theorem exists_enMonoidalCategory_one_carrier_eq_nerve (M : Type u) [Monoid M] :
    ∃ C : EnMonoidalCategory.{u} 1 0,
      C.carrier = NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete) :=
  ⟨⟨_, isIteratedMonoid_nerve_singleObj M, fun e => absurd e Nat.one_ne_zero⟩, rfl⟩

/-- A 1-tuply monoidal k-category, given by a delooping with a weakly contractible space of
objects, is the `(∞, k)`-category under an `E_1`-monoidal `(∞, k)`-category. -/
theorem exists_enMonoidalCategory_one_of_kTuplyMonoidalStructure
    {D : NUpleSimplicialSpace.{u} k} (S : KTuplyMonoidalStructure 1 D) :
    ∃ C : EnMonoidalCategory.{u} 1 k, Nonempty (C.underlying ≅ D) :=
  ⟨⟨S.delooping, isIteratedMonoid_one_of_isKMonoidal S.isKMonoidal,
    fun h => absurd h Nat.one_ne_zero⟩, ⟨S.shiftIso⟩⟩

/-- A monoid `M` underlies an `E_1`-monoidal `(∞, 0)`-category: the set `M`, as a discrete
space, with the nerve of `M` as a category with one object as structure. -/
theorem exists_enMonoidalCategory_one_underlying_iso_discrete (M : Type u) [Monoid M] :
    ∃ C : EnMonoidalCategory.{u} 1 0,
      Nonempty (C.underlying ≅ NUpleSimplicialSpace.const 0 (discrete.obj M)) :=
  exists_enMonoidalCategory_one_of_kTuplyMonoidalStructure (KTuplyMonoidalStructure.ofMonoid M)

/-- The structure is more than the `(∞, k)`-category underneath, and it remembers the product:
the set with two elements underlies two `E_1`-monoidal `(∞, 0)`-categories, one for the
addition and one for the multiplication modulo 2, and their carriers are not isomorphic. -/
theorem exists_enMonoidalCategory_one_isEmpty_carrier_iso :
    ∃ C D : EnMonoidalCategory.{0} 1 0,
      Nonempty (C.underlying ≅ NUpleSimplicialSpace.const 0 (discrete.obj (ZMod 2))) ∧
        Nonempty (D.underlying ≅ NUpleSimplicialSpace.const 0 (discrete.obj (ZMod 2))) ∧
          IsEmpty (C.carrier ≅ D.carrier) :=
  ⟨⟨_, isIteratedMonoid_nerve_singleObj (Multiplicative (ZMod 2)),
      fun h => absurd h Nat.one_ne_zero⟩,
    ⟨_, isIteratedMonoid_nerve_singleObj (ZMod 2), fun h => absurd h Nat.one_ne_zero⟩,
    ⟨(KTuplyMonoidalStructure.ofMonoid (Multiplicative (ZMod 2))).shiftIso⟩,
    ⟨(KTuplyMonoidalStructure.ofMonoid (ZMod 2)).shiftIso⟩,
    ⟨fun e => isEmpty_mulEquiv_zmod_two.false (mulEquivOfNerveIso e)⟩⟩

/-! ### `E_2`: the Eckmann–Hilton argument -/

/-- **Eckmann–Hilton.** The product of an `E_2`-monoidal set is commutative. Let `D` be a
bisimplicial set that, with discrete levels, is a monoid in sets in both of its directions. In
its first direction, over the edge in the second, if two 2-simplices have the same short edges
in opposite orders, then they have the same long edge. -/
theorem IsIteratedMonoid.map_δ_one_eq_of_swap {D : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u}
    (h : IsIteratedMonoid 2 (k := 0) (D ⋙ discrete))
    (s t : ((sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ D).obj (op ⦋1 + 1⦌))
    (h₁ :
      ((sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ D).map (SimplexCategory.δ (2 : Fin 3)).op s =
        ((sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ D).map (SimplexCategory.δ (0 : Fin 3)).op t)
    (h₂ :
      ((sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ D).map (SimplexCategory.δ (0 : Fin 3)).op s =
        ((sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ D).map (SimplexCategory.δ (2 : Fin 3)).op t) :
    ((sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ D).map (SimplexCategory.δ (1 : Fin 3)).op s =
      ((sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ D).map (SimplexCategory.δ (1 : Fin 3)).op
        t := by
  have hR : ∀ b, SSet.IsStrictSegal ((rowFunctor b).op ⋙ D : SSet.{u}) := fun b => by
    have hS : IsSegalSpace (NUpleSimplicialSpace.slice (n := 2) (D ⋙ discrete) 0
        (pairIndex ⦋0⦌ b)) := h.2.2 0 (pairIndex ⦋0⦌ b)
    have e : NUpleSimplicialSpace.slice (n := 2) (D ⋙ discrete) 0 (pairIndex ⦋0⦌ b) =
        ((rowFunctor b).op ⋙ D) ⋙ discrete := by
      show ((sliceFunctor (0 : Fin 2) (pairIndex ⦋0⦌ b)).op ⋙ D) ⋙ discrete = _
      rw [sliceFunctor_zero_eq_rowFunctor]
      rfl
    rw [e] at hS
    exact (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal _).1 hS.2
  have hC : ∀ a, SSet.IsStrictSegal ((colFunctor a).op ⋙ D : SSet.{u}) := fun a => by
    have hS : IsSegalSpace (NUpleSimplicialSpace.slice (n := 2) (D ⋙ discrete) 1
        (pairIndex a ⦋0⦌)) := h.2.2 1 (pairIndex a ⦋0⦌)
    have e : NUpleSimplicialSpace.slice (n := 2) (D ⋙ discrete) 1 (pairIndex a ⦋0⦌) =
        ((colFunctor a).op ⋙ D) ⋙ discrete := by
      show ((sliceFunctor (1 : Fin 2) (pairIndex a ⦋0⦌)).op ⋙ D) ⋙ discrete = _
      rw [sliceFunctor_one_eq_colFunctor]
      rfl
    rw [e] at hS
    exact (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal _).1 hS.2
  have hR0 : ∀ b, Subsingleton (D.obj (op (pairIndex ⦋0⦌ b))) := fun b => by
    obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff _).1 (h.2.1 0 (pairIndex ⦋0⦌ b) rfl)
    exact ⟨fun x y => (u.uniq x).trans (u.uniq y).symm⟩
  have hC0 : ∀ a, Subsingleton (D.obj (op (pairIndex a ⦋0⦌))) := fun a => by
    obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff _).1 (h.2.1 1 (pairIndex a ⦋0⦌) rfl)
    exact ⟨fun x y => (u.uniq x).trans (u.uniq y).symm⟩
  revert s t
  rw [sliceFunctor_zero_eq_rowFunctor]
  intro s t h₁ h₂
  exact map_inner_eq_of_swap hR hC hR0 hC0 s t h₁ h₂

/-- A monoid that is not commutative is not `E_2`-monoidal: if the first monoid direction of an
`E_2`-monoidal set, over the edge in the second direction, is the nerve of a monoid `M`, then
`M` is commutative. -/
theorem mul_comm_of_isIteratedMonoid_two {M : Type u} [Monoid M]
    {D : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u}
    (h : IsIteratedMonoid 2 (k := 0) (D ⋙ discrete))
    (φ : (sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ D ≅ nerve (SingleObj M)) (g g' : M) :
    g * g' = g' * g := by
  let τ₁ : (nerve (SingleObj M)) _⦋1 + 1⦌ :=
    ComposableArrows.mk₂ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M)
      (X₂ := SingleObj.star M) g' g
  let τ₂ : (nerve (SingleObj M)) _⦋1 + 1⦌ :=
    ComposableArrows.mk₂ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M)
      (X₂ := SingleObj.star M) g g'
  have nat : ∀ (i : Fin 3) (τ : (nerve (SingleObj M)) _⦋1 + 1⦌),
      ((sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ D).map (SimplexCategory.δ i).op
          (φ.inv.app (op ⦋1 + 1⦌) τ) =
        φ.inv.app (op ⦋1⦌) ((nerve (SingleObj M)).δ i τ) := fun i τ =>
    (NatTrans.naturality_apply φ.inv (SimplexCategory.δ i).op τ).symm
  have key := IsIteratedMonoid.map_δ_one_eq_of_swap h (φ.inv.app (op ⦋1 + 1⦌) τ₁)
    (φ.inv.app (op ⦋1 + 1⦌) τ₂)
    (by rw [nat, nat, nerve.δ₂_mk₂_eq, nerve.δ₀_mk₂_eq])
    (by rw [nat, nat, nerve.δ₂_mk₂_eq, nerve.δ₀_mk₂_eq])
  rw [nat, nat] at key
  have key' : (nerve (SingleObj M)).δ 1 τ₁ = (nerve (SingleObj M)).δ 1 τ₂ := by
    have := congrArg (φ.hom.app (op ⦋1⦌)) key
    have e : ∀ y : (nerve (SingleObj M)) _⦋1⦌, φ.hom.app (op ⦋1⦌) (φ.inv.app (op ⦋1⦌) y) = y :=
      fun y => congrArg (fun m : nerve (SingleObj M) ⟶ nerve (SingleObj M) => m.app (op ⦋1⦌) y)
        φ.inv_hom_id
    rwa [e, e] at this
  have h3 := congrArg GroupNerve.elt key'
  rw [GroupNerve.elt_δ_one, GroupNerve.elt_δ_one, nerve.δ₀_mk₂_eq, nerve.δ₂_mk₂_eq,
    nerve.δ₀_mk₂_eq, nerve.δ₂_mk₂_eq, GroupNerve.elt_mk₁, GroupNerve.elt_mk₁] at h3
  exact h3

/-- The product of an `E_2`-monoidal `(∞, 0)`-category with discrete levels is commutative: if
its first monoid direction, over the edge in the second, is the nerve of a monoid `M`, then `M`
is commutative. -/
theorem EnMonoidalCategory.mul_comm_of_iso_nerve {M : Type u} [Monoid M]
    (C : EnMonoidalCategory.{u} 2 0) {D : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u}
    (hD : C.carrier = D ⋙ discrete)
    (φ : (sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ D ≅ nerve (SingleObj M)) (g g' : M) :
    g * g' = g' * g := by
  obtain ⟨Y, hY, c⟩ := C
  obtain rfl : Y = D ⋙ discrete := hD
  exact mul_comm_of_isIteratedMonoid_two hY φ g g'

/-- The group of permutations of three letters, which is not commutative, is `E_1`-monoidal by
its nerve, and it is not `E_2`-monoidal: its nerve is not the first monoid direction of an
`E_2`-monoidal `(∞, 0)`-category with discrete levels. -/
theorem EnMonoidalCategory.isEmpty_iso_nerve_perm (C : EnMonoidalCategory.{0} 2 0)
    {D : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type} (hD : C.carrier = D ⋙ discrete) :
    IsEmpty ((sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ D ≅
      nerve (SingleObj (Equiv.Perm (Fin 3)))) :=
  ⟨fun φ => absurd (congrArg (fun e : Equiv.Perm (Fin 3) => e 0)
    (C.mul_comm_of_iso_nerve hD φ (Equiv.swap 0 1) (Equiv.swap 1 2))) (by decide)⟩

/-! ### The unit and the product -/

/-- The product: in each of the `n` monoid directions, with the other indices fixed at any
values, the map from the level `a + b` to the product of the levels `a` and `b`, by the front
face and the back face, is a weak homotopy equivalence. So the level `2` is the product of two
copies of the level `1`, and the face map from the level `2` to the level `1` that forgets the
middle vertex is the product of the monoid. -/
theorem IsIteratedMonoid.isWeakEquivalence_lift_subinterval
    {Y : NUpleSimplicialSpace.{u} (n + k)} (h : IsIteratedMonoid n Y) (i : Fin n)
    (x : Fin (n + k) → SimplexCategory) (a b : ℕ) :
    IsWeakEquivalence (lift
      ((Y.slice (Fin.castAdd k i) x).map
        (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op)
      ((Y.slice (Fin.castAdd k i) x).map
        (SimplexCategory.subinterval (n := a + b) a b le_rfl).op)) := by
  have hS := h.2.2 i x
  have h0 : IsWeakEquivalence (toUnit ((Y.slice (Fin.castAdd k i) x) _⦋0⦌)) := by
    refine h.2.1 i _ ?_
    show (if Fin.castAdd k i = Fin.castAdd k i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (x (Fin.castAdd k i))).obj ⦋0⦌ = ⦋0⦌
    rw [if_pos rfl]
    rfl
  have := hS.1 a
  have := hS.1 b
  have := hS.1 0
  exact isWeakEquivalence_lift_of_isHomotopyPullback_of_isWeakEquivalence_toUnit h0 (hS.2 a b)

/-- The product of an `E_n`-monoidal `(∞, k)`-category: in each of the `n` monoid directions
of its carrier, the map from the level `a + b` to the product of the levels `a` and `b` is a
weak homotopy equivalence. -/
theorem EnMonoidalCategory.isWeakEquivalence_lift_subinterval (C : EnMonoidalCategory.{u} n k)
    (i : Fin n) (x : Fin (n + k) → SimplexCategory) (a b : ℕ) :
    IsWeakEquivalence (lift
      ((C.carrier.slice (Fin.castAdd k i) x).map
        (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op)
      ((C.carrier.slice (Fin.castAdd k i) x).map
        (SimplexCategory.subinterval (n := a + b) a b le_rfl).op)) :=
  C.isIteratedMonoid.isWeakEquivalence_lift_subinterval i x a b

/-- The unit of an `E_n`-monoidal `(∞, k)`-category with `n ≥ 1`: the space of objects of its
carrier is weakly contractible. -/
theorem EnMonoidalCategory.isWeakEquivalence_toUnit_obj_zeroIndex
    (C : EnMonoidalCategory.{u} (n + 1) k) :
    IsWeakEquivalence (toUnit (C.carrier.obj (op (zeroIndex (n + 1 + k))))) :=
  C.isIteratedMonoid.2.1 0 _ rfl

/-! ### Weak equivalences, not isomorphisms -/

/-- A monoid in `(∞, k)`-categories has Kan complexes as levels. -/
theorem IsIteratedMonoid.kanComplex_obj {Y : NUpleSimplicialSpace.{u} (n + k)}
    (h : IsIteratedMonoid n Y) (x : Fin (n + k) → SimplexCategory) :
    SSet.KanComplex (Y.obj (op x)) := by
  have := (h.1 fun i => x (Fin.castAdd k i)).2.1 fun j => x (Fin.natAdd n j)
  rwa [Functor.comp_obj, Functor.op_obj, unop_op, prependIndexFunctor_obj_comp] at this

/-- The levelwise product of two monoids in `(∞, k)`-categories is a monoid in
`(∞, k)`-categories. -/
theorem IsIteratedMonoid.tensor {Y Y' : NUpleSimplicialSpace.{u} (n + k)}
    (h : IsIteratedMonoid n Y) (h' : IsIteratedMonoid n Y') : IsIteratedMonoid n (Y ⊗ Y') := by
  refine ⟨fun a => (h.1 a).tensor (h'.1 a), fun i x hx => ?_, fun i x => ?_⟩
  · have := h.kanComplex_obj x
    have := h'.kanComplex_obj x
    have e : toUnit ((Y ⊗ Y').obj (op x)) =
        (toUnit (Y.obj (op x)) ⊗ₘ toUnit (Y'.obj (op x))) ≫ (λ_ (𝟙_ SSet.{u})).hom :=
      toUnit_unique _ _
    rw [e]
    exact (isWeakEquivalence_tensorHom_of_kanComplex (h.2.1 i x hx) (h'.2.1 i x hx)).comp
      (isWeakEquivalence_of_isIso _)
  · exact (isSegalSpace_hoPullbackFunctor
      (Functor.whiskerLeft (sliceFunctor (Fin.castAdd k i) x).op (toPoint Y))
      (Functor.whiskerLeft (sliceFunctor (Fin.castAdd k i) x).op (toPoint Y')) (h.2.2 i x)
      ((isSegalSpace_const_iff _).2 kanComplex_stdSimplex_zero) (h'.2.2 i x)).of_iso
      (Functor.isoWhiskerLeft (sliceFunctor (Fin.castAdd k i) x).op
        (hoPullbackFunctorToPointIso Y Y'))

/-- The constant diagram at a weakly contractible Kan complex is a monoid in
`(∞, k)`-categories in every direction: the trivial monoid, whose spaces are weakly
contractible and need not be points. -/
theorem isIteratedMonoid_const (n k : ℕ) (E : SSet.{u}) [SSet.KanComplex E]
    (hE : IsWeakEquivalence (toUnit E)) :
    IsIteratedMonoid n (NUpleSimplicialSpace.const (n + k) E) :=
  ⟨fun _ => isCompleteNFoldSegal_const_of_kanComplex k E, fun _ _ _ => hE,
    fun _ _ => (isSegalSpace_const_iff E).2 inferInstance⟩

/-- A monoid may be fattened: the levelwise product of the n-fold bar construction of a
commutative monoid with a weakly contractible Kan complex `E` that has a vertex is the carrier
of an `E_n`-monoidal `(∞, 0)`-category. Its levels with a `0` are copies of `E`, weakly
contractible and not points. -/
theorem exists_enMonoidalCategory_carrier_eq_bar_tensor_const (n : ℕ) (A : Type u)
    [AddCommMonoid A] (E : SSet.{u}) [SSet.KanComplex E] (hE : IsWeakEquivalence (toUnit E))
    (e : E _⦋0⦌) :
    ∃ C : EnMonoidalCategory.{u} n 0,
      C.carrier = bar n A ⊗ NUpleSimplicialSpace.const (n + 0) E :=
  ⟨{ carrier := bar n A ⊗ NUpleSimplicialSpace.const (n + 0) E
     isIteratedMonoid := (isIteratedMonoid_bar n A).tensor (isIteratedMonoid_const n 0 E hE)
     unit := fun _ => (barSet.zero A _, e) }, rfl⟩

/-- The unit of an `E_n`-monoidal `(∞, k)`-category is asked up to weak homotopy equivalence:
for `n ≥ 1` the space of objects of the carrier is weakly contractible, and it need not be a
point. The trivial monoid fattened by the nerve of the category with two objects and exactly
one arrow between any two of them has two objects. -/
theorem exists_enMonoidalCategory_succ_not_subsingleton_obj (n : ℕ) :
    ∃ C : EnMonoidalCategory.{u} (n + 1) 0, ¬ Subsingleton C.carrier.Obj := by
  have := kanComplex_nerve_codiscrete (ULift.{u} Bool)
  obtain ⟨C, hC⟩ := exists_enMonoidalCategory_carrier_eq_bar_tensor_const (n + 1) PUnit.{u + 1}
    (nerve (Codiscrete (ULift.{u} Bool))) (isWeakEquivalence_toUnit_nerve_codiscrete _)
    (nerveEquiv.symm (Codiscrete.mk ⟨true⟩))
  refine ⟨C, fun hs => ?_⟩
  rw [hC] at hs
  have h := congrArg Prod.snd (hs.elim
    ((barSet.zero PUnit.{u + 1} _, nerveEquiv.symm (Codiscrete.mk ⟨true⟩)) :
      (bar (n + 1) PUnit.{u + 1} ⊗ NUpleSimplicialSpace.const (n + 1 + 0)
        (nerve (Codiscrete (ULift.{u} Bool)))).Obj)
    (barSet.zero PUnit.{u + 1} _, nerveEquiv.symm (Codiscrete.mk ⟨false⟩)))
  exact Bool.noConfusion (congrArg (fun x => x.as.down) (nerveEquiv.symm.injective h))

/-! ### What is not a monoid -/

/-- The empty space is not `E_n`-monoidal for `n ≥ 1`, in any number of category directions: a
monoid has a unit. -/
theorem not_isIteratedMonoid_succ_const_empty (n k : ℕ) :
    ¬ IsIteratedMonoid (n + 1) (k := k)
      (NUpleSimplicialSpace.const (n + 1 + k) (discrete.obj PEmpty.{u + 1})) := fun h => by
  obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff _).1
    (h.2.1 0 (zeroIndex (n + 1 + k)) rfl)
  exact PEmpty.elim u.default

/-- The conditions are asked in every direction, not only in the first: the n-fold bar
construction of a non-trivial commutative monoid, a monoid in each of its `n` directions,
extended by one more direction in which it is constant, is not a monoid in that direction, since
its level `(1, …, 1, 0)` is the monoid and not a point. -/
theorem not_isIteratedMonoid_succ_extension_bar (n : ℕ) (A : Type u) [AddCommMonoid A]
    [Nontrivial A] : ¬ IsIteratedMonoid (n + 1) (k := 0) (bar n A).extension := fun h => by
  have h1 := h.2.1 (Fin.last n) (fun j => if j = Fin.last n then ⦋0⦌ else ⦋1⦌) (if_pos rfl)
  have e : (initFunctor n).obj (fun j : Fin (n + 1) => if j = Fin.last n then ⦋0⦌ else ⦋1⦌) =
      fun _ => ⦋1⦌ := funext fun a => if_neg (Fin.castSucc_lt_last a).ne
  have h2 : IsWeakEquivalence (toUnit ((bar n A).obj (op fun _ => ⦋1⦌))) := by
    rw [← e]
    exact h1
  exact not_subsingleton A ((isWeakEquivalence_toUnit_bar_cube_iff A).1 h2)

/-- A category that is a monoid has exactly one object: its nerve is an `E_1`-monoidal
`(∞, 0)`-category only then. So a category with two objects is not a monoid. -/
theorem nonempty_unique_of_isIteratedMonoid_nerve (C : Type u) [Category.{u} C]
    (h : IsIteratedMonoid 1 (k := 0)
      (NUpleSimplicialSpace.ofSimplicial.obj (nerve C ⋙ discrete))) : Nonempty (Unique C) := by
  obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff _).1 (h.2.1 0 (zeroIndex (1 + 0)) rfl)
  have u' : Unique (ComposableArrows C 0) := u
  exact ⟨(nerveEquiv (C := C)).symm.unique⟩

/-- The nerve of the order on two elements, a category with two objects, is not a monoid. -/
theorem not_isIteratedMonoid_nerve_fin_two :
    ¬ IsIteratedMonoid 1 (k := 0)
      (NUpleSimplicialSpace.ofSimplicial.obj (nerve (ULift.{u} (Fin 2)) ⋙ discrete)) := fun h => by
  obtain ⟨u⟩ := nonempty_unique_of_isIteratedMonoid_nerve _ h
  exact absurd (ULift.up.inj ((u.uniq ⟨0⟩).trans (u.uniq ⟨1⟩).symm)) (by decide)

/-- The simplicial interval, which is not a Kan complex, is not the carrier of any
`E_n`-monoidal `(∞, k)`-category: its levels are not spaces. -/
theorem not_isIteratedMonoid_const_stdSimplex (n k : ℕ) :
    ¬ IsIteratedMonoid n (k := k) (NUpleSimplicialSpace.const (n + k) (Δ[1] : SSet.{u})) :=
  fun h => not_kanComplex_stdSimplex_one ((h.1 fun _ => ⦋1⦌).2.1 (zeroIndex k))

/-- The double bar construction of a non-trivial commutative group `G` is a monoid in sets in
both of its directions, but it is not a monoid in categories in its first direction: read as
categories in the second direction, its levels are nerves of groups, in which every arrow is
invertible, and these are not complete. -/
theorem not_isIteratedMonoid_one_bar_two (G : Type u) [AddCommGroup G] [Nontrivial G] :
    ¬ IsIteratedMonoid 1 (k := 1) (bar 2 G) := fun h => by
  have hC := (h.1 fun _ => ⦋1⦌).2.2 0 (zeroIndex 1)
  have e : NUpleSimplicialSpace.slice
      ((prependIndexFunctor (fun _ : Fin 1 => ⦋1⦌) 1).op ⋙ bar 2 G) 0
        (zeroAfter 0 (zeroIndex 1)) =
      (bar 2 G).slice (Fin.natAdd 1 (0 : Fin 1))
        ((prependIndexFunctor (fun _ : Fin 1 => ⦋1⦌) 1).obj (zeroAfter 0 (zeroIndex 1))) := by
    show (sliceFunctor 0 (zeroAfter 0 (zeroIndex 1)) ⋙
      prependIndexFunctor (fun _ : Fin 1 => ⦋1⦌) 1).op ⋙ bar 2 G = _
    rw [sliceFunctor_comp_prependIndexFunctor]
    rfl
  rw [e] at hC
  refine not_isCompleteSegalSpace_bar_slice G (Fin.natAdd 1 (0 : Fin 1)) _ (fun j hj => ?_) hC
  obtain rfl : j = Fin.castAdd 1 (0 : Fin 1) := Fin.ext (by
    have h1 : (j : ℕ) ≠ 1 := fun h => hj (Fin.ext h)
    have h2 := j.2
    show (j : ℕ) = 0
    omega)
  rw [prependIndexFunctor_obj_castAdd]

/-- The diagonal of the double bar construction of the group with two elements, the simplicial
set whose `m`-simplices label the cells of a grid with `m` rows and `m` columns, has a single
vertex and discrete levels, but it is not a monoid: it has sixteen 2-simplices, too many for the
four pairs of its 1-simplices. -/
theorem not_isIteratedMonoid_diagonal_bar :
    ¬ IsIteratedMonoid 1 (k := 0) (NUpleSimplicialSpace.ofSimplicial.obj
      ((Functor.pi' fun _ : Fin 2 => 𝟭 SimplexCategory).op ⋙ bar 2 (ZMod 2))) := by
  intro h
  let D : SSet.{0} := (Functor.pi' fun _ : Fin 2 => 𝟭 SimplexCategory).op ⋙ barSet 2 (ZMod 2)
  have hS : IsSegalSpace (D ⋙ discrete) := by
    have := h.2.2 0 (zeroIndex (1 + 0))
    rwa [NUpleSimplicialSpace.ofSimplicial_slice] at this
  have hD : D.IsStrictSegal :=
    (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal D).1 hS.2
  have hinj : Function.Injective (fun x : D _⦋1 + 1⦌ =>
      (D.map (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)).op x,
        D.map (SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl).op x)) := by
    intro x x' hxx
    obtain ⟨hx1, hx2⟩ := Prod.ext_iff.1 hxx
    exact (existsUnique_glue_of_strictSegal (SSet.StrictSegal.ofIsStrictSegal D) 1 1 _ _
      (map_map_eq_of_isHomotopyPullback_comp_discrete D (hS.2 1 1) x)).unique ⟨rfl, rfl⟩
      ⟨hx1.symm, hx2.symm⟩
  have e2 : D _⦋1 + 1⦌ ≃ (GridCell (fun _ : Fin 2 => ⦋2⦌) → ZMod 2) :=
    barSet.cellsEquiv (ZMod 2) _
  have e1 : D _⦋1⦌ ≃ (GridCell (fun _ : Fin 2 => ⦋1⦌) → ZMod 2) :=
    barSet.cellsEquiv (ZMod 2) _
  have : Finite (D _⦋1⦌) := Finite.of_equiv _ e1.symm
  have hcard := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_congr e2, Nat.card_congr e1] at hcard
  simp [Nat.card_eq_fintype_card, Fintype.card_pi] at hcard

/-- The empty space is not the carrier of an `E_n`-monoidal `(∞, k)`-category for `n ≥ 1`. -/
theorem EnMonoidalCategory.carrier_ne_const_empty (C : EnMonoidalCategory.{u} (n + 1) k) :
    C.carrier ≠ NUpleSimplicialSpace.const (n + 1 + k) (discrete.obj PEmpty.{u + 1}) :=
  fun h => not_isIteratedMonoid_succ_const_empty n k (h ▸ C.isIteratedMonoid)

/-- The bar construction of a non-trivial commutative monoid, extended by a constant direction,
is not the carrier of an `E_{n+1}`-monoidal `(∞, 0)`-category: a monoid in `n` directions is
not one in a further direction for free. -/
theorem EnMonoidalCategory.carrier_ne_extension_bar (C : EnMonoidalCategory.{u} (n + 1) 0)
    (A : Type u) [AddCommMonoid A] [Nontrivial A] : C.carrier ≠ (bar n A).extension :=
  fun h => not_isIteratedMonoid_succ_extension_bar n A (h ▸ C.isIteratedMonoid)

/-- The nerve of a category with two objects is not the carrier of an `E_1`-monoidal
`(∞, 0)`-category. -/
theorem EnMonoidalCategory.carrier_ne_nerve_fin_two (C : EnMonoidalCategory.{u} 1 0) :
    C.carrier ≠
      NUpleSimplicialSpace.ofSimplicial.obj (nerve (ULift.{u} (Fin 2)) ⋙ discrete) :=
  fun h => not_isIteratedMonoid_nerve_fin_two (h ▸ C.isIteratedMonoid)

/-- The simplicial interval is not the carrier of any `E_n`-monoidal `(∞, k)`-category. -/
theorem EnMonoidalCategory.carrier_ne_const_stdSimplex (C : EnMonoidalCategory.{u} n k) :
    C.carrier ≠ NUpleSimplicialSpace.const (n + k) (Δ[1] : SSet.{u}) :=
  fun h => not_isIteratedMonoid_const_stdSimplex n k (h ▸ C.isIteratedMonoid)

/-- The double bar construction of a non-trivial commutative group is not the carrier of an
`E_1`-monoidal `(∞, 1)`-category: its categories are not complete. -/
theorem EnMonoidalCategory.carrier_ne_bar_two (C : EnMonoidalCategory.{u} 1 1) (G : Type u)
    [AddCommGroup G] [Nontrivial G] : C.carrier ≠ bar 2 G :=
  fun h => not_isIteratedMonoid_one_bar_two G (h ▸ C.isIteratedMonoid)

/-- The diagonal of the double bar construction of the group with two elements, which has a
single vertex and no product, is not the carrier of an `E_1`-monoidal `(∞, 0)`-category. -/
theorem EnMonoidalCategory.carrier_ne_diagonal_bar (C : EnMonoidalCategory.{0} 1 0) :
    C.carrier ≠ NUpleSimplicialSpace.ofSimplicial.obj
      ((Functor.pi' fun _ : Fin 2 => 𝟭 SimplexCategory).op ⋙ bar 2 (ZMod 2)) :=
  fun h => not_isIteratedMonoid_diagonal_bar (h ▸ C.isIteratedMonoid)

end HigherCat
