import Canon.BarNatan.ComplexOperation
import Canon.BarNatan.Bracket
import Canon.BarNatan.Cob3.Sanity
import Canon.BarNatan.PlanarArcDiagram.Sanity
import Canon.Lemmas.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.KhovanovFunctor
import Canon.Lemmas.BarNatan.PlanarAlgebraLaws
import Canon.Lemmas.BarNatan.PlanarOperation
import Canon.Lemmas.BarNatan.RegionExists
import Canon.Lemmas.BarNatan.RegionSubstExists
import Canon.Lemmas.BarNatan.SlotAdditive
import Canon.Lemmas.BarNatan.SlotScalar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Preadditive.SingleObj

/-!
# Tests for the operation of a planar arc diagram on formal complexes

* The sign `BarNatan.operationSign`: values for two and three slots, and its product form.
* For a functor additive in each slot, the matrices `BarNatan.operationD` compose to zero, so
  that they are the differentials of `BarNatan.operationComplex` and of
  `BarNatan.complexOperation`.
* The tensor product of two two-term complexes of free abelian groups of rank one, with all
  entries of its differential computed.
* The tensor product of three two-term complexes: the sign of the third factor counts the
  degrees of both earlier slots.
* The entries of the differential between two summands that differ in one slot, and in two.
* Morphisms, homotopies and homotopy equivalences of the factors induce such of the values.
* For the complex `BarNatan.ArcDiagram.complexOp` of a planar wiring diagram: the chain objects
  are the smoothings obtained by placing smoothings into the holes, and the differential is the
  signed sum of the diagram applied to one differential and identities; it is the prescribed
  one.
* Crossings in the holes of a planar arc diagram: the summands are the smoothings of the states,
  and the differential is the cube of saddles with its signs; the square of a diagram with two
  crossings.
* Three complexes without boundary points placed side by side by a planar arc diagram with
  three holes: the sign of the third hole counts the degrees of both earlier holes.
* The radial diagram acts as the identity, and the operation of a diagram with diagrams placed
  into its holes is the composite of the operations, up to isomorphism of formal complexes.
* For planar arc diagrams up to planar isotopy, `BarNatan.PlanarArcDiagram.complexOp`: the
  complex is that of the wiring diagram of any record of the diagram, and every complex of a
  planar wiring diagram arises in this way; its chain objects and its differential, with the
  signs; crossings in the holes of a diagram; the unit law for the radial diagram, the
  composition law for diagrams placed into the holes of a diagram, and the transfer of homotopy
  equivalences.
-/

namespace BarNatan

namespace ComplexOperationSanity

open CategoryTheory

/-! ### The sign -/

section Sign

/-- In the first slot the sign is `+1`, whatever the degrees. -/
theorem operationSign_pair_first : operationSign (![1, 1] : Fin 2 → ℤ) 0 = 1 := by
  decide

/-- In the second of two slots the sign is `-1` when the first degree is odd. -/
theorem operationSign_pair_second_odd : operationSign (![1, 0] : Fin 2 → ℤ) 1 = -1 := by
  decide

/-- In the second of two slots the sign is `+1` when the first degree is even; the degree of the
second slot itself plays no role. -/
theorem operationSign_pair_second_even : operationSign (![2, 5] : Fin 2 → ℤ) 1 = 1 := by
  decide

/-- A negative odd degree counts like a positive one. -/
theorem operationSign_pair_second_neg : operationSign (![-3, 0] : Fin 2 → ℤ) 1 = -1 := by
  decide

/-- With three slots, the sign of the last slot is given by the sum of the first two degrees,
and the sign of the middle slot by the first degree. -/
theorem operationSign_triple :
    operationSign (![1, 1, 0] : Fin 3 → ℤ) 2 = 1 ∧ operationSign (![1, 0, 1] : Fin 3 → ℤ) 2 = -1 ∧
      operationSign (![0, 1, 1] : Fin 3 → ℤ) 1 = 1 ∧
      operationSign (![1, 0, 0] : Fin 3 → ℤ) 1 = -1 := by
  decide

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- The sign is the product of the signs `(-1)^(r l)` of the slots before `i`. -/
theorem operationSign_eq_prod (r : ι → ℤ) (i : ι) :
    operationSign r i = ∏ l ∈ Finset.univ.filter (· < i), (-1 : ℤ) ^ (r l).natAbs := by
  have hv : ∀ n : ℤ, (-1 : ℤ) ^ n.natAbs = (n.negOnePow : ℤ) := fun n => by
    have h := Int.coe_negOnePow ℤ n
    rw [Int.cast_id] at h
    exact h.symm
  unfold operationSign
  have h : ∀ J : Finset ι, (-1 : ℤ) ^ (∑ l ∈ J, r l).natAbs = ∏ l ∈ J, (-1 : ℤ) ^ (r l).natAbs := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert a J ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, hv, Int.negOnePow_add, Units.val_mul,
        ← hv, ← hv, ih]
  exact h _

/-- The signs of two slots, taken on a multidegree and on the multidegree after a step in the
other slot, differ by `-1`: this is what makes the differential square to zero. -/
theorem operationSign_anticomm (r : ι → ℤ) (i j : ι) (hij : i < j) :
    operationSign r i * operationSign (Function.update r i (r i + 1)) j =
      -(operationSign r j * operationSign (Function.update r j (r j + 1)) i) := by
  have hv : ∀ n : ℤ, (-1 : ℤ) ^ n.natAbs = (n.negOnePow : ℤ) := fun n => by
    have h := Int.coe_negOnePow ℤ n
    rw [Int.cast_id] at h
    exact h.symm
  have h1 : operationSign (Function.update r j (r j + 1)) i = operationSign r i := by
    unfold operationSign
    congr 2
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_filter] at hl
    rw [Function.update_of_ne (ne_of_lt (hl.2.trans hij))]
  have h2 : operationSign (Function.update r i (r i + 1)) j = -operationSign r j := by
    rw [operationSign_eq_prod, operationSign_eq_prod]
    have hi : i ∈ Finset.univ.filter (· < j) := by simp [hij]
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi, Function.update_self,
      hv (r i + 1), Int.negOnePow_succ, Units.val_neg, ← hv, neg_mul]
    congr 2
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [h1, h2]
  ring

end Sign

/-! ### The differential squares to zero -/

section SquareZero

universe v v' u u'

/-- The matrix of all differentials of a complex of formal direct sums has square zero. -/
theorem flatD_comp_flatD {A : Type u} [Category.{v} A] [Preadditive A]
    (K : CochainComplex (Mat_ A) ℤ) (S : Finset ℤ) : flatD K S ≫ flatD K S = 0 := by
  ext x z
  change ∑ y : (Σ p : S, (K.X p).ι), K.d x.1 y.1 x.2 y.2 ≫ K.d y.1 z.1 y.2 z.2 = 0
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h := congrFun (congrFun (K.d_comp_d x.1 p z.1) x.2) z.2
  exact h

/-- A nonzero entry of the matrix of all differentials raises the degree by one. -/
theorem flatD_ne_zero {A : Type u} [Category.{v} A] [Preadditive A]
    (K : CochainComplex (Mat_ A) ℤ) (S : Finset ℤ) (x y : (flatObj K S).ι)
    (h : flatD K S x y ≠ 0) : (y.1 : ℤ) = x.1 + 1 := by
  by_contra hne
  apply h
  change K.d x.1 y.1 x.2 y.2 = 0
  rw [K.shape _ _ (fun h' => hne h'.symm)]
  rfl

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']

/-- For a functor additive in each slot, a nonzero entry of the induced differential raises the
total degree by one. -/
theorem operationEntry_ne_zero {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F)
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ)
    (x y : ∀ i, (flatObj (Ω i) (S i)).ι) (h : operationEntry F Ω S x y ≠ 0) :
    ∑ i, ((y i).1 : ℤ) = ∑ i, ((x i).1 : ℤ) + 1 := by
  classical
  by_contra hne
  apply h
  unfold operationEntry
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : F.map ((fun l => if l = i then flatD (Ω l) (S l) (x l) (y l)
      else (𝟙 (flatObj (Ω l) (S l)) : Mat_.Hom _ _) (x l) (y l) :
      ∀ l, (flatObj (Ω l) (S l)).X (x l) ⟶ (flatObj (Ω l) (S l)).X (y l)) :
      (fun l => (flatObj (Ω l) (S l)).X (x l)) ⟶ (fun l => (flatObj (Ω l) (S l)).X (y l))) =
      0 := by
    by_contra hmap
    apply hne
    have hi : ((y i).1 : ℤ) = (x i).1 + 1 := by
      refine flatD_ne_zero (Ω i) (S i) (x i) (y i) fun h0 => hmap (hF.map_eq_zero _ i ?_)
      rw [if_pos rfl]
      exact h0
    have hl : ∀ l, l ≠ i → x l = y l := by
      intro l hli
      by_contra hxy
      refine hmap (hF.map_eq_zero _ l ?_)
      rw [if_neg hli]
      exact Mat_.id_apply_of_ne _ _ _ hxy
    have hsum : ∑ l, (((y l).1 : ℤ) - (x l).1) = 1 := by
      rw [Finset.sum_eq_single i]
      · rw [hi]; ring
      · intro l _ hli
        rw [hl l hli, sub_self]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add'] at hsum
    exact hsum
  rw [hz, smul_zero]

/-- **The prescribed differential squares to zero.**  For a functor additive in each slot, two
consecutive matrices `operationD` compose to zero. -/
theorem operationD_comp_operationD {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F)
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ) (r : ℤ) :
    operationD F Ω S r ≫ operationD F Ω S (r + 1) = 0 := by
  classical
  ext x z
  change ∑ y : (operationObj F Ω S (r + 1)).ι,
    operationEntry F Ω S x.1 y.1 ≫ operationEntry F Ω S y.1 z.1 = 0
  have hv : ∀ n : ℤ, (-1 : ℤ) ^ n.natAbs = (n.negOnePow : ℤ) := fun n => by
    have h := Int.coe_negOnePow ℤ n
    rw [Int.cast_id] at h
    exact h.symm
  have key := entry_koszul_comp hF (fun i => flatObj (Ω i) (S i))
    (fun i a => (-1 : ℤ) ^ ((a.1 : ℤ)).natAbs) (fun i => flatD (Ω i) (S i))
    (fun i => flatD_comp_flatD _ _)
    (fun i a b hab => by
      rw [flatD_ne_zero _ _ a b hab, hv, hv, Int.negOnePow_succ, Units.val_neg])
    x.1 z.1
  have e : ∀ x y : ∀ i, (flatObj (Ω i) (S i)).ι, operationEntry F Ω S x y =
      ∑ i, (∏ l ∈ Finset.univ.filter (· < i), (-1 : ℤ) ^ (((x l).1 : ℤ)).natAbs) •
        F.map ((fun l => if l = i then flatD (Ω l) (S l) (x l) (y l)
          else (𝟙 (flatObj (Ω l) (S l)) : Mat_.Hom _ _) (x l) (y l) :
          ∀ l, (flatObj (Ω l) (S l)).X (x l) ⟶ (flatObj (Ω l) (S l)).X (y l)) :
          (fun l => (flatObj (Ω l) (S l)).X (x l)) ⟶
            (fun l => (flatObj (Ω l) (S l)).X (y l))) := by
    intro x y
    unfold operationEntry
    exact Finset.sum_congr rfl fun i _ => by rw [operationSign_eq_prod]
  rw [← key]
  rw [← Finset.sum_subtype (Finset.univ.filter fun y : ∀ i, (flatObj (Ω i) (S i)).ι =>
    ∑ i, ((y i).1 : ℤ) = r + 1) (fun y => by simp)
    (fun y => operationEntry F Ω S x.1 y ≫ operationEntry F Ω S y z.1)]
  rw [Finset.sum_filter_of_ne]
  · exact Finset.sum_congr rfl fun y _ => by rw [e, e]
  · intro y _ hy
    have h1 : operationEntry F Ω S x.1 y ≠ 0 := fun h0 => hy (by rw [h0, Limits.zero_comp])
    rw [operationEntry_ne_zero hF Ω S x.1 y h1, x.2]

/-- For a functor additive in each slot, the differentials of the tensor-type complex are the
prescribed matrices. -/
theorem operationComplex_d {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F)
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ) (r : ℤ) :
    (operationComplex F Ω S).d r (r + 1) = operationD F Ω S r := by
  have key : ∀ (d : ∀ n, operationObj F Ω S n ⟶ operationObj F Ω S (n + 1))
      (sq : ∀ n, d n ≫ d (n + 1) = 0),
      (CochainComplex.of (operationObj F Ω S) d sq).d r (r + 1) = d r :=
    fun d _ => CochainComplex.of_d (operationObj F Ω S) d r
  unfold operationComplex
  rw [key]
  exact if_pos fun n => operationD_comp_operationD hF Ω S n

/-- For a functor additive in each slot, the differential of the complex that the operation
assigns to a family of formal complexes has the prescribed entries: signed sums, over the slots,
of the functor applied to one differential and identities. -/
theorem complexOperation_d_apply {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F)
    (Ω : ∀ i, Kom (Mat_ (C i))) (r : ℤ)
    (x : (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) (r + 1)).ι) :
    ((complexOperation F Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) (r + 1))) x y =
      operationEntry F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) x.1 y.1 := by
  have h := operationComplex_d hF (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r
  exact congrFun (congrFun h x) y

end SquareZero

/-! ### A tensor product of two two-term complexes -/

section Example

/-- The functor of two slots on the one-object category of the integers that multiplies the two
components of a morphism: the matrix form of the tensor product of free abelian groups. -/
def mulFunctor : (∀ _ : Fin 2, SingleObj ℤ) ⥤ SingleObj ℤ where
  obj _ := SingleObj.star ℤ
  map f := @HMul.hMul ℤ ℤ ℤ _ (f 0) (f 1)
  map_id _ := mul_one (1 : ℤ)
  map_comp f g := mul_mul_mul_comm (G := ℤ) (g 0) (f 0) (g 1) (f 1)

theorem mulFunctor_map {X Y : ∀ _ : Fin 2, SingleObj ℤ} (f : ∀ i, X i ⟶ Y i) :
    mulFunctor.map (f : X ⟶ Y) = @HMul.hMul ℤ ℤ ℤ _ (f 0) (f 1) :=
  rfl

/-- Multiplication is additive in each of the two slots. -/
theorem isSlotAdditive_mulFunctor : IsSlotAdditive mulFunctor := by
  intro X Y f i g h
  rw [mulFunctor_map, mulFunctor_map, mulFunctor_map]
  fin_cases i
  · exact add_mul (R := ℤ) g h (f 1)
  · exact mul_add (R := ℤ) (f 0) g h

/-- The complex of formal direct sums over the integers with one summand in each of the degrees
`0` and `1`, no summand elsewhere, and the differential `m` from degree `0` to degree `1`. -/
def twoTermComplex (m : ℤ) : CochainComplex (Mat_ (SingleObj ℤ)) ℤ where
  X n := ⟨{_u : Unit // n = 0 ∨ n = 1}, fun _ => SingleObj.star ℤ⟩
  d i j := fun _ _ => (if i + 1 = j then m else 0 : ℤ)
  shape i j h := by
    ext a b
    exact if_neg h
  d_comp_d' i j k hij hjk := by
    ext a c
    have ha := a.2
    have hc := c.2
    simp only [ComplexShape.up_Rel] at hij hjk
    omega

theorem isZero_twoTermComplex_X_iff (m n : ℤ) :
    Limits.IsZero ((twoTermComplex m).X n) ↔ ¬ (n = 0 ∨ n = 1) := by
  constructor
  · intro hz hn
    have h := (Limits.IsZero.iff_id_eq_zero _).1 hz
    have h1 := congrFun (congrFun h ⟨(), hn⟩) ⟨(), hn⟩
    have h2 := Mat_.id_apply_self ((twoTermComplex m).X n) ⟨(), hn⟩
    exact one_ne_zero (α := ℤ) (h2.symm.trans h1)
  · intro hn
    have hempty : IsEmpty ((twoTermComplex m).X n).ι := ⟨fun x => hn x.2⟩
    rw [Limits.IsZero.iff_id_eq_zero]
    ext i
    exact isEmptyElim i

/-- The two-term complex as a formal complex. -/
def twoTerm (m : ℤ) : Kom (Mat_ (SingleObj ℤ)) :=
  ⟨twoTermComplex m, 0, 1, fun n hn => (isZero_twoTermComplex_X_iff m n).2 (by omega)⟩

/-- The degrees in which a two-term complex is nonzero are `0` and `1`. -/
theorem mem_nonzeroDegrees_twoTerm (m n : ℤ) :
    n ∈ nonzeroDegrees (twoTerm m) ↔ n = 0 ∨ n = 1 := by
  unfold nonzeroDegrees
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  change ¬ Limits.IsZero ((twoTermComplex m).X n) ↔ _
  rw [isZero_twoTermComplex_X_iff, not_not]

theorem operationSign_fin_two_zero (r : Fin 2 → ℤ) : operationSign r 0 = 1 := by
  unfold operationSign
  have h : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by decide
  rw [h, Finset.sum_empty]
  rfl

theorem operationSign_fin_two_one (r : Fin 2 → ℤ) :
    operationSign r 1 = (-1) ^ (r 0).natAbs := by
  unfold operationSign
  have h : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
  rw [h, Finset.sum_singleton]

/-- The entries of the identity matrix of the summands of a two-term complex in the degrees of a
finite set: `1` between a summand and itself, and `0` between the summands of two degrees. -/
theorem id_flatObj_twoTermComplex (m : ℤ) (S : Finset ℤ) (x y : (flatObj (twoTermComplex m) S).ι) :
    (𝟙 (flatObj (twoTermComplex m) S) : Mat_.Hom _ _) x y =
      (if (x.1 : ℤ) = y.1 then 1 else 0 : ℤ) := by
  have hxy : x = y ↔ (x.1 : ℤ) = y.1 := by
    constructor
    · rintro rfl
      rfl
    · intro h
      obtain ⟨⟨p, hp⟩, ⟨⟨⟩, hx⟩⟩ := x
      obtain ⟨⟨q, hq⟩, ⟨⟨⟩, hy⟩⟩ := y
      obtain rfl : p = q := h
      rfl
  by_cases h : x = y
  · subst h
    rw [if_pos rfl]
    exact Mat_.id_apply_self _ x
  · rw [if_neg fun h' => h (hxy.2 h')]
    exact Mat_.id_apply_of_ne _ x y h

/-- All entries of the prescribed differential for the multiplication functor and two two-term
complexes, whatever the degree sets: the differential of the first factor times the identity
entry of the second, plus `(-1)` to the first degree times the identity entry of the first
factor times the differential of the second. -/
theorem operationEntry_mulFunctor (w : Fin 2 → ℤ) (S : Fin 2 → Finset ℤ)
    (x y : ∀ i, (flatObj (twoTermComplex (w i)) (S i)).ι) :
    operationEntry mulFunctor (fun i => twoTermComplex (w i)) S x y =
      (if ((x 0).1 : ℤ) + 1 = (y 0).1 then w 0 else 0) *
          (if ((x 1).1 : ℤ) = (y 1).1 then 1 else 0) +
        (-1) ^ ((x 0).1 : ℤ).natAbs * ((if ((x 0).1 : ℤ) = (y 0).1 then 1 else 0) *
          (if ((x 1).1 : ℤ) + 1 = (y 1).1 then w 1 else 0)) := by
  unfold operationEntry
  rw [Fin.sum_univ_two, mulFunctor_map, mulFunctor_map, operationSign_fin_two_zero,
    operationSign_fin_two_one, one_smul]
  rw [if_pos rfl, if_pos rfl, if_neg (by decide : ¬ (1 : Fin 2) = 0),
    if_neg (by decide : ¬ (0 : Fin 2) = 1)]
  have e0 := id_flatObj_twoTermComplex (w 0) (S 0) (x 0) (y 0)
  have e1 := id_flatObj_twoTermComplex (w 1) (S 1) (x 1) (y 1)
  refine congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl e1) ?_
  exact congrArg₂ (· • ·) rfl (congrArg₂ (· * ·) e0 rfl)

/-- The summand of degree `p` of a two-term complex, among the summands in the degrees `0`
and `1`. -/
def twoTermSummand (m p : ℤ) (hp : p = 0 ∨ p = 1) : (flatObj (twoTermComplex m) {0, 1}).ι :=
  ⟨⟨p, by
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact hp⟩, ⟨(), hp⟩⟩

/-- With the degree sets `{0, 1}` given explicitly: the entry of the prescribed differential from
bidegree `(0, 0)` to bidegree `(1, 0)` is the differential of the first factor, and the entry
from bidegree `(1, 0)` to bidegree `(1, 1)` is minus the differential of the second factor. -/
theorem operationEntry_twoTerm (w : Fin 2 → ℤ) :
    operationEntry mulFunctor (fun i => twoTermComplex (w i)) (fun _ => {0, 1})
        (fun i => twoTermSummand (w i) 0 (.inl rfl))
        (fun i => twoTermSummand (w i) (if i = 0 then 1 else 0) (by split_ifs <;> simp)) = w 0 ∧
      operationEntry mulFunctor (fun i => twoTermComplex (w i)) (fun _ => {0, 1})
        (fun i => twoTermSummand (w i) (if i = 0 then 1 else 0) (by split_ifs <;> simp))
        (fun i => twoTermSummand (w i) 1 (.inr rfl)) = -w 1 := by
  rw [operationEntry_mulFunctor, operationEntry_mulFunctor]
  simp [twoTermSummand]

/-- The summand of bidegree `(a, b)` of the tensor product of two two-term complexes, for `a`
and `b` in `{0, 1}`, as a summand of the complex that the operation of the multiplication functor
assigns to them. -/
noncomputable def summand (w : Fin 2 → ℤ) (a b r : ℤ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hr : a + b = r) :
    (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
      (fun i => nonzeroDegrees (twoTerm (w i))) r).ι :=
  ⟨fun i => ⟨⟨![a, b] i, (mem_nonzeroDegrees_twoTerm _ _).2 (by fin_cases i <;> assumption)⟩,
    ⟨(), by fin_cases i <;> assumption⟩⟩, by
    rw [Fin.sum_univ_two]
    exact hr⟩

/-- The tensor product has exactly one summand in every bidegree `(a, b)` with `a` and `b` in
`{0, 1}`, and no other summand. -/
theorem summand_surjective (w : Fin 2 → ℤ) (r : ℤ)
    (x : (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
      (fun i => nonzeroDegrees (twoTerm (w i))) r).ι) :
    ∃ a b ha hb hr, x = summand w a b r ha hb hr := by
  have h0 := (mem_nonzeroDegrees_twoTerm _ _).1 (x.1 0).1.2
  have h1 := (mem_nonzeroDegrees_twoTerm _ _).1 (x.1 1).1.2
  have hr := x.2
  rw [Fin.sum_univ_two] at hr
  refine ⟨_, _, h0, h1, hr, ?_⟩
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

/-- The tensor product of two two-term complexes is zero in degree `3`. -/
theorem isZero_complexOperation_three (w : Fin 2 → ℤ) :
    Limits.IsZero ((complexOperation mulFunctor fun i => twoTerm (w i)).obj.X 3) := by
  have hempty : IsEmpty (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
      (fun i => nonzeroDegrees (twoTerm (w i))) 3).ι := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, b, ha, hb, hr, -⟩ := summand_surjective w 3 x
    omega
  change Limits.IsZero (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
    (fun i => nonzeroDegrees (twoTerm (w i))) 3)
  rw [Limits.IsZero.iff_id_eq_zero]
  ext i
  exact isEmptyElim i

/-- The tensor product of two two-term complexes is not zero in degree `2`, the total degree of
the summand of bidegree `(1, 1)`. -/
theorem not_isZero_complexOperation_two (w : Fin 2 → ℤ) :
    ¬ Limits.IsZero ((complexOperation mulFunctor fun i => twoTerm (w i)).obj.X 2) := by
  intro hz
  have h := (Limits.IsZero.iff_id_eq_zero _).1 hz
  have h1 := congrFun (congrFun h (summand w 1 1 2 (.inr rfl) (.inr rfl) rfl))
    (summand w 1 1 2 (.inr rfl) (.inr rfl) rfl)
  have h2 := Mat_.id_apply_self (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
    (fun i => nonzeroDegrees (twoTerm (w i))) 2) (summand w 1 1 2 (.inr rfl) (.inr rfl) rfl)
  exact one_ne_zero (α := ℤ) (h2.symm.trans h1)

/-- All entries of the differential of the tensor product: from the summand of bidegree `(a, b)`
to the summand of bidegree `(a', b')`, the differential of the first factor if `a' = a + 1` and
`b' = b`, plus `(-1)^a` times the differential of the second factor if `a' = a` and
`b' = b + 1`. -/
theorem complexOperation_d_summand (w : Fin 2 → ℤ) (a b a' b' r : ℤ) (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hr : a + b = r) (ha' : a' = 0 ∨ a' = 1) (hb' : b' = 0 ∨ b' = 1)
    (hr' : a' + b' = r + 1) :
    ((complexOperation mulFunctor fun i => twoTerm (w i)).obj.d r (r + 1) :
      Mat_.Hom (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
        (fun i => nonzeroDegrees (twoTerm (w i))) r)
        (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
          (fun i => nonzeroDegrees (twoTerm (w i))) (r + 1)))
      (summand w a b r ha hb hr) (summand w a' b' (r + 1) ha' hb' hr') =
      (if a + 1 = a' then w 0 else 0) * (if b = b' then 1 else 0) +
        (-1) ^ a.natAbs * ((if a = a' then 1 else 0) * (if b + 1 = b' then w 1 else 0)) := by
  refine (complexOperation_d_apply isSlotAdditive_mulFunctor (fun i => twoTerm (w i)) r _ _).trans
    ?_
  exact operationEntry_mulFunctor w _ _ _

/-- From bidegree `(0, 0)` to bidegree `(1, 0)`: the differential of the first factor. -/
theorem complexOperation_d_first (w : Fin 2 → ℤ) :
    ((complexOperation mulFunctor fun i => twoTerm (w i)).obj.d 0 (0 + 1) :
      Mat_.Hom (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
        (fun i => nonzeroDegrees (twoTerm (w i))) 0)
        (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
          (fun i => nonzeroDegrees (twoTerm (w i))) (0 + 1)))
      (summand w 0 0 0 (.inl rfl) (.inl rfl) rfl)
      (summand w 1 0 (0 + 1) (.inr rfl) (.inl rfl) rfl) = w 0 := by
  rw [complexOperation_d_summand]
  simp

/-- From bidegree `(0, 0)` to bidegree `(0, 1)`: the differential of the second factor. -/
theorem complexOperation_d_second (w : Fin 2 → ℤ) :
    ((complexOperation mulFunctor fun i => twoTerm (w i)).obj.d 0 (0 + 1) :
      Mat_.Hom (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
        (fun i => nonzeroDegrees (twoTerm (w i))) 0)
        (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
          (fun i => nonzeroDegrees (twoTerm (w i))) (0 + 1)))
      (summand w 0 0 0 (.inl rfl) (.inl rfl) rfl)
      (summand w 0 1 (0 + 1) (.inl rfl) (.inr rfl) rfl) = w 1 := by
  rw [complexOperation_d_summand]
  simp

/-- From bidegree `(0, 1)` to bidegree `(1, 1)`: the differential of the first factor. -/
theorem complexOperation_d_first_top (w : Fin 2 → ℤ) :
    ((complexOperation mulFunctor fun i => twoTerm (w i)).obj.d 1 (1 + 1) :
      Mat_.Hom (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
        (fun i => nonzeroDegrees (twoTerm (w i))) 1)
        (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
          (fun i => nonzeroDegrees (twoTerm (w i))) (1 + 1)))
      (summand w 0 1 1 (.inl rfl) (.inr rfl) rfl)
      (summand w 1 1 (1 + 1) (.inr rfl) (.inr rfl) rfl) = w 0 := by
  rw [complexOperation_d_summand]
  simp

/-- From bidegree `(1, 0)` to bidegree `(1, 1)`: minus the differential of the second factor,
as the first degree is odd. -/
theorem complexOperation_d_second_top (w : Fin 2 → ℤ) :
    ((complexOperation mulFunctor fun i => twoTerm (w i)).obj.d 1 (1 + 1) :
      Mat_.Hom (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
        (fun i => nonzeroDegrees (twoTerm (w i))) 1)
        (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
          (fun i => nonzeroDegrees (twoTerm (w i))) (1 + 1)))
      (summand w 1 0 1 (.inr rfl) (.inl rfl) rfl)
      (summand w 1 1 (1 + 1) (.inr rfl) (.inr rfl) rfl) = -w 1 := by
  rw [complexOperation_d_summand]
  simp

end Example

/-! ### Three slots -/

section ThreeSlots

/-- The functor of three slots on the one-object category of the integers that multiplies the
three components of a morphism. -/
def mulFunctor₃ : (∀ _ : Fin 3, SingleObj ℤ) ⥤ SingleObj ℤ where
  obj _ := SingleObj.star ℤ
  map f := @HMul.hMul ℤ ℤ ℤ _ (@HMul.hMul ℤ ℤ ℤ _ (f 0) (f 1)) (f 2)
  map_id _ := (mul_one ((1 : ℤ) * 1)).trans (mul_one 1)
  map_comp f g := (by intros; ring : ∀ a b c a' b' c' : ℤ,
    a * a' * (b * b') * (c * c') = a * b * c * (a' * b' * c')) (g 0) (g 1) (g 2) (f 0) (f 1) (f 2)

theorem mulFunctor₃_map {X Y : ∀ _ : Fin 3, SingleObj ℤ} (f : ∀ i, X i ⟶ Y i) :
    mulFunctor₃.map (f : X ⟶ Y) = @HMul.hMul ℤ ℤ ℤ _ (@HMul.hMul ℤ ℤ ℤ _ (f 0) (f 1)) (f 2) :=
  rfl

/-- Multiplication is additive in each of the three slots. -/
theorem isSlotAdditive_mulFunctor₃ : IsSlotAdditive mulFunctor₃ := by
  intro X Y f i g h
  rw [mulFunctor₃_map, mulFunctor₃_map, mulFunctor₃_map]
  fin_cases i
  · exact (by intros; ring : ∀ a b c d : ℤ, (a + b) * c * d = a * c * d + b * c * d)
      g h (f 1) (f 2)
  · exact (by intros; ring : ∀ a b c d : ℤ, c * (a + b) * d = c * a * d + c * b * d)
      g h (f 0) (f 2)
  · exact (by intros; ring : ∀ a b c d : ℤ, c * d * (a + b) = c * d * a + c * d * b)
      g h (f 0) (f 1)

/-- All entries of the prescribed differential for the multiplication functor of three slots and
three two-term complexes: the differential of one factor times the identity entries of the other
two, with the sign `+` for the first factor, `(-1)` to the first degree for the second factor and
`(-1)` to the sum of the first two degrees for the third factor. -/
theorem operationEntry_mulFunctor₃ (w : Fin 3 → ℤ) (S : Fin 3 → Finset ℤ)
    (x y : ∀ i, (flatObj (twoTermComplex (w i)) (S i)).ι) :
    operationEntry mulFunctor₃ (fun i => twoTermComplex (w i)) S x y =
      (if ((x 0).1 : ℤ) + 1 = (y 0).1 then w 0 else 0) *
          (if ((x 1).1 : ℤ) = (y 1).1 then 1 else 0) * (if ((x 2).1 : ℤ) = (y 2).1 then 1 else 0) +
        (-1) ^ ((x 0).1 : ℤ).natAbs * ((if ((x 0).1 : ℤ) = (y 0).1 then 1 else 0) *
          (if ((x 1).1 : ℤ) + 1 = (y 1).1 then w 1 else 0) *
          (if ((x 2).1 : ℤ) = (y 2).1 then 1 else 0)) +
        (-1) ^ (((x 0).1 : ℤ) + (x 1).1).natAbs * ((if ((x 0).1 : ℤ) = (y 0).1 then 1 else 0) *
          (if ((x 1).1 : ℤ) = (y 1).1 then 1 else 0) *
          (if ((x 2).1 : ℤ) + 1 = (y 2).1 then w 2 else 0)) := by
  have s0 : ∀ r : Fin 3 → ℤ, operationSign r 0 = 1 := fun r => by
    unfold operationSign
    rw [show Finset.univ.filter (· < (0 : Fin 3)) = ∅ from by decide, Finset.sum_empty]
    rfl
  have s1 : ∀ r : Fin 3 → ℤ, operationSign r 1 = (-1) ^ (r 0).natAbs := fun r => by
    unfold operationSign
    rw [show Finset.univ.filter (· < (1 : Fin 3)) = {0} from by decide, Finset.sum_singleton]
  have s2 : ∀ r : Fin 3 → ℤ, operationSign r 2 = (-1) ^ (r 0 + r 1).natAbs := fun r => by
    unfold operationSign
    rw [show Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} from by decide,
      Finset.sum_pair (by decide)]
  unfold operationEntry
  rw [Fin.sum_univ_three, mulFunctor₃_map, mulFunctor₃_map, mulFunctor₃_map, s0, s1, s2, one_smul]
  simp only [if_pos, if_neg (by decide : ¬ (1 : Fin 3) = 0), if_neg (by decide : ¬ (2 : Fin 3) = 0),
    if_neg (by decide : ¬ (0 : Fin 3) = 1), if_neg (by decide : ¬ (2 : Fin 3) = 1),
    if_neg (by decide : ¬ (0 : Fin 3) = 2), if_neg (by decide : ¬ (1 : Fin 3) = 2)]
  have e0 := id_flatObj_twoTermComplex (w 0) (S 0) (x 0) (y 0)
  have e1 := id_flatObj_twoTermComplex (w 1) (S 1) (x 1) (y 1)
  have e2 := id_flatObj_twoTermComplex (w 2) (S 2) (x 2) (y 2)
  refine congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl e1) e2) ?_) ?_
  · exact congrArg₂ (· • ·) rfl (congrArg₂ (· * ·) (congrArg₂ (· * ·) e0 rfl) e2)
  · exact congrArg₂ (· • ·) rfl (congrArg₂ (· * ·) (congrArg₂ (· * ·) e0 e1) rfl)

/-- The summand of tridegree `a` of the tensor product of three two-term complexes, for `a` with
values in `{0, 1}`, as a summand of the complex that the operation of the multiplication functor
of three slots assigns to them. -/
noncomputable def summand₃ (w a : Fin 3 → ℤ) (r : ℤ) (ha : ∀ i, a i = 0 ∨ a i = 1)
    (hr : ∑ i, a i = r) :
    (operationObj mulFunctor₃ (fun i => (twoTerm (w i)).obj)
      (fun i => nonzeroDegrees (twoTerm (w i))) r).ι :=
  ⟨fun i => ⟨⟨a i, (mem_nonzeroDegrees_twoTerm _ _).2 (ha i)⟩, ⟨(), ha i⟩⟩, hr⟩

/-- **Three slots: the sign counts all earlier slots.**  In the tensor product of three two-term
complexes the differential of the third factor enters with `(-1)` to the sum of the first two
degrees: from tridegree `(1, 0, 0)` to `(1, 0, 1)` the entry of the differential is minus the
differential of the third factor, although the slot just before the third has degree `0`, and
from tridegree `(1, 1, 0)` to `(1, 1, 1)` it is plus the differential of the third factor,
although the slot just before the third has degree `1`. -/
theorem complexOperation_d_third (w : Fin 3 → ℤ) :
    ((complexOperation mulFunctor₃ fun i => twoTerm (w i)).obj.d 1 (1 + 1) :
      Mat_.Hom (operationObj mulFunctor₃ (fun i => (twoTerm (w i)).obj)
        (fun i => nonzeroDegrees (twoTerm (w i))) 1)
        (operationObj mulFunctor₃ (fun i => (twoTerm (w i)).obj)
          (fun i => nonzeroDegrees (twoTerm (w i))) (1 + 1)))
      (summand₃ w ![1, 0, 0] 1 (by decide) (by decide))
      (summand₃ w ![1, 0, 1] (1 + 1) (by decide) (by decide)) = -w 2 ∧
    ((complexOperation mulFunctor₃ fun i => twoTerm (w i)).obj.d 2 (2 + 1) :
      Mat_.Hom (operationObj mulFunctor₃ (fun i => (twoTerm (w i)).obj)
        (fun i => nonzeroDegrees (twoTerm (w i))) 2)
        (operationObj mulFunctor₃ (fun i => (twoTerm (w i)).obj)
          (fun i => nonzeroDegrees (twoTerm (w i))) (2 + 1)))
      (summand₃ w ![1, 1, 0] 2 (by decide) (by decide))
      (summand₃ w ![1, 1, 1] (2 + 1) (by decide) (by decide)) = w 2 := by
  constructor
  · refine (complexOperation_d_apply isSlotAdditive_mulFunctor₃ (fun i => twoTerm (w i)) 1
      _ _).trans ((operationEntry_mulFunctor₃ w _ _ _).trans ?_)
    simp [summand₃]
  · refine (complexOperation_d_apply isSlotAdditive_mulFunctor₃ (fun i => twoTerm (w i)) 2
      _ _).trans ((operationEntry_mulFunctor₃ w _ _ _).trans ?_)
    simp [summand₃]

end ThreeSlots

/-! ### One slot at a time -/

section Slots

universe v v' u u'

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']

/-- The entry of the identity matrix of a formal direct sum between two equal summands is the
identification of the two summands. -/
theorem id_apply_of_eq {A : Type u} [Category.{v} A] [Preadditive A] (M : Mat_ A) {a b : M.ι}
    (h : a = b) : (𝟙 M : Mat_.Hom M M) a b = eqToHom (by rw [h]) := by
  subst h
  exact Mat_.id_apply_self M a

/-- **One slot moves.**  For a functor additive in each slot, take two summands that choose the
same summand of `Ω l` in every slot `l` other than `i`.  The entry of the differential between
them is `(-1)` to the sum of the degrees chosen before `i`, times the functor applied to the
entry of the differential of `Ω i` in the slot `i` and to identities in the other slots. -/
theorem complexOperation_d_apply_of_eq {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F)
    (Ω : ∀ i, Kom (Mat_ (C i))) (r : ℤ)
    (x : (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) (r + 1)).ι)
    (i : ι) (h : ∀ l, l ≠ i → x.1 l = y.1 l) :
    ((complexOperation F Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) (r + 1))) x y =
      (-1 : ℤ) ^ (∑ l ∈ Finset.univ.filter (· < i), ((x.1 l).1 : ℤ)).natAbs •
        F.map ((fun l => if hl : l = i
          then (Ω l).obj.d (x.1 l).1 (y.1 l).1 (x.1 l).2 (y.1 l).2
          else eqToHom (by rw [h l hl]) :
          ∀ l, (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l) ⟶
            (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l)) :
          (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l)) ⟶
            (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l))) := by
  classical
  rw [complexOperation_d_apply hF]
  unfold operationEntry
  rw [Finset.sum_eq_single i]
  · congr 2
    funext l
    by_cases hl : l = i
    · rw [if_pos hl, dif_pos hl]
      rfl
    · rw [if_neg hl, dif_neg hl]
      exact id_apply_of_eq _ (h l hl)
  · intro j _ hji
    rw [hF.map_eq_zero _ j, smul_zero]
    rw [if_pos rfl]
    change (Ω j).obj.d (x.1 j).1 (y.1 j).1 (x.1 j).2 (y.1 j).2 = 0
    rw [← h j hji, (Ω j).obj.shape _ _ (by simp)]
    rfl
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Two slots move.**  For a functor additive in each slot, the entry of the differential
between two summands that choose different summands in two slots is zero. -/
theorem complexOperation_d_apply_eq_zero {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F)
    (Ω : ∀ i, Kom (Mat_ (C i))) (r : ℤ)
    (x : (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) (r + 1)).ι)
    (i j : ι) (hij : i ≠ j) (hi : x.1 i ≠ y.1 i) (hj : x.1 j ≠ y.1 j) :
    ((complexOperation F Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) (r + 1))) x y =
      0 := by
  classical
  rw [complexOperation_d_apply hF]
  unfold operationEntry
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : i = l
  · rw [hF.map_eq_zero _ j ?_, smul_zero]
    · rfl
    · rw [if_neg (fun h' : j = l => hij (hl.trans h'.symm))]
      exact Mat_.id_apply_of_ne _ _ _ hj
  · rw [hF.map_eq_zero _ i ?_, smul_zero]
    · rfl
    · rw [if_neg hl]
      exact Mat_.id_apply_of_ne _ _ _ hi

end Slots

/-! ### Morphisms and homotopies -/

section Maps

universe v v' u u'

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']

/-- **Morphisms transfer.**  For a functor `F` additive in each slot, a family of morphisms
`Ψ i : Ω i ⟶ Ω' i` of formal complexes induces the morphism `complexOperationMap hF Ψ` from
`complexOperation F Ω` to `complexOperation F Ω'`.  Its entry in degree `r` between two summands
is `F` applied to the family of the entries of the `Ψ i` between the summands chosen in the
slots, where `homFamily f p q` is the component `f.f p` of a chain map `f` if `p = q`, and zero
otherwise. -/
theorem complexOperation_map_apply {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F)
    {Ω Ω' : ∀ i, Kom (Mat_ (C i))} (Ψ : ∀ i, Ω i ⟶ Ω' i) (r : ℤ)
    (x : (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj F (fun i => (Ω' i).obj) (fun i => nonzeroDegrees (Ω' i)) r).ι) :
    ((complexOperationMap hF Ψ : complexOperation F Ω ⟶ complexOperation F Ω').hom.f r :
      Mat_.Hom (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj F (fun i => (Ω' i).obj) (fun i => nonzeroDegrees (Ω' i)) r)) x y =
      F.map ((fun i => homFamily (Ψ i).hom (x.1 i).1 (y.1 i).1 (x.1 i).2 (y.1 i).2 :
        ∀ i, (flatObj (Ω i).obj (nonzeroDegrees (Ω i))).X (x.1 i) ⟶
          (flatObj (Ω' i).obj (nonzeroDegrees (Ω' i))).X (y.1 i)) :
        (fun i => (flatObj (Ω i).obj (nonzeroDegrees (Ω i))).X (x.1 i)) ⟶
          (fun i => (flatObj (Ω' i).obj (nonzeroDegrees (Ω' i))).X (y.1 i))) :=
  rfl

/-- Multiplication by the integer `c` on a two-term complex, as a morphism of formal complexes. -/
noncomputable def twoTermScalar (m c : ℤ) : twoTerm m ⟶ twoTerm m :=
  ObjectProperty.homMk
    { f := fun n => (fun _ _ => c : Mat_.Hom ((twoTermComplex m).X n) ((twoTermComplex m).X n))
      comm' := fun i j _ => by
        have : ∀ n, Subsingleton ((twoTerm m).obj.X n).ι := fun n =>
          inferInstanceAs (Subsingleton {_u : Unit // n = 0 ∨ n = 1})
        ext a b
        have h := (Mat_.comp_apply ((twoTerm m).obj.d i j) (fun _ _ => c :
          Mat_.Hom ((twoTermComplex m).X j) ((twoTermComplex m).X j)) a b).trans
          (Fintype.sum_subsingleton _ b)
        exact ((Mat_.comp_apply _ _ a b).trans (Fintype.sum_subsingleton _ a)).trans
          ((mul_comm (G := ℤ) _ _).trans h.symm) }

/-- An induced morphism computed: multiplication by `c 0` and by `c 1` on two two-term complexes
induces, on every summand of their tensor product, multiplication by `c 0 * c 1`. -/
theorem complexOperation_map_scalar (w c : Fin 2 → ℤ) (a b r : ℤ) (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hr : a + b = r) :
    ((complexOperationMap isSlotAdditive_mulFunctor (fun i => twoTermScalar (w i) (c i)) :
        complexOperation mulFunctor (fun i => twoTerm (w i)) ⟶
          complexOperation mulFunctor fun i => twoTerm (w i)).hom.f r :
      Mat_.Hom (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
        (fun i => nonzeroDegrees (twoTerm (w i))) r)
        (operationObj mulFunctor (fun i => (twoTerm (w i)).obj)
          (fun i => nonzeroDegrees (twoTerm (w i))) r))
      (summand w a b r ha hb hr) (summand w a b r ha hb hr) = c 0 * c 1 := by
  rw [complexOperation_map_apply, mulFunctor_map, homFamily_self, homFamily_self]
  rfl

/-- The induced morphisms are compatible with identities and with composition: the operation is
a functor on families of formal complexes. -/
theorem complexOperation_map_id_comp {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F)
    {Ω Ω' Ω'' : ∀ i, Kom (Mat_ (C i))} (Ψ : ∀ i, Ω i ⟶ Ω' i) (Ψ' : ∀ i, Ω' i ⟶ Ω'' i) :
    complexOperationMap hF (fun i => 𝟙 (Ω i)) = 𝟙 (complexOperation F Ω) ∧
      complexOperationMap hF (fun i => Ψ i ≫ Ψ' i) =
        (complexOperationMap hF Ψ ≫ complexOperationMap hF Ψ' :
          complexOperation F Ω ⟶ complexOperation F Ω'') :=
  ⟨complexOperationMap_id hF Ω, complexOperationMap_comp hF Ψ Ψ'⟩

/-- **Homotopies transfer.**  Families of morphisms that are homotopic slot by slot induce
homotopic morphisms between the values of the operation. -/
theorem complexOperation_map_homotopic {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F)
    {Ω Ω' : ∀ i, Kom (Mat_ (C i))} (Ψ Φ : ∀ i, Ω i ⟶ Ω' i)
    (h : ∀ i, Kom.homotopic (Mat_ (C i)) (Ψ i) (Φ i)) :
    Kom.homotopic (Mat_ C')
      (complexOperationMap hF Ψ : complexOperation F Ω ⟶ complexOperation F Ω')
      (complexOperationMap hF Φ) :=
  complexOperationMap_homotopic hF Ψ Φ h

/-- **Homotopy equivalences transfer.**  The operation of a planar arc diagram sends families of
formal complexes over `Cob3l` that are homotopy equivalent hole by hole to homotopy equivalent
formal complexes. -/
theorem arcDiagram_complexOp_homotopyEquiv {k d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks k)
    (hD : D.IsDrawable) {Ω Ω' : ∀ i, Kom (Mat_ (Cob3l (ks i)))}
    (e : ∀ i, HomotopyEquiv (Ω i).obj (Ω' i).obj) :
    Nonempty (HomotopyEquiv (D.complexOp hD Ω).obj (D.complexOp hD Ω').obj) :=
  nonempty_homotopyEquiv_complexOperation (D.isSlotAdditive_coblOp hD) e

end Maps

/-! ### Planar arc diagrams -/

section Planar

variable {k d : ℕ} {ks : Fin d → ℕ}

/-- **The chain objects of the operation of a planar arc diagram.**  Every summand of the chain
object in degree `r` chooses in each hole `i` a degree and a summand of the chain object of
`Ω i` in that degree, a smoothing, the degrees adding up to `r`; the summand is the smoothing
obtained by placing the chosen smoothings into the holes of the diagram. -/
theorem arcDiagram_complexOp_X (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) (r : ℤ)
    (x : ((D.complexOp hD Ω).obj.X r).ι) :
    ∑ i, ((x.1 i).1 : ℤ) = r ∧ ((D.complexOp hD Ω).obj.X r).X x =
      Cob3l.of (D.smoothing fun i => (((Ω i).obj.X (x.1 i).1).X (x.1 i).2).smoothing) :=
  ⟨x.2, rfl⟩

/-- **The differential of the operation of a planar arc diagram is the prescribed one**: its
entries are the signed sums, over the holes, of the diagram applied to one differential and to
identities.  The default of the construction for functors is not used, the operation of the
diagram on cobordisms being additive in each hole. -/
theorem complexOp_d_apply (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) (r : ℤ)
    (x : (operationObj (D.coblOp hD) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj (D.coblOp hD) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i))
      (r + 1)).ι) :
    ((D.complexOp hD Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.coblOp hD) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj (D.coblOp hD) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i))
          (r + 1))) x y =
      operationEntry (D.coblOp hD) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) x.1 y.1 :=
  complexOperation_d_apply (D.isSlotAdditive_coblOp hD) Ω r x y

/-- The differential of the operation of a planar arc diagram, when one hole moves: for two
summands that choose the same smoothing in every hole other than `i`, the entry of the
differential is `(-1)` to the sum of the degrees chosen before `i`, times the diagram applied to
the entry of the differential of `Ω i` in the hole `i` and to identities in the other holes. -/
theorem arcDiagram_complexOp_d_apply_of_eq (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) (r : ℤ)
    (x : (operationObj (D.coblOp hD) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj (D.coblOp hD) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i))
      (r + 1)).ι)
    (i : Fin d) (h : ∀ l, l ≠ i → x.1 l = y.1 l) :
    ((D.complexOp hD Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.coblOp hD) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj (D.coblOp hD) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i))
          (r + 1))) x y =
      (-1 : ℤ) ^ (∑ l ∈ Finset.univ.filter (· < i), ((x.1 l).1 : ℤ)).natAbs •
        (D.coblOp hD).map ((fun l => if hl : l = i
          then (Ω l).obj.d (x.1 l).1 (y.1 l).1 (x.1 l).2 (y.1 l).2
          else eqToHom (by rw [h l hl]) :
          ∀ l, (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l) ⟶
            (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l)) :
          (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l)) ⟶
            (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l))) :=
  complexOperation_d_apply_of_eq (D.isSlotAdditive_coblOp hD) Ω r x y i h

/-- The differential of the operation of a planar arc diagram has no entry between two summands
that choose different smoothings in two holes. -/
theorem arcDiagram_complexOp_d_apply_eq_zero (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) (r : ℤ)
    (x : (operationObj (D.coblOp hD) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj (D.coblOp hD) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i))
      (r + 1)).ι)
    (i j : Fin d) (hij : i ≠ j) (hi : x.1 i ≠ y.1 i) (hj : x.1 j ≠ y.1 j) :
    ((D.complexOp hD Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.coblOp hD) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj (D.coblOp hD) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i))
          (r + 1))) x y = 0 :=
  complexOperation_d_apply_eq_zero (D.isSlotAdditive_coblOp hD) Ω r x y i j hij hi hj

end Planar

/-! ### Crossings in the holes of a planar arc diagram -/

section Crossings

/-- The identity of a smoothing without boundary points is not zero modulo the local relations:
Khovanov's matrices respect them. -/
theorem id_ne_zero_closed (O : Smoothing 0) : 𝟙 (Cob3l.of O) ≠ 0 := by
  have : (CategoryTheory.Quotient.functor (localRel 0)).Additive :=
    CategoryTheory.Quotient.functor_additive (localRel 0) localRel_add
  intro h
  have h1 : (CategoryTheory.Quotient.functor (localRel 0)).map
      (Cob3.freeMk (Cobordism.id O)) = (CategoryTheory.Quotient.functor (localRel 0)).map 0 := by
    rw [Functor.map_zero]
    exact (Cob3l.homMk_id O).trans h
  have h2 := Cob3Sanity.khovanov_eq_of_localRel _ _
    ((CategoryTheory.Quotient.functor_map_eq_iff (localRel 0) _ _).1 h1)
  have h3 := congrFun (congrFun h2 ∅) ∅
  rw [map_zero, Cob3Sanity.khovanov_freeMk, Cobordism.khovanovEntry_id, if_pos rfl,
    Matrix.zero_apply] at h3
  exact one_ne_zero h3

/-- The arc diagram that closes a crossing: one hole with four marked points, no marked point on
the outer circle, and two arcs outside the hole. -/
def closure : ArcDiagram (Fin 1) (fun _ => 4) 0 where
  pair x := Sum.elim Fin.elim0 (fun y => Sum.inr ⟨y.1, ![1, 0, 3, 2] y.2⟩) x
  pair_pair := by decide
  pair_ne := by decide
  loops := 0

/-- The identity of a smoothing with four boundary points is not zero modulo the local
relations: closing it up by a planar arc diagram gives a smoothing without boundary points. -/
theorem id_ne_zero_four (X : Cob3l 4) : 𝟙 X ≠ 0 := by
  have hD : closure.IsDrawable := by decide
  intro h
  refine id_ne_zero_closed ((closure.coblOp hD).obj fun _ => X).smoothing ?_
  have h1 : (closure.coblOp hD).map (𝟙 (fun _ : Fin 1 => X)) = 0 :=
    (closure.isSlotAdditive_coblOp hD).map_eq_zero _ 0 h
  rw [CategoryTheory.Functor.map_id] at h1
  exact h1

/-- The formal complex of a crossing: its `0`-smoothing in degree `0`, its `1`-smoothing in
degree `1`, and the saddle between them as the differential. -/
noncomputable def crossingComplexB (ov : Bool) : CochainComplex (Mat_ (Cob3l 4)) ℤ where
  X n := ⟨{b : Bool // n = b.toNat}, fun b => Cob3l.of (crossingSmoothing ov b.1)⟩
  d i j := fun b b' => if i + 1 = j then Cob3l.homMk (crossingCob ov b.1 b'.1) else 0
  shape i j h := by
    ext b b'
    exact if_neg h
  d_comp_d' i j k hij hjk := by
    ext b b''
    have h1 := b.2
    have h2 := b''.2
    have h3 := Bool.toNat_le b''.1
    simp only [ComplexShape.up_Rel] at hij hjk
    omega

/-- The complex of a crossing as a formal complex. -/
noncomputable def crossingKom (ov : Bool) : Kom (Mat_ (Cob3l 4)) :=
  ⟨crossingComplexB ov, 0, 1, fun n hn => by
    have hempty : IsEmpty ((crossingComplexB ov).X n).ι := by
      refine ⟨fun b => ?_⟩
      have h1 := b.2
      have h3 := Bool.toNat_le b.1
      omega
    rw [Limits.IsZero.iff_id_eq_zero]
    ext i
    exact isEmptyElim i⟩

/-- The complex of a crossing is not zero in the degrees `0` and `1` of its two smoothings. -/
theorem toNat_mem_nonzeroDegrees (ov b : Bool) :
    (b.toNat : ℤ) ∈ nonzeroDegrees (crossingKom ov) := by
  unfold nonzeroDegrees
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  intro hz
  have h := (Limits.IsZero.iff_id_eq_zero _).1 hz
  have h1 := congrFun (congrFun h ⟨b, rfl⟩) ⟨b, rfl⟩
  have h2 := Mat_.id_apply_self ((crossingComplexB ov).X b.toNat) ⟨b, rfl⟩
  exact id_ne_zero_four _ (h2.symm.trans h1)

/-- The smoothing `b` of a crossing, as a summand of the complex of the crossing. -/
noncomputable def crossingSummand (ov b : Bool) :
    (flatObj (crossingKom ov).obj (nonzeroDegrees (crossingKom ov))).ι :=
  ⟨⟨b.toNat, toNat_mem_nonzeroDegrees ov b⟩, ⟨b, rfl⟩⟩

/-- Every summand of the complex of a crossing is one of its two smoothings. -/
theorem eq_crossingSummand (ov : Bool)
    (z : (flatObj (crossingKom ov).obj (nonzeroDegrees (crossingKom ov))).ι) :
    z = crossingSummand ov z.2.1 := by
  obtain ⟨⟨p, hp⟩, ⟨b, hb⟩⟩ := z
  change p = (b.toNat : ℤ) at hb
  subst hb
  rfl

variable {k d : ℕ}

/-- The summand of the state `a` in the complex that a planar arc diagram assigns to crossings
placed into its holes: the state `a` chooses the smoothing `a i` of the crossing in the
hole `i`. -/
noncomputable def stateSummand (D : ArcDiagram (Fin d) (fun _ => 4) k) (hD : D.IsDrawable)
    (o a : Fin d → Bool) (r : ℤ) (hr : ∑ i, ((a i).toNat : ℤ) = r) :
    (operationObj (D.coblOp hD) (fun i => (crossingKom (o i)).obj)
      (fun i => nonzeroDegrees (crossingKom (o i))) r).ι :=
  ⟨fun i => crossingSummand (o i) (a i), hr⟩

/-- The summands of the complex that a planar arc diagram assigns to crossings are the states:
the choices of a smoothing for every crossing, in the degree given by the number of
`1`-smoothings. -/
theorem stateSummand_surjective (D : ArcDiagram (Fin d) (fun _ => 4) k) (hD : D.IsDrawable)
    (o : Fin d → Bool) (r : ℤ)
    (x : (operationObj (D.coblOp hD) (fun i => (crossingKom (o i)).obj)
      (fun i => nonzeroDegrees (crossingKom (o i))) r).ι) :
    ∃ a hr, x = stateSummand D hD o a r hr := by
  have key : ∀ i, x.1 i = crossingSummand (o i) (x.1 i).2.1 := fun i =>
    eq_crossingSummand (o i) (x.1 i)
  have hr : ∑ i, (((x.1 i).2.1.toNat : ℕ) : ℤ) = r :=
    (Finset.sum_congr rfl fun i _ => (x.1 i).2.2.symm).trans x.2
  exact ⟨fun i => (x.1 i).2.1, hr, Subtype.ext (funext key)⟩

/-- The summand of a state is the smoothing obtained by placing the chosen smoothings of the
crossings into the holes of the diagram: the smoothing of the tangle diagram in that state. -/
theorem arcDiagram_complexOp_crossing_X (D : ArcDiagram (Fin d) (fun _ => 4) k) (hD : D.IsDrawable)
    (o a : Fin d → Bool) (r : ℤ) (hr : ∑ i, ((a i).toNat : ℤ) = r) :
    ((D.complexOp hD fun i => crossingKom (o i)).obj.X r).X
        (stateSummand D hD o a r hr) =
      Cob3l.of (D.smoothing fun i => crossingSmoothing (o i) (a i)) :=
  rfl

/-- The identification of two equal smoothings of a crossing is the product cobordism. -/
theorem eqToHom_eq_homMk_crossingCob (ov b b' : Bool) (h : b = b')
    (h' : Cob3l.of (crossingSmoothing ov b) = Cob3l.of (crossingSmoothing ov b')) :
    eqToHom h' = Cob3l.homMk (crossingCob ov b b') := by
  subst h
  have hid : ∀ ov b : Bool, crossingCob ov b b = Cobordism.id (crossingSmoothing ov b) := by
    decide
  rw [eqToHom_refl, hid, Cob3l.homMk_id]

/-- **The cube of smoothings of crossings in a planar arc diagram.**  Take two states `a` and
`a'` that differ only at the crossing in the hole `i`, which has its `0`-smoothing in `a` and
its `1`-smoothing in `a'`.  The entry of the differential between their summands is the
cobordism that is a saddle in the hole `i` and a product in the other holes, with the sign
`(-1)^m`, where `m` is the number of crossings before `i` that have their `1`-smoothing. -/
theorem arcDiagram_complexOp_crossing_d (D : ArcDiagram (Fin d) (fun _ => 4) k) (hD : D.IsDrawable)
    (o a a' : Fin d → Bool) (r : ℤ) (hr : ∑ i, ((a i).toNat : ℤ) = r)
    (hr' : ∑ i, ((a' i).toNat : ℤ) = r + 1) (i : Fin d) (hi : a i = false) (hi' : a' i = true)
    (h : ∀ l, l ≠ i → a l = a' l) :
    ((D.complexOp hD fun i => crossingKom (o i)).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.coblOp hD) (fun i => (crossingKom (o i)).obj)
        (fun i => nonzeroDegrees (crossingKom (o i))) r)
        (operationObj (D.coblOp hD) (fun i => (crossingKom (o i)).obj)
          (fun i => nonzeroDegrees (crossingKom (o i))) (r + 1)))
        (stateSummand D hD o a r hr) (stateSummand D hD o a' (r + 1) hr') =
      (-1 : ℤ) ^ (∑ l ∈ Finset.univ.filter (· < i), (a l).toNat) •
        Cob3l.homMk (D.map fun l => crossingCob (o l) (a l) (a' l)) := by
  have hsign : (∑ l ∈ Finset.univ.filter (· < i),
      (((stateSummand D hD o a r hr).1 l).1 : ℤ)).natAbs =
      ∑ l ∈ Finset.univ.filter (· < i), (a l).toNat := by
    have h1 : ∑ l ∈ Finset.univ.filter (· < i), (((stateSummand D hD o a r hr).1 l).1 : ℤ) =
        ((∑ l ∈ Finset.univ.filter (· < i), (a l).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      rfl
    rw [h1, Int.natAbs_natCast]
  refine (complexOperation_d_apply_of_eq (D.isSlotAdditive_coblOp hD) _ r _ _ i
    (fun l hl => congrArg (crossingSummand (o l)) (h l hl))).trans ?_
  rw [hsign]
  refine congrArg _ (Eq.trans (congrArg (fun f => (D.coblOp hD).map f) ?_)
    (D.coblOp_map hD fun l => crossingCob (o l) (a l) (a' l)))
  funext l
  by_cases hl : l = i
  · subst hl
    rw [dif_pos rfl]
    change (if ((a l).toNat : ℤ) + 1 = ((a' l).toNat : ℤ)
      then Cob3l.homMk (crossingCob (o l) (a l) (a' l)) else 0) = _
    rw [if_pos (by rw [hi, hi']; rfl)]
  · rw [dif_neg hl]
    exact eqToHom_eq_homMk_crossingCob (o l) (a l) (a' l) (h l hl) _

/-- The differential has no entry between two states that differ at two crossings. -/
theorem arcDiagram_complexOp_crossing_d_eq_zero (D : ArcDiagram (Fin d) (fun _ => 4) k) (hD : D.IsDrawable)
    (o a a' : Fin d → Bool) (r : ℤ) (hr : ∑ i, ((a i).toNat : ℤ) = r)
    (hr' : ∑ i, ((a' i).toNat : ℤ) = r + 1) (i j : Fin d) (hij : i ≠ j) (hi : a i ≠ a' i)
    (hj : a j ≠ a' j) :
    ((D.complexOp hD fun i => crossingKom (o i)).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.coblOp hD) (fun i => (crossingKom (o i)).obj)
        (fun i => nonzeroDegrees (crossingKom (o i))) r)
        (operationObj (D.coblOp hD) (fun i => (crossingKom (o i)).obj)
          (fun i => nonzeroDegrees (crossingKom (o i))) (r + 1)))
        (stateSummand D hD o a r hr) (stateSummand D hD o a' (r + 1) hr') = 0 :=
  complexOperation_d_apply_eq_zero (D.isSlotAdditive_coblOp hD) _ r _ _ i j hij
    (fun h => hi (congrArg (fun z => z.2.1) h)) (fun h => hj (congrArg (fun z => z.2.1) h))

/-- A diagram with two holes, each with four marked points, and four marked points on the outer
circle: two arcs run from the outer circle to the first hole, two from the first hole to the
second, and two from the second hole to the outer circle.  With a crossing in each hole it is a
tangle diagram with two crossings. -/
def chain : ArcDiagram (Fin 2) (fun _ => 4) 4 where
  pair := fun x => match x with
    | Sum.inl 0 => Sum.inr ⟨0, 0⟩
    | Sum.inl 1 => Sum.inr ⟨0, 1⟩
    | Sum.inl 2 => Sum.inr ⟨1, 2⟩
    | Sum.inl 3 => Sum.inr ⟨1, 3⟩
    | Sum.inr ⟨0, 0⟩ => Sum.inl 0
    | Sum.inr ⟨0, 1⟩ => Sum.inl 1
    | Sum.inr ⟨0, 2⟩ => Sum.inr ⟨1, 1⟩
    | Sum.inr ⟨0, 3⟩ => Sum.inr ⟨1, 0⟩
    | Sum.inr ⟨1, 0⟩ => Sum.inr ⟨0, 3⟩
    | Sum.inr ⟨1, 1⟩ => Sum.inr ⟨0, 2⟩
    | Sum.inr ⟨1, 2⟩ => Sum.inl 2
    | Sum.inr ⟨1, 3⟩ => Sum.inl 3
  loops := 0

/-- The diagram `chain` is planar. -/
theorem chain_isDrawable : chain.IsDrawable := by decide

/-- No crossing comes before the first one. -/
theorem sum_toNat_lt_zero (a : Fin 2 → Bool) :
    (∑ l ∈ Finset.univ.filter (· < (0 : Fin 2)), (a l).toNat) = 0 := by
  have h : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by decide
  rw [h, Finset.sum_empty]

/-- Only the first crossing comes before the second one. -/
theorem sum_toNat_lt_one (a : Fin 2 → Bool) :
    (∑ l ∈ Finset.univ.filter (· < (1 : Fin 2)), (a l).toNat) = (a 0).toNat := by
  have h : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
  rw [h, Finset.sum_singleton]

/-- **A tangle diagram with two crossings.**  In the complex that the planar arc diagram `chain`
assigns to two crossings, the entry of the differential from the state `(0, 0)` to the state
`(1, 0)` is the saddle at the first crossing. -/
theorem complexOp_chain_d_first (o : Fin 2 → Bool) :
    ((chain.complexOp chain_isDrawable fun i => crossingKom (o i)).obj.d 0 (0 + 1) :
      Mat_.Hom (operationObj (chain.coblOp chain_isDrawable) (fun i => (crossingKom (o i)).obj)
        (fun i => nonzeroDegrees (crossingKom (o i))) 0)
        (operationObj (chain.coblOp chain_isDrawable) (fun i => (crossingKom (o i)).obj)
          (fun i => nonzeroDegrees (crossingKom (o i))) (0 + 1)))
        (stateSummand chain chain_isDrawable o ![false, false] 0 rfl)
        (stateSummand chain chain_isDrawable o ![true, false] (0 + 1) rfl) =
      Cob3l.homMk
        (chain.map fun l => crossingCob (o l) (![false, false] l) (![true, false] l)) := by
  refine (arcDiagram_complexOp_crossing_d chain chain_isDrawable o _ _ 0 rfl rfl 0 rfl rfl
    (by decide)).trans ?_
  rw [sum_toNat_lt_zero, pow_zero, one_smul]

/-- In the complex of `chain`, the entry of the differential from the state `(0, 0)` to the state
`(0, 1)` is the saddle at the second crossing. -/
theorem complexOp_chain_d_second (o : Fin 2 → Bool) :
    ((chain.complexOp chain_isDrawable fun i => crossingKom (o i)).obj.d 0 (0 + 1) :
      Mat_.Hom (operationObj (chain.coblOp chain_isDrawable) (fun i => (crossingKom (o i)).obj)
        (fun i => nonzeroDegrees (crossingKom (o i))) 0)
        (operationObj (chain.coblOp chain_isDrawable) (fun i => (crossingKom (o i)).obj)
          (fun i => nonzeroDegrees (crossingKom (o i))) (0 + 1)))
        (stateSummand chain chain_isDrawable o ![false, false] 0 rfl)
        (stateSummand chain chain_isDrawable o ![false, true] (0 + 1) rfl) =
      Cob3l.homMk
        (chain.map fun l => crossingCob (o l) (![false, false] l) (![false, true] l)) := by
  refine (arcDiagram_complexOp_crossing_d chain chain_isDrawable o _ _ 0 rfl rfl 1 rfl rfl
    (by decide)).trans ?_
  rw [sum_toNat_lt_one]
  exact one_smul _ _

/-- In the complex of `chain`, the entry of the differential from the state `(0, 1)` to the state
`(1, 1)` is the saddle at the first crossing. -/
theorem complexOp_chain_d_first_top (o : Fin 2 → Bool) :
    ((chain.complexOp chain_isDrawable fun i => crossingKom (o i)).obj.d 1 (1 + 1) :
      Mat_.Hom (operationObj (chain.coblOp chain_isDrawable) (fun i => (crossingKom (o i)).obj)
        (fun i => nonzeroDegrees (crossingKom (o i))) 1)
        (operationObj (chain.coblOp chain_isDrawable) (fun i => (crossingKom (o i)).obj)
          (fun i => nonzeroDegrees (crossingKom (o i))) (1 + 1)))
        (stateSummand chain chain_isDrawable o ![false, true] 1 rfl)
        (stateSummand chain chain_isDrawable o ![true, true] (1 + 1) rfl) =
      Cob3l.homMk
        (chain.map fun l => crossingCob (o l) (![false, true] l) (![true, true] l)) := by
  refine (arcDiagram_complexOp_crossing_d chain chain_isDrawable o _ _ 1 rfl rfl 0 rfl rfl
    (by decide)).trans ?_
  rw [sum_toNat_lt_zero, pow_zero, one_smul]

/-- In the complex of `chain`, the entry of the differential from the state `(1, 0)` to the state
`(1, 1)` is minus the saddle at the second crossing: the first crossing, which comes before the
second, has its `1`-smoothing.  So the square of the four states anticommutes. -/
theorem complexOp_chain_d_second_top (o : Fin 2 → Bool) :
    ((chain.complexOp chain_isDrawable fun i => crossingKom (o i)).obj.d 1 (1 + 1) :
      Mat_.Hom (operationObj (chain.coblOp chain_isDrawable) (fun i => (crossingKom (o i)).obj)
        (fun i => nonzeroDegrees (crossingKom (o i))) 1)
        (operationObj (chain.coblOp chain_isDrawable) (fun i => (crossingKom (o i)).obj)
          (fun i => nonzeroDegrees (crossingKom (o i))) (1 + 1)))
        (stateSummand chain chain_isDrawable o ![true, false] 1 rfl)
        (stateSummand chain chain_isDrawable o ![true, true] (1 + 1) rfl) =
      -Cob3l.homMk
        (chain.map fun l => crossingCob (o l) (![true, false] l) (![true, true] l)) := by
  refine (arcDiagram_complexOp_crossing_d chain chain_isDrawable o _ _ 1 rfl rfl 1 rfl rfl
    (by decide)).trans ?_
  rw [sum_toNat_lt_one]
  exact neg_one_smul _ _

end Crossings

/-! ### Three holes: the sign counts all earlier holes -/

section ThreeHoles

/-- The planar arc diagram with three holes and no marked point, neither on the holes nor on the
outer circle: it places three smoothings without boundary points side by side. -/
def triple : ArcDiagram (Fin 3) (fun _ => 0) 0 where
  pair x := x
  loops := 0

/-- The diagram `triple` is planar. -/
theorem triple_isDrawable : triple.IsDrawable := by decide

/-- The complex of formal direct sums over `Cob3l 0` with the smoothing `O` as its one summand in
each of the degrees `0` and `1`, no summand elsewhere, and `m` times the identity cobordism as
the differential from degree `0` to degree `1`. -/
noncomputable def scalarComplex (O : Smoothing 0) (m : ℤ) : CochainComplex (Mat_ (Cob3l 0)) ℤ where
  X n := ⟨{_u : Unit // n = 0 ∨ n = 1}, fun _ => Cob3l.of O⟩
  d i j := fun _ _ => if i + 1 = j then m • 𝟙 (Cob3l.of O) else 0
  shape i j h := by
    ext a b
    exact if_neg h
  d_comp_d' i j k hij hjk := by
    ext a c
    have ha := a.2
    have hc := c.2
    simp only [ComplexShape.up_Rel] at hij hjk
    omega

/-- The chain object of `scalarComplex` in degree `n` is zero exactly when `n` is not `0` or
`1`: the identity of a smoothing without boundary points is not zero. -/
theorem isZero_scalarComplex_X_iff (O : Smoothing 0) (m n : ℤ) :
    Limits.IsZero ((scalarComplex O m).X n) ↔ ¬ (n = 0 ∨ n = 1) := by
  constructor
  · intro hz hn
    have h := (Limits.IsZero.iff_id_eq_zero _).1 hz
    have h1 := congrFun (congrFun h ⟨(), hn⟩) ⟨(), hn⟩
    have h2 := Mat_.id_apply_self ((scalarComplex O m).X n) ⟨(), hn⟩
    have h3 : (1 : ℤ) • 𝟙 (Cob3l.of O) = 0 := (one_smul ℤ _).trans (h2.symm.trans h1)
    exact one_ne_zero ((Cob3l.zsmul_id_eq_zero_iff O 1).1 h3)
  · intro hn
    have hempty : IsEmpty ((scalarComplex O m).X n).ι := ⟨fun x => hn x.2⟩
    rw [Limits.IsZero.iff_id_eq_zero]
    ext i
    exact isEmptyElim i

/-- The complex `scalarComplex` as a formal complex. -/
noncomputable def scalarKom (O : Smoothing 0) (m : ℤ) : Kom (Mat_ (Cob3l 0)) :=
  ⟨scalarComplex O m, 0, 1, fun n hn => (isZero_scalarComplex_X_iff O m n).2 (by omega)⟩

/-- The degrees in which `scalarKom` is nonzero are `0` and `1`. -/
theorem mem_nonzeroDegrees_scalarKom (O : Smoothing 0) (m n : ℤ) :
    n ∈ nonzeroDegrees (scalarKom O m) ↔ n = 0 ∨ n = 1 := by
  unfold nonzeroDegrees
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  change ¬ Limits.IsZero ((scalarComplex O m).X n) ↔ _
  rw [isZero_scalarComplex_X_iff, not_not]

/-- The summand of tridegree `a`, with values in `{0, 1}`, of the complex that the diagram
`triple` assigns to three complexes `scalarKom`. -/
noncomputable def scalarSummand (O : Smoothing 0) (w a : Fin 3 → ℤ) (r : ℤ)
    (ha : ∀ i, a i = 0 ∨ a i = 1) (hr : ∑ i, a i = r) :
    (operationObj (triple.coblOp triple_isDrawable) (fun i => (scalarKom O (w i)).obj)
      (fun i => nonzeroDegrees (scalarKom O (w i))) r).ι :=
  ⟨fun i => ⟨⟨a i, (mem_nonzeroDegrees_scalarKom _ _ _).2 (ha i)⟩, ⟨(), ha i⟩⟩, hr⟩

/-- The entries of the matrix of all differentials of `scalarComplex`. -/
theorem flatD_scalarComplex (O : Smoothing 0) (m : ℤ) (S : Finset ℤ)
    (x y : (flatObj (scalarComplex O m) S).ι) :
    flatD (scalarComplex O m) S x y =
      if (x.1 : ℤ) + 1 = y.1 then m • 𝟙 (Cob3l.of O) else 0 :=
  rfl

/-- **Three holes: the sign counts all earlier holes.**  The diagram `triple` places three
complexes side by side, each with the smoothing `O` in the degrees `0` and `1` and the
differential `w i` times the identity.  From tridegree `(1, 0, 0)` to tridegree `(1, 0, 1)` the
entry of the differential is minus the differential of the third complex: the sign is `(-1)` to
the sum `1 + 0` of the first two degrees, although the hole just before the third has
degree `0`. -/
theorem complexOp_triple_d_third (O : Smoothing 0) (w : Fin 3 → ℤ) :
    ((triple.complexOp triple_isDrawable fun i => scalarKom O (w i)).obj.d 1 (1 + 1) :
      Mat_.Hom (operationObj (triple.coblOp triple_isDrawable) (fun i => (scalarKom O (w i)).obj)
        (fun i => nonzeroDegrees (scalarKom O (w i))) 1)
        (operationObj (triple.coblOp triple_isDrawable) (fun i => (scalarKom O (w i)).obj)
          (fun i => nonzeroDegrees (scalarKom O (w i))) (1 + 1)))
      (scalarSummand O w ![1, 0, 0] 1 (by decide) (by decide))
      (scalarSummand O w ![1, 0, 1] (1 + 1) (by decide) (by decide)) =
      (-w 2) • 𝟙 (Cob3l.of (triple.smoothing fun _ => O)) := by
  refine (complexOp_d_apply triple triple_isDrawable (fun i => scalarKom O (w i)) 1 _ _).trans ?_
  have hF := triple.isSlotAdditive_coblOp triple_isDrawable
  unfold operationEntry
  refine (hF.sum_zsmul_map_ite _ _ _ 2 ?_).trans ?_
  · intro i hi
    refine (flatD_scalarComplex O (w i) _ _ _).trans (if_neg ?_)
    show ¬ ((![1, 0, 0] : Fin 3 → ℤ) i + 1 = (![1, 0, 1] : Fin 3 → ℤ) i)
    revert i
    decide
  · have hs : operationSign (fun l => (((scalarSummand O w ![1, 0, 0] 1 (by decide)
        (by decide)).1 l).1 : ℤ)) 2 = -1 := by
      show operationSign (![1, 0, 0] : Fin 3 → ℤ) 2 = -1
      decide
    rw [hs]
    refine (congrArg ((-1 : ℤ) • ·) (hF.map_eq_zsmul_id (fun _ => Cob3l.of O) 2 (w 2) _
      ?_ ?_)).trans ?_
    · exact (if_pos rfl).trans ((flatD_scalarComplex O (w 2) _ _ _).trans
        (if_pos (show (0 : ℤ) + 1 = 1 from rfl)))
    · intro l hl
      refine (if_neg hl).trans ?_
      fin_cases l
      · exact Mat_.id_apply_self _ _
      · exact Mat_.id_apply_self _ _
      · exact absurd rfl hl
    · exact (neg_one_zsmul _).trans (neg_smul _ _).symm

/-- From tridegree `(1, 1, 0)` to tridegree `(1, 1, 1)` the entry of the differential is plus
the differential of the third complex: the sum `1 + 1` of the first two degrees is even,
although the hole just before the third has degree `1`. -/
theorem complexOp_triple_d_third_even (O : Smoothing 0) (w : Fin 3 → ℤ) :
    ((triple.complexOp triple_isDrawable fun i => scalarKom O (w i)).obj.d 2 (2 + 1) :
      Mat_.Hom (operationObj (triple.coblOp triple_isDrawable) (fun i => (scalarKom O (w i)).obj)
        (fun i => nonzeroDegrees (scalarKom O (w i))) 2)
        (operationObj (triple.coblOp triple_isDrawable) (fun i => (scalarKom O (w i)).obj)
          (fun i => nonzeroDegrees (scalarKom O (w i))) (2 + 1)))
      (scalarSummand O w ![1, 1, 0] 2 (by decide) (by decide))
      (scalarSummand O w ![1, 1, 1] (2 + 1) (by decide) (by decide)) =
      w 2 • 𝟙 (Cob3l.of (triple.smoothing fun _ => O)) := by
  refine (complexOp_d_apply triple triple_isDrawable (fun i => scalarKom O (w i)) 2 _ _).trans ?_
  have hF := triple.isSlotAdditive_coblOp triple_isDrawable
  unfold operationEntry
  refine (hF.sum_zsmul_map_ite _ _ _ 2 ?_).trans ?_
  · intro i hi
    refine (flatD_scalarComplex O (w i) _ _ _).trans (if_neg ?_)
    show ¬ ((![1, 1, 0] : Fin 3 → ℤ) i + 1 = (![1, 1, 1] : Fin 3 → ℤ) i)
    revert i
    decide
  · have hs : operationSign (fun l => (((scalarSummand O w ![1, 1, 0] 2 (by decide)
        (by decide)).1 l).1 : ℤ)) 2 = 1 := by
      show operationSign (![1, 1, 0] : Fin 3 → ℤ) 2 = 1
      decide
    rw [hs]
    refine (congrArg ((1 : ℤ) • ·) (hF.map_eq_zsmul_id (fun _ => Cob3l.of O) 2 (w 2) _
      ?_ ?_)).trans (one_smul _ _)
    · exact (if_pos rfl).trans ((flatD_scalarComplex O (w 2) _ _ _).trans
        (if_pos (show (0 : ℤ) + 1 = 1 from rfl)))
    · intro l hl
      refine (if_neg hl).trans ?_
      fin_cases l
      · exact Mat_.id_apply_self _ _
      · exact Mat_.id_apply_self _ _
      · exact absurd rfl hl

end ThreeHoles

/-! ### The unit and the composition of the operations -/

section Laws

/-- **The radial diagram acts as the identity.**  The planar arc diagram with one hole whose
marked points are joined to the marked points of the outer circle by radial arcs sends every
formal complex to an isomorphic one. -/
theorem arcDiagram_complexOp_radial (k : ℕ) (h : (ArcDiagram.radial k).IsDrawable) (Ω : Kom (Mat_ (Cob3l k))) :
    Nonempty ((ArcDiagram.radial k).complexOp h (fun _ => Ω) ≅ Ω) :=
  ArcDiagram.nonempty_complexOperation_coblOp_radial k h Ω

/-- **The operations compose.**  Placing planar arc diagrams `E i` into the holes of `D`, and
formal complexes into the holes of the resulting diagram, gives up to isomorphism the complex
obtained by letting first the diagrams `E i` act and then `D`. -/
theorem arcDiagram_complexOp_subst {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : ArcDiagram (Fin d) ks k)
    (hD : D.IsDrawable) {n : Fin d → ℕ} {ls : ∀ i, Fin (n i) → ℕ}
    (E : ∀ i, ArcDiagram (Fin (n i)) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (h : ((D.subst E).reindex finSigmaFinEquiv).IsDrawable)
    (Ω : ∀ i j, Kom (Mat_ (Cob3l (ls i j)))) :
    Nonempty (((D.subst E).reindex finSigmaFinEquiv).complexOp h
        (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
      D.complexOp hD fun i => (E i).complexOp (hE i) (Ω i)) :=
  D.nonempty_complexOperation_coblOp_subst hD E hE h Ω

end Laws

/-! ## Planar arc diagrams up to planar isotopy -/

section PlanarArcDiagram

open PlanarArcDiagramSanity

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}

/-! ### The complex is that of the wiring diagram -/

/-- **The complex of a planar arc diagram is the complex of the wiring diagram of any of its
records.** -/
theorem complexOp_mk (c : PlanarArcCode (Fin d) ks k) (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) :
    (PlanarArcDiagram.mk c).complexOp Ω = c.toArcDiagram.complexOp c.planar Ω :=
  rfl

/-- The complex of a wiring diagram does not depend on the proof that it is planar. -/
theorem arcDiagram_complexOp_congr {G G' : ArcDiagram (Fin d) ks k} (h : G = G')
    (hG : G.IsDrawable) (hG' : G'.IsDrawable) (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) :
    G.complexOp hG Ω = G'.complexOp hG' Ω := by
  subst h
  rfl

/-- Planar arc diagrams with the same wiring diagram make the same complex of the same
complexes: the regions of a diagram do not enter. -/
theorem complexOp_eq_of_toArcDiagram_eq {D D' : PlanarArcDiagram (Fin d) ks k}
    (h : D.toArcDiagram = D'.toArcDiagram) (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) :
    D.complexOp Ω = D'.complexOp Ω :=
  arcDiagram_complexOp_congr h D.planar D'.planar Ω

/-- **Every complex of a planar wiring diagram is the complex of a planar arc diagram**: a planar
wiring diagram is the wiring diagram of a planar arc diagram, and the two complexes agree. -/
theorem exists_complexOp_eq (G : ArcDiagram (Fin d) ks k) (hG : G.IsDrawable) :
    ∃ D : PlanarArcDiagram (Fin d) ks k, D.toArcDiagram = G ∧
      ∀ Ω : ∀ i, Kom (Mat_ (Cob3l (ks i))), D.complexOp Ω = G.complexOp hG Ω := by
  obtain ⟨D, rfl⟩ := hG.exists_planarArcDiagram
  exact ⟨D, rfl, fun Ω => rfl⟩

/-- A hole that is not joined to the rest, on one side of an arc and on the other: two different
planar arc diagrams that make the same complex of every complex. -/
theorem complexOp_arcHole :
    PlanarArcDiagram.mk (arcHole 0) ≠ PlanarArcDiagram.mk (arcHole 1) ∧
      ∀ Ω : Fin 1 → Kom (Mat_ (Cob3l 0)), (PlanarArcDiagram.mk (arcHole 0)).complexOp Ω =
        (PlanarArcDiagram.mk (arcHole 1)).complexOp Ω :=
  ⟨ne_arcHole.2, fun _ => rfl⟩

/-! ### Chain objects -/

/-- **The chain objects of the complex of a planar arc diagram.**  Every summand of the chain
object in degree `r` chooses in each hole `i` a degree and a summand of the chain object of
`Ω i` in that degree, a smoothing, the degrees adding up to `r`; the summand is the smoothing
obtained by placing the chosen smoothings into the holes of the diagram. -/
theorem complexOp_X (D : PlanarArcDiagram (Fin d) ks k) (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i))))
    (r : ℤ) (x : ((D.complexOp Ω).obj.X r).ι) :
    ∑ i, ((x.1 i).1 : ℤ) = r ∧ ((D.complexOp Ω).obj.X r).X x =
      Cob3l.of (D.toArcDiagram.smoothing fun i =>
        (((Ω i).obj.X (x.1 i).1).X (x.1 i).2).smoothing) :=
  ⟨x.2, rfl⟩

/-- **The closed arcs of a planar arc diagram are closed curves of every summand** of every
chain object of its complexes. -/
theorem loops_le_card_loop (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) (r : ℤ) (x : ((D.complexOp Ω).obj.X r).ι) :
    D.toArcDiagram.loops ≤ Fintype.card (((D.complexOp Ω).obj.X r).X x).smoothing.Loop := by
  exact (Fintype.card_fin _).symm.trans_le
    (Fintype.card_le_of_injective (Sum.inl : Fin D.toArcDiagram.loops → _) Sum.inl_injective)

/-! ### The differential -/

/-- **The differential of the complex of a planar arc diagram, when one hole moves**: for two
summands that choose the same smoothing in every hole other than `i`, the entry of the
differential is `(-1)` to the sum of the degrees chosen before `i`, times the diagram applied to
the entry of the differential of `Ω i` in the hole `i` and to identities in the other holes. -/
theorem complexOp_d_apply_of_eq (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) (r : ℤ)
    (x : (operationObj (D.toArcDiagram.coblOp D.planar) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj (D.toArcDiagram.coblOp D.planar) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) (r + 1)).ι)
    (i : Fin d) (h : ∀ l, l ≠ i → x.1 l = y.1 l) :
    ((D.complexOp Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.toArcDiagram.coblOp D.planar) (fun i => (Ω i).obj)
        (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj (D.toArcDiagram.coblOp D.planar) (fun i => (Ω i).obj)
          (fun i => nonzeroDegrees (Ω i)) (r + 1))) x y =
      (-1 : ℤ) ^ (∑ l ∈ Finset.univ.filter (· < i), ((x.1 l).1 : ℤ)).natAbs •
        (D.toArcDiagram.coblOp D.planar).map ((fun l => if hl : l = i
          then (Ω l).obj.d (x.1 l).1 (y.1 l).1 (x.1 l).2 (y.1 l).2
          else eqToHom (by rw [h l hl]) :
          ∀ l, (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l) ⟶
            (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l)) :
          (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l)) ⟶
            (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l))) :=
  arcDiagram_complexOp_d_apply_of_eq D.toArcDiagram D.planar Ω r x y i h

/-- The differential of the complex of a planar arc diagram has no entry between two summands
that choose different smoothings in two holes. -/
theorem complexOp_d_apply_eq_zero (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) (r : ℤ)
    (x : (operationObj (D.toArcDiagram.coblOp D.planar) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj (D.toArcDiagram.coblOp D.planar) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) (r + 1)).ι)
    (i j : Fin d) (hij : i ≠ j) (hi : x.1 i ≠ y.1 i) (hj : x.1 j ≠ y.1 j) :
    ((D.complexOp Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.toArcDiagram.coblOp D.planar) (fun i => (Ω i).obj)
        (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj (D.toArcDiagram.coblOp D.planar) (fun i => (Ω i).obj)
          (fun i => nonzeroDegrees (Ω i)) (r + 1))) x y = 0 :=
  arcDiagram_complexOp_d_apply_eq_zero D.toArcDiagram D.planar Ω r x y i j hij hi hj

/-! ### Crossings in the holes of a planar arc diagram -/

section Crossings

/-- The summand of a state of crossings placed into the holes of a planar arc diagram is the
smoothing obtained by placing the chosen smoothings of the crossings into the holes: the
smoothing of the tangle diagram in that state. -/
theorem complexOp_crossing_X (D : PlanarArcDiagram (Fin d) (fun _ => 4) k)
    (o a : Fin d → Bool) (r : ℤ) (hr : ∑ i, ((a i).toNat : ℤ) = r) :
    ((D.complexOp fun i => crossingKom (o i)).obj.X r).X
        (stateSummand D.toArcDiagram D.planar o a r hr) =
      Cob3l.of (D.toArcDiagram.smoothing fun i => crossingSmoothing (o i) (a i)) :=
  rfl

/-- **The cube of smoothings of crossings in a planar arc diagram.**  Take two states `a` and
`a'` that differ only at the crossing in the hole `i`, which has its `0`-smoothing in `a` and
its `1`-smoothing in `a'`.  The entry of the differential between their summands is the
cobordism that is a saddle in the hole `i` and a product in the other holes, with the sign
`(-1)^m`, where `m` is the number of crossings before `i` that have their `1`-smoothing. -/
theorem complexOp_crossing_d (D : PlanarArcDiagram (Fin d) (fun _ => 4) k)
    (o a a' : Fin d → Bool) (r : ℤ) (hr : ∑ i, ((a i).toNat : ℤ) = r)
    (hr' : ∑ i, ((a' i).toNat : ℤ) = r + 1) (i : Fin d) (hi : a i = false) (hi' : a' i = true)
    (h : ∀ l, l ≠ i → a l = a' l) :
    ((D.complexOp fun i => crossingKom (o i)).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.toArcDiagram.coblOp D.planar) (fun i => (crossingKom (o i)).obj)
        (fun i => nonzeroDegrees (crossingKom (o i))) r)
        (operationObj (D.toArcDiagram.coblOp D.planar) (fun i => (crossingKom (o i)).obj)
          (fun i => nonzeroDegrees (crossingKom (o i))) (r + 1)))
        (stateSummand D.toArcDiagram D.planar o a r hr)
        (stateSummand D.toArcDiagram D.planar o a' (r + 1) hr') =
      (-1 : ℤ) ^ (∑ l ∈ Finset.univ.filter (· < i), (a l).toNat) •
        Cob3l.homMk (D.toArcDiagram.map fun l => crossingCob (o l) (a l) (a' l)) :=
  arcDiagram_complexOp_crossing_d D.toArcDiagram D.planar o a a' r hr hr' i hi hi' h

/-- The differential has no entry between two states that differ at two crossings. -/
theorem complexOp_crossing_d_eq_zero (D : PlanarArcDiagram (Fin d) (fun _ => 4) k)
    (o a a' : Fin d → Bool) (r : ℤ) (hr : ∑ i, ((a i).toNat : ℤ) = r)
    (hr' : ∑ i, ((a' i).toNat : ℤ) = r + 1) (i j : Fin d) (hij : i ≠ j) (hi : a i ≠ a' i)
    (hj : a j ≠ a' j) :
    ((D.complexOp fun i => crossingKom (o i)).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.toArcDiagram.coblOp D.planar) (fun i => (crossingKom (o i)).obj)
        (fun i => nonzeroDegrees (crossingKom (o i))) r)
        (operationObj (D.toArcDiagram.coblOp D.planar) (fun i => (crossingKom (o i)).obj)
          (fun i => nonzeroDegrees (crossingKom (o i))) (r + 1)))
        (stateSummand D.toArcDiagram D.planar o a r hr)
        (stateSummand D.toArcDiagram D.planar o a' (r + 1) hr') = 0 :=
  arcDiagram_complexOp_crossing_d_eq_zero D.toArcDiagram D.planar o a a' r hr hr' i j
    hij hi hj

/-- The planar arc diagram that closes a crossing up: one hole with four marked points, no
marked point on the outer circle, and two arcs outside the hole, one joining the marked points
`0` and `1` and one joining the marked points `2` and `3`.  The region `1` lies between the first
arc and the hole, the region `2` between the second arc and the hole, and the region `0` borders
the other two pieces of the boundary of the hole and the outer circle. -/
def closeUpCrossing : PlanarArcCode (Fin 1) (fun _ => 4) 0 :=
  .mk closure 3 (Sum.elim Fin.elim0 fun y => ![0, 1, 0, 2] y.2) (fun _ => 0) Fin.elim0

/-- **A crossing closed up.**  The complex that the diagram `closeUpCrossing` makes of the
complex of a crossing has the closed-up `0`-smoothing in degree `0`, the closed-up `1`-smoothing
in degree `1`, and between them the saddle, closed up. -/
theorem complexOp_closeUpCrossing_d (ov : Bool) :
    (((PlanarArcDiagram.mk closeUpCrossing).complexOp fun _ => crossingKom ov).obj.d 0 (0 + 1) :
      Mat_.Hom (operationObj (closure.coblOp closeUpCrossing.planar) (fun _ => (crossingKom ov).obj)
        (fun _ => nonzeroDegrees (crossingKom ov)) 0)
        (operationObj (closure.coblOp closeUpCrossing.planar) (fun _ => (crossingKom ov).obj)
          (fun _ => nonzeroDegrees (crossingKom ov)) (0 + 1)))
        (stateSummand closure closeUpCrossing.planar (fun _ => ov) (fun _ => false) 0 rfl)
        (stateSummand closure closeUpCrossing.planar (fun _ => ov) (fun _ => true) (0 + 1) rfl) =
      Cob3l.homMk (closure.map fun _ => crossingCob ov false true) := by
  refine (complexOp_crossing_d (PlanarArcDiagram.mk closeUpCrossing) (fun _ => ov)
    (fun _ => false) (fun _ => true) 0 rfl rfl 0 rfl rfl
    (fun l hl => absurd (Subsingleton.elim l 0) hl)).trans ?_
  have h0 : (Finset.univ.filter (· < (0 : Fin 1))) = ∅ := by decide
  rw [h0, Finset.sum_empty, pow_zero, one_smul]
  rfl

end Crossings

/-! ### Three holes: the sign counts all earlier holes -/

section ThreeHoles

/-- The planar arc diagram with three holes and no marked point, neither on the holes nor on the
outer circle, and no arc: the three holes lie in its one region. -/
def threeHoles : PlanarArcCode (Fin 3) (fun _ => 0) 0 :=
  .mk triple 1 (fun _ => 0) (fun _ => 0) Fin.elim0

/-- **Three holes: the sign counts all earlier holes.**  The diagram `threeHoles` places three
complexes side by side, each with the smoothing `O` in the degrees `0` and `1` and the
differential `w i` times the identity.  From tridegree `(1, 0, 0)` to tridegree `(1, 0, 1)` the
entry of the differential is minus the differential of the third complex: the sign is `(-1)` to
the sum `1 + 0` of the first two degrees. -/
theorem complexOp_threeHoles_d_third (O : Smoothing 0) (w : Fin 3 → ℤ) :
    (((PlanarArcDiagram.mk threeHoles).complexOp fun i => scalarKom O (w i)).obj.d 1 (1 + 1) :
      Mat_.Hom (operationObj (triple.coblOp triple_isDrawable) (fun i => (scalarKom O (w i)).obj)
        (fun i => nonzeroDegrees (scalarKom O (w i))) 1)
        (operationObj (triple.coblOp triple_isDrawable) (fun i => (scalarKom O (w i)).obj)
          (fun i => nonzeroDegrees (scalarKom O (w i))) (1 + 1)))
      (scalarSummand O w ![1, 0, 0] 1 (by decide) (by decide))
      (scalarSummand O w ![1, 0, 1] (1 + 1) (by decide) (by decide)) =
      (-w 2) • 𝟙 (Cob3l.of (triple.smoothing fun _ => O)) :=
  complexOp_triple_d_third O w

/-- **Three holes: the degrees.**  The complex that the diagram `threeHoles` makes of three
complexes with the smoothing `O` in the degrees `0` and `1` is zero exactly outside the degrees
`0`, …, `3`: its chain object in degree `n` has one summand for every way of writing `n` as a sum
of three numbers in `{0, 1}`, the degrees of the three complexes. -/
theorem isZero_complexOp_threeHoles_X_iff (O : Smoothing 0) (w : Fin 3 → ℤ) (n : ℤ) :
    Limits.IsZero (((PlanarArcDiagram.mk threeHoles).complexOp
      fun i => scalarKom O (w i)).obj.X n) ↔ n < 0 ∨ 3 < n := by
  change Limits.IsZero (operationObj (triple.coblOp triple_isDrawable)
    (fun i => (scalarKom O (w i)).obj) (fun i => nonzeroDegrees (scalarKom O (w i))) n) ↔ _
  constructor
  · intro hz
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    obtain ⟨a, ha, hsum⟩ : ∃ a : Fin 3 → ℤ, (∀ i, a i = 0 ∨ a i = 1) ∧ ∑ i, a i = n := by
      have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact ⟨![0, 0, 0], by decide, by decide⟩
      · exact ⟨![1, 0, 0], by decide, by decide⟩
      · exact ⟨![1, 1, 0], by decide, by decide⟩
      · exact ⟨![1, 1, 1], by decide, by decide⟩
    have h := (Limits.IsZero.iff_id_eq_zero _).1 hz
    have h1 := congrFun (congrFun h (scalarSummand O w a n ha hsum))
      (scalarSummand O w a n ha hsum)
    have h2 := Mat_.id_apply_self (operationObj (triple.coblOp triple_isDrawable)
      (fun i => (scalarKom O (w i)).obj) (fun i => nonzeroDegrees (scalarKom O (w i))) n)
      (scalarSummand O w a n ha hsum)
    exact id_ne_zero_closed _ (h2.symm.trans h1)
  · intro hn
    have hempty : IsEmpty (operationObj (triple.coblOp triple_isDrawable)
        (fun i => (scalarKom O (w i)).obj) (fun i => nonzeroDegrees (scalarKom O (w i))) n).ι := by
      refine ⟨fun x => ?_⟩
      have h0 := fun i => (mem_nonzeroDegrees_scalarKom O (w i) _).1 (x.1 i).1.2
      have hr := x.2
      rw [Fin.sum_univ_three] at hr
      have := h0 0
      have := h0 1
      have := h0 2
      omega
    rw [Limits.IsZero.iff_id_eq_zero]
    ext i
    exact isEmptyElim i

end ThreeHoles

/-! ### The unit, the composition and homotopy equivalences -/

section Laws

/-- **The radial diagram acts as the identity.**  The planar arc diagram with one hole whose
marked points are joined to the marked points of the outer circle by radial arcs, of which there
is exactly one (`BarNatan.PlanarArcDiagramSanity.existsUnique_radial`), sends every formal
complex to an isomorphic one. -/
theorem complexOp_radial (D : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (h : D.toArcDiagram = ArcDiagram.radial k) (Ω : Kom (Mat_ (Cob3l k))) :
    Nonempty (D.complexOp (fun _ => Ω) ≅ Ω) := by
  rw [show D.complexOp (fun _ => Ω) = (ArcDiagram.radial k).complexOp (h ▸ D.planar)
    (fun _ => Ω) from arcDiagram_complexOp_congr h _ _ _]
  exact arcDiagram_complexOp_radial k _ Ω

/-- **The operations compose.**  When the planar arc diagram `F` is the result of placing the
planar arc diagrams `E i` into the holes of `D`, the complex that `F` makes of formal complexes
is isomorphic to the complex obtained by letting first the diagrams `E i` act and then `D`. -/
theorem complexOp_subst (D : PlanarArcDiagram (Fin d) ks k) {n : Fin d → ℕ}
    {ls : ∀ i, Fin (n i) → ℕ} (E : ∀ i, PlanarArcDiagram (Fin (n i)) (ls i) (ks i))
    (F : PlanarArcDiagram (Fin (∑ i, n i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k)
    (h : D.IsSubst E finSigmaFinEquiv F) (Ω : ∀ i j, Kom (Mat_ (Cob3l (ls i j)))) :
    Nonempty (F.complexOp (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
      D.complexOp fun i => (E i).complexOp (Ω i)) := by
  obtain ⟨d₀, e₀, f₀, rfl, he, rfl, hF, -⟩ := h
  obtain rfl : (fun i => PlanarArcDiagram.mk (e₀ i)) = E := funext he
  rw [show (PlanarArcDiagram.mk f₀).complexOp
      (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
      ((d₀.toArcDiagram.subst fun i => (e₀ i).toArcDiagram).reindex finSigmaFinEquiv).complexOp
        (hF ▸ f₀.planar) (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2)
    from arcDiagram_complexOp_congr hF _ _ _]
  exact arcDiagram_complexOp_subst d₀.toArcDiagram d₀.planar
    (fun i => (e₀ i).toArcDiagram) (fun i => (e₀ i).planar) _ Ω

/-- **Placing diagrams into holes always has a result, and the operations compose along it.** -/
theorem exists_isSubst_complexOp (D : PlanarArcDiagram (Fin d) ks k) {n : Fin d → ℕ}
    {ls : ∀ i, Fin (n i) → ℕ} (E : ∀ i, PlanarArcDiagram (Fin (n i)) (ls i) (ks i))
    (Ω : ∀ i j, Kom (Mat_ (Cob3l (ls i j)))) :
    ∃ F : PlanarArcDiagram (Fin (∑ i, n i))
        (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k,
      D.IsSubst E finSigmaFinEquiv F ∧
      Nonempty (F.complexOp
          (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
        D.complexOp fun i => (E i).complexOp (Ω i)) := by
  obtain ⟨F, hF⟩ := D.exists_isSubst E finSigmaFinEquiv
  exact ⟨F, hF, complexOp_subst D E F hF Ω⟩

/-- **Homotopy equivalences transfer.**  A planar arc diagram sends families of formal complexes
that are homotopy equivalent hole by hole to homotopy equivalent formal complexes. -/
theorem complexOp_homotopyEquiv (D : PlanarArcDiagram (Fin d) ks k)
    {Ω Ω' : ∀ i, Kom (Mat_ (Cob3l (ks i)))} (e : ∀ i, HomotopyEquiv (Ω i).obj (Ω' i).obj) :
    Nonempty (HomotopyEquiv (D.complexOp Ω).obj (D.complexOp Ω').obj) :=
  arcDiagram_complexOp_homotopyEquiv D.toArcDiagram D.planar e

end Laws

end PlanarArcDiagram

end ComplexOperationSanity

end BarNatan
