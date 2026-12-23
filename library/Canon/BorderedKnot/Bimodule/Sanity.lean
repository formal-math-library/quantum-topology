/-
Tests of type DA bimodules and their box tensor products.
-/
import Canon.BorderedKnot.Bimodule
import Canon.BorderedKnot.Crossing.Sanity
import Canon.BorderedKnot.Minimum
import Canon.BorderedKnot.SliceAlgebra.Sanity
import Canon.Lemmas.BorderedKnot.AdaptedIntervals
import Canon.Lemmas.BorderedKnot.AdaptedRows
import Canon.Lemmas.BorderedKnot.BoxAdapted
import Canon.Lemmas.BorderedKnot.BoxCompatible
import Canon.Lemmas.BorderedKnot.CrossingBimodule
import Canon.Lemmas.BorderedKnot.CrossingGradings
import Canon.Lemmas.BorderedKnot.Invariance.Associativity
import Canon.Lemmas.BorderedKnot.Invariance.Identity
import Canon.Lemmas.BorderedKnot.MaximumBimodule
import Canon.Lemmas.BorderedKnot.ShortInputs
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests of type DA bimodules

* The bimodule of the empty slab is a type DA bimodule and is adapted to the empty one-manifold.
* An arrow of Maslov degree minus one is one too; consequences of each law, and operations that
  fail one law each: no unit, a differential whose square is not zero, gradings that do not fit.
* A one-manifold that is not a matching, and an arc with the wrong orientation.
* The box tensor product: gradings add, operations of one factor reach the product, a pair
  whose product is not defined, one whose product is defined because runs cancel, and for
  compatible pairs the sums are finite.
* Cancellation: a zigzag through one or two cancelled pairs becomes an operation of what remains.
* The order of steps and of zigzags, on coefficients that do not commute.
* The numbers of occupied intervals that a one-manifold allows, for crossings, maxima, minima and
  pairs of points.  A bimodule with one generator and no operation but that of the unit is graded by
  every one-manifold and adapted to those that allow its numbers.
* Adapted in the words of the source, to oriented intervals with relative classes as gradings: for
  every bimodule with a generator this is the same.
* The identity bimodule of any slice algebra is a type DA bimodule, adapted to straight arcs, and
  neutral for the box product; the bimodules of a crossing and of a maximum are adapted; products
  of type DA bimodules are type DA bimodules and associate; cancelling nothing changes nothing,
  and cancelling an arrow with coefficient one keeps the laws and adaptedness.
* Products with bimodules whose arcs run from line to line are adapted.  Without this a product is
  graded by the union of the one-manifolds, which need not allow its numbers.
* The bimodule of a homomorphism of differential graded algebras.  On lines without points a type DA
  bimodule is a finite graded complex.  The laws give the Maslov grading of the north corner.
-/

namespace BorderedKnot

namespace BimoduleSanity

open SliceAlgebra DAOperations SliceState

/-- The state of the slice without points. -/
def pt : IdemState 0 0 := ⟨∅, by decide⟩

theorem eq_pt (x : IdemState 0 0) : x = pt := Subtype.ext (Finset.card_eq_zero.1 x.card)

/-- The unit of `B(0, 0, ∅)` as a pure element. -/
def unitPt : PureElement 0 0 ∅ := PureElement.idem pt

theorem eq_unitPt (p : PureElement 0 0 ∅) : p = unitPt := by
  obtain ⟨hg, hw, -⟩ := SliceAlgebraSanity.zero_zero p
  ext1
  · exact eq_pt _
  · exact eq_pt _
  · exact hw
  · exact hg

/-- The unit of `B(0, 0, ∅)`. -/
noncomputable def e₀ : SliceAlgebra 0 0 ∅ := basisElem unitPt

theorem e₀_mul : e₀ * e₀ = e₀ :=
  SliceAlgebraSanity.basisElem_mul _ _ _ rfl (by decide) rfl rfl (fun _ => rfl) rfl

theorem e₀_ne_zero : e₀ ≠ 0 := SliceAlgebraSanity.basisElem_ne_zero _

theorem differential_e₀ : differential e₀ = 0 := by
  simp [e₀, differential, unitPt, PureElement.idem]

open Classical in
/-- Operations over `B(0, 0, ∅)` given by arrows without input, with the unit as identity. -/
noncomputable def arrows (n : ℕ) (R : Fin n → Fin n → Prop) (M : Fin n → ℤ) :
    DAOperations 0 0 ∅ 0 0 ∅ where
  Gen := Fin n
  fintype := inferInstance
  left _ := pt
  right _ := pt
  maslov := M
  alexander _ := 0
  op x as y := if (as = [] ∧ R x y) ∨ (as = [unitPt] ∧ x = y) then e₀ else 0

/-! ### The laws -/

/-- The bimodule of the empty slab is a type DA bimodule. -/
theorem empty_isDABimodule : DAOperations.empty.IsDABimodule where
  outgoing x as y b _ := ⟨(eq_pt _).trans (eq_pt _).symm, (eq_pt _).trans (eq_pt _).symm⟩
  incoming x as y h := by
    by_cases hc : x = y ∧ as = [PureElement.idem x]
    · obtain ⟨rfl, rfl⟩ := hc
      exact ⟨rfl, rfl⟩
    · exact absurd (if_neg hc) h
  unit_self x := if_pos ⟨rfl, rfl⟩
  unit_other x y h := if_neg fun a => h a.1
  unit_among x as y h _ := if_neg fun a => by simp [a.2] at h
  maslov_op x as y b hb := by
    by_cases hc : x = y ∧ as = [PureElement.idem x]
    · obtain ⟨rfl, rfl⟩ := hc
      simp [eq_unitPt b, unitPt, PureElement.maslov, PureElement.idem,
        PureElement.totalWeight]
    · exact absurd (by rw [show DAOperations.empty.op x as y = 0 from if_neg hc]; rfl) hb
  alexander_op x as y b hb := by
    by_cases hc : x = y ∧ as = [PureElement.idem x]
    · obtain ⟨rfl, rfl⟩ := hc
      simp [eq_unitPt b, unitPt, PureElement.alexander, PureElement.idem,
        PureElement.totalWeight]
    · exact absurd (by rw [show DAOperations.empty.op x as y = 0 from if_neg hc]; rfl) hb
  structure_eq x as y := by
    have hx : ∀ z : DAOperations.empty.Gen, z = pt := eq_pt
    have h0 : ∀ a b, DAOperations.empty.op a [] b = 0 := fun a b => if_neg fun h => by simp at h
    have h2 : ∀ a (l : List (PureElement 0 0 ∅)) b, 2 ≤ l.length →
        DAOperations.empty.op a l b = 0 := fun a l b hl => if_neg fun h => by simp [h.2] at hl
    have h1 : ∀ a p b, DAOperations.empty.op a [p] b = e₀ := fun a p b => by
      obtain rfl := hx a
      obtain rfl := hx b
      obtain rfl := eq_unitPt p
      exact if_pos ⟨rfl, rfl⟩
    match as with
    | [] => simp [relation_nil, h0]
    | [a] =>
      have hd : differential (basisElem a) = 0 := eq_unitPt a ▸ differential_e₀
      simp [relation_single, h0, h1, hd, differential_e₀]
    | [a, b] =>
      have hd : differential (basisElem a) = 0 := eq_unitPt a ▸ differential_e₀
      have hd' : differential (basisElem b) = 0 := eq_unitPt b ▸ differential_e₀
      have hm : basisElem a * basisElem b = e₀ := by
        rw [eq_unitPt a, eq_unitPt b]; exact e₀_mul
      have hs : ∀ f : DAOperations.empty.Gen → SliceAlgebra 0 0 ∅, ∑ z, f z = f x := fun f =>
        Fintype.sum_eq_single x fun z h => absurd ((hx z).trans (hx x).symm) h
      rw [relation_pair, hd, hd', hm, hs, hs, hs, show e₀ = basisElem unitPt from rfl,
        extend_basisElem]
      simp only [h0, h1, h2 _ [a, b] _ le_rfl, e₀_mul, map_zero, mul_zero, add_zero,
        zero_add]
      exact ZModModule.add_self _
    | a :: b :: c :: r =>
      exact relation_eq_zero_of_long _ 2 h2 x _ y (by simp) (by simp)

/-- In a type DA bimodule the coefficient of `y` in an operation on `x` lies between the outgoing
states of the two. -/
theorem outgoing_states :
    ∀ (X : DAOperations 1 1 ∅ 0 0 ∅) (x y : X.Gen) (as : List (PureElement 0 0 ∅))
      (b : PureElement 1 1 ∅), X.IsDABimodule → coeff (X.op x as y) b ≠ 0 →
        b.left = X.left x := fun _ x y as b h hb => (h.outgoing x as y b hb).1

/-- With two inputs the structure equation has the two derivatives, the product of the inputs and
the three ways to apply two operations in turn. -/
theorem relation_two :
    ∀ (X : DAOperations 0 0 ∅ 1 1 ∅) (x : X.Gen) (a b : PureElement 1 1 ∅) (y : X.Gen),
      X.relation x [a, b] y = differential (X.op x [a, b] y) +
        (extend (fun u => X.op x [u, b] y) (differential (basisElem a)) +
          extend (fun u => X.op x [a, u] y) (differential (basisElem b))) +
        extend (fun u => X.op x [u] y) (basisElem a * basisElem b) +
        (∑ z : X.Gen, X.op x [] z * X.op z [a, b] y + ∑ z : X.Gen, X.op x [a] z * X.op z [b] y +
          ∑ z : X.Gen, X.op x [a, b] z * X.op z [] y) :=
  fun X x a b y => relation_pair X x a b y

/-- Operations without a unit are no type DA bimodule. -/
theorem not_isDABimodule_zero :
    ¬ ({ DAOperations.empty with op := fun _ _ _ => 0 } :
      DAOperations 0 0 ∅ 0 0 ∅).IsDABimodule := fun h =>
  SliceAlgebraSanity.basisElem_ne_zero _ (h.unit_self pt).symm

/-- A differential whose square is not zero: one generator over `B(1, 1, {1})`, mapped to a
second one with coefficient `C_1`, breaks the structure equation by `dC_1 = U_1`. -/
theorem not_isDABimodule_derivative (X : DAOperations 1 1 {1} 0 0 ∅) (x y : X.Gen)
    (h : ∀ u v, X.op u [] v ≠ 0 → u = x ∧ v = y) (hxy : x ≠ y)
    (hop : X.op x [] y = basisElem SliceAlgebraSanity.c0) : ¬ X.IsDABimodule := by
  intro hX
  have hz : ∑ z : X.Gen, X.op x [] z * X.op z [] y = 0 := Finset.sum_eq_zero fun z _ => by
    by_cases h1 : X.op x [] z = 0
    · rw [h1, zero_mul]
    · by_cases h2 : X.op z [] y = 0
      · rw [h2, mul_zero]
      · exact absurd ((h x z h1).2.symm.trans (h z y h2).1).symm hxy
  have e := hX.structure_eq x [] y
  rw [relation_nil, hz, add_zero, hop,
    SliceAlgebraSanity.differential_of_gens SliceAlgebraSanity.c0 SliceAlgebraSanity.u0 1 rfl rfl
      rfl (funext fun t => by
        simp only [SliceAlgebraSanity.u0, SliceAlgebraSanity.c0, SliceAlgebraSanity.elem,
          SliceAlgebraSanity.atOne, SlicePure.raise]
        split <;> rfl) rfl] at e
  exact SliceAlgebraSanity.basisElem_ne_zero _ e

open Classical in
/-- Two generators over `B(1, 1, {1})` and one arrow, with coefficient `C_1`. -/
noncomputable def derivativeArrow : DAOperations 1 1 {1} 0 0 ∅ where
  Gen := Bool
  fintype := inferInstance
  left _ := SliceAlgebraSanity.s0
  right _ := pt
  maslov _ := 0
  alexander u := if u then 1 else 0
  op u as v :=
    open Classical in
    if u = false ∧ v = true ∧ as = [] then basisElem SliceAlgebraSanity.c0 else 0

/-- So this arrow is no type DA bimodule. -/
theorem not_isDABimodule_derivativeArrow : ¬ derivativeArrow.IsDABimodule := by
  refine not_isDABimodule_derivative derivativeArrow false true (fun u v h => ?_) Bool.false_ne_true
    (by classical simp [derivativeArrow])
  by_contra hn
  exact h (if_neg fun a => hn ⟨a.1, a.2.1⟩)

/-- An arrow of Maslov degree minus one between two generators is a type DA bimodule. -/
theorem arrow_isDABimodule :
    (arrows 2 (fun i j => i = 0 ∧ j = 1) fun i => -(i.val : ℤ)).IsDABimodule := by
  classical
  let X := arrows 2 (fun i j => i = 0 ∧ j = 1) fun i => -(i.val : ℤ)
  have hop : ∀ x as y, X.op x as y ≠ 0 →
      (as = [] ∧ x = (0 : Fin 2) ∧ y = (1 : Fin 2)) ∨ (as = [unitPt] ∧ x = y) := fun x as y h =>
    (by_contra fun hn => h (if_neg fun e => hn (e.imp (fun a => ⟨a.1, a.2⟩) id)))
  have hm : ∀ b : PureElement 0 0 ∅, b.maslov = 0 ∧ b.alexander = 0 := fun b => by
    simp [eq_unitPt b, unitPt, PureElement.maslov, PureElement.alexander, PureElement.idem,
      PureElement.totalWeight]
  have comp : ∀ (as : List (PureElement 0 0 ∅)) (u v : IdemState 0 0), Composable u as v := by
    intro as
    induction as with
    | nil => exact fun u v => (eq_pt u).trans (eq_pt v).symm
    | cons a l ih => exact fun u v => ⟨(eq_pt _).trans (eq_pt u).symm, ih _ v⟩
  refine ⟨fun x as y b _ => ⟨(eq_pt _).trans (eq_pt _).symm, (eq_pt _).trans (eq_pt _).symm⟩,
    fun x as y _ => comp as _ _,
    fun x => if_pos (.inr ⟨by rw [eq_unitPt (PureElement.idem _)], rfl⟩),
    fun x y h => if_neg fun e => e.elim (fun a => by simp at a) fun a => h a.2,
    fun x as y h _ => if_neg fun e => e.elim (fun a => by simp [a.1] at h) fun a => by
      simp [a.1] at h, fun x as y b hb => ?_, fun x as y b hb => ?_, fun x as y => ?_⟩
  · rcases hop x as y fun e => hb (by rw [e]; rfl) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [hm, X, arrows]
  · rcases hop x as y fun e => hb (by rw [e]; rfl) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [hm, X, arrows]
  · have h2 : ∀ a l b, 2 ≤ l.length → X.op a l b = 0 := fun a l b hl =>
      if_neg fun e => e.elim (fun h => by simp [h.1] at hl) fun h => by simp [h.1] at hl
    have hd : ∀ a : PureElement 0 0 ∅, differential (basisElem a) = 0 := fun a =>
      eq_unitPt a ▸ differential_e₀
    have hop0 : ∀ u v : Fin 2, X.op u [] v = if u = 0 ∧ v = 1 then e₀ else 0 := fun u v =>
      @if_congr _ _ _ (_) (_) _ _ _ _ (by simp) rfl rfl
    have hop1 : ∀ (u : Fin 2) a (v : Fin 2), X.op u [a] v = if u = v then e₀ else 0 :=
      fun u a v => if_congr (by simp [eq_unitPt a]) rfl rfl
    have hsum : ∀ f : Fin 2 → SliceAlgebra 0 0 ∅, (∑ z : X.Gen, f z) = f 0 + f 1 :=
      fun f => Fin.sum_univ_two f
    match as with
    | [] =>
      rw [relation_nil]
      revert x y
      intro (x : Fin 2) (y : Fin 2)
      show differential (X.op x [] y) + ∑ z : X.Gen, X.op x [] z * X.op z [] y = 0
      erw [hsum]
      fin_cases x <;> fin_cases y <;> simp [hop0, differential_e₀]
    | [a] =>
      rw [relation_single, hd, map_zero]
      revert x y
      intro (x : Fin 2) (y : Fin 2)
      show differential (X.op x [a] y) + 0 + (∑ z : X.Gen, X.op x [] z * X.op z [a] y +
        ∑ z : X.Gen, X.op x [a] z * X.op z [] y) = 0
      erw [hsum, hsum]
      fin_cases x <;> fin_cases y <;>
        simp [hop0, hop1, differential_e₀, e₀_mul, ZModModule.add_self]
    | [a, b] =>
      have hab : basisElem a * basisElem b = e₀ := by
        rw [eq_unitPt a, eq_unitPt b]; exact e₀_mul
      rw [relation_pair, hd, hd, hab, show e₀ = basisElem unitPt from rfl, extend_basisElem]
      revert x y
      intro (x : Fin 2) (y : Fin 2)
      show differential (X.op x [a, b] y) + ((extend fun u => X.op x [u, b] y) 0 +
        (extend fun u => X.op x [a, u] y) 0) + X.op x [unitPt] y +
        (∑ z : X.Gen, X.op x [] z * X.op z [a, b] y + ∑ z : X.Gen, X.op x [a] z * X.op z [b] y +
          ∑ z : X.Gen, X.op x [a, b] z * X.op z [] y) = 0
      have h2' : ∀ u v : Fin 2, X.op u [a, b] v = 0 := fun u v => h2 u _ v le_rfl
      erw [hsum, hsum, hsum]
      fin_cases x <;> fin_cases y <;>
        simp [hop0, hop1, h2', e₀_mul, ZModModule.add_self]
    | a :: b :: c :: r => exact relation_eq_zero_of_long _ 2 h2 x _ y (by simp) (by simp)

/-- The differential lowers the Maslov grading by one, so the same arrow at equal gradings is no
type DA bimodule. -/
theorem maslov_lowers :
    (∀ (X : DAOperations 0 0 ∅ 0 0 ∅) (x y : X.Gen), X.IsDABimodule → X.op x [] y = e₀ →
      X.maslov y = X.maslov x - 1) ∧
      ¬ (arrows 2 (fun i j => i = 0 ∧ j = 1) fun _ => 0).IsDABimodule := by
  have key : ∀ (X : DAOperations 0 0 ∅ 0 0 ∅) (x y : X.Gen), X.IsDABimodule →
      X.op x [] y = e₀ → X.maslov y = X.maslov x - 1 := fun X x y h e => by
    have := h.maslov_op x [] y unitPt (by rw [e]; simp [coeff, e₀, basisElem])
    simpa [unitPt, PureElement.maslov, PureElement.idem, PureElement.totalWeight] using this
  refine ⟨key, fun h => ?_⟩
  have := key _ (0 : Fin 2) (1 : Fin 2) h (by simp [arrows])
  simp [arrows] at this

/-- The differential keeps the Alexander grading, so an arrow that lowers it is no type DA
bimodule. -/
theorem alexander_kept :
    (∀ (X : DAOperations 0 0 ∅ 0 0 ∅) (x y : X.Gen), X.IsDABimodule → X.op x [] y = e₀ →
      X.alexander y = X.alexander x) ∧
      ¬ DAOperations.IsDABimodule
        { arrows 2 (fun i j => i = 0 ∧ j = 1) (fun i => -(i.val : ℤ)) with
          alexander := fun i : Fin 2 => -(i.val : ℚ) } := by
  have key : ∀ (X : DAOperations 0 0 ∅ 0 0 ∅) (x y : X.Gen), X.IsDABimodule →
      X.op x [] y = e₀ → X.alexander y = X.alexander x := fun X x y h e => by
    have := h.alexander_op x [] y unitPt (by rw [e]; simp [coeff, e₀, basisElem])
    simpa [unitPt, PureElement.alexander, PureElement.idem, PureElement.totalWeight] using this
  refine ⟨key, fun h => ?_⟩
  have := key _ (0 : Fin 2) (1 : Fin 2) h (by simp [arrows])
  simp [arrows] at this

/-- The unit takes no generator to another one and is no entry of a longer operation. -/
theorem strictly_unital :
    ∀ (X : DAOperations 0 0 ∅ 0 0 ∅) (x y : X.Gen), X.IsDABimodule →
      (x ≠ y → X.op x [unitPt] y = 0) ∧ X.op x [unitPt, unitPt] y = 0 := fun X x y h =>
  ⟨fun hn => eq_unitPt (PureElement.idem (X.right x)) ▸ h.unit_other x y hn,
    h.unit_among x _ y le_rfl ⟨pt, by simp [unitPt]⟩⟩

/-- An arrow without input joins generators with the same incoming state. -/
theorem incoming_states :
    ∀ (X : DAOperations 0 0 ∅ 1 1 ∅) (x y : X.Gen), X.IsDABimodule → X.op x [] y ≠ 0 →
      X.right x = X.right y := fun _ x y h hop => h.incoming x [] y hop

/-- An Alexander grading may take a value that is no integer. -/
theorem exists_alexander_half :
    ∃ (X : DAOperations 0 0 ∅ 0 0 ∅) (x : X.Gen),
      X.IsDABimodule ∧ X.alexander x = 1 / 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := empty_isDABimodule
  refine ⟨{ DAOperations.empty with alexander := fun _ => 1 / 2 }, pt,
    ⟨h1, h2, h3, h4, h5, h6, fun x as y b hb => ?_, h8⟩, rfl⟩
  have := h7 x as y b hb
  simp only [DAOperations.empty] at this ⊢
  linarith

/-! ### One-manifolds -/

/-- An arc between the two points of one side needs one upward end; an arc through needs ends of
the same kind. -/
theorem isOrientedMatching_examples :
    IsOrientedMatching 2 {1} 0 ∅ (Sum.elim (fun t => Sum.inl (3 - t)) Sum.inr) ∧
      ¬ IsOrientedMatching 2 {1, 2} 0 ∅ (Sum.elim (fun t => Sum.inl (3 - t)) Sum.inr) ∧
      IsOrientedMatching 1 {1} 1 {1} (Sum.elim Sum.inr Sum.inl) ∧
      ¬ IsOrientedMatching 1 {1} 1 ∅ (Sum.elim Sum.inr Sum.inl) ∧
      ¬ IsOrientedMatching 2 {1} 0 ∅ id := by
  refine ⟨?_, fun h => ?_, ?_, fun h => ?_, fun h => ?_⟩
  · intro p hp
    rcases p with t | t <;> simp [boundaryPoints] at hp
    obtain ⟨h1, h2⟩ := hp
    interval_cases t <;> simp [boundaryPoints, IsUpward]
  · have := (h (Sum.inl 1) (by simp [boundaryPoints])).2.2.2
    simp [IsUpward] at this
  · intro p hp
    rcases p with t | t <;> simp [boundaryPoints] at hp <;>
      (obtain rfl : t = 1 := by omega) <;> simp [boundaryPoints, IsUpward]
  · have := (h (Sum.inl 1) (by simp [boundaryPoints])).2.2.2
    simp [IsUpward] at this
  · exact (h (Sum.inl 1) (by simp [boundaryPoints])).2.2.1 rfl

/-- An arc through a slab whose two ends point the same way is an oriented matching. -/
theorem through_arc : IsOrientedMatching 1 {1} 1 {1} (Sum.elim Sum.inr Sum.inl) :=
  isOrientedMatching_examples.2.2.1

/-- On one arc through a slab the Alexander grading drops by the weight that an operation without
input puts out at a downward point. -/
theorem isAdapted_conservation :
    ∀ (X : DAOperations 1 1 ∅ 1 1 ∅) (x y : X.Gen) (b : PureElement 1 1 ∅),
      X.IsAdapted (Sum.elim Sum.inr Sum.inl) → coeff (X.op x [] y) b ≠ 0 →
        X.alexander x = X.alexander y + (b.totalWeight 1 : ℚ) / 2 := by
  rintro X x y b ⟨⟨-, -, gr, hc, hA, hg⟩, -⟩ hb
  have he : boundaryPoints 1 1 = {Sum.inl 1, Sum.inr 1} := by decide
  have hp : (Sum.inl 1 : ℕ ⊕ ℕ) ∈ boundaryPoints 1 1 := by simp [boundaryPoints]
  have h1 : ∀ g, X.alexander g = gr g (Sum.inl 1) := fun g => by
    have := hc g _ hp
    rw [hA g, he, Finset.sum_pair (by decide)]
    simp only [Sum.elim_inl] at this
    linarith
  have := hg x [] y b hb _ hp
  simp [inputWeight] at this
  rw [h1 x, h1 y]
  linarith

/-- The empty slab is adapted to the empty one-manifold. -/
theorem empty_isAdapted (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : DAOperations.empty.IsAdapted W := by
  refine ⟨⟨?_, empty_isDABimodule.maslov_op, fun _ _ => 0, fun _ _ _ => rfl, fun _ => ?_,
    fun _ _ _ _ _ p hp => ?_⟩, fun _ => ⟨0, by simp, rfl, rfl⟩⟩
  · intro p hp
    rcases p with t | t <;> simp [boundaryPoints] at hp
  · simp [DAOperations.empty, boundaryPoints]
  · rcases p with t | t <;> simp [boundaryPoints] at hp

/-- Operations that are not adapted: the differential of Maslov degree zero. -/
theorem not_isAdapted_loop (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) :
    ¬ (arrows 1 (fun _ _ => True) fun _ => 0).IsAdapted W := fun h => by
  have := h.1.2.1 (0 : Fin 1) [] (0 : Fin 1) unitPt (by simp [arrows, coeff, e₀, basisElem])
  simp [arrows, unitPt, PureElement.maslov, PureElement.idem, PureElement.totalWeight] at this

/-- An operation of a cap puts out the same weight at its two ends, up to the change of the
grading. -/
theorem cap_conservation :
    ∀ (X : DAOperations 2 1 {1} 0 0 ∅) (x y : X.Gen) (b : PureElement 2 1 {1}),
      X.IsAdapted (Sum.elim (fun t => Sum.inl (3 - t)) Sum.inr) → coeff (X.op x [] y) b ≠ 0 →
        X.alexander x - X.alexander y = ((b.totalWeight 2 : ℚ) - b.totalWeight 1) / 2 := by
  rintro X x y b ⟨⟨-, -, gr, hc, hA, hg⟩, -⟩ hb
  have he : boundaryPoints 2 0 = {Sum.inl 1, Sum.inl 2} := by decide
  have hp : (Sum.inl 1 : ℕ ⊕ ℕ) ∈ boundaryPoints 2 0 := by simp [boundaryPoints]
  have h1 : ∀ g, X.alexander g = gr g (Sum.inl 1) := fun g => by
    have := hc g _ hp
    rw [hA g, he, Finset.sum_pair (by decide)]
    simp only [Sum.elim_inl] at this
    linarith
  have := hg x [] y b hb _ hp
  simp [inputWeight] at this
  rw [h1 x, h1 y]
  linarith

/-- The state `{0}` of two points. -/
def q0 : IdemState 2 1 := ⟨{0}, by decide⟩

/-- The state `{2}` of two points. -/
def q2 : IdemState 2 1 := ⟨{2}, by decide⟩

/-- The doubled weight two at the point `j`. -/
def atPoint (j : ℕ) : ℕ → ℕ := fun t => if t = j then 2 else 0

/-- `U_1` at `{0}`. -/
def outU : PureElement 2 1 ∅ :=
  have h := SliceAlgebraSanity.isAllowed_of_bounded (S := ∅) q0 q0 (atPoint 1) ∅
    (fun t ht => by simp [atPoint]; omega) (by decide) (by decide) (by decide)
  ⟨q0, q0, atPoint 1, ∅, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- `U_2` at `{2}`. -/
def inU : PureElement 2 1 ∅ :=
  have h := SliceAlgebraSanity.isAllowed_of_bounded (S := ∅) q2 q2 (atPoint 2) ∅
    (fun t ht => by simp [atPoint]; omega) (by decide) (by decide) (by decide)
  ⟨q2, q2, atPoint 2, ∅, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

open Classical in
/-- One generator between two slices with two downward strands, sending `U_2` to `U_1`. -/
noncomputable def crossWeight : DAOperations 2 1 ∅ 2 1 ∅ where
  Gen := Fin 1
  fintype := inferInstance
  left _ := q0
  right _ := q2
  maslov _ := 0
  alexander _ := 0
  op _ as _ := if as = [inU] then basisElem outU else 0

/-- An operation that keeps both total gradings but moves weight from one straight arc to the other
is not adapted to the two arcs. -/
theorem not_isAdapted_crossWeight :
    inU.alexander = outU.alexander ∧ inU.maslov = outU.maslov ∧
      ¬ crossWeight.IsAdapted (Sum.elim Sum.inr Sum.inl) := by
  have hI : Finset.Icc 1 2 = {1, 2} := by decide
  refine ⟨?_, ?_, fun h => ?_⟩
  · simp +decide [PureElement.alexander, PureElement.totalWeight, inU, outU, atPoint, hI]
  · simp [PureElement.maslov, inU, outU]
  · obtain ⟨⟨-, -, gr, hc, -, hg⟩, -⟩ := h
    have := hg (0 : Fin 1) [inU] (0 : Fin 1) outU (by simp [crossWeight, coeff, basisElem])
      (Sum.inl 1) (by simp [boundaryPoints])
    simp [inputWeight, PureElement.totalWeight, inU, outU, atPoint] at this

/-- `C_1` at `{0}` of two points. -/
def capC : PureElement 2 1 {1} :=
  have h := SliceAlgebraSanity.isAllowed_of_bounded (S := {1}) q0 q0 (fun _ => 0) {1}
    (fun _ _ => rfl) (by decide) (by decide) (by decide)
  ⟨q0, q0, fun _ => 0, {1}, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

open Classical in
/-- One generator below a cap whose differential puts out weight at one end only. -/
noncomputable def oneEnded : DAOperations 2 1 {1} 0 0 ∅ where
  Gen := Fin 1
  fintype := inferInstance
  left _ := q0
  right _ := pt
  maslov _ := 0
  alexander _ := 0
  op _ as _ := if as = [] then basisElem capC else 0

/-- An operation that puts weight on one end of a cap only is not adapted to it. -/
theorem not_isAdapted_oneEnded :
    capC.maslov = -1 ∧ ¬ oneEnded.IsAdapted (Sum.elim (fun t => Sum.inl (3 - t)) Sum.inr) := by
  refine ⟨?_, fun h => ?_⟩
  · have hI : Finset.Icc 1 2 = {1, 2} := by decide
    simp +decide [PureElement.maslov, PureElement.totalWeight, capC, hI]
  · have := cap_conservation oneEnded (0 : Fin 1) (0 : Fin 1) capC h
      (by simp [oneEnded, coeff, basisElem])
    simp [oneEnded, PureElement.totalWeight, capC] at this

/-- `R_1` of one point without upward strands. -/
def shiftUp : PureElement 1 1 ∅ :=
  have h := SliceAlgebraSanity.isAllowed_of_bounded (S := ∅) SliceAlgebraSanity.s0
    SliceAlgebraSanity.s1 (SliceAlgebraSanity.atOne 1) ∅ (SliceAlgebraSanity.atOne_support 1)
    (by decide) (by decide) (by decide)
  ⟨SliceAlgebraSanity.s0, SliceAlgebraSanity.s1, SliceAlgebraSanity.atOne 1, ∅,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

open Classical in
/-- An arrow with coefficient `R_1` on an arc through a slab; its source has Alexander grading one
half. -/
noncomputable def shiftArrow : DAOperations 1 1 ∅ 1 1 ∅ where
  Gen := Bool
  fintype := inferInstance
  left u := if u then SliceAlgebraSanity.s1 else SliceAlgebraSanity.s0
  right _ := SliceAlgebraSanity.s0
  maslov u := if u then -1 else 0
  alexander u := if u then 0 else 1 / 2
  op u as v := if u = false ∧ v = true ∧ as = [] then basisElem shiftUp else 0

/-- An arc may carry an operation of weight one half: its ends then differ by one half in the
Alexander grading. -/
theorem exists_adapted_shift :
    ∃ (X : DAOperations 1 1 ∅ 1 1 ∅) (x y : X.Gen) (b : PureElement 1 1 ∅),
      X.IsAdapted (Sum.elim Sum.inr Sum.inl) ∧ b.left ≠ b.right ∧ coeff (X.op x [] y) b ≠ 0 := by
  have he : boundaryPoints 1 1 = {Sum.inl 1, Sum.inr 1} := by decide
  have hop : ∀ (u v : shiftArrow.Gen) as b, coeff (shiftArrow.op u as v) b ≠ 0 →
      u = false ∧ v = true ∧ as = [] ∧ b = shiftUp := by
    intro (u : Bool) (v : Bool) as b hb
    by_cases hc : u = false ∧ v = true ∧ as = []
    · refine ⟨hc.1, hc.2.1, hc.2.2, by_contra fun hne => hb ?_⟩
      rw [show shiftArrow.op u as v = basisElem shiftUp from if_pos hc]
      exact Finsupp.single_eq_of_ne hne
    · exact absurd (by rw [show shiftArrow.op u as v = 0 from if_neg hc]; rfl) hb
  refine ⟨shiftArrow, false, true, shiftUp,
    ⟨⟨?_, ?_, fun (u : Bool) _ => if u then 0 else 1 / 2, fun _ _ _ => rfl, ?_, ?_⟩,
      fun _ => ⟨1, by simp⟩⟩, by decide, by simp [shiftArrow, coeff, basisElem]⟩
  · intro p hp
    rcases p with t | t <;> simp [boundaryPoints] at hp <;> subst hp <;>
      simp [boundaryPoints, IsUpward]
  · intro u as v b hb
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hop u v as b hb
    simp [shiftArrow, PureElement.maslov, shiftUp]
  · intro (u : Bool)
    rw [he, Finset.sum_pair (by decide)]
    show (if u then (0 : ℚ) else 1 / 2) = _
    cases u <;> norm_num
  · intro u as v b hb p hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hop u v as b hb
    rcases p with t | t <;> simp [boundaryPoints] at hp <;> subst hp <;>
      simp [inputWeight, shiftUp, PureElement.totalWeight, SliceAlgebraSanity.atOne]

/-! ### The box tensor product -/

/-- The generators of a product over `B(0, 0, ∅)` are all pairs and the gradings add. -/
theorem box_gradings :
    let X := arrows 2 (fun _ _ => False) fun i => i.val
    let Y := arrows 3 (fun _ _ => False) fun i => 10 * (i.val : ℤ)
    Fintype.card (X.box Y).Gen = 6 ∧
      ∀ p : (X.box Y).Gen, (X.box Y).maslov p = (p.1.1.val : ℤ) + 10 * (p.1.2.val : ℤ) := by
  refine ⟨?_, fun p => rfl⟩
  show Fintype.card {p : Fin 2 × Fin 3 // pt = pt} = 6
  simp

open Classical in
/-- The zeroth iterate keeps each generator. -/
theorem arrows_multiplicity_nil (n : ℕ) (R : Fin n → Fin n → Prop) (M : Fin n → ℤ) (y z : Fin n) :
    multiplicity (arrows n R M) y [] [] z = if y = z then 1 else 0 :=
  (multiplicity_nil (Y := arrows n R M) y z []).trans (if_congr (and_iff_right rfl) rfl rfl)

open Classical in
/-- Without inputs the multiplicities of one step more are the sums over the arrows out of the
generator. -/
theorem arrows_multiplicity_cons (n : ℕ) (R : Fin n → Fin n → Prop) (M : Fin n → ℤ) (y z : Fin n)
    (b : PureElement 0 0 ∅) (bs : List (PureElement 0 0 ∅)) :
    multiplicity (arrows n R M) y [] (b :: bs) z =
      ∑ w : Fin n, if R y w then multiplicity (arrows n R M) w [] bs z else 0 := by
  obtain rfl := eq_unitPt b
  refine (multiplicity_cons (Y := arrows n R M) y z [] unitPt bs).trans ?_
  refine (Finset.sum_singleton _ 0).trans (Finset.sum_congr rfl ?_)
  intro (w : Fin n) _
  have hop : (arrows n R M).op y [] w = if R y w then e₀ else 0 := if_congr (by simp) rfl rfl
  show coeff ((arrows n R M).op y [] w) unitPt * multiplicity (arrows n R M) w [] bs z = _
  rw [hop]
  split_ifs
  · rw [show coeff e₀ unitPt = 1 from Finsupp.single_eq_same]
    exact one_mul _
  · exact zero_mul _

/-- An arrow of the factor `Y` reaches the product through one operation with one input of `X`,
and the product of the two is defined. -/
theorem box_op :
    let X := arrows 1 (fun _ _ => False) fun _ => 0
    let Y := arrows 2 (fun i j => i = 0 ∧ j = 1) fun i => -(i.val : ℤ)
    X.IsBoxDefined Y ∧
      (X.box Y).op ⟨((0 : Fin 1), (0 : Fin 2)), rfl⟩ [] ⟨((0 : Fin 1), (1 : Fin 2)), rfl⟩ = e₀ := by
  intro X Y
  classical
  refine ⟨fun p as => ⟨2, fun bs hlen _ _ x' => ?_⟩, ?_⟩
  · match bs, hlen with
    | b :: b' :: r, _ => simp [X, arrows]
  · show ∑ᶠ bs, Y.multiplicity (0 : Fin 2) [] bs (1 : Fin 2) • X.op (0 : Fin 1) bs (0 : Fin 1) = e₀
    refine (finsum_eq_single _ [unitPt] fun bs hne => ?_).trans ?_
    · exact smul_eq_zero_of_right _ (by simp [X, arrows, hne])
    · rw [show Y.multiplicity (0 : Fin 2) [] [unitPt] (1 : Fin 2) = 1 by
        erw [arrows_multiplicity_cons]; simp [arrows_multiplicity_nil]]
      exact (one_smul _ _).trans (if_pos (.inr ⟨rfl, rfl⟩))

/-- One generator with an operation for every number of inputs. -/
noncomputable def allInputs : DAOperations 0 0 ∅ 0 0 ∅ where
  Gen := Fin 1
  fintype := inferInstance
  left _ := pt
  right _ := pt
  maslov _ := 0
  alexander _ := 0
  op _ _ _ := e₀

/-- A product that is not defined: `X` has operations with any number of inputs and `Y` has a
loop without input. -/
theorem not_isBoxDefined :
    ¬ allInputs.IsBoxDefined (arrows 1 (fun _ _ => True) fun _ => 0) := by
  intro h
  classical
  obtain ⟨N, hN⟩ := h ⟨((0 : Fin 1), (0 : Fin 1)), rfl⟩ []
  have hp : ∀ n, multiplicity (arrows 1 (fun _ _ => True) fun _ => 0) (0 : Fin 1) []
      (List.replicate n unitPt) (0 : Fin 1) = 1 := by
    intro n
    induction n with
    | zero => exact (arrows_multiplicity_nil 1 _ _ 0 0).trans (if_pos rfl)
    | succ n ih =>
      rw [List.replicate_succ]
      exact (arrows_multiplicity_cons 1 _ _ 0 0 _ _).trans (by simpa using ih)
  exact e₀_ne_zero (hN (List.replicate N unitPt) (List.length_replicate ..).ge (0 : Fin 1)
    (by erw [hp N]; decide) (0 : Fin 1))

/-- Two generators with all four arrows: every generator is joined to each by `2 ^ (n - 1)` runs
of `n` steps without input. -/
noncomputable def doubleLoop : DAOperations 0 0 ∅ 0 0 ∅ := arrows 2 (fun _ _ => True) fun _ => 0

/-- The first of the steps that put out `b :: bs` is an arrow, which reads nothing and leads
anywhere, or it reads one unit and stays. -/
theorem multiplicity_doubleLoop_cons (y z : Fin 2) (as : List (PureElement 0 0 ∅))
    (b : PureElement 0 0 ∅) (bs : List (PureElement 0 0 ∅)) :
    doubleLoop.multiplicity y as (b :: bs) z =
      (doubleLoop.multiplicity (0 : Fin 2) as bs z + doubleLoop.multiplicity (1 : Fin 2) as bs z) +
        if as = [] then 0 else doubleLoop.multiplicity y as.tail bs z := by
  classical
  obtain rfl := eq_unitPt b
  have h0 : ∀ u w : Fin 2, coeff (doubleLoop.op u [] w) unitPt = 1 := fun u w => by
    rw [show doubleLoop.op u [] w = e₀ from if_pos (.inl ⟨rfl, trivial⟩)]
    exact Finsupp.single_eq_same
  cases as with
  | nil =>
    rw [if_pos rfl, add_zero, ← Fin.sum_univ_two fun w => doubleLoop.multiplicity w [] bs z]
    exact (arrows_multiplicity_cons 2 _ _ y z unitPt bs).trans
      (Finset.sum_congr rfl fun w _ => if_pos trivial)
  | cons a l =>
    refine (multiplicity_cons (Y := doubleLoop) y z (a :: l) unitPt bs).trans ?_
    rw [List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_eq_zero, zero_add, if_neg (List.cons_ne_nil _ _), add_comm]
    · congr 1
      · refine (Fin.sum_univ_two _).trans ?_
        rw [List.take_zero, List.drop_zero]
        erw [h0, h0]
        exact congrArg₂ (· + ·) (one_mul _) (one_mul _)
      · refine (Fintype.sum_eq_single (α := Fin 2) y fun w hw => ?_).trans ?_
        · rw [show doubleLoop.op y ((a :: l).take (0 + 1)) w = 0 from
            if_neg fun e => e.elim (fun e => by simp at e) fun e => hw e.2.symm]
          exact zero_mul _
        · rw [show doubleLoop.op y ((a :: l).take (0 + 1)) y = e₀ from
            if_pos (.inr ⟨by simp [eq_unitPt a], rfl⟩)]
          rw [show coeff e₀ unitPt = 1 from Finsupp.single_eq_same]
          exact one_mul _
    · intro j hj
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [show doubleLoop.op y ((a :: l).take (j + 1 + 1)) w = 0 from if_neg fun e => e.elim
        (fun e => by simp at e) fun e => ?_]
      · exact zero_mul _
      · have := congrArg List.length e.1
        simp only [List.length_take, List.length_cons, List.length_nil, Finset.mem_range] at this hj
        omega

/-- Out of the two generators together every long sequence comes an even number of times. -/
theorem multiplicity_doubleLoop_sum (z : Fin 2) (bs : List (PureElement 0 0 ∅)) :
    ∀ as : List (PureElement 0 0 ∅), as.length < bs.length →
      doubleLoop.multiplicity (0 : Fin 2) as bs z + doubleLoop.multiplicity (1 : Fin 2) as bs z =
        0 := by
  induction bs with
  | nil => simp
  | cons b r ih =>
    intro as h
    rw [multiplicity_doubleLoop_cons, multiplicity_doubleLoop_cons, add_add_add_comm,
      ZModModule.add_self, zero_add]
    split_ifs with he
    · exact add_zero _
    · exact ih _ (by cases as <;> simp at h he ⊢; omega)

/-- Runs with two arrows or more cancel in pairs. -/
theorem multiplicity_doubleLoop (y z : Fin 2) (bs : List (PureElement 0 0 ∅)) :
    ∀ as : List (PureElement 0 0 ∅), as.length + 2 ≤ bs.length →
      doubleLoop.multiplicity y as bs z = 0 := by
  induction bs with
  | nil => simp
  | cons b r ih =>
    intro as h
    rw [multiplicity_doubleLoop_cons, multiplicity_doubleLoop_sum z r as (by simp at h; omega),
      zero_add]
    split_ifs with he
    · rfl
    · exact ih _ (by cases as <;> simp at h he ⊢; omega)

/-- Compatibility counts sequences with multiplicity: `X` takes any number of inputs and `Y` has
runs of every length, but those of two arrows or more cancel, so the product is defined, and its
operation between the two generators is the single arrow. -/
theorem isBoxDefined_doubleLoop :
    allInputs.IsBoxDefined doubleLoop ∧
      ∀ p q : (allInputs.box doubleLoop).Gen, p.1.2 ≠ q.1.2 →
        (allInputs.box doubleLoop).op p [] q = e₀ := by
  classical
  refine ⟨fun p as => ⟨as.length + 2, fun bs hlen z hne => absurd
    (multiplicity_doubleLoop p.1.2 z bs as hlen) hne⟩, ?_⟩
  rintro ⟨⟨g, y⟩, hg⟩ ⟨⟨g', z⟩, hg'⟩ hyz
  show ∑ᶠ bs, doubleLoop.multiplicity y [] bs z • allInputs.op g bs g' = e₀
  refine (finsum_eq_single _ [unitPt] fun bs hne => smul_eq_zero_of_left ?_ _).trans ?_
  · match bs with
    | [] => exact (arrows_multiplicity_nil 2 _ _ y z).trans (if_neg hyz)
    | [b] => exact absurd (by rw [eq_unitPt b]) hne
    | b :: b' :: r => exact multiplicity_doubleLoop y z _ [] (by simp)
  · rw [show doubleLoop.multiplicity y [] [unitPt] z = 1 by
      refine (arrows_multiplicity_cons 2 _ _ y z _ _).trans ?_
      refine (Finset.sum_congr rfl fun w _ => (if_pos trivial).trans
        (arrows_multiplicity_nil 2 _ _ w z)).trans ?_
      revert y z; intro (y : Fin 2) _ (z : Fin 2) _ _
      exact (Finset.sum_ite_eq' (Finset.univ : Finset (Fin 2)) z fun _ => (1 : ZMod 2)).trans
        (if_pos (Finset.mem_univ z))]
    exact one_smul _ _

/-- **Operations of bounded length are compatible with every bimodule.** -/
theorem isBoxDefined_of_bounded {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
    (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂) (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (L : ℕ)
    (hL : ∀ x as x', L < as.length → X.op x as x' = 0) : X.IsBoxDefined Y :=
  fun p _ => ⟨L + 1, fun bs hlen _ _ x' => hL p.1.1 bs x' (by omega)⟩

/-- For compatible bimodules every operation of the product is a finite sum. -/
theorem finite_of_isBoxDefined {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
    {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    (h : X.IsBoxDefined Y) (p : (X.box Y).Gen) (as : List (PureElement m₁ k₁ S₁))
    (q : (X.box Y).Gen) :
    (Function.support fun bs => Y.multiplicity p.1.2 as bs q.1.2 • X.op p.1.1 bs q.1.1).Finite :=
  h.finite_support p as q

/-! ### Cancellation -/

/-- The arrows `0 → 1 ← 2 → 3`. -/
def fence (i j : Fin 4) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3)

/-- Cancelling the pair `2 → 1` of the fence leaves the two generators `0` and `3`, and the
zigzag between them becomes an arrow, which the fence itself does not have. -/
theorem cancel_fence :
    let X := arrows 4 fence fun i => -(i.val % 2 : ℤ)
    let P : Fin 4 → Fin 4 → Prop := fun i j => i = 2 ∧ j = 1
    X.op (0 : Fin 4) [] (3 : Fin 4) = 0 ∧
      ∀ g h : (X.cancel P).Gen, g.1 = (0 : Fin 4) → h.1 = (3 : Fin 4) →
        (X.cancel P).op g [] h = e₀ := by
  intro X P
  classical
  refine ⟨by simp [X, arrows, fence], ?_⟩
  rintro ⟨g, hg⟩ ⟨h, hh⟩ rfl rfl
  show ∑ᶠ p : List (List (PureElement 0 0 ∅) × Fin 4 × Fin 4) × List (PureElement 0 0 ∅),
    (if (p.1.map fun s => s.1).flatten ++ p.2 = [] then
      X.zigzag P (0 : Fin 4) p.1 p.2 (3 : Fin 4) else 0) = e₀
  rw [finsum_eq_single _ ([([], 1, 2)], []) fun p hne => ?_]
  · simp [zigzag, reduced, X, P, arrows, fence, e₀_mul]
  · obtain ⟨l, last⟩ := p
    split_ifs with hf
    swap
    · rfl
    obtain ⟨hl, rfl⟩ := List.append_eq_nil_iff.1 hf
    match l with
    | [] => simp [zigzag, reduced, X, P, arrows, fence]
    | [(a, t, s)] =>
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil] at hl
      subst hl
      by_cases hP : s = 2 ∧ t = 1
      · exact absurd (by rw [hP.1, hP.2]) hne
      · simp [zigzag, P, hP]
    | (a, t, s) :: (a', t', s') :: r =>
      simp only [List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at hl
      obtain ⟨rfl, rfl, -⟩ := hl
      by_cases hP : s = 2 ∧ t = 1 ∧ s' = 2 ∧ t' = 1
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hP
        have : reduced X P (2 : Fin 4) [] (1 : Fin 4) = 0 := by
          simp [reduced, X, P, arrows, fence]
          exact ZModModule.add_self _
        simp [zigzag, P, this]
      · simp only [zigzag, P]
        split_ifs <;> simp_all

/-- The arrows `0 → 1 ← 2 → 3 ← 4 → 5`. -/
def longFence (i j : Fin 6) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 3) ∨ (i = 4 ∧ j = 5)

/-- The generators `0, …, 5` with these arrows. -/
noncomputable def longX : DAOperations 0 0 ∅ 0 0 ∅ := arrows 6 longFence fun i => -(i.val % 2 : ℤ)

/-- The pairs `2 → 1` and `4 → 3`. -/
def twoPairs (i j : longX.Gen) : Prop :=
  (i = (2 : Fin 6) ∧ j = (1 : Fin 6)) ∨ (i = (4 : Fin 6) ∧ j = (3 : Fin 6))

theorem reduced_longX (g h : Fin 6) : longX.reduced twoPairs g [] h =
    if (g = 0 ∧ h = 1) ∨ (g = 2 ∧ h = 3) ∨ (g = 4 ∧ h = 5) then e₀ else 0 := by
  classical
  have hs : e₀ + e₀ = 0 := ZModModule.add_self _
  have hx : longX.op g [] h = if longFence g h then e₀ else 0 := by
    refine if_congr ?_ rfl rfl
    simp
  have hp : (if ([] : List (PureElement 0 0 ∅)) = [] ∧ twoPairs g h then
      basisElem (PureElement.idem (longX.left g)) else 0) =
        if (g = 2 ∧ h = 1) ∨ (g = 4 ∧ h = 3) then e₀ else 0 :=
    if_congr (by rw [eq_self_iff_true, true_and]; exact Iff.rfl) rfl rfl
  refine (congrArg₂ (· + ·) hx hp).trans ?_
  simp only [longFence]
  fin_cases g <;> fin_cases h <;> simp [hs]

open Classical in
/-- The zigzags to the last generator: each starts where an arrow leads to the next pair. -/
theorem zigzag_longX (l : List (List (PureElement 0 0 ∅) × Fin 6 × Fin 6)) :
    (l.map fun s => s.1).flatten = [] → ∀ g : Fin 6, longX.zigzag twoPairs g l [] (5 : Fin 6) =
      if (g = 0 ∧ l = [([], 1, 2), ([], 3, 4)]) ∨ (g = 2 ∧ l = [([], 3, 4)]) ∨ (g = 4 ∧ l = [])
        then e₀ else 0 := by
  induction l with
  | nil =>
    intro _ g
    refine (reduced_longX g 5).trans ?_
    simp
  | cons a r ih =>
    obtain ⟨bs, t, s⟩ := a
    intro hl g
    simp only [List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at hl
    obtain ⟨rfl, hl⟩ := hl
    have h1 : longX.zigzag twoPairs g (([], t, s) :: r) [] (5 : Fin 6) =
        if twoPairs s t then
          longX.reduced twoPairs g [] t * longX.zigzag twoPairs s r [] (5 : Fin 6)
        else 0 := rfl
    have h2 : longX.reduced twoPairs g [] t * longX.zigzag twoPairs s r [] (5 : Fin 6) =
        (if (g = 0 ∧ t = 1) ∨ (g = 2 ∧ t = 3) ∨ (g = 4 ∧ t = 5) then e₀ else 0) *
          if (s = 0 ∧ r = [([], 1, 2), ([], 3, 4)]) ∨ (s = 2 ∧ r = [([], 3, 4)]) ∨ (s = 4 ∧ r = [])
            then e₀ else 0 := congrArg₂ (· * ·) (reduced_longX g t) (ih hl s)
    refine h1.trans ((if_congr Iff.rfl h2 rfl).trans ?_)
    by_cases hP : (s = 2 ∧ t = 1) ∨ (s = 4 ∧ t = 3)
    · refine (if_pos hP).trans ?_
      rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hg : g = 0 <;> by_cases hr : r = [([], 3, 4)] <;> simp [hg, hr, e₀_mul]
      · by_cases hg : g = 2 <;> by_cases hr : r = [] <;> simp [hg, hr, e₀_mul]
    · refine (if_neg hP).trans (if_neg ?_).symm
      rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩)
      · simp at h; exact hP (Or.inl ⟨h.1.2, h.1.1⟩)
      · simp at h; exact hP (Or.inr ⟨h.1.2, h.1.1⟩)
      · exact List.cons_ne_nil _ _ h

/-- Two pairs cancelled at once: the arrow from `0` to `5` that is left runs through both. -/
theorem cancel_twoPairs : ∀ g h : (longX.cancel twoPairs).Gen,
    g.1 = (0 : Fin 6) → h.1 = (5 : Fin 6) → (longX.cancel twoPairs).op g [] h = e₀ := by
  classical
  rintro ⟨g, hg⟩ ⟨h, hh⟩ rfl rfl
  refine (finsum_eq_single _ ([([], (1 : Fin 6), (2 : Fin 6)), ([], (3 : Fin 6), (4 : Fin 6))], [])
    fun p hne => ?_).trans ?_
  · split_ifs with hf
    · obtain ⟨hl, h0⟩ := List.append_eq_nil_iff.1 hf
      rw [h0]
      refine (zigzag_longX p.1 hl 0).trans (if_neg ?_)
      rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact hne (Prod.ext h h0)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · rfl
  · refine (if_pos rfl).trans ((zigzag_longX _ rfl 0).trans (if_pos ?_))
    simp

/-! ### Order -/

open SliceAlgebraSanity (s0 s1 r1 l1 u0) in
open Classical in
/-- One generator that reads `R_1` and then `L_1`. -/
noncomputable def readsRL : DAOperations 0 0 ∅ 1 1 {1} where
  Gen := Fin 1
  fintype := inferInstance
  left _ := pt
  right _ := s0
  maslov _ := 0
  alexander _ := 0
  op _ as _ := if as = [r1, l1] then e₀ else 0

open SliceAlgebraSanity (s0 s1 r1 l1) in
open Classical in
/-- The path `0 → 1 → 2` with the coefficients `R_1` and `L_1`. -/
noncomputable def pathRL : DAOperations 1 1 {1} 0 0 ∅ where
  Gen := Fin 3
  fintype := inferInstance
  left i := if i = 1 then s1 else s0
  right _ := pt
  maslov _ := 0
  alexander _ := 0
  op i as j :=
    if as = [] ∧ i = 0 ∧ j = 1 then basisElem r1
    else if as = [] ∧ i = 1 ∧ j = 2 then basisElem l1 else 0

/-- The outputs of the steps are fed in the order in which they are made. -/
theorem box_order :
    (readsRL.box pathRL).op ⟨((0 : Fin 1), (0 : Fin 3)), rfl⟩ []
      ⟨((0 : Fin 1), (2 : Fin 3)), rfl⟩ = e₀ := by
  classical
  show ∑ᶠ bs, pathRL.multiplicity (0 : Fin 3) [] bs (2 : Fin 3) •
    readsRL.op (0 : Fin 1) bs (0 : Fin 1) = e₀
  refine (finsum_eq_single _ [SliceAlgebraSanity.r1, SliceAlgebraSanity.l1] fun bs hne =>
    smul_eq_zero_of_right _ (if_neg hne)).trans ?_
  simp [multiplicity_cons, multiplicity_nil, pathRL, coeff, basisElem, Fin.sum_univ_three]
  exact one_smul _ _

open SliceAlgebraSanity (s0 s1 r1 l1) in
open Classical in
/-- The fence `0 → 1 ← 2 → 3` with the coefficients `R_1`, one and `L_1`. -/
noncomputable def fenceRL : DAOperations 1 1 {1} 0 0 ∅ where
  Gen := Fin 4
  fintype := inferInstance
  left i := if i = 1 ∨ i = 2 then s1 else s0
  right _ := pt
  maslov _ := 0
  alexander _ := 0
  op i as j :=
    if as = [] ∧ i = 0 ∧ j = 1 then basisElem r1
    else if as = [] ∧ i = 2 ∧ j = 1 then basisElem (PureElement.idem s1)
    else if as = [] ∧ i = 2 ∧ j = 3 then basisElem l1 else 0

/-- Along a zigzag the coefficients multiply from the left: `R_1 L_1 = U_1` at `{0}`. -/
theorem zigzag_order :
    fenceRL.zigzag (fun i j : Fin 4 => i = 2 ∧ j = 1) (0 : Fin 4)
      [([], (1 : Fin 4), (2 : Fin 4))] [] (3 : Fin 4) = basisElem SliceAlgebraSanity.u0 := by
  classical
  rw [← SliceAlgebraSanity.basisElem_mul SliceAlgebraSanity.r1 SliceAlgebraSanity.l1
    SliceAlgebraSanity.u0 rfl (by decide) rfl rfl (fun t => by
      simp [SliceAlgebraSanity.r1, SliceAlgebraSanity.l1, SliceAlgebraSanity.u0,
        SliceAlgebraSanity.elem, SliceAlgebraSanity.atOne]; split <;> rfl) rfl]
  simp [zigzag, reduced, fenceRL]

/-- The bimodule of the empty slab on the left is neutral for the Alexander grading. -/
theorem empty_box_alexander :
    ∀ (X : DAOperations 0 0 ∅ 0 0 ∅) (p : (DAOperations.empty.box X).Gen),
      (DAOperations.empty.box X).alexander p = X.alexander p.1.2 :=
  fun _ _ => zero_add _

/-- A generator of Maslov grading five beside a pair `1 → 2` of gradings one and zero. -/
noncomputable def lonelyPair : DAOperations 0 0 ∅ 0 0 ∅ :=
  arrows 3 (fun i j => i = 1 ∧ j = 2) ![5, 1, 0]

/-- The pair of the two joined generators. -/
def joined (i j : Fin 3) : Prop := i = 1 ∧ j = 2

theorem isUnpaired_joined_iff (g : Fin 3) :
    IsUnpaired (X := lonelyPair) joined g ↔ g = 0 := by
  constructor
  · intro h
    by_contra hne
    rcases (by omega : g.val = 1 ∨ g.val = 2) with e | e
    · exact (h (2 : Fin 3)).1 ⟨Fin.ext e, rfl⟩
    · exact (h (1 : Fin 3)).2 ⟨rfl, Fin.ext e⟩
  · rintro rfl k
    exact ⟨fun e => Fin.zero_ne_one e.1, fun e => absurd e.2 (by decide)⟩

open Classical in
/-- Cancelling both ends of the arrow leaves a single generator. -/
theorem cancel_joined_card : Fintype.card (lonelyPair.cancel joined).Gen = 1 :=
  Fintype.card_eq_one_iff.2 ⟨⟨(0 : Fin 3), (isUnpaired_joined_iff 0).2 rfl⟩,
    fun g => Subtype.ext ((isUnpaired_joined_iff g.1).1 g.2)⟩

/-- The generator that is left lies in Maslov grading five, as before cancelling. -/
theorem cancel_joined_maslov :
    ∀ g : (lonelyPair.cancel joined).Gen, (lonelyPair.cancel joined).maslov g = 5 := fun g => by
  show ![(5 : ℤ), 1, 0] g.1 = 5
  rw [(isUnpaired_joined_iff g.1).1 g.2]
  rfl

/-! ### Numbers of occupied intervals -/

section Occupied

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}

/-- A crossing has as many occupied intervals above as below it, a maximum has one more below it and
a minimum one more above it.  Without incoming points half as many intervals are occupied as there
are points. -/
theorem allowsOccupied_rows {m k k' c : ℕ} (f : ℕ → ℕ) (hc : 1 ≤ c) (hcm : c ≤ m + 1) :
    (AllowsOccupied m k' m k (crossingArcs c) ↔ k' = k ∧ k ≤ m + 1) ∧
      (AllowsOccupied (m + 2) k' m k (maximumArcs c) ↔ k' = k + 1 ∧ k ≤ m + 1) ∧
      (AllowsOccupied m k' (m + 2) k (minimumArcs c) ↔ k = k' + 1 ∧ k ≤ m + 2) ∧
      (AllowsOccupied m k 0 0 (Sum.map f id) ↔ 2 * k = m) :=
  ⟨allowsOccupied_crossingArcs, allowsOccupied_maximumArcs hc hcm,
    allowsOccupied_minimumArcs (m := m + 2) hc (by omega), allowsOccupied_pairs⟩

/-- A line with one point has two intervals, and a straight arc between two such lines allows any
number of them to be occupied, the same on both. -/
theorem allowsOccupied_straight :
    ∀ k₂ k₁ : ℕ, AllowsOccupied 1 k₂ 1 k₁ (Sum.elim Sum.inr Sum.inl) ↔ k₂ = k₁ ∧ k₁ ≤ 2 :=
  fun _ _ => allowsOccupied_across (f := fun t => t) (g := fun t => t)

open Classical in
/-- One generator with the two given states, and no operation but that of the unit. -/
noncomputable def point (S₂ S₁ : Finset ℕ) (x : IdemState m₂ k₂) (y : IdemState m₁ k₁) :
    DAOperations m₂ k₂ S₂ m₁ k₁ S₁ where
  Gen := Unit
  fintype := inferInstance
  left _ := x
  right _ := y
  maslov _ := 0
  alexander _ := 0
  op _ as _ := if as = [PureElement.idem y] then basisElem (PureElement.idem x) else 0

/-- Its only operation reads a unit and returns one. -/
theorem point_op (x : IdemState m₂ k₂) (y : IdemState m₁ k₁) {u v : Unit}
    {as : List (PureElement m₁ k₁ S₁)} {b : PureElement m₂ k₂ S₂}
    (h : coeff ((point S₂ S₁ x y).op u as v) b ≠ 0) :
    as = [PureElement.idem y] ∧ b = PureElement.idem x := by
  classical
  by_cases ha : as = [PureElement.idem y]
  · refine ⟨ha, by_contra fun hb => h ?_⟩
    rw [show (point S₂ S₁ x y).op u as v = basisElem (PureElement.idem x) from if_pos ha]
    exact Finsupp.single_eq_of_ne hb
  · exact absurd (by rw [show (point S₂ S₁ x y).op u as v = 0 from if_neg ha]; rfl) h

/-- A derivative contains no idempotent, and neither does a product of other elements. -/
theorem extend_idem {m k : ℕ} {S : Finset ℕ} {V : Type*} [AddCommGroup V] [Module SliceField V]
    (y : IdemState m k) (f : PureElement m k S → V) (hf : ∀ p, p ≠ PureElement.idem y → f p = 0)
    (a b : PureElement m k S) :
    extend f (differential (basisElem a)) = 0 ∧
      (¬ (a = PureElement.idem y ∧ b = PureElement.idem y) →
        extend f (basisElem a * basisElem b) = 0) := by
  constructor
  · rw [differential_basisElem, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    cases hd : PureElement.deriv j a with
    | none => simp [ofOption]
    | some u =>
      rw [ofOption, extend_basisElem]
      refine hf u fun e => ?_
      have hw : u.weight j ≠ 0 := by
        unfold PureElement.deriv PureElement.ofData at hd
        rw [if_pos hj] at hd
        split at hd <;> cases hd
        simp [SlicePure.raise]
      exact hw (by rw [e]; rfl)
  · intro hab
    rw [mul_def, mulHom_basisElem]
    cases hd : PureElement.mul a b with
    | none => simp [ofOption]
    | some u =>
      rw [ofOption, extend_basisElem]
      refine hf u fun e => hab ?_
      obtain ⟨h1, -, h3, h4, h5, h6⟩ := PureElement.of_mul_eq_some hd
      subst e
      have hw : ∀ t, a.weight t = 0 ∧ b.weight t = 0 := fun t => by
        have := congrFun h5 t
        simp only [PureElement.idem] at this
        omega
      have hg : a.gens = ∅ ∧ b.gens = ∅ := Finset.union_eq_empty.1 h6.symm
      have hs : a.left = a.right := Subtype.ext (eq_of_countFrom_eq fun t => by
        have := a.min_le t
        rw [(hw t).1] at this
        obtain ⟨_, _⟩ := abs_le.1 this
        omega)
      exact ⟨PureElement.ext h3.symm (hs ▸ h3.symm) (funext fun t => (hw t).1) hg.1,
        PureElement.ext (h1 ▸ hs ▸ h3.symm) h4.symm (funext fun t => (hw t).2) hg.2⟩

/-- One generator with no operation but that of the unit is a type DA bimodule. -/
theorem point_isDABimodule (x : IdemState m₂ k₂) (y : IdemState m₁ k₁) :
    (point S₂ S₁ x y).IsDABimodule := by
  classical
  let X := point S₂ S₁ x y
  have h0 : ∀ u v, X.op u [] v = 0 := by simp [X, point]
  have h1 : ∀ u v, X.op u [PureElement.idem y] v = basisElem (PureElement.idem x) :=
    fun _ _ => if_pos rfl
  have h1' : ∀ u v (a : PureElement m₁ k₁ S₁), a ≠ PureElement.idem y → X.op u [a] v = 0 :=
    fun _ _ a ha => if_neg (by simpa using ha)
  have h2 : ∀ u (l : List (PureElement m₁ k₁ S₁)) v, 2 ≤ l.length → X.op u l v = 0 :=
    fun _ l _ hl => if_neg fun e => by simp [e] at hl
  have hs : ∀ (f : X.Gen → SliceAlgebra m₂ k₂ S₂) u, ∑ z, f z = f u :=
    fun f u => Fintype.sum_eq_single u fun z h => absurd rfl h
  have hm : basisElem (PureElement.idem x) * basisElem (PureElement.idem x) =
      (basisElem (PureElement.idem x) : SliceAlgebra m₂ k₂ S₂) :=
    SliceAlgebraSanity.basisElem_mul _ _ _ rfl (Finset.disjoint_empty_left _) rfl rfl
      (fun _ => rfl) rfl
  refine ⟨fun u as v b h => ?_, fun u as v h => ?_, fun u => h1 u u, fun u v h => absurd rfl h,
    fun u as v h _ => h2 u as v h, fun u as v b h => ?_, fun u as v b h => ?_, fun u as v => ?_⟩
  · obtain ⟨-, rfl⟩ := point_op x y h
    exact ⟨rfl, rfl⟩
  · obtain rfl : as = [PureElement.idem y] := by_contra fun hn => h (if_neg hn)
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := point_op x y h
    simp [PureElement.maslov, PureElement.idem, PureElement.totalWeight, point]
  · obtain ⟨rfl, rfl⟩ := point_op x y h
    simp [PureElement.alexander, PureElement.idem, PureElement.totalWeight, point]
  · change X.relation u as v = 0
    match as with
    | [] => rw [relation_nil, hs _ u, h0, map_zero, h0, zero_mul, zero_add]
    | [a] =>
      rw [relation_single, hs _ u, hs _ u, (extend_idem y _ (h1' u v) a a).1, h0, h0, zero_mul,
        mul_zero]
      by_cases ha : a = PureElement.idem y
      · rw [ha, h1, differential_basisElem]
        simp [PureElement.idem]
      · simp [h1' u v a ha]
    | [a, b] =>
      rw [relation_pair, hs _ u, hs _ u, hs _ u, h2 _ [a, b] _ le_rfl, h0, h0,
        (extend_idem y (fun p => X.op u [p, b] v) (fun p _ => h2 _ _ _ le_rfl) a a).1,
        (extend_idem y (fun p => X.op u [a, p] v) (fun p _ => h2 _ _ _ le_rfl) b b).1]
      by_cases hab : a = PureElement.idem y ∧ b = PureElement.idem y
      · rw [hab.1, hab.2, SliceAlgebraSanity.basisElem_mul _ _ (PureElement.idem y) rfl
          (Finset.disjoint_empty_left _) rfl rfl (fun _ => rfl) rfl, extend_basisElem, h1, h1, hm]
        simpa using ZModModule.add_self _
      · rw [(extend_idem y _ (h1' u v) a b).2 hab]
        rcases not_and_or.1 hab with h | h <;> simp [h1' _ _ _ h]
    | a :: b :: c :: r => exact relation_eq_zero_of_long _ 2 h2 u _ v (by simp) (by simp)

/-- Operations that only read and return units are graded by every one-manifold. -/
theorem isGradedBy_of_units (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (hX : X.IsDABimodule)
    (h : ∀ u as v b, coeff (X.op u as v) b ≠ 0 →
      (∃ y, as = [PureElement.idem y]) ∧ ∃ x, b = PureElement.idem x)
    (h0 : ∀ u, X.alexander u = 0) {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W) :
    X.IsGradedBy W := by
  refine ⟨hW, hX.maslov_op, fun _ _ => 0, fun _ _ _ => rfl, fun u => by simp [h0],
    fun u as v b hb p _ => ?_⟩
  obtain ⟨⟨y, rfl⟩, x, rfl⟩ := h u as v b hb
  have hy : inputWeight [(PureElement.idem y : PureElement m₁ k₁ S₁)] = 0 := rfl
  have hx : (PureElement.idem x : PureElement m₂ k₂ S₂).totalWeight = 0 := rfl
  rcases p with t | t <;> simp [hx, hy]

/-- It is graded by every one-manifold. -/
theorem point_isGradedBy (x : IdemState m₂ k₂) (y : IdemState m₁ k₁) {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W) : (point S₂ S₁ x y).IsGradedBy W :=
  isGradedBy_of_units _ (point_isDABimodule x y)
    (fun _ _ _ _ hb => ⟨⟨_, (point_op x y hb).1⟩, _, (point_op x y hb).2⟩) (fun _ => rfl) hW

/-- It is adapted to the one-manifolds that allow its numbers of occupied intervals. -/
theorem point_isAdapted_iff (x : IdemState m₂ k₂) (y : IdemState m₁ k₁) {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W) :
    (point S₂ S₁ x y).IsAdapted W ↔ AllowsOccupied m₂ k₂ m₁ k₁ W :=
  ⟨fun h => h.2 ⟨()⟩, fun h => ⟨point_isGradedBy x y hW, fun _ => h⟩⟩

instance decidableIsUpward (S₂ S₁ : Finset ℕ) : DecidablePred (IsUpward S₂ S₁)
  | .inl t => inferInstanceAs (Decidable (t ∈ S₂))
  | .inr t => inferInstanceAs (Decidable (t ∈ S₁))

theorem isOrientedMatching_cap : IsOrientedMatching 2 {1} 0 ∅ (maximumArcs 1) := by
  unfold IsOrientedMatching
  decide

/-- Over a single arc with both ends on the outgoing line, the outgoing algebra has one or two
occupied intervals and the incoming one has one fewer. -/
theorem point_isAdapted_cap (x : IdemState 2 k₂) (y : IdemState 0 k₁) :
    (point {1} ∅ x y).IsAdapted (maximumArcs 1) ↔ k₂ = 1 ∧ k₁ = 0 ∨ k₂ = 2 ∧ k₁ = 1 := by
  have h := y.le_add_one
  rw [point_isAdapted_iff x y isOrientedMatching_cap, allowsOccupied_maximumArcs le_rfl le_rfl]
  omega

/-- The numbers count: over the algebra of two points without an occupied interval there is a type
DA bimodule with one generator that is graded by the arc, but it is not adapted to it. -/
theorem not_isAdapted_unoccupied (e : IdemState 2 0) :
    (point {1} ∅ e pt).IsDABimodule ∧ (point {1} ∅ e pt).IsGradedBy (maximumArcs 1) ∧
      ¬ (point {1} ∅ e pt).IsAdapted (maximumArcs 1) :=
  ⟨point_isDABimodule e pt, point_isGradedBy e pt isOrientedMatching_cap, fun h => by
    simpa using (point_isAdapted_cap e pt).1 h⟩

/-- The product of two such bimodules with a common state is defined and is of this kind. -/
theorem box_point (z : IdemState m₃ k₃) (x : IdemState m₂ k₂) (y : IdemState m₁ k₁)
    {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hW : IsOrientedMatching m₃ S₃ m₁ S₁ W) :
    (point S₃ S₂ z x).IsBoxDefined (point S₂ S₁ x y) ∧
      Nonempty ((point S₃ S₂ z x).box (point S₂ S₁ x y)).Gen ∧
        ((point S₃ S₂ z x).box (point S₂ S₁ x y)).IsDABimodule ∧
          ((point S₃ S₂ z x).box (point S₂ S₁ x y)).IsGradedBy W := by
  classical
  have hs : Settled (point S₃ S₂ z x) (point S₂ S₁ x y) :=
    settled_of_length 1 fun _ as _ h => if_neg fun e => by simp [e] at h
  have hB := hs.isDABimodule_box (point_isDABimodule z x) (point_isDABimodule x y)
  refine ⟨hs.isBoxDefined, ⟨⟨((), ()), rfl⟩⟩, hB,
    isGradedBy_of_units _ hB (fun p as q c hc => ?_) (fun _ => add_zero _) hW⟩
  obtain ⟨steps, rfl, hp, hx⟩ := exists_steps_of_box hc
  obtain ⟨ho, rfl⟩ := point_op z x hx
  obtain ⟨⟨as, b, w⟩, rfl, hb⟩ := List.map_eq_singleton_iff.1 ho
  obtain ⟨rfl, -⟩ := point_op x y (left_ne_zero_of_mul hp)
  exact ⟨⟨y, rfl⟩, z, rfl⟩

/-- The one-manifold of a maximum above a minimum beside it, which is the union of those of the two
rows: the two points of either line are joined. -/
def besideArcs : ℕ ⊕ ℕ → ℕ ⊕ ℕ := Sum.elim (fun t => .inl (3 - t)) fun t => .inr (3 - t)

theorem isOrientedMatching_besideArcs : IsOrientedMatching 2 {1} 2 {1} besideArcs := by
  unfold IsOrientedMatching
  decide

/-- Over these two arcs both algebras have one or two of their three intervals occupied. -/
theorem point_isAdapted_beside (x : IdemState 2 k₂) (y : IdemState 2 k₁) :
    (point {1} {1} x y).IsAdapted besideArcs ↔ k₂ = k₁ ∧ 1 ≤ k₁ ∧ k₁ ≤ 2 := by
  rw [point_isAdapted_iff x y isOrientedMatching_besideArcs]
  simp only [AllowsOccupied, besideArcs, Sum.elim_inl, Sum.elim_inr]
  simp
  constructor
  · rintro ⟨s, hs, h, h'⟩
    omega
  · exact fun h => ⟨k₁ - 1, by omega⟩

/-- A product of adapted bimodules is graded by the union of their one-manifolds, but need not be
adapted to it: here a minimum below a maximum beside it, with one occupied interval in between, has
none on the outer lines. -/
theorem not_isAdapted_box (e : IdemState 2 0) (x : IdemState 4 1) :
    (point {1} {1, 3} e x).IsAdapted (minimumArcs 1) ∧
      (point {1, 3} {1} x e).IsAdapted (maximumArcs 3) ∧
        ((point {1} {1, 3} e x).box (point {1, 3} {1} x e)).IsGradedBy besideArcs ∧
          ¬ ((point {1} {1, 3} e x).box (point {1, 3} {1} x e)).IsAdapted besideArcs := by
  obtain ⟨-, h2, -, h4⟩ := box_point e x e isOrientedMatching_besideArcs
  refine ⟨(point_isAdapted_iff e x (by unfold IsOrientedMatching; decide)).2
      ((allowsOccupied_minimumArcs (m := 4) le_rfl (by omega)).2 ⟨rfl, by omega⟩),
    (point_isAdapted_iff x e (by unfold IsOrientedMatching; decide)).2
      ((allowsOccupied_maximumArcs (by omega) le_rfl).2 ⟨rfl, by omega⟩), h4, fun h => ?_⟩
  obtain ⟨s, -, hs, -⟩ := h.2 h2
  simp [besideArcs] at hs

/-! ### The notion of the source -/

/-- **The notion of the source.**  A bimodule with a generator is adapted to `W` exactly if it is
adapted, in the words of the source, to oriented intervals whose ends `W` exchanges. -/
theorem exists_isAdaptedTo_iff (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (hX : Nonempty X.Gen)
    (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) :
    (∃ V : OrientedIntervals m₂ m₁, V.Joins W ∧ X.IsAdaptedTo V) ↔ X.IsAdapted W :=
  (X.isAdapted_iff_exists_intervals hX W).symm

/-- The bimodules of a crossing and of a maximum are adapted in the words of the source. -/
theorem exists_isAdaptedTo_rows {m k c : ℕ} {S : Finset ℕ} {up : Bool} (hk : k ≤ m + 1)
    (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) :
    (c + 1 ≤ m → ∃ V : OrientedIntervals m m, V.Joins (crossingArcs c) ∧
      (positiveCrossing m k S c).IsAdaptedTo V) ∧
    (c ≤ m + 1 → ∃ V : OrientedIntervals (m + 2) m, V.Joins (maximumArcs c) ∧
      (maximum m k S c up).IsAdaptedTo V) :=
  ⟨fun h => exists_isAdaptedTo (positiveCrossing_isGradedBy hc h)
      (allowsOccupied_crossingArcs.2 ⟨rfl, hk⟩),
    fun h => exists_isAdaptedTo (maximum_isGradedBy hS hc h)
      ((allowsOccupied_maximumArcs hc h).2 ⟨rfl, hk⟩)⟩

end Occupied

/-! ### Products, identities and cancellation in general -/

/-- Over every slice algebra the identity bimodule, with one generator for each state and no
operation but returning its one input, is a type DA bimodule adapted to the straight arcs. -/
theorem exists_identity_isDABimodule (m k : ℕ) (S : Finset ℕ) :
    ∃ (X : DAOperations m k S m k S) (e : IdemState m k ≃ X.Gen),
      X.IsDABimodule ∧ X.IsAdapted Sum.swap ∧
      (∀ x, X.left (e x) = x ∧ X.right (e x) = x) ∧
      (∀ a : PureElement m k S, X.op (e a.left) [a] (e a.right) = basisElem a) ∧
      ∀ x as y, as.length ≠ 1 → X.op x as y = 0 :=
  ⟨straight m k S, Equiv.refl _, straight_isDABimodule,
    ⟨straight_isGradedBy, fun ⟨x⟩ => allowsOccupied_across.2 ⟨rfl, IdemState.le_add_one x⟩⟩,
    fun _ => ⟨rfl, rfl⟩, fun _ => if_pos ⟨rfl, rfl⟩,
    fun _ _ _ h => straight_op_of_length h _ _⟩

/-- The identity bimodule of `B(2, 1, {1})` is a type DA bimodule that returns `C_1`. -/
theorem straight_two_isDABimodule :
    (straight 2 1 {1}).IsDABimodule ∧
      (straight 2 1 {1}).op q0 [capC] q0 = basisElem capC ∧
        basisElem capC ≠ (0 : SliceAlgebra 2 1 {1}) :=
  ⟨straight_isDABimodule, (straight_op_single q0 q0 capC).trans (if_pos ⟨rfl, rfl⟩),
    SliceAlgebraSanity.basisElem_ne_zero _⟩

/-- The identity bimodule is neutral for the box product. -/
theorem straight_box_isRelabelledTo {m k m' k' : ℕ} {S S' : Finset ℕ}
    (A : DAOperations m k S m' k' S') (hA : A.IsDABimodule) :
    ((straight m k S).box A).IsRelabelledTo A :=
  straight_box hA

/-- The bimodule of a positive crossing is a type DA bimodule adapted to its two crossing arcs and
the straight ones. -/
theorem positiveCrossing_isDABimodule_isAdapted {m k i : ℕ} {S : Finset ℕ} (hi : 1 ≤ i)
    (him : i + 1 ≤ m) :
    (positiveCrossing m k S i).IsDABimodule ∧
      (positiveCrossing m k S i).IsAdapted (crossingArcs i) :=
  ⟨positiveCrossing_isDABimodule, positiveCrossing_isAdapted hi him⟩

/-- The bimodule of a maximum is a type DA bimodule adapted to a one-manifold with a cap. -/
theorem maximum_isDABimodule_isAdapted {m k c : ℕ} {S : Finset ℕ} {up : Bool}
    (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hcm : c ≤ m + 1) :
    (maximum m k S c up).IsDABimodule ∧ (maximum m k S c up).IsAdapted (maximumArcs c) :=
  ⟨maximum_isDABimodule hS hc hcm, maximum_isAdapted hS hc hcm⟩

/-- The numbers of occupied intervals may be read off across arcs that run from line to line. -/
theorem allowsOccupied_through {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
    {WX WY : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hX : IsOrientedMatching m₃ S₃ m₂ S₂ WX)
    (hY : IsOrientedMatching m₂ S₂ m₁ S₁ WY) (hr : RunsThrough m₂ m₁ WY)
    (h : AllowsOccupied m₃ k₃ m₂ k₂ WX) (h' : AllowsOccupied m₂ k₂ m₁ k₁ WY) :
    AllowsOccupied m₃ k₃ m₁ k₁ (throughArcs WX WY) := by
  obtain ⟨s, hs, e₃, e₂⟩ := h
  obtain ⟨s', -, e₂', e₁⟩ := h'
  have hl : ∀ p ∈ boundaryPoints m₃ m₁,
      (throughArcs WX WY p).isLeft = (WX (pullPoint WY p)).isLeft := fun p hp =>
    (pushPoint_spec (S₃ := S₃) hY hr (hX _ (pullPoint_spec hY hr hp).1).1).2.2.1
  have hsum : ∀ f : ℕ ⊕ ℕ → ℕ,
      ∑ p ∈ boundaryPoints m₃ m₁, f (pullPoint WY p) = ∑ q ∈ boundaryPoints m₃ m₂, f q := fun f =>
    Finset.sum_nbij' (pullPoint WY) (pushPoint WY) (fun p hp => (pullPoint_spec hY hr hp).1)
      (fun q hq => (pushPoint_spec (S₃ := S₃) hY hr hq).1)
      (fun p hp => (pullPoint_spec hY hr hp).2)
      (fun q hq => (pushPoint_spec (S₃ := S₃) hY hr hq).2.1) fun _ _ => rfl
  have h0 : k₁ = k₂ := by
    rw [Finset.filter_false_of_mem fun t ht => by obtain ⟨u, hu⟩ := hr.1 t ht; simp [hu]] at e₂'
    rw [Finset.filter_false_of_mem fun t ht => by obtain ⟨u, hu⟩ := hr.2 t ht; simp [hu]] at e₁
    omega
  have h1 := hsum fun q => if q.isRight ∧ (WX q).isRight then 1 else 0
  rw [boundaryPoints, boundaryPoints, Finset.sum_disjSum, Finset.sum_disjSum] at h1
  simp only [pullPoint, Sum.elim_inl, Sum.elim_inr, Sum.isRight_inl, Sum.isRight_inr, true_and,
    Bool.false_eq_true, false_and, if_false, Finset.sum_const_zero, zero_add,
    ← Finset.card_filter] at h1
  have hR : ∀ p ∈ boundaryPoints m₃ m₁,
      (throughArcs WX WY p).isRight = (WX (pullPoint WY p)).isRight := fun p hp => by
    simpa using congrArg Bool.not (hl p hp)
  have c₁ : ∀ t ∈ Finset.Icc 1 m₃, (throughArcs WX WY (.inl t)).isRight = (WX (.inl t)).isRight ∧
      (throughArcs WX WY (.inl t)).isLeft = (WX (.inl t)).isLeft := fun t ht =>
    ⟨hR _ (Finset.inl_mem_disjSum.2 ht), hl _ (Finset.inl_mem_disjSum.2 ht)⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · rwa [Finset.filter_congr fun t ht => by rw [(c₁ t ht).1]]
  · rwa [Finset.filter_congr fun t ht => by rw [(c₁ t ht).2]]
  · rw [h0, e₂, ← h1]
    refine congrArg (2 * s + ·) (congrArg Finset.card (Finset.filter_congr fun t ht => ?_))
    rw [hR _ (Finset.inr_mem_disjSum.2 ht)]
    rfl

/-- When every arc of `Y` runs from one line to the other, the box product with `Y` is defined and
is an adapted type DA bimodule. -/
theorem box_isDABimodule_isAdapted {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
    (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂) (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)
    (WX WY : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (hX : X.IsDABimodule) (hY : Y.IsDABimodule)
    (hXW : X.IsAdapted WX) (hYW : Y.IsAdapted WY) (hr : RunsThrough m₂ m₁ WY) :
    X.IsBoxDefined Y ∧ (X.box Y).IsDABimodule ∧
      (X.box Y).IsAdapted (throughArcs WX WY) :=
  have hs : Settled X Y := settled_of_through hY hYW.1 hr
  ⟨hs.isBoxDefined, hs.isDABimodule_box hX hY,
    isGradedBy_box_of_through hXW.1 hYW.1 hr (hs.isDABimodule_box hX hY), fun ⟨g⟩ =>
      allowsOccupied_through hXW.1.1 hYW.1.1 hr (hXW.2 ⟨g.1.1⟩) (hYW.2 ⟨g.1.2⟩)⟩

/-- Box products associate: here the outer factor has operations of bounded length and the arcs of
the inner one run from one line to the other. -/
theorem box_associative {m₄ k₄ m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₄ S₃ S₂ S₁ : Finset ℕ}
    (X : DAOperations m₄ k₄ S₄ m₃ k₃ S₃) (P : DAOperations m₃ k₃ S₃ m₂ k₂ S₂)
    (A : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (L : ℕ) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ)
    (hL : ∀ g as g', L < as.length → X.op g as g' = 0) (hX : X.IsDABimodule)
    (hP : P.IsDABimodule) (hA : A.IsDABimodule) (hAW : A.IsAdapted W)
    (hr : RunsThrough m₂ m₁ W) :
    ((X.box P).box A).IsRelabelledTo (X.box (P.box A)) :=
  box_assoc_of_length L hL hX hP hA (settled_of_through hA hAW.1 hr)
    (settled_of_through hA hAW.1 hr)

/-- Cancelling no pair keeps every generator and every operation. -/
theorem cancel_nothing {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}
    (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    ∃ e : (X.cancel fun _ _ => False).Gen ≃ X.Gen, ∀ g as h,
      (X.cancel fun _ _ => False).op g as h = X.op (e g) as (e h) := by
  classical
  refine ⟨Equiv.subtypeUnivEquiv fun _ _ => ⟨id, id⟩, fun g as h => ?_⟩
  refine (finsum_eq_single _ ([], as) fun p hne => ?_).trans ?_
  · obtain ⟨_ | ⟨⟨bs, t, s⟩, r⟩, last⟩ := p
    · split_ifs with he
      · exact absurd (congrArg (Prod.mk []) he) hne
      · rfl
    · simp [zigzag]
  · simp [zigzag, reduced, Equiv.subtypeUnivEquiv]; rfl

/-- Cancelling an arrow with coefficient one in a type DA bimodule leaves a type DA bimodule,
adapted to the same one-manifold. -/
theorem cancel_arrow_isDABimodule_isAdapted {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}
    (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (s t : X.Gen)
    (hX : X.IsDABimodule) (hW : X.IsAdapted W) (hst : s ≠ t)
    (hop : X.op s [] t = basisElem (PureElement.idem (X.left s))) :
    (X.cancel fun u v => u = s ∧ v = t).IsDABimodule ∧
      (X.cancel fun u v => u = s ∧ v = t).IsAdapted W := by
  classical
  have hP : X.IsCancellable fun u v => u = s ∧ v = t :=
    { target_unique := fun a b => a.2.trans b.2.symm
      source_unique := fun a b => a.1.trans b.1.symm
      disjoint := fun a b => hst (b.1.symm.trans a.2)
      arrow := fun a => by
        rw [a.1, a.2, hop]
        simp [coeff, basisElem]
      ranked := ⟨fun _ => 0, fun {_ _ _ _} a b h => absurd (by
        rw [a.1, b.2, reduced, if_pos ⟨rfl, rfl, rfl⟩, hop]
        exact ZModModule.add_self _) h⟩ }
  exact ⟨hP.isDABimodule_cancel hX, hP.isGradedBy_cancel hX hW.1, fun ⟨g⟩ => hW.2 ⟨g.1⟩⟩

/-! ### Homomorphisms, complexes and the corners of a crossing -/

section Morphism

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- The operations `[φ]` of a map between two slice algebras: one generator for each incoming state,
and the map applied to one input. -/
noncomputable abbrev ofMap (φ : SliceAlgebra m₁ k₁ S₁ → SliceAlgebra m₂ k₂ S₂)
    (ι : IdemState m₁ k₁ → IdemState m₂ k₂) : DAOperations m₂ k₂ S₂ m₁ k₁ S₁ where
  Gen := IdemState m₁ k₁
  fintype := inferInstance
  left := ι
  right := id
  maslov _ := 0
  alexander _ := 0
  op x as y :=
    match as with
    | [a] => if a.left = x ∧ a.right = y then φ (basisElem a) else 0
    | _ => 0

/-- Linear extensions agree on an element when the maps agree on its terms. -/
theorem extend_congr {f g : PureElement m₁ k₁ S₁ → SliceAlgebra m₂ k₂ S₂}
    {c : SliceAlgebra m₁ k₁ S₁} (h : ∀ p, coeff c p ≠ 0 → f p = g p) : extend f c = extend g c := by
  refine toFinsupp.injective ?_
  rw [toFinsupp_extend, toFinsupp_extend]
  exact Coefficients.spread_congr fun p hp => by rw [h p (Finsupp.mem_support_iff.1 hp)]

/-- A linear extension vanishes on an element when the map vanishes on its terms. -/
theorem extend_eq_zero {f : PureElement m₁ k₁ S₁ → SliceAlgebra m₂ k₂ S₂}
    {c : SliceAlgebra m₁ k₁ S₁} (h : ∀ p, coeff c p ≠ 0 → f p = 0) : extend f c = 0 := by
  refine toFinsupp.injective ?_
  rw [toFinsupp_extend, map_zero]
  exact Coefficients.spread_eq_zero fun p hp => by
    rw [h p (Finsupp.mem_support_iff.1 hp), map_zero]

/-- A homomorphism `φ` of differential graded algebras that keeps the gradings, and takes the
idempotent of a state `x` to that of `ι x`, gives a type DA bimodule `[φ]`, whose only operation
applies `φ` to one input. -/
theorem ofMap_isDABimodule (φ : SliceAlgebra m₁ k₁ S₁ →+* SliceAlgebra m₂ k₂ S₂)
    (ι : IdemState m₁ k₁ → IdemState m₂ k₂)
    (hι : ∀ x, φ (basisElem (PureElement.idem x)) = basisElem (PureElement.idem (ι x)))
    (hd : ∀ a, φ (differential a) = differential (φ a))
    (hgr : ∀ a b, coeff (φ (basisElem a)) b ≠ 0 →
      b.maslov = a.maslov ∧ b.alexander = a.alexander) : (ofMap φ ι).IsDABimodule := by
  let X := ofMap φ ι
  have h0 : ∀ x (l : List (PureElement m₁ k₁ S₁)) y, l.length ≠ 1 → X.op x l y = 0 :=
    fun x l y hl => by
      match l, hl with
      | [], _ => rfl
      | [_], hl => simp at hl
      | _ :: _ :: _, _ => rfl
  have h1 : ∀ (x : IdemState m₁ k₁) a (y : IdemState m₁ k₁),
      X.op x [a] y = if a.left = x ∧ a.right = y then φ (basisElem a) else 0 := fun _ _ _ => rfl
  have hid : ∀ {n l : ℕ} {T : Finset ℕ} {a p : PureElement n l T}, coeff (basisElem a) p ≠ 0 →
      p = a := fun h => by_contra fun hne => h (Finsupp.single_eq_of_ne hne)
  -- the terms of a value run between the images of the two states
  have hst : ∀ {a b}, coeff (φ (basisElem a)) b ≠ 0 → b.left = ι a.left ∧ b.right = ι a.right := by
    intro a b hb
    constructor
    · rw [← idem_mul_of_left (a := basisElem a) fun p hp => by rw [hid hp], map_mul, hι] at hb
      obtain ⟨p, q, hp, -, hpq⟩ := exists_mul_of_coeff_ne_zero hb
      exact (PureElement.of_mul_eq_some hpq).2.2.1.trans (by rw [hid hp]; rfl)
    · rw [← mul_idem_of_right (a := basisElem a) fun p hp => by rw [hid hp], map_mul, hι] at hb
      obtain ⟨p, q, -, hq, hpq⟩ := exists_mul_of_coeff_ne_zero hb
      exact (PureElement.of_mul_eq_some hpq).2.2.2.1.trans (by rw [hid hq]; rfl)
  have hop : ∀ {x : IdemState m₁ k₁} {as} {y : IdemState m₁ k₁} {b}, coeff (X.op x as y) b ≠ 0 →
      ∃ a, as = [a] ∧ a.left = x ∧ a.right = y ∧ coeff (φ (basisElem a)) b ≠ 0 := by
    intro x as y b hb
    match as, hb with
    | [], hb => exact absurd rfl hb
    | [a], hb =>
      rw [h1] at hb
      split_ifs at hb with hc
      · exact ⟨a, rfl, hc.1, hc.2, hb⟩
      · exact absurd rfl hb
    | _ :: _ :: _, hb => exact absurd rfl hb
  -- the map is linear, so it can be applied to the terms between the two states
  have hlin : ∀ c, extend (fun b => φ (basisElem b)) c = φ c := fun c => by
    induction c using SliceAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single p r => rw [map_smul, extend_basisElem, ZMod.map_smul]
  have hin : ∀ {x y : IdemState m₁ k₁} {c}, (∀ p, coeff c p ≠ 0 → p.left = x ∧ p.right = y) →
      extend (fun b => X.op x [b] y) c = φ c := fun h =>
    (extend_congr fun p hp => (h1 _ _ _).trans (if_pos (h p hp))).trans (hlin _)
  have hout : ∀ {x y : IdemState m₁ k₁} {c}, (∀ p, coeff c p ≠ 0 → ¬ (p.left = x ∧ p.right = y)) →
      extend (fun b => X.op x [b] y) c = 0 := fun h =>
    extend_eq_zero fun p hp => (h1 _ _ _).trans (if_neg (h p hp))
  refine ⟨fun x as y b hb => ?_, fun x as y h => ?_, fun x => ?_, fun x y h => ?_,
    fun x as y h _ => h0 x as y (by omega), fun x as y b hb => ?_, fun x as y b hb => ?_,
    fun x as y => ?_⟩
  · obtain ⟨a, rfl, rfl, rfl, ha⟩ := hop hb
    exact hst ha
  · obtain ⟨b, hb⟩ := exists_coeff_ne_zero h
    obtain ⟨a, rfl, e1, e2, -⟩ := hop hb
    exact ⟨e1, e2⟩
  · exact (h1 _ _ _).trans ((if_pos ⟨rfl, rfl⟩).trans (hι _))
  · exact (h1 _ _ _).trans (if_neg fun e => h e.2)
  · obtain ⟨a, rfl, -, -, ha⟩ := hop hb
    simp [(hgr a b ha).1]
  · obtain ⟨a, rfl, -, -, ha⟩ := hop hb
    simp [(hgr a b ha).2]
  · change X.relation x as y = 0
    have s0 : ∀ (l : List (PureElement m₁ k₁ S₁)), ∑ z : X.Gen, X.op x [] z * X.op z l y = 0 :=
      fun l => Finset.sum_eq_zero fun z _ => by rw [h0 _ [] _ (by simp), zero_mul]
    have s1 : ∀ (l : List (PureElement m₁ k₁ S₁)), ∑ z : X.Gen, X.op x l z * X.op z [] y = 0 :=
      fun l => Finset.sum_eq_zero fun z _ => by rw [h0 _ [] _ (by simp), mul_zero]
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
    · rw [relation_nil, h0 _ _ _ (by simp), map_zero, zero_add, s0]
    · rw [relation_single, s0, s1, add_zero, add_zero, h1]
      have hda : ∀ p, coeff (differential (basisElem a)) p ≠ 0 →
          p.left = a.left ∧ p.right = a.right := fun p hp => by
        rw [coeff_eq, differential_basisElem, map_sum, Finsupp.finsetSum_apply] at hp
        obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
        have := eq_some_of_coeff_ne_zero (o := PureElement.deriv j a) (b := p) hj
        unfold PureElement.deriv at this
        split_ifs at this
        obtain ⟨e1, e2, -⟩ := PureElement.eq_of_ofData this
        exact ⟨e1, e2⟩
      by_cases hc : a.left = x ∧ a.right = y
      · rw [if_pos hc, hin fun p hp => ⟨(hda p hp).1.trans hc.1, (hda p hp).2.trans hc.2⟩, hd,
          ZModModule.add_self]
      · rw [if_neg hc, map_zero, zero_add, hout fun p hp e =>
          hc ⟨(hda p hp).1.symm.trans e.1, (hda p hp).2.symm.trans e.2⟩]
    · rw [relation_pair, s0, h0 _ _ _ (by simp), map_zero, zero_add, zero_add, add_zero,
        extend_eq_zero fun p _ => h0 _ _ _ (by simp), extend_eq_zero fun p _ => h0 _ _ _ (by simp),
        add_zero, zero_add]
      have hab : ∀ p, coeff (basisElem a * basisElem b) p ≠ 0 →
          p.left = a.left ∧ p.right = b.right := fun p hp => by
        rw [mul_def, mulHom_basisElem] at hp
        obtain ⟨-, -, h3, h4, -⟩ := PureElement.of_mul_eq_some (eq_some_of_coeff_ne_zero hp)
        exact ⟨h3, h4⟩
      by_cases hx : a.left = x ∧ b.right = y
      · rw [hin fun p hp => ⟨(hab p hp).1.trans hx.1, (hab p hp).2.trans hx.2⟩, map_mul,
          Finset.sum_eq_single a.right (fun z _ hz => ?_) (by simp), h1, if_pos ⟨hx.1, rfl⟩, h1]
        · by_cases hm : b.left = a.right
          · rw [if_pos ⟨hm, hx.2⟩, ZModModule.add_self]
          · rw [if_neg fun h => hm h.1, mul_zero, add_zero, ← map_mul, mul_def, mulHom_basisElem,
              PureElement.mul, if_neg fun h => hm h.1.symm]
            exact map_zero φ
        · rw [h1, if_neg fun h => hz h.2.symm, zero_mul]
      · rw [hout fun p hp e => hx ⟨(hab p hp).1.symm.trans e.1, (hab p hp).2.symm.trans e.2⟩,
          zero_add]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [h1, h1]
        by_cases ha : a.left = x ∧ a.right = z
        · rw [if_neg (c := b.left = z ∧ b.right = y) fun h => hx ⟨ha.1, h.2⟩, mul_zero]
        · rw [if_neg ha, zero_mul]
    · exact relation_eq_zero_of_long _ 2 (fun u l v hl => h0 u l v (by omega)) x _ y (by simp)
        (by simp)
end Morphism

/-- Every bimodule with one generator for each state and no operation but returning its one input is
neutral for the box product: below it, the operations of a type DA bimodule stay the same. -/
theorem identity_box_op {m k m' k' : ℕ} {S S' : Finset ℕ} (I : DAOperations m k S m k S)
    (e : IdemState m k → I.Gen) (he : ∀ x, I.right (e x) = x)
    (h1 : ∀ x a y, I.op (e x) [a] (e y) = if a.left = x ∧ a.right = y then basisElem a else 0)
    (h0 : ∀ x as y, as.length ≠ 1 → I.op x as y = 0) (A : DAOperations m k S m' k' S')
    (hA : A.IsDABimodule) (g h : A.Gen) (as : List (PureElement m' k' S')) :
    (I.box A).op ⟨(e (A.left g), g), he _⟩ as ⟨(e (A.left h), h), he _⟩ = A.op g as h := by
  refine (box_op_of_length_one (X := I) (fun z l z' hl => h0 z l z' (by omega)) _ _ as).trans ?_
  rw [h0 _ [] _ (by simp), ite_self, zero_add]
  refine toFinsupp.injective ?_
  rw [toFinsupp_extend, Coefficients.spread_congr (g := fun p => Finsupp.single p 1)
    fun b hb => ?_]
  · simp [Coefficients.spread, Finsupp.linearCombination_apply]
  · rw [h1, if_pos (hA.outgoing g as h b (Finsupp.mem_support_iff.1 hb)), toFinsupp_basisElem]

/-- Over the field, that is on lines without points, arrows without input form a type DA bimodule
exactly when they are a finite graded complex: they lower the Maslov grading by one, and the number
of ways to follow two arrows from one generator to another is even. -/
theorem arrows_isDABimodule_iff (n : ℕ) (R : Fin n → Fin n → Prop) (M : Fin n → ℤ) :
    (arrows n R M).IsDABimodule ↔
      (∀ i j, R i j → M j = M i - 1) ∧ ∀ i k, Even (Nat.card {j // R i j ∧ R j k}) := by
  classical
  let X := arrows n R M
  have hop0 : ∀ u v : Fin n, X.op u [] v = if R u v then e₀ else 0 := fun u v =>
    @if_congr _ _ _ (_) (_) _ _ _ _ (by simp) rfl rfl
  have hop1 : ∀ (u : Fin n) a (v : Fin n), X.op u [a] v = if u = v then e₀ else 0 :=
    fun u a v => if_congr (by simp [eq_unitPt a]) rfl rfl
  have hop2 : ∀ a l b, 2 ≤ l.length → X.op a l b = 0 := fun a l b hl =>
    if_neg fun e => e.elim (fun h => by simp [h.1] at hl) fun h => by simp [h.1] at hl
  have hval : ∀ u l v, X.op u l v = 0 ∨ X.op u l v = e₀ := fun u l v => by
    simp only [X, arrows]
    split_ifs <;> simp
  have hd : ∀ u l v, differential (X.op u l v) = 0 := fun u l v => by
    rcases hval u l v with h | h <;> rw [h]
    exacts [map_zero _, differential_e₀]
  have hsq : ∀ u v : Fin n, ∑ z : Fin n, X.op u [] z * X.op z [] v =
      Nat.card {j // R u j ∧ R j v} • e₀ := fun u v => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hop0, hop0, ite_and]
    split_ifs <;> simp [e₀_mul]
  have hnil : ∀ u v : Fin n, X.relation u [] v = Nat.card {j // R u j ∧ R j v} • e₀ := fun u v =>
    (relation_nil X u v).trans ((congrArg (· + _) (hd _ _ _)).trans ((zero_add _).trans (hsq u v)))
  have hcard : ∀ c : ℕ, c • e₀ = 0 ↔ Even c := fun c => by
    rw [← Nat.cast_smul_eq_nsmul SliceField, smul_eq_zero_iff_left e₀_ne_zero]
    exact ZMod.natCast_eq_zero_iff_even
  refine ⟨fun h => ⟨fun i j hij => ?_, fun i k => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · exact maslov_lowers.1 X i j h ((hop0 i j).trans (if_pos hij))
  · rw [← hcard, ← hnil]
    exact h.structure_eq i [] k
  have hop : ∀ x as y, X.op x as y ≠ 0 → (as = [] ∧ R x y) ∨ (as = [unitPt] ∧ x = y) :=
    fun x as y h => by_contra fun hn => h (if_neg hn)
  have hm : ∀ b : PureElement 0 0 ∅, b.maslov = 0 ∧ b.alexander = 0 := fun b =>
    eq_unitPt b ▸ ⟨(PureElement.idem_gradings pt).1, (PureElement.idem_gradings pt).2.1⟩
  have hcomp : ∀ (as : List (PureElement 0 0 ∅)) (u v : IdemState 0 0), Composable u as v := by
    intro as
    induction as with
    | nil => exact fun u v => (eq_pt u).trans (eq_pt v).symm
    | cons a l ih => exact fun u v => ⟨(eq_pt _).trans (eq_pt u).symm, ih _ v⟩
  have ha : ∀ a : PureElement 0 0 ∅, differential (basisElem a) = 0 := fun a =>
    eq_unitPt a ▸ differential_e₀
  have hl : ∀ (u : Fin n) a (f : Fin n → SliceAlgebra 0 0 ∅),
      ∑ z : Fin n, X.op u [a] z * f z = e₀ * f u := fun u a f =>
    (Fintype.sum_eq_single u fun z hz => by rw [hop1, if_neg hz.symm, zero_mul]).trans
      (by rw [hop1, if_pos rfl])
  have hr : ∀ (v : Fin n) a (f : Fin n → SliceAlgebra 0 0 ∅),
      ∑ z : Fin n, f z * X.op z [a] v = f v * e₀ := fun v a f =>
    (Fintype.sum_eq_single v fun z hz => by rw [hop1, if_neg hz, mul_zero]).trans
      (by rw [hop1, if_pos rfl])
  have he : ∀ u l v, X.op u l v * e₀ = X.op u l v ∧ e₀ * X.op u l v = X.op u l v := fun u l v => by
    rcases hval u l v with h | h <;> rw [h] <;> simp [e₀_mul]
  refine ⟨fun x as y b _ => ⟨(eq_pt _).trans (eq_pt _).symm, (eq_pt _).trans (eq_pt _).symm⟩,
    fun x as y _ => hcomp as _ _, fun x => (hop1 x _ x).trans ((if_pos rfl).trans (by
      rw [eq_unitPt (PureElement.idem _)]; rfl)),
    fun x y h => (hop1 x _ y).trans (if_neg h), fun x as y h _ => hop2 x as y h,
    fun x as y b hb => ?_, fun x as y b hb => ?_, fun x as y => ?_⟩
  · rcases hop x as y fun e => hb (by rw [e]; rfl) with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
    · simp [hm, arrows, h1 _ _ h]
    · simp [hm]
  · rcases hop x as y fun e => hb (by rw [e]; rfl) with ⟨rfl, h⟩ | ⟨rfl, rfl⟩ <;> simp [hm, arrows]
  · match as with
    | [] => exact (hnil x y).trans ((hcard _).2 (h2 x y))
    | [a] =>
      refine (relation_single X x a y).trans ?_
      rw [hd, ha, map_zero, zero_add, zero_add]
      refine (congrArg₂ (· + ·) (hr y a fun z => X.op x [] z)
        (hl x a fun z => X.op z [] y)).trans ?_
      exact (congrArg₂ (· + ·) (he x [] y).1 (he x [] y).2).trans (ZModModule.add_self _)
    | [a, b] =>
      refine (relation_pair X x a b y).trans ?_
      rw [hd, ha, ha, map_zero, map_zero, eq_unitPt a, eq_unitPt b,
        show basisElem unitPt * basisElem unitPt = basisElem unitPt from e₀_mul, extend_basisElem,
        Finset.sum_eq_zero fun z _ => by rw [hop2 z _ y le_rfl, mul_zero],
        Finset.sum_eq_zero (f := fun z => X.op x [unitPt, unitPt] z * _) fun z _ => by
          rw [hop2 x _ z le_rfl, zero_mul], zero_add, zero_add, zero_add, add_zero, zero_add]
      refine (congrArg (_ + ·) (hr y unitPt fun z => X.op x [unitPt] z)).trans ?_
      exact (congrArg (_ + ·) (he x _ y).1).trans (ZModModule.add_self _)
    | a :: b :: c :: r => exact relation_eq_zero_of_long _ 2 hop2 x _ y (by simp) (by simp)

/-- An operation with one input that returns a unit adds the gradings of the input.  At a crossing
of two upward strands west, of Maslov grading `0`, reads `R_1`, of Maslov grading `-1`, and goes to
north with coefficient one; so north has Maslov grading `-1`. -/
theorem maslov_north :
    (∀ {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (x y : X.Gen)
      (a : PureElement m₁ k₁ S₁) (z : IdemState m₂ k₂), X.IsDABimodule →
        X.op x [a] y = basisElem (PureElement.idem z) →
          X.maslov y = X.maslov x + a.maslov ∧ X.alexander y = X.alexander x + a.alexander) ∧
      (positiveCrossing 2 1 {1, 2} 1).maslov CrossingSanity.genW = 0 ∧
        CrossingSanity.r1'.maslov = -1 ∧
          (positiveCrossing 2 1 {1, 2} 1).maslov CrossingSanity.genN = -1 := by
  have key : ∀ {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)
      (x y : X.Gen) (a : PureElement m₁ k₁ S₁) (z : IdemState m₂ k₂), X.IsDABimodule →
        X.op x [a] y = basisElem (PureElement.idem z) →
          X.maslov y = X.maslov x + a.maslov ∧ X.alexander y = X.alexander x + a.alexander := by
    intro m₂ k₂ m₁ k₁ S₂ S₁ X x y a z hX hop
    have hz : coeff (X.op x [a] y) (PureElement.idem z) ≠ 0 := by
      rw [hop]
      simp [coeff, basisElem]
    obtain ⟨h1, h2, -⟩ := PureElement.idem_gradings (S := S₂) z
    exact ⟨by simpa [h1] using hX.maslov_op _ _ _ _ hz,
      by simpa [h2] using hX.alexander_op _ _ _ _ hz⟩
  have hW : (positiveCrossing 2 1 {1, 2} 1).maslov CrossingSanity.genW = 0 := by
    decide
  have hR : CrossingSanity.r1'.maslov = -1 := by
    decide
  exact ⟨key, hW, hR, by
    rw [(key _ _ _ _ _ positiveCrossing_isDABimodule CrossingSanity.op_west_north.1).1, hW, hR]
    rfl⟩

end BimoduleSanity

end BorderedKnot
