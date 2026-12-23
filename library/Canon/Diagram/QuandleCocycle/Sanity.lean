/-
Tests for quandle colourings of oriented diagrams and their state sums.
-/
import Canon.Diagram.QuandleCocycle
import Canon.Diagram.FoxColouring
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Lemmas.Diagram.QuandleStateSumCount
import Canon.Diagram.Witnesses.Standard
import Canon.Skein.Quandle.Basic
import Mathlib.Algebra.Quandle
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the quandle cocycle state sum

* At a positive crossing the outgoing under arc is `x * y` and the weight is `φ(x, y)`, with `x`
  the incoming one; at a negative crossing the incoming under arc is `x * y` and the weight is
  `φ(x, y)⁻¹`, with `x` the outgoing one.
* The colourings by the dihedral quandle are the Fox colourings.
* State sums of the trivial cocycle, of diagrams without crossings and of the kink.
* The Hopf link with the two-element trivial quandle, `2 + 2 t^{±1}`; the trefoil and the
  figure-eight knot with the quandle of four elements, `4 + 12 t`.
* For a cocycle the state sum is invariant under oriented Reidemeister moves; cohomologous
  functions give equal sums, and a coboundary counts the colourings.
-/

namespace Diagram

namespace QuandleCocycleSanity

open Quandles

open PD Example

variable {X : Type*} [Quandle X] {G : Type*} [CommGroup G]

/-! ### Crossings -/

/-- The rule and the weight at the crossing of an under dart `d` at which the strand arrives, when
the crossing is positive. -/
theorem positive_crossing {D : PD} {o : D.Orientation} (C : D.QuandleColouring o X)
    (φ : X → X → G) (d : D.Dart) (hu : D.isOver d = false) (hin : o.out d = false)
    (hs : D.sign o d.1 = 1) :
    C.dart (D.opp d) = C.dart (D.rot d) ◃ C.dart d ∧
      C.weight φ d.1 = φ (C.dart d) (C.dart (D.rot d)) := by
  obtain ⟨c, i⟩ := d
  have hr : D.rightUnderDart o c = (c, i) := by
    have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
    have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
    rw [D.isOver_eq] at hu
    simp only [PD.sign] at hs
    unfold PD.rightUnderDart
    obtain rfl | rfl | rfl | rfl := (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    all_goals
      cases ho : D.oddOver c <;> cases h0 : o.out (c, 0) <;> cases h1 : o.out (c, 1) <;>
        simp_all <;> revert hu <;> decide
  refine ⟨hr ▸ C.dart_act c, ?_⟩
  show φ _ _ ^ D.sign o c = _
  rw [hs, zpow_one, hr]

/-- The rule and the weight at the crossing of an under dart `d` at which the strand arrives, when
the crossing is negative. -/
theorem negative_crossing {D : PD} {o : D.Orientation} (C : D.QuandleColouring o X)
    (φ : X → X → G) (d : D.Dart) (hu : D.isOver d = false) (hin : o.out d = false)
    (hs : D.sign o d.1 = -1) :
    C.dart d = C.dart (D.rot d) ◃ C.dart (D.opp d) ∧
      C.weight φ d.1 = (φ (C.dart (D.opp d)) (C.dart (D.rot d)))⁻¹ := by
  obtain ⟨c, i⟩ := d
  have hr : D.rightUnderDart o c = (c, i + 2) := by
    have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
    have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
    replace hu := (D.isOver_eq c i).symm.trans hu
    simp only [PD.sign] at hs
    unfold PD.rightUnderDart
    obtain rfl | rfl | rfl | rfl := (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    all_goals
      cases ho : D.oddOver c <;> cases h0 : o.out (c, 0) <;> cases h1 : o.out (c, 1) <;>
        simp_all <;> first | decide | (revert hu; decide)
  have hopp : D.opp (c, i + 2) = (c, i) :=
    Prod.ext rfl ((by decide : ∀ j : ZMod 4, j + 2 + 2 = j) i)
  have hov : D.isOver (D.rot (c, i)) = true := by
    show D.isOver (c, i + 1) = true
    rw [D.isOver_rot, hu]; rfl
  have hrot : C.dart (D.rot (c, i + 2)) = C.dart (D.rot (c, i)) := by
    rw [show D.rot (c, i + 2) = D.opp (D.rot (c, i)) from
      Prod.ext rfl (add_right_comm i 2 1), C.dart_opp _ hov]
  constructor
  · have := C.dart_act c
    rw [hr, hopp, hrot] at this
    exact this
  · show φ _ _ ^ D.sign o c = _
    rw [hs, zpow_neg, zpow_one, hr, hrot]
    rfl

/-- The dart `D.rightUnderDart o c` lies at `c`, on the under strand, and is followed
counterclockwise by the dart at which the over strand leaves. -/
theorem rightUnderDart_spec (D : PD) (o : D.Orientation) (c : D.Crossing) :
    (D.rightUnderDart o c).1 = c ∧ D.isOver (D.rightUnderDart o c) = false ∧
      D.isOver (D.rot (D.rightUnderDart o c)) = true ∧
        o.out (D.rot (D.rightUnderDart o c)) = true := by
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  unfold PD.rightUnderDart
  cases ho : D.oddOver c <;> cases h0 : o.out (c, 0) <;> cases h1 : o.out (c, 1) <;>
    simp [PD.rot, D.isOver_eq, ho, (by decide : (3 : ZMod 4) + 1 = 0),
      (by decide : (2 : ZMod 4) + 1 = 3), (by decide : (1 : ZMod 4) + 1 = 2), h0, h1, h2, h3] <;>
    decide

/-- By a quandle with trivial operation every component has one colour: the colour at a dart
does not change when one passes the crossing and the next edge. -/
theorem trivial_component_constant : ∀ (Y : Type) [Quandle Y], (∀ x y : Y, x ◃ y = y) →
    ∀ (D : PD) (o : D.Orientation) (C : D.QuandleColouring o Y) (d : D.Dart),
      C.dart (D.edge (D.opp d)) = C.dart d := by
  intro Y _ hY D o C d
  rw [C.dart_edge]
  cases hd : D.isOver d
  · obtain ⟨c, i⟩ := d
    obtain ⟨hc, hu, -, -⟩ := rightUnderDart_spec D o c
    have hact : C.dart (D.opp (D.rightUnderDart o c)) = C.dart (D.rightUnderDart o c) :=
      (C.dart_act c).trans (hY _ _)
    generalize D.rightUnderDart o c = r at hc hu hact
    obtain ⟨c', j⟩ := r
    subst hc
    rw [D.isOver_eq] at hd hu
    have hij : i = j ∨ i = j + 2 :=
      (by decide : ∀ (b : Bool) (k l : ZMod 4), (decide (k = 1 ∨ k = 3) == b) = false →
        (decide (l = 1 ∨ l = 3) == b) = false → k = l ∨ k = l + 2) _ i j hd hu
    rcases hij with rfl | rfl
    · exact hact
    · have e : D.opp (c', j + 2) = (c', j) :=
        Prod.ext rfl ((by decide : ∀ k : ZMod 4, k + 2 + 2 = k) j)
      rw [e]
      exact hact.symm
  · exact C.dart_opp d hd

/-! ### Fox colourings -/

/-- Colourings by the dihedral quandle correspond to Fox colourings with the same colours. -/
theorem exists_equiv_foxColouring (D : PD) (o : D.Orientation) (n : ℕ) :
    ∃ e : D.QuandleColouring o (Quandle.Dihedral n) ≃ D.FoxColouring n,
      ∀ C, (∀ d, (e C).dart d = C.dart d) ∧ ∀ i, (e C).loop i = C.loop i := by
  have key : ∀ d : D.Dart, D.isOver d = false →
      (d = D.rightUnderDart o d.1 ∨ d = D.opp (D.rightUnderDart o d.1)) := by
    rintro ⟨c, i⟩ hu
    rw [D.isOver_eq] at hu
    unfold PD.rightUnderDart
    cases ho : D.oddOver c <;> cases o.out (c, 0) <;> cases o.out (c, 1) <;>
      simp [ho, PD.opp] at hu ⊢ <;> revert i <;> decide
  have hund : ∀ c, D.isOver (D.rightUnderDart o c) = false := by
    intro c
    unfold PD.rightUnderDart
    cases ho : D.oddOver c <;> cases o.out (c, 0) <;> cases o.out (c, 1) <;>
      simp [D.isOver_eq, ho] <;> decide
  have hov : ∀ f : D.Dart → ZMod n, (∀ d, D.isOver d = true → f (D.opp d) = f d) → ∀ c,
      f (D.rot (D.opp (D.rightUnderDart o c))) = f (D.rot (D.rightUnderDart o c)) := by
    intro f hf c
    have h : D.isOver (D.rot (D.rightUnderDart o c)) = true := by
      show D.isOver ((D.rightUnderDart o c).1, (D.rightUnderDart o c).2 + 1) = true
      rw [D.isOver_rot, hund c]; rfl
    rw [show D.rot (D.opp (D.rightUnderDart o c)) = D.opp (D.rot (D.rightUnderDart o c)) from
      Prod.ext rfl (add_right_comm _ 2 1), hf _ h]
  have fwd : ∀ f : D.Dart → ZMod n, (∀ d, D.isOver d = true → f (D.opp d) = f d) →
      (∀ c, f (D.opp (D.rightUnderDart o c)) =
        2 * f (D.rot (D.rightUnderDart o c)) - f (D.rightUnderDart o c)) →
      ∀ d, D.isOver d = false → f d + f (D.opp d) = 2 * f (D.rot d) := by
    rintro f hf hc ⟨c, i⟩ hd
    rcases key (c, i) hd with e | e <;> rw [e]
    · linear_combination hc c
    · have e1 : D.opp (D.opp (D.rightUnderDart o c)) = D.rightUnderDart o c :=
        Prod.ext rfl ((by decide : ∀ j : ZMod 4, j + 2 + 2 = j) _)
      rw [e1, hov f hf c]
      linear_combination hc c
  have bwd : ∀ f : D.Dart → ZMod n,
      (∀ d, D.isOver d = false → f d + f (D.opp d) = 2 * f (D.rot d)) → ∀ c,
      f (D.opp (D.rightUnderDart o c)) =
        2 * f (D.rot (D.rightUnderDart o c)) - f (D.rightUnderDart o c) := fun f hf c => by
    linear_combination hf _ (hund c)
  exact ⟨⟨fun C => ⟨C.dart, C.loop, C.dart_edge, C.dart_opp, fwd C.dart C.dart_opp C.dart_act⟩,
    fun C => ⟨C.dart, C.loop, C.dart_edge, C.dart_opp, bwd C.dart C.dart_add⟩,
    fun _ => rfl, fun _ => rfl⟩, fun C => ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-! ### General values of the state sum -/

/-- The state sum as a sum over any type in bijection with the colourings. -/
theorem stateSum_eq_sum [Finite X] {α : Type*} [Fintype α] {D : PD} {o : D.Orientation}
    (e : α ≃ D.QuandleColouring o X) (φ : X → X → G) :
    D.quandleStateSum φ o = ∑ a, MonoidAlgebra.single (∏ c, (e a).weight φ c) 1 := by
  unfold PD.quandleStateSum
  exact (@Fintype.sum_equiv _ _ _ _ (Fintype.ofFinite _) _ e _ _ fun _ => rfl).symm

/-- The trivial cocycle counts the colourings. -/
theorem stateSum_one [Finite X] (D : PD) (o : D.Orientation) :
    D.quandleStateSum (fun _ _ : X => (1 : G)) o =
      MonoidAlgebra.single (1 : G) (Nat.card (D.QuandleColouring o X) : ℤ) := by
  have := Fintype.ofFinite (D.QuandleColouring o X)
  rw [stateSum_eq_sum (Equiv.refl _), Nat.card_eq_fintype_card]
  simp [PD.QuandleColouring.weight, MonoidAlgebra.smul_single]

/-- Every diagram has the constant colourings. -/
theorem exists_const (D : PD) (o : D.Orientation) (a : X) :
    ∃ C : D.QuandleColouring o X, (∀ d, C.dart d = a) ∧ ∀ i, C.loop i = a :=
  ⟨⟨fun _ => a, fun _ => a, fun _ => rfl, fun _ _ => rfl, fun _ => Quandle.fix.symm⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- A diagram of `k` circles has the state sum `|X|^k`. -/
theorem stateSum_unlink [Finite X] (φ : X → X → G) (k : ℕ) (dir : Fin k → Bool) :
    (unlink k).quandleStateSum φ (unlinkOrientation k dir) =
      MonoidAlgebra.single (1 : G) ((Nat.card X : ℤ) ^ k) := by
  have := Fintype.ofFinite X
  let e : (Fin k → X) ≃ (unlink k).QuandleColouring (unlinkOrientation k dir) X :=
    ⟨fun f => ⟨fun d => d.1.elim0, f, fun d => d.1.elim0, fun d => d.1.elim0, fun c => c.elim0⟩,
      fun C => C.loop, fun _ => rfl,
      fun C => PD.QuandleColouring.ext (funext fun d => d.1.elim0) rfl⟩
  have h1 : ∀ a, (∏ c, (e a).weight φ c) = 1 := fun a =>
    Finset.prod_eq_one fun c _ => c.elim0
  rw [stateSum_eq_sum e, Nat.card_eq_fintype_card]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    MonoidAlgebra.smul_single, nsmul_one, Nat.cast_pow]

/-- On the kink every weight is a value on the diagonal, so a `2`-cocycle gives the unknot's
state sum `|X|`. -/
theorem stateSum_kink [Finite X] (φ : X → X → G) (hφ : Quandle.IsTwoCocycle φ) :
    kink.quandleStateSum φ kinkOrientation = MonoidAlgebra.single (1 : G) (Nat.card X : ℤ) := by
  have := Fintype.ofFinite X
  have hall : ∀ (C : kink.QuandleColouring kinkOrientation X) (d : kink.Dart),
      C.dart d = C.dart ((0 : Fin 1), 1) := by
    intro C d
    have e0 : C.dart ((0 : Fin 1), 1) = C.dart ((0 : Fin 1), 0) :=
      C.dart_edge ((0 : Fin 1), 0)
    have e2 : C.dart ((0 : Fin 1), 3) = C.dart ((0 : Fin 1), 2) :=
      C.dart_edge ((0 : Fin 1), 2)
    have o1 : C.dart ((0 : Fin 1), 3) = C.dart ((0 : Fin 1), 1) :=
      C.dart_opp ((0 : Fin 1), 1) rfl
    obtain ⟨c, i⟩ := d
    obtain rfl : c = (0 : Fin 1) := Fin.fin_one_eq_zero c
    fin_cases i
    · exact e0.symm
    · rfl
    · exact e2.symm.trans o1
    · exact o1
  let e : X ≃ kink.QuandleColouring kinkOrientation X :=
    ⟨fun a => ⟨fun _ => a, fun i => i.elim0, fun _ => rfl, fun _ _ => rfl,
        fun _ => Quandle.fix.symm⟩,
      fun C => C.dart ((0 : Fin 1), 1), fun _ => rfl,
      fun C => PD.QuandleColouring.ext (funext fun d => (hall C d).symm) (funext fun i => i.elim0)⟩
  rw [stateSum_eq_sum e, Nat.card_eq_fintype_card]
  simp [e, PD.QuandleColouring.weight, hφ.1, MonoidAlgebra.smul_single]

/-- Oriented Reidemeister moves do not change the state sum of a `2`-cocycle. -/
theorem stateSum_eq_of_orientedReidemeisterEquivalent [Finite X] (φ : X → X → G)
    (hφ : Quandle.IsTwoCocycle φ) (E E' : Σ D : PD, D.Orientation)
    (h : OrientedReidemeisterEquivalent Set.univ E E') :
    E.1.quandleStateSum φ E.2 = E'.1.quandleStateSum φ E'.2 :=
  quandleStateSum_eq_of_cocycleCount_eq (cocycleCount_eq_of_equivalent hφ.1 hφ.2 h)

/-- Cohomologous functions have equal state sums on every diagram. -/
theorem stateSum_eq_of_areCohomologous [Finite X] (φ φ' : X → X → G)
    (h : Quandle.AreCohomologous φ φ') (D : PD) (o : D.Orientation) :
    D.quandleStateSum φ o = D.quandleStateSum φ' o := by
  obtain ⟨ψ, hψ⟩ := h
  exact quandleStateSum_eq_of_cocycleCount_eq (cocycleCount_eq_of_cohomologous hψ D o)

/-- A coboundary counts the colourings. -/
theorem stateSum_coboundary [Finite X] (ψ : X → G) (D : PD) (o : D.Orientation) :
    D.quandleStateSum (fun x y => ψ (y ◃ x) * (ψ x)⁻¹) o =
      MonoidAlgebra.single (1 : G) (Nat.card (D.QuandleColouring o X) : ℤ) := by
  rw [← stateSum_eq_of_areCohomologous (fun _ _ => (1 : G)) _ ⟨ψ, fun x y => by simp⟩ D o,
    stateSum_one]

/-! ### The Hopf link -/

/-- The colours of the darts of the Hopf diagram when its two over arcs have the colours `p`. -/
def hopfColours (p : X × X) (d : Fin 2 × ZMod 4) : X :=
  if d.1 = 0 ↔ (d.2 = 1 ∨ d.2 = 3) then p.1 else p.2

section Hopf

/-- The function on two colours that is `t` at `(0, 1)` and `1` elsewhere. -/
def chi (x y : Quandle.Trivial (Fin 2)) : Multiplicative ℤ :=
  (fun a b : Fin 2 => Multiplicative.ofAdd (if a = 0 ∧ b = 1 then (1 : ℤ) else 0)) x y

/-- With the trivial quandle the colours of the two components of the Hopf diagram are free. -/
def hopfEquiv (o : hopf.Orientation) :
    Fin 2 × Fin 2 ≃ hopf.QuandleColouring o (Quandle.Trivial (Fin 2)) where
  toFun p := ⟨hopfColours (X := Quandle.Trivial (Fin 2)) p, fun i => i.elim0,
    fun d => by
      show hopfColours (X := Quandle.Trivial (Fin 2)) p (hopfEdge d) = hopfColours p d
      obtain ⟨c, i⟩ := d; fin_cases c <;> fin_cases i <;> rfl,
    fun d _ => by
      obtain ⟨c, i⟩ := d; fin_cases c <;> fin_cases i <;> rfl,
    fun c => by
      show hopfColours (X := Quandle.Trivial (Fin 2)) p (hopf.opp (hopf.rightUnderDart o c)) =
        hopfColours p (hopf.rightUnderDart o c)
      generalize hopf.rightUnderDart o c = d
      obtain ⟨c, i⟩ := d
      fin_cases c <;> fin_cases i <;> rfl⟩
  invFun C := (C.dart ((0 : Fin 2), 1), C.dart ((1 : Fin 2), 1))
  left_inv _ := rfl
  right_inv C := by
    refine PD.QuandleColouring.ext (funext fun d => ?_) (funext fun i => i.elim0)
    have a3 : C.dart ((0 : Fin 2), 3) = C.dart ((0 : Fin 2), 1) :=
      C.dart_opp ((0 : Fin 2), 1) rfl
    have b3 : C.dart ((1 : Fin 2), 3) = C.dart ((1 : Fin 2), 1) :=
      C.dart_opp ((1 : Fin 2), 1) rfl
    have e0 : C.dart ((1 : Fin 2), 3) = C.dart ((0 : Fin 2), 0) := C.dart_edge ((0 : Fin 2), 0)
    have e1 : C.dart ((1 : Fin 2), 2) = C.dart ((0 : Fin 2), 1) := C.dart_edge ((0 : Fin 2), 1)
    have e2 : C.dart ((1 : Fin 2), 1) = C.dart ((0 : Fin 2), 2) := C.dart_edge ((0 : Fin 2), 2)
    have e3 : C.dart ((1 : Fin 2), 0) = C.dart ((0 : Fin 2), 3) := C.dart_edge ((0 : Fin 2), 3)
    obtain ⟨c, i⟩ := d
    fin_cases c <;> fin_cases i
    · exact (e0.symm.trans b3).symm
    · rfl
    · exact e2
    · exact a3.symm
    · exact (e3.trans a3).symm
    · rfl
    · exact e1.symm
    · exact b3.symm

local instance finite_trivial : Finite (Quandle.Trivial (Fin 2)) := inferInstanceAs (Finite (Fin 2))

/-- The positive Hopf link: `2 + 2 t`. -/
theorem stateSum_hopf : hopf.quandleStateSum chi hopfOrientation =
    MonoidAlgebra.single (1 : Multiplicative ℤ) (2 : ℤ) +
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 2 := by
  have hw : ∀ p : Fin 2 × Fin 2, (∏ c, (hopfEquiv hopfOrientation p).weight chi c) =
      if p.1 = p.2 then 1 else Multiplicative.ofAdd (1 : ℤ) := by
    intro p
    refine (Fin.prod_univ_two fun c : Fin 2 => (hopfEquiv hopfOrientation p).weight chi c).trans ?_
    fin_cases p <;> decide
  rw [stateSum_eq_sum (hopfEquiv hopfOrientation)]
  simp only [hw, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num
  rw [← one_add_one_eq_two, MonoidAlgebra.single_add, MonoidAlgebra.single_add]
  abel

/-- The negative Hopf link: `2 + 2 t⁻¹`. -/
theorem stateSum_hopfNeg : hopf.quandleStateSum chi hopfOrientationNeg =
    MonoidAlgebra.single (1 : Multiplicative ℤ) (2 : ℤ) +
      MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) 2 := by
  have hw : ∀ p : Fin 2 × Fin 2, (∏ c, (hopfEquiv hopfOrientationNeg p).weight chi c) =
      if p.1 = p.2 then 1 else Multiplicative.ofAdd (-1 : ℤ) := by
    intro p
    refine (Fin.prod_univ_two fun c : Fin 2 => (hopfEquiv hopfOrientationNeg p).weight chi c).trans ?_
    fin_cases p <;> decide
  rw [stateSum_eq_sum (hopfEquiv hopfOrientationNeg)]
  simp only [hw, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num
  rw [← one_add_one_eq_two, MonoidAlgebra.single_add, MonoidAlgebra.single_add]
  abel

end Hopf

/-! ### The right-handed trefoil -/

/-- The colours of the darts of the trefoil diagram when the over arcs at its first two crossings
have the colours `p`: the third over arc has the colour `p.2 * p.1`. -/
def trefoilColours (p : X × X) (d : Fin 3 × ZMod 4) : X :=
  if d.1 = 0 then (if d.2 = 1 then p.2 else if d.2 = 3 then p.1 ◃ p.2 else p.1)
  else if d.1 = 1 then (if d.2 = 1 then p.1 ◃ p.2 else if d.2 = 3 then p.1 else p.2)
  else (if d.2 = 1 then p.1 else if d.2 = 3 then p.2 else p.1 ◃ p.2)

/-- The colourings of the trefoil by a quandle in which `p₂ ◃ (p₁ ◃ p₂) = p₁` and
`(p₁ ◃ p₂) ◃ p₁ = p₂` for every pair are given by the colours of two over arcs. -/
def trefoilEquiv (h : ∀ p : X × X, p.2 ◃ (p.1 ◃ p.2) = p.1 ∧ (p.1 ◃ p.2) ◃ p.1 = p.2) :
    X × X ≃ trefoilRight.QuandleColouring trefoilRightOrientation X where
  toFun p := ⟨trefoilColours p, fun i => i.elim0,
    fun d => by
      show trefoilColours p (trefoilEdge d) = trefoilColours p d
      obtain ⟨c, i⟩ := d; fin_cases c <;> fin_cases i <;> rfl,
    fun d hd => by
      revert hd
      obtain ⟨c, i⟩ := d
      fin_cases c <;> fin_cases i <;> intro hd <;> first | rfl | exact Bool.noConfusion hd,
    fun c => by
      fin_cases c
      · rfl
      · exact (h p).1.symm
      · exact (h p).2.symm⟩
  invFun C := (C.dart ((0 : Fin 3), 0), C.dart ((1 : Fin 3), 0))
  left_inv _ := rfl
  right_inv C := by
    refine PD.QuandleColouring.ext (funext fun d => ?_) (funext fun i => i.elim0)
    have o0 : C.dart ((0 : Fin 3), 2) = C.dart ((0 : Fin 3), 0) :=
      C.dart_opp ((0 : Fin 3), 0) rfl
    have o1 : C.dart ((1 : Fin 3), 2) = C.dart ((1 : Fin 3), 0) :=
      C.dart_opp ((1 : Fin 3), 0) rfl
    have o2 : C.dart ((2 : Fin 3), 2) = C.dart ((2 : Fin 3), 0) :=
      C.dart_opp ((2 : Fin 3), 0) rfl
    have e00 : C.dart ((1 : Fin 3), 3) = C.dart ((0 : Fin 3), 0) := C.dart_edge ((0 : Fin 3), 0)
    have e01 : C.dart ((1 : Fin 3), 2) = C.dart ((0 : Fin 3), 1) := C.dart_edge ((0 : Fin 3), 1)
    have e02 : C.dart ((2 : Fin 3), 1) = C.dart ((0 : Fin 3), 2) := C.dart_edge ((0 : Fin 3), 2)
    have e03 : C.dart ((2 : Fin 3), 0) = C.dart ((0 : Fin 3), 3) := C.dart_edge ((0 : Fin 3), 3)
    have e10 : C.dart ((2 : Fin 3), 3) = C.dart ((1 : Fin 3), 0) := C.dart_edge ((1 : Fin 3), 0)
    have e11 : C.dart ((2 : Fin 3), 2) = C.dart ((1 : Fin 3), 1) := C.dart_edge ((1 : Fin 3), 1)
    have r : C.dart ((0 : Fin 3), 3) = C.dart ((0 : Fin 3), 2) ◃ C.dart ((0 : Fin 3), 1) :=
      C.dart_act (0 : Fin 3)
    rw [o0, ← e01, o1] at r
    obtain ⟨c, i⟩ := d
    fin_cases c <;> fin_cases i
    · rfl
    · exact o1.symm.trans e01
    · exact o0.symm
    · exact r.symm
    · rfl
    · exact (e11.symm.trans (o2.trans (e03.trans r))).symm
    · exact o1.symm
    · exact e00.symm
    · exact (e03.trans r).symm
    · exact (e02.trans o0).symm
    · exact (o2.trans (e03.trans r)).symm
    · exact e10.symm

section Four

/-- The operation `x * y = T x + (1 + T) y` of the quandle `ℤ/2[T]/(T² + T + 1)`, the element
`a + b T` being the pair `(a, b)`. -/
def fourOp (x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (x.2 + (y.1 + y.2), x.1 + x.2 + y.1)

/-- The quandle of four elements. -/
@[implicit_reducible]
def fourQuandle : Quandle (ZMod 2 × ZMod 2) where
  act y x := fourOp x y
  self_distrib {x y z} := by revert x y z; decide
  invAct y x := fourOp (fourOp x y) y
  left_inv := by intro y x; revert y x; decide
  right_inv := by intro y x; revert y x; decide
  fix {x} := by revert x; decide

attribute [local instance] fourQuandle

/-- The values of the cocycle of the source on the quandle of four elements. -/
def fourCocycle (x y : ZMod 2 × ZMod 2) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (if (x, y) ∈ [((0, 0), (1, 0)), ((1, 0), (0, 0)), ((1, 1), (0, 0)),
    ((0, 0), (1, 1)), ((1, 0), (1, 1)), ((1, 1), (1, 0))] then 1 else 0)

/-- The trefoil has the state sum `4 + 12 t` for this cocycle. -/
theorem stateSum_trefoil :
    trefoilRight.quandleStateSum fourCocycle trefoilRightOrientation =
      MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) (4 : ℤ) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 12 := by
  have h : ∀ p : (ZMod 2 × ZMod 2) × ZMod 2 × ZMod 2,
      fourOp (fourOp p.2 p.1) p.2 = p.1 ∧ fourOp p.1 (fourOp p.2 p.1) = p.2 := by decide
  have hw : ∀ p, (∏ c, (trefoilEquiv h p).weight fourCocycle c) =
      fourCocycle p.2 p.1 * fourCocycle (fourOp p.2 p.1) p.2 *
        fourCocycle p.1 (fourOp p.2 p.1) := by
    intro p
    refine (Fin.prod_univ_three fun c : Fin 3 => (trefoilEquiv h p).weight fourCocycle c).trans ?_
    show fourCocycle _ _ ^ (1 : ℤ) * fourCocycle _ _ ^ (1 : ℤ) *
      fourCocycle _ _ ^ (1 : ℤ) = _
    simp only [zpow_one]
    rfl
  rw [stateSum_eq_sum (trefoilEquiv h)]
  simp only [hw]
  apply MonoidAlgebra.coeff_injective
  ext g
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.add_apply, Finsupp.single_apply]
  obtain rfl | rfl : g = 1 ∨ g = Multiplicative.ofAdd 1 :=
    (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) g
  all_goals decide +kernel

/-- The arc of the figure-eight diagram through a dart, numbered by an arc: `0` is the arc through
`(0, 0)`, `1` the one through `(0, 1)`, `2` through `(0, 2)` and `3` through `(1, 0)`. -/
def figureEightArc (d : Fin 4 × ZMod 4) : Fin 4 :=
  ![![0, 1, 2, 1], ![3, 2, 1, 2], ![2, 0, 3, 0], ![1, 3, 0, 3]] d.1 d.2

/-- Colours of the four arcs of the figure-eight diagram satisfy the rule at every crossing. -/
def IsFigureEightColouring (f : Fin 4 → ZMod 2 × ZMod 2) : Prop :=
  ∀ c : Fin 4,
    f (figureEightArc (figureEight.opp (figureEight.rightUnderDart figureEightOrientation c))) =
      fourOp (f (figureEightArc (figureEight.rightUnderDart figureEightOrientation c)))
        (f (figureEightArc
          (figureEight.rot (figureEight.rightUnderDart figureEightOrientation c))))

instance : DecidablePred IsFigureEightColouring := fun _ =>
  inferInstanceAs (Decidable (∀ _ : Fin 4, _ = _))

/-- The colour of every dart of the figure-eight diagram is that of its arc. -/
theorem figureEight_dart_eq (C : figureEight.QuandleColouring figureEightOrientation
      (ZMod 2 × ZMod 2)) (d : figureEight.Dart) :
    C.dart d = ![C.dart ((0 : Fin 4), 0), C.dart ((0 : Fin 4), 1), C.dart ((0 : Fin 4), 2),
      C.dart ((1 : Fin 4), 0)] (figureEightArc d) := by
  have e : ∀ a b, figureEight.edge a = b → C.dart b = C.dart a := fun a b h => h ▸ C.dart_edge a
  have v : ∀ a b, figureEight.isOver a = true → figureEight.opp a = b → C.dart b = C.dart a :=
    fun a b ha h => h ▸ C.dart_opp a ha
  have a1 := e ((0 : Fin 4), 0) ((2 : Fin 4), 3) rfl
  have a2 := (v ((2 : Fin 4), 3) ((2 : Fin 4), 1) rfl rfl).trans a1
  have a3 := (e ((2 : Fin 4), 1) ((3 : Fin 4), 2) rfl).trans a2
  have b1 := e ((0 : Fin 4), 1) ((3 : Fin 4), 0) rfl
  have b2 := v ((0 : Fin 4), 1) ((0 : Fin 4), 3) rfl rfl
  have b3 := (e ((0 : Fin 4), 3) ((1 : Fin 4), 2) rfl).trans b2
  have c1 := e ((0 : Fin 4), 2) ((1 : Fin 4), 3) rfl
  have c2 := (v ((1 : Fin 4), 3) ((1 : Fin 4), 1) rfl rfl).trans c1
  have c3 := (e ((1 : Fin 4), 1) ((2 : Fin 4), 0) rfl).trans c2
  have d1 := e ((1 : Fin 4), 0) ((3 : Fin 4), 3) rfl
  have d2 := (v ((3 : Fin 4), 3) ((3 : Fin 4), 1) rfl rfl).trans d1
  have d3 := (e ((3 : Fin 4), 1) ((2 : Fin 4), 2) rfl).trans d2
  obtain ⟨c, i⟩ := d
  fin_cases c <;> fin_cases i <;> first | rfl | assumption

/-- A colouring of the figure-eight diagram is given by the colours of its four arcs. -/
def figureEightEquiv : {f : Fin 4 → ZMod 2 × ZMod 2 // IsFigureEightColouring f} ≃
    figureEight.QuandleColouring figureEightOrientation (ZMod 2 × ZMod 2) where
  toFun f := ⟨fun d => f.1 (figureEightArc d), fun i => i.elim0,
    fun d => congrArg f.1 ((show ∀ d, figureEightArc (figureEightEdge d) = figureEightArc d by
      decide) d),
    fun d hd => congrArg f.1 (show figureEightArc (figureEight.opp d) = figureEightArc d by
      revert hd
      obtain ⟨c, i⟩ := d
      fin_cases c <;> fin_cases i <;> intro hd <;> first | rfl | exact Bool.noConfusion hd),
    fun c => f.2 c⟩
  invFun C := ⟨![C.dart ((0 : Fin 4), 0), C.dart ((0 : Fin 4), 1), C.dart ((0 : Fin 4), 2),
    C.dart ((1 : Fin 4), 0)], fun c => by
      have key := figureEight_dart_eq C
      rw [← key, ← key, ← key]
      exact C.dart_act c⟩
  left_inv f := by
    refine Subtype.ext (funext fun a => ?_)
    fin_cases a <;> rfl
  right_inv C := PD.QuandleColouring.ext (funext fun d => (figureEight_dart_eq C d).symm)
    (funext fun i => i.elim0)

/-- The figure-eight knot has, like the trefoil, the state sum `4 + 12 t` for this cocycle. -/
theorem stateSum_figureEight :
    figureEight.quandleStateSum fourCocycle figureEightOrientation =
      MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) (4 : ℤ) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 12 := by
  rw [stateSum_eq_sum figureEightEquiv]
  apply MonoidAlgebra.coeff_injective
  ext g
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.add_apply, Finsupp.single_apply]
  obtain rfl | rfl : g = 1 ∨ g = Multiplicative.ofAdd 1 :=
    (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) g
  all_goals decide +kernel

end Four

section Seven

/-- The Alexander quandle `x * y = 3 x + (1 - 3) y` on `ℤ/7`, which is not involutory. -/
@[implicit_reducible]
def sevenQuandle : Quandle (ZMod 7) where
  act y x := 3 * x - 2 * y
  self_distrib {x y z} := by ring
  invAct y x := 5 * x - 4 * y
  left_inv := by intro y x; revert y x; decide
  right_inv := by intro y x; revert y x; decide
  fix {x} := by ring

attribute [local instance] sevenQuandle

/-- The colours `0`, `1`, `3` of the over arcs colour the right-handed trefoil by this quandle. -/
theorem exists_colouring_seven :
    ∃ C : trefoilRight.QuandleColouring trefoilRightOrientation (ZMod 7),
      C.dart ((0 : Fin 3), 0) = 0 ∧ C.dart ((1 : Fin 3), 0) = 1 ∧ C.dart ((2 : Fin 3), 0) = 3 :=
  ⟨trefoilEquiv (by decide) (0, 1), rfl, rfl, by decide⟩

end Seven

/-! ### Tests that wrong variants fail -/

/-- The rule and the weight at crossings of both signs, read from the incoming under dart. -/
theorem crossing_rules : ∀ (Y : Type) [Quandle Y] (D : PD) (o : D.Orientation) (C : D.QuandleColouring o Y)
      (φ : Y → Y → Multiplicative ℤ) (d : D.Dart), D.isOver d = false → o.out d = false →
      (D.sign o d.1 = 1 → C.dart (D.opp d) = C.dart (D.rot d) ◃ C.dart d ∧
          C.weight φ d.1 = φ (C.dart d) (C.dart (D.rot d))) ∧
        (D.sign o d.1 = -1 → C.dart d = C.dart (D.rot d) ◃ C.dart (D.opp d) ∧
          C.weight φ d.1 = (φ (C.dart (D.opp d)) (C.dart (D.rot d)))⁻¹) :=
  fun _ _ _ _ C φ d hu hin =>
    ⟨positive_crossing C φ d hu hin, negative_crossing C φ d hu hin⟩

/-- With the quandle of one element the state sum is one term, whose exponent is the writhe. -/
theorem stateSum_dihedral_one : ∀ [Finite (Quandle.Dihedral 1)] (D : PD) (o : D.Orientation)
      (φ : Quandle.Dihedral 1 → Quandle.Dihedral 1 → Multiplicative ℤ),
      D.quandleStateSum φ o =
        MonoidAlgebra.single (φ (show ZMod 1 from 0) (show ZMod 1 from 0) ^ D.writhe o) 1 := by
  intro _ D o φ
  let : Unique (Quandle.Dihedral 1) := inferInstanceAs (Unique (Fin 1))
  let e : Unit ≃ D.QuandleColouring o (Quandle.Dihedral 1) :=
    ⟨fun _ => ⟨fun _ => default, fun _ => default, fun _ => rfl, fun _ _ => rfl,
        fun _ => Subsingleton.elim _ _⟩,
      fun _ => (), fun _ => rfl,
      fun C => PD.QuandleColouring.ext (funext fun _ => Subsingleton.elim _ _)
        (funext fun _ => Subsingleton.elim _ _)⟩
  rw [stateSum_eq_sum e, Fintype.sum_unique]
  refine congrArg (fun g => MonoidAlgebra.single g (1 : ℤ)) ?_
  have h : ∀ a b : Quandle.Dihedral 1,
      φ a b = φ (show ZMod 1 from 0) (show ZMod 1 from 0) := fun a b => by
    rw [Subsingleton.elim a (show ZMod 1 from 0), Subsingleton.elim b (show ZMod 1 from 0)]
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod, toAdd_zpow, PD.writhe, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  show (φ _ _ ^ D.sign o c).toAdd = _
  rw [h, toAdd_zpow]

/-- Equal terms add up: the round circle has the state sum `2` for the trivial function on two
colours, not `1`. -/
theorem stateSum_unknot_two : ∀ [Finite (Quandle.Dihedral 2)],
    (unlink 1).quandleStateSum (fun _ _ : Quandle.Dihedral 2 => (1 : Multiplicative ℤ))
        (unlinkOrientation 1 fun _ => true) =
      MonoidAlgebra.single (1 : Multiplicative ℤ) 2 := by
  intro _
  rw [stateSum_unlink, show Nat.card (Quandle.Dihedral 2) = 2 from Nat.card_zmod 2]
  norm_num

end QuandleCocycleSanity

end Diagram
