/-
The finite algebra of the weights of the GPPV formula.
-/
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The weights of the GPPV formula

For a finite abelian group `G` with a symmetric biadditive form `b` in `ℚ/ℤ`, the weight of the
orbit `{x, -x}` for a class `c` is `e(k b(x,x))` times `e(b(x,c)) + e(b(-x,c))`, halved when
`x = -x`.  So every element of `G` counts once, and the weights of all orbits add up to a Gauss
sum.  When `b` is nondegenerate, these Gauss sums for all classes `c` add up to the order of `G`.

## Main results

* `ConjectureProofs.GPPV.sum_transversal`
* `ConjectureProofs.GPPV.sum_orbitWeight`
* `ConjectureProofs.GPPV.sum_sum_circleExp`
* `ConjectureProofs.GPPV.exists_transversal`
-/

open Finset

noncomputable section

namespace ConjectureProofs.GPPV

/-- The exponential `e^{2πiq}` of a rational number is periodic of period one. -/
theorem periodic_exp_two_pi :
    Function.Periodic (fun q : ℚ => Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))) 1 := by
  intro q
  simp only [Rat.cast_add, Rat.cast_one, mul_add, mul_one, Complex.exp_add,
    Complex.exp_two_pi_mul_I]

/-- The character `q ↦ e^{2πiq}` of `ℚ/ℤ`. -/
def circleExp : AddChar (AddCircle (1 : ℚ)) ℂ where
  toFun := periodic_exp_two_pi.lift
  map_zero_eq_one' := by
    rw [← QuotientAddGroup.mk_zero, Function.Periodic.lift_coe]
    simp
  map_add_eq_mul' x y := by
    induction x using QuotientAddGroup.induction_on
    induction y using QuotientAddGroup.induction_on
    rw [← QuotientAddGroup.mk_add]
    simp only [Function.Periodic.lift_coe, Rat.cast_add, mul_add, Complex.exp_add]

/-- The character on the class of a rational number. -/
theorem circleExp_coe (q : ℚ) :
    circleExp (q : AddCircle (1 : ℚ)) = Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) :=
  periodic_exp_two_pi.lift_coe q

/-- A point with trivial character is zero. -/
theorem eq_zero_of_circleExp_eq_one {x : AddCircle (1 : ℚ)} (h : circleExp x = 1) : x = 0 := by
  induction x using QuotientAddGroup.induction_on with | _ q
  rw [circleExp_coe, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [mul_comm (n : ℂ)] at hn
  have hq := mul_left_cancel₀ (by simp [Real.pi_ne_zero] : 2 * (Real.pi : ℂ) * Complex.I ≠ 0) hn
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩)
  have : q = (n : ℚ) := by exact_mod_cast hq
  simp [this]

section Involution

variable {S : Type*} [DecidableEq S] {σ : S → S}

/-- A sum over a finite set with an involution is the sum over representatives of the orbits of
the two values, halved at the fixed points. -/
theorem sum_transversal [Fintype S] {B : Finset S}
    (hB : ∀ s, ∃! y, y ∈ B ∧ (s = y ∨ s = σ y)) (f : S → ℂ) :
    ∑ s ∈ B, (f s + f (σ s)) / (if s = σ s then 2 else 1) = ∑ s, f s := by
  have hd : (B : Set S).PairwiseDisjoint fun y => ({y, σ y} : Finset S) := by
    intro y hy y' hy' hne
    refine disjoint_left.2 fun x hx hx' => hne ?_
    simp only [mem_insert, mem_singleton] at hx hx'
    exact (hB x).unique ⟨hy, hx⟩ ⟨hy', hx'⟩
  have hu : B.biUnion (fun y => ({y, σ y} : Finset S)) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, ⟨hy, hxy⟩, -⟩ := hB x
    exact mem_biUnion.2 ⟨y, hy, by simpa using hxy⟩
  rw [← hu, sum_biUnion hd]
  refine sum_congr rfl fun y _ => ?_
  rcases eq_or_ne y (σ y) with h | h
  · rw [if_pos h, ← h, insert_eq_of_mem (mem_singleton_self _), sum_singleton]
    ring
  · rw [if_neg h, sum_pair h, div_one]

/-- An involution of a finite type has a set of representatives of its orbits. -/
theorem exists_transversal [Finite S] (hσ : ∀ s, σ (σ s) = s) :
    ∃ B : Finset S, ∀ s, ∃! y, y ∈ B ∧ (s = y ∨ s = σ y) := by
  classical
  have := Fintype.ofFinite S
  let R : Setoid S :=
    { r := fun s y => s = y ∨ s = σ y
      iseqv := ⟨fun s => Or.inl rfl,
        fun {s y} h => h.imp Eq.symm fun e => by rw [e, hσ],
        fun {s y z} h h' => by
          rcases h with rfl | rfl
          · exact h'
          · rcases h' with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl (hσ z)⟩ }
  refine ⟨univ.image fun s => (Quotient.mk R s).out, fun s => ⟨(Quotient.mk R s).out,
    ⟨mem_image_of_mem _ (mem_univ s), R.symm (Quotient.mk_out s)⟩, ?_⟩⟩
  rintro y ⟨hy, hsy⟩
  obtain ⟨z, -, rfl⟩ := mem_image.1 hy
  have : (Quotient.mk R z) = Quotient.mk R s :=
    Quotient.sound (R.trans (R.symm (Quotient.mk_out z)) (R.symm hsy))
  rw [this]

end Involution

variable {G : Type*} [AddCommGroup G] [DecidableEq G] (b : G →+ G →+ AddCircle (1 : ℚ))

/-- The weight of the orbit of `x` for the class `c`. -/
def orbitWeight (k : ℕ) (c x : G) : ℂ :=
  circleExp (k • b x x) *
    ((circleExp (b x c) + circleExp (b (-x) c)) / (if x = -x then 2 else 1))

/-- Opposite representatives of an orbit have the same weight. -/
theorem orbitWeight_neg_left (k : ℕ) (c x : G) :
    orbitWeight b k c (-x) = orbitWeight b k c x := by
  simp only [orbitWeight, neg_neg, map_neg, AddMonoidHom.neg_apply, eq_comm (a := -x),
    add_comm (circleExp (-b x c))]

/-- Opposite classes give the same weights. -/
theorem orbitWeight_neg_right (k : ℕ) (c x : G) :
    orbitWeight b k (-c) x = orbitWeight b k c x := by
  simp only [orbitWeight, neg_neg, map_neg, AddMonoidHom.neg_apply,
    add_comm (circleExp (-b x c))]

variable [Fintype G]

/-- **The weights of the orbits add up to a Gauss sum**, in which every element counts once. -/
theorem sum_orbitWeight (k : ℕ) (c : G) {A : Finset G}
    (hA : ∀ x, ∃! y, y ∈ A ∧ (x = y ∨ x = -y)) :
    ∑ x ∈ A, orbitWeight b k c x = ∑ x, circleExp (k • b x x + b x c) := by
  rw [← sum_transversal hA]
  refine sum_congr rfl fun x _ => ?_
  simp only [orbitWeight, AddChar.map_add_eq_mul, map_neg, AddMonoidHom.neg_apply, neg_neg]
  ring

/-- **The Gauss sums of all classes** add up to the order of the group. -/
theorem sum_sum_circleExp (hb : ∀ x, (∀ y, b x y = 0) → x = 0) (k : ℕ) :
    ∑ h, ∑ x, circleExp (k • b x x + b x h) = Fintype.card G := by
  have hinner : ∀ x, ∑ h, circleExp (b x h) = if x = 0 then (Fintype.card G : ℂ) else 0 := by
    intro x
    refine ((circleExp.compAddMonoidHom (b x)).sum_eq_ite).trans
      (if_congr ⟨fun h => hb _ fun y => eq_zero_of_circleExp_eq_one ?_, ?_⟩ rfl rfl)
    · exact DFunLike.congr_fun h y
    · rintro rfl
      exact AddChar.ext _ _ fun y => by simp
  rw [sum_comm]
  simp only [AddChar.map_add_eq_mul, ← mul_sum, hinner]
  simp

end ConjectureProofs.GPPV

end

