/-
Tests of the graded Euler characteristic of a family of modules with two gradings.
-/
import Canon.Algebra.GradedEulerChar
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic

/-!
# Tests of the graded Euler characteristic

* When only finitely many of the modules have non-zero rank, the graded Euler characteristic is
  the finite sum of the terms `(-1) ^ d * rank (H d s) * t ^ s`; when infinitely many have
  non-zero rank it is `0`.
* It only depends on the modules up to linear isomorphism.
* Its coefficient at `t ^ s` is the Euler characteristic, in the sense of Mathlib, of the graded
  module `d ↦ H d s`.
* Raising the degrees by one changes its sign; it is additive for direct sums; a complex of
  finite-dimensional vector spaces and its homology have the same graded Euler characteristic.
* Values: a single group `ℤ` in bidegree `(0, 0)` gives `1`; in bidegree `(1, s)` it gives
  `-t ^ s`; a free group of rank `r` in bidegree `(d, s)` gives `(-1) ^ d * r * t ^ s`; finite
  groups do not count; over a field the rank is the dimension.
* The bigraded group of the Hopf link, four copies of `ℤ` in the bidegrees `(1; 1/2, 1/2)`,
  `(0; 1/2, -1/2)`, `(0; -1/2, 1/2)` and `(-1; -1/2, -1/2)`, gives
  `-(t₁^(1/2) - t₁^(-1/2)) * (t₂^(1/2) - t₂^(-1/2))`, and the collapsed group of the trefoil
  gives `T - 1 + T⁻¹`.
-/

namespace Module

namespace GradedEulerCharSanity

open AddMonoidAlgebra

/-! ### General properties -/

section General

variable {k : Type*} [Semiring k] {A : Type*} (H : ℤ → A → Type*)
  [∀ d s, AddCommMonoid (H d s)] [∀ d s, Module k (H d s)]

/-- If the rank of `H d s` vanishes outside a finite set of pairs `(d, s)`, the graded Euler
characteristic is the sum over this set. -/
theorem gradedEulerChar_eq_sum (F : Finset (ℤ × A))
    (hF : ∀ p, p ∉ F → Module.finrank k (H p.1 p.2) = 0) :
    gradedEulerChar k H =
      ∑ p ∈ F, single p.2 ((p.1.negOnePow : ℤ) * (Module.finrank k (H p.1 p.2) : ℤ)) := by
  unfold gradedEulerChar
  apply finsum_eq_sum_of_support_subset
  intro p hp
  by_contra hpF
  apply hp
  simp [hF p (by simpa using hpF)]

/-- If all the modules have rank `0`, the graded Euler characteristic is `0`. -/
theorem gradedEulerChar_eq_zero (h : ∀ d s, Module.finrank k (H d s) = 0) :
    gradedEulerChar k H = 0 := by
  rw [gradedEulerChar_eq_sum H ∅ (fun p _ => h p.1 p.2)]
  simp

/-- The graded Euler characteristic is `0` when infinitely many of the modules have non-zero
rank. -/
theorem gradedEulerChar_of_infinite
    (h : {p : ℤ × A | Module.finrank k (H p.1 p.2) ≠ 0}.Infinite) :
    gradedEulerChar k H = 0 := by
  unfold gradedEulerChar
  apply finsum_of_infinite_support
  refine h.mono ?_
  intro p hp
  simp only [Function.mem_support, ne_eq, single_eq_zero, mul_eq_zero, Nat.cast_eq_zero,
    not_or]
  exact ⟨Units.ne_zero _, hp⟩

/-- Families of modules that are isomorphic in every bidegree have the same graded Euler
characteristic. -/
theorem gradedEulerChar_congr (H' : ℤ → A → Type*) [∀ d s, AddCommMonoid (H' d s)]
    [∀ d s, Module k (H' d s)] (e : ∀ d s, H d s ≃ₗ[k] H' d s) :
    gradedEulerChar k H = gradedEulerChar k H' := by
  unfold gradedEulerChar
  congr 1
  funext p
  rw [(e p.1 p.2).finrank_eq]

end General

/-! ### Families of free modules -/

section Free

variable {A : Type*}

/-- The family of the free abelian groups of the ranks `r d s`. -/
theorem gradedEulerChar_fin_fun (r : ℤ → A → ℕ) (F : Finset (ℤ × A))
    (hF : ∀ p, p ∉ F → r p.1 p.2 = 0) :
    gradedEulerChar ℤ (fun d s => Fin (r d s) → ℤ) =
      ∑ p ∈ F, single p.2 ((p.1.negOnePow : ℤ) * (r p.1 p.2 : ℤ)) := by
  rw [gradedEulerChar_eq_sum (k := ℤ) (fun d s => Fin (r d s) → ℤ) F]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Module.finrank_fin_fun]
  · intro p hp
    rw [Module.finrank_fin_fun]
    exact hF p hp

/-- Over a field the rank is the dimension: the family of the vector spaces `ℚ ^ (r d s)`. -/
theorem gradedEulerChar_fin_fun_rat (r : ℤ → A → ℕ) (F : Finset (ℤ × A))
    (hF : ∀ p, p ∉ F → r p.1 p.2 = 0) :
    gradedEulerChar ℚ (fun d s => Fin (r d s) → ℚ) =
      ∑ p ∈ F, single p.2 ((p.1.negOnePow : ℤ) * (r p.1 p.2 : ℤ)) := by
  rw [gradedEulerChar_eq_sum (k := ℚ) (fun d s => Fin (r d s) → ℚ) F]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Module.finrank_fin_fun]
  · intro p hp
    rw [Module.finrank_fin_fun]
    exact hF p hp

/-- Finite groups have rank `0`: a family of powers of `ℤ / 5` has graded Euler characteristic
`0`, whatever the exponents. -/
theorem gradedEulerChar_torsion (r : ℤ → A → ℕ) :
    gradedEulerChar ℤ (fun d s => Fin (r d s) → ZMod 5) = 0 := by
  apply gradedEulerChar_eq_zero
  intro d s
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro x
  refine ⟨5, by norm_num, ?_⟩
  funext i
  have h5 : (5 : ZMod 5) = 0 := by decide
  simp [h5]

/-- The constant family `ℤ` over all bidegrees has infinitely many non-zero ranks, and its graded
Euler characteristic is `0` by convention. -/
theorem gradedEulerChar_const : gradedEulerChar ℤ (fun (_ : ℤ) (_ : ℤ) => ℤ) = 0 := by
  apply gradedEulerChar_of_infinite
  have h : {p : ℤ × ℤ | Module.finrank ℤ ℤ ≠ 0} = Set.univ := by
    ext p
    simp [Module.finrank_self]
  rw [h]
  exact Set.infinite_univ

end Free

/-! ### The Euler characteristic of Mathlib -/

/-- The coefficient of `t ^ s` in the graded Euler characteristic is the Euler characteristic of
the graded module `d ↦ H d s`, as defined in Mathlib, provided that only finitely many of the
modules have non-zero rank. -/
theorem coeff_gradedEulerChar_eq_eulerChar {k : Type*} [Ring k] {A : Type*} (H : ℤ → A → Type*)
    [∀ d s, AddCommGroup (H d s)] [∀ d s, Module k (H d s)]
    (hfin : {p : ℤ × A | Module.finrank k (H p.1 p.2) ≠ 0}.Finite) (s : A) :
    (gradedEulerChar k H).coeff s =
      GradedObject.eulerChar (ComplexShape.up ℤ) (fun d => ModuleCat.of k (H d s)) := by
  classical
  rw [gradedEulerChar_eq_sum H hfin.toFinset (by simp)]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [← Finset.sum_filter]
  rw [GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset (ComplexShape.up ℤ) _
    ((hfin.toFinset.filter (fun p => p.2 = s)).image Prod.fst)]
  · rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [← hp.2]
      rfl
    · intro p hp q hq h
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext h (hp.2.trans hq.2.symm)
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(d, s), ?_, rfl⟩
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨hd, rfl⟩

/-! ### Shifts, direct sums and homology -/

/-- Raising all degrees by one changes the sign of the graded Euler characteristic. -/
theorem gradedEulerChar_shift {k : Type*} [Semiring k] {A : Type*} (H : ℤ → A → Type*)
    [∀ d s, AddCommMonoid (H d s)] [∀ d s, Module k (H d s)] :
    gradedEulerChar k (fun d s => H (d + 1) s) = -gradedEulerChar k H := by
  have he : ∀ p : ℤ × A, ((Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl A)) p = (p.1 + 1, p.2) :=
    fun p => rfl
  unfold gradedEulerChar
  rw [← finsum_neg_distrib, ← finsum_comp_equiv ((Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl A))
    (f := fun p : ℤ × A => -single p.2 ((p.1.negOnePow : ℤ) * (Module.finrank k (H p.1 p.2) : ℤ)))]
  apply finsum_congr
  intro p
  rw [he]
  simp only [Int.negOnePow_succ, Units.val_neg, neg_mul, single_neg, neg_neg]

/-- The graded Euler characteristic is additive: the family of the direct sums `H d s × H' d s`
of finite-dimensional vector spaces has the sum of the two graded Euler characteristics. -/
theorem gradedEulerChar_prod {k : Type*} [Field k] {A : Type*} (H H' : ℤ → A → Type*)
    [∀ d s, AddCommGroup (H d s)] [∀ d s, Module k (H d s)] [∀ d s, Module.Finite k (H d s)]
    [∀ d s, AddCommGroup (H' d s)] [∀ d s, Module k (H' d s)] [∀ d s, Module.Finite k (H' d s)]
    (hfin : {p : ℤ × A | Module.finrank k (H p.1 p.2) ≠ 0}.Finite)
    (hfin' : {p : ℤ × A | Module.finrank k (H' p.1 p.2) ≠ 0}.Finite) :
    gradedEulerChar k (fun d s => H d s × H' d s) =
      gradedEulerChar k H + gradedEulerChar k H' := by
  classical
  have h1 : ∀ p, p ∉ hfin.toFinset ∪ hfin'.toFinset → Module.finrank k (H p.1 p.2) = 0 := by
    intro p hp
    by_contra h
    exact hp (Finset.mem_union_left _ (hfin.mem_toFinset.2 h))
  have h2 : ∀ p, p ∉ hfin.toFinset ∪ hfin'.toFinset → Module.finrank k (H' p.1 p.2) = 0 := by
    intro p hp
    by_contra h
    exact hp (Finset.mem_union_right _ (hfin'.mem_toFinset.2 h))
  rw [gradedEulerChar_eq_sum H _ h1, gradedEulerChar_eq_sum H' _ h2,
    gradedEulerChar_eq_sum (fun d s => H d s × H' d s) (hfin.toFinset ∪ hfin'.toFinset)
      (fun p hp => by rw [Module.finrank_prod, h1 p hp, h2 p hp]),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [Module.finrank_prod, Nat.cast_add, mul_add, single_add]

/-- The Euler–Poincaré principle: a complex of finite-dimensional vector spaces, with
differentials `δ d (d + 1) s` that raise the degree `d` by one and keep the grading `s`, and with
only finitely many non-zero terms, has the same graded Euler characteristic as its homology, the
kernels of the differentials modulo their images. -/
theorem gradedEulerChar_homology {k : Type*} [Field k] {A : Type*} (C : ℤ → A → Type*)
    [∀ d s, AddCommGroup (C d s)] [∀ d s, Module k (C d s)] [∀ d s, Module.Finite k (C d s)]
    (δ : ∀ d e s, C d s →ₗ[k] C e s)
    (hδ : ∀ d s x, δ d (d + 1) s (δ (d - 1) d s x) = 0)
    (hfin : {p : ℤ × A | Module.finrank k (C p.1 p.2) ≠ 0}.Finite) :
    gradedEulerChar k (fun d s => LinearMap.ker (δ d (d + 1) s) ⧸
      (LinearMap.range (δ (d - 1) d s)).submoduleOf (LinearMap.ker (δ d (d + 1) s))) =
      gradedEulerChar k C := by
  classical
  have he : ∀ p : ℤ × A, ((Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl A)) p = (p.1 + 1, p.2) :=
    fun p => rfl
  let b : ℤ × A → ℕ := fun p => Module.finrank k (LinearMap.range (δ (p.1 - 1) p.1 p.2))
  let z : ℤ × A → ℕ := fun p => Module.finrank k (LinearMap.ker (δ p.1 (p.1 + 1) p.2))
  have hC : ∀ p : ℤ × A, Module.finrank k (C p.1 p.2) = z p + b (p.1 + 1, p.2) := by
    intro p
    have h := LinearMap.finrank_range_add_finrank_ker (δ p.1 (p.1 + 1) p.2)
    have e : p.1 + 1 - 1 = p.1 := by omega
    change _ = Module.finrank k (LinearMap.ker (δ p.1 (p.1 + 1) p.2)) +
      Module.finrank k (LinearMap.range (δ (p.1 + 1 - 1) (p.1 + 1) p.2))
    rw [e]
    omega
  have hH : ∀ p : ℤ × A, Module.finrank k (LinearMap.ker (δ p.1 (p.1 + 1) p.2) ⧸
      (LinearMap.range (δ (p.1 - 1) p.1 p.2)).submoduleOf
        (LinearMap.ker (δ p.1 (p.1 + 1) p.2))) + b p = z p := by
    intro p
    have hle : LinearMap.range (δ (p.1 - 1) p.1 p.2) ≤ LinearMap.ker (δ p.1 (p.1 + 1) p.2) := by
      rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.2 (hδ p.1 p.2 x)
    have h1 := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range (δ (p.1 - 1) p.1 p.2)).submoduleOf (LinearMap.ker (δ p.1 (p.1 + 1) p.2)))
    have h2 := (Submodule.submoduleOfEquivOfLe hle).finrank_eq
    change _ + Module.finrank k (LinearMap.range (δ (p.1 - 1) p.1 p.2)) =
      Module.finrank k (LinearMap.ker (δ p.1 (p.1 + 1) p.2))
    omega
  have hb : ∀ p : ℤ × A, b p ≤ Module.finrank k (C p.1 p.2) := fun p =>
    Submodule.finrank_le _
  let f : ℤ × A → AddMonoidAlgebra ℤ A := fun p => single p.2 ((p.1.negOnePow : ℤ) * (b p : ℤ))
  let g : ℤ × A → AddMonoidAlgebra ℤ A := fun p => single p.2 ((p.1.negOnePow : ℤ) * (z p : ℤ))
  have hg : (Function.support g).Finite := by
    refine hfin.subset fun p hp h0 => hp ?_
    have h : z p = 0 := by have := hC p; omega
    change single p.2 ((p.1.negOnePow : ℤ) * (z p : ℤ)) = 0
    rw [h, Nat.cast_zero, mul_zero, single_zero]
  have hf : (Function.support f).Finite := by
    refine hfin.subset fun p hp h0 => hp ?_
    have h : b p = 0 := by have := hb p; omega
    change single p.2 ((p.1.negOnePow : ℤ) * (b p : ℤ)) = 0
    rw [h, Nat.cast_zero, mul_zero, single_zero]
  have hf' : (Function.support
      (fun p => f (((Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl A)) p))).Finite := by
    refine hfin.subset fun p hp h0 => hp ?_
    have h : b (p.1 + 1, p.2) = 0 := by have := hC p; omega
    change single p.2 (((p.1 + 1).negOnePow : ℤ) * (b (p.1 + 1, p.2) : ℤ)) = 0
    rw [h, Nat.cast_zero, mul_zero, single_zero]
  have hL : gradedEulerChar k (fun d s => LinearMap.ker (δ d (d + 1) s) ⧸
      (LinearMap.range (δ (d - 1) d s)).submoduleOf (LinearMap.ker (δ d (d + 1) s))) =
      ∑ᶠ p, (g p - f p) := by
    unfold gradedEulerChar
    apply finsum_congr
    intro p
    have h := hH p
    change _ = single p.2 ((p.1.negOnePow : ℤ) * (z p : ℤ)) -
      single p.2 ((p.1.negOnePow : ℤ) * (b p : ℤ))
    rw [← single_sub, ← mul_sub, ← h]
    push_cast
    ring_nf
  have hR : gradedEulerChar k C =
      ∑ᶠ p, (g p - f (((Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl A)) p)) := by
    unfold gradedEulerChar
    apply finsum_congr
    intro p
    have h := hC p
    change _ = single p.2 ((p.1.negOnePow : ℤ) * (z p : ℤ)) -
      single p.2 (((p.1 + 1).negOnePow : ℤ) * (b (p.1 + 1, p.2) : ℤ))
    rw [Int.negOnePow_succ, Units.val_neg, neg_mul, single_neg, sub_neg_eq_add, ← single_add,
      ← mul_add, h]
    push_cast
    rfl
  rw [hL, hR, finsum_sub_distrib hg hf, finsum_sub_distrib hg hf',
    finsum_comp_equiv ((Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl A))]

/-! ### Values -/

/-- One copy of `ℤ` in bidegree `(0, 0)`, as for the hat homology of the unknot: the graded Euler
characteristic is `1`. -/
theorem gradedEulerChar_single_zero :
    gradedEulerChar ℤ (fun (d s : ℤ) => Fin (if d = 0 ∧ s = 0 then 1 else 0) → ℤ) =
      (1 : AddMonoidAlgebra ℤ ℤ) := by
  rw [gradedEulerChar_fin_fun (fun (d s : ℤ) => if d = 0 ∧ s = 0 then 1 else 0) {(0, 0)}]
  · rw [Finset.sum_singleton, AddMonoidAlgebra.one_def]
    have e0 : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
    simp
  · intro p hp
    have hp' : ¬ (p.1 = 0 ∧ p.2 = 0) := fun h => hp (by simp [Prod.ext_iff, h.1, h.2])
    simp [hp']

/-- A free group of rank `r` in the single bidegree `(d₀, s₀)` contributes
`(-1) ^ d₀ * r * t ^ s₀`. -/
theorem gradedEulerChar_single {A : Type*} [DecidableEq A] (d₀ : ℤ) (s₀ : A) (r : ℕ) :
    gradedEulerChar ℤ (fun (d : ℤ) (s : A) => Fin (if d = d₀ ∧ s = s₀ then r else 0) → ℤ) =
      single s₀ ((d₀.negOnePow : ℤ) * (r : ℤ)) := by
  rw [gradedEulerChar_fin_fun (fun (d : ℤ) (s : A) => if d = d₀ ∧ s = s₀ then r else 0)
    {(d₀, s₀)}]
  · simp
  · intro p hp
    have hp' : ¬ (p.1 = d₀ ∧ p.2 = s₀) := fun h => hp (by simp [Prod.ext_iff, h.1, h.2])
    simp [hp']

/-- A copy of `ℤ` in odd degree counts negatively: in bidegree `(1, s)` it gives `-t ^ s`. -/
theorem gradedEulerChar_single_one (s₀ : ℤ) :
    gradedEulerChar ℤ (fun (d s : ℤ) => Fin (if d = 1 ∧ s = s₀ then 1 else 0) → ℤ) =
      -(LaurentPolynomial.T s₀ : LaurentPolynomial ℤ) := by
  rw [gradedEulerChar_single 1 s₀ 1]
  have e1 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
  rw [e1, Nat.cast_one, mul_one, AddMonoidAlgebra.single_neg]
  rfl

/-- The ranks of the collapsed hat homology of the trefoil: one copy of `ℤ` in each of the
bidegrees `(2, 1)`, `(1, 0)` and `(0, -1)`. -/
def trefoilRank (d s : ℤ) : ℕ :=
  if (d = 2 ∧ s = 1) ∨ (d = 1 ∧ s = 0) ∨ (d = 0 ∧ s = -1) then 1 else 0

/-- The graded Euler characteristic of the trefoil family is `T - 1 + T⁻¹`, the Alexander
polynomial of the trefoil. -/
theorem gradedEulerChar_trefoil :
    gradedEulerChar ℤ (fun d s : ℤ => Fin (trefoilRank d s) → ℤ) =
      (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) := by
  rw [gradedEulerChar_fin_fun trefoilRank {(2, 1), (1, 0), (0, -1)}]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : trefoilRank 2 1 = 1 := by decide
    have h2 : trefoilRank 1 0 = 1 := by decide
    have h3 : trefoilRank 0 (-1) = 1 := by decide
    simp only [h1, h2, h3]
    have e2 : ((2 : ℤ).negOnePow : ℤ) = 1 := by decide
    have e1 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
    have e0 : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
    rw [e2, e1, e0]
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.one_def, Nat.cast_one, mul_one,
      AddMonoidAlgebra.single_neg]
    abel
  · intro p hp
    have hp' : ¬ ((p.1 = 2 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = -1)) := by
      intro h
      apply hp
      rcases h with h | h | h <;> simp [Prod.ext_iff, h.1, h.2]
    simp [trefoilRank, hp']

/-- The ranks of the link Floer homology of the Hopf link: one copy of `ℤ` in each of the
bidegrees `(1; 1/2, 1/2)`, `(0; 1/2, -1/2)`, `(0; -1/2, 1/2)` and `(-1; -1/2, -1/2)`, the
degree first and then the two Alexander gradings. -/
def hopfRank (d : ℤ) (s : Fin 2 → ℚ) : ℕ :=
  if (d = 1 ∧ s = ![1 / 2, 1 / 2]) ∨ (d = 0 ∧ s = ![1 / 2, -1 / 2]) ∨
    (d = 0 ∧ s = ![-1 / 2, 1 / 2]) ∨ (d = -1 ∧ s = ![-1 / 2, -1 / 2]) then 1 else 0

/-- The graded Euler characteristic of the Hopf link family, in two variables with half-integer
exponents, is `-(t₁ ^ (1/2) - t₁ ^ (-1/2)) * (t₂ ^ (1/2) - t₂ ^ (-1/2))`; here
`t₁ ^ a * t₂ ^ b` is the basis element `single ![a, b] 1`. -/
theorem gradedEulerChar_hopf :
    gradedEulerChar ℤ (fun (d : ℤ) (s : Fin 2 → ℚ) => Fin (hopfRank d s) → ℤ) =
      -((single ![1 / 2, 0] 1 - single ![-1 / 2, 0] 1) *
        (single ![0, 1 / 2] 1 - single ![0, -1 / 2] 1) : AddMonoidAlgebra ℤ (Fin 2 → ℚ)) := by
  have hne : (![1 / 2, -1 / 2] : Fin 2 → ℚ) ≠ ![-1 / 2, 1 / 2] := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  rw [gradedEulerChar_fin_fun hopfRank
    {(1, ![1 / 2, 1 / 2]), (0, ![1 / 2, -1 / 2]), (0, ![-1 / 2, 1 / 2]), (-1, ![-1 / 2, -1 / 2])}]
  · have h1 : hopfRank 1 ![1 / 2, 1 / 2] = 1 := if_pos (Or.inl ⟨rfl, rfl⟩)
    have h2 : hopfRank 0 ![1 / 2, -1 / 2] = 1 := if_pos (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h3 : hopfRank 0 ![-1 / 2, 1 / 2] = 1 := if_pos (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h4 : hopfRank (-1) ![-1 / 2, -1 / 2] = 1 :=
      if_pos (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    have m1 : ((1 : ℤ), (![1 / 2, 1 / 2] : Fin 2 → ℚ)) ∉
        ({(0, ![1 / 2, -1 / 2]), (0, ![-1 / 2, 1 / 2]), (-1, ![-1 / 2, -1 / 2])} :
          Finset (ℤ × (Fin 2 → ℚ))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)
    have m2 : ((0 : ℤ), (![1 / 2, -1 / 2] : Fin 2 → ℚ)) ∉
        ({(0, ![-1 / 2, 1 / 2]), (-1, ![-1 / 2, -1 / 2])} : Finset (ℤ × (Fin 2 → ℚ))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hne h
      · exact absurd h (by decide)
    have m3 : ((0 : ℤ), (![-1 / 2, 1 / 2] : Fin 2 → ℚ)) ∉
        ({(-1, ![-1 / 2, -1 / 2])} : Finset (ℤ × (Fin 2 → ℚ))) := by
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      rintro ⟨h, -⟩
      exact absurd h (by decide)
    rw [Finset.sum_insert m1, Finset.sum_insert m2, Finset.sum_insert m3, Finset.sum_singleton]
    simp only [h1, h2, h3, h4]
    have e1 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
    have e0 : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
    have em : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
    rw [e1, e0, em]
    have a1 : (![1 / 2, 0] : Fin 2 → ℚ) + ![0, 1 / 2] = ![1 / 2, 1 / 2] := by
      ext i; fin_cases i <;> simp
    have a2 : (![1 / 2, 0] : Fin 2 → ℚ) + ![0, -1 / 2] = ![1 / 2, -1 / 2] := by
      ext i; fin_cases i <;> simp
    have a3 : (![-1 / 2, 0] : Fin 2 → ℚ) + ![0, 1 / 2] = ![-1 / 2, 1 / 2] := by
      ext i; fin_cases i <;> simp
    have a4 : (![-1 / 2, 0] : Fin 2 → ℚ) + ![0, -1 / 2] = ![-1 / 2, -1 / 2] := by
      ext i; fin_cases i <;> simp
    rw [sub_mul, mul_sub, mul_sub, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, a1, a2, a3, a4]
    simp only [Nat.cast_one, mul_one, AddMonoidAlgebra.single_neg]
    abel
  · intro p hp
    refine if_neg fun h => hp ?_
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h with h | h | h | h
    · exact Or.inl (Prod.ext h.1 h.2)
    · exact Or.inr (Or.inl (Prod.ext h.1 h.2))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext h.1 h.2)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext h.1 h.2)))

end GradedEulerCharSanity

end Module
