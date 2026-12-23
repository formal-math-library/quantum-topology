/-
Products of brackets along the arcs of matchings of a row.
-/
import Canon.Lemmas.GilmerMasbaum.BracketMonomials
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsPairing
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateRows
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Brackets along the arcs of a row

The points of a row carry labels of blocks, weakly increasing along the row, and each label has a
vector of two variables.  The value of a matching at `A = -1` is the product over its arcs of the
brackets of the vectors at their ends.  A matching with an arc inside a block has value zero, and
the values of the others are linearly independent over every commutative ring: in the weight that
gives the second variable of the block `j` the weight `j` their leading terms are distinct
monomials, as in a block the right ends of arcs come before the left ends.

## Main definitions

* `Canon.PlanarMatching.rowBracket`

## Main results

* `Canon.PlanarMatching.sum_mul_eq_zero_of_sum_rowBracket`
-/

open Finset Polynomial
open scoped BigOperators

namespace Canon.PlanarMatching

variable {n g : ℕ} (κ : Type*) [CommRing κ]

/-- The first variable of a label. -/
noncomputable def fstVar (j : Fin g) : MvPolynomial (Fin g × Bool) κ :=
  MvPolynomial.X (j, false)

/-- The second variable of a label. -/
noncomputable def sndVar (j : Fin g) : MvPolynomial (Fin g × Bool) κ :=
  MvPolynomial.X (j, true)

/-- The left ends of the arcs of a matching of a row. -/
noncomputable def leftEnds (D : PlanarMatching 0 n) : Finset (Fin n) :=
  univ.filter fun x => x < rowMap D x

/-- The product over the arcs of the brackets of the vectors of their ends. -/
noncomputable def rowBracket (blk : Fin n → Fin g) (D : PlanarMatching 0 n) :
    MvPolynomial (Fin g × Bool) κ :=
  ∏ x ∈ leftEnds D, BracketMonomial.bracket (fstVar κ) (sndVar κ) (blk x) (blk (rowMap D x))

variable {κ}

theorem mem_leftEnds {D : PlanarMatching 0 n} {x : Fin n} :
    x ∈ leftEnds D ↔ x < rowMap D x := by
  simp [leftEnds]

theorem rowMap_rowMap (D : PlanarMatching 0 n) (x : Fin n) : rowMap D (rowMap D x) = x :=
  rowMap_involutive D x

theorem lt_rowMap_or_rowMap_lt (D : PlanarMatching 0 n) (x : Fin n) :
    x < rowMap D x ∨ rowMap D x < x :=
  lt_or_gt_of_ne (rowMap_ne D x).symm

/-- A point under an arc has its partner under the arc. -/
theorem rowMap_mem_of_mem (D : PlanarMatching 0 n) {x y : Fin n} (h₁ : x < y)
    (h₂ : y < rowMap D x) : x < rowMap D y ∧ rowMap D y < rowMap D x := by
  have hne : rowMap D y ≠ x := fun e => by
    have := congrArg (rowMap D) e
    rw [rowMap_rowMap] at this
    exact h₂.ne this
  have hne' : rowMap D y ≠ rowMap D x := fun e =>
    h₁.ne' ((rowMap_involutive D).injective e)
  refine ⟨?_, lt_of_le_of_ne (not_lt.1 (rowMap_noncrossing D x y h₁ h₂)) hne'⟩
  by_contra h
  have := rowMap_noncrossing D (rowMap D y) x (lt_of_le_of_ne (not_lt.1 h) hne)
    (by rwa [rowMap_rowMap])
  rw [rowMap_rowMap] at this
  exact this h₂

variable {blk : Fin n → Fin g}

/-- A matching with an arc inside a block has value zero. -/
theorem rowBracket_eq_zero {D : PlanarMatching 0 n} {x : Fin n}
    (h : blk x = blk (rowMap D x)) : rowBracket κ blk D = 0 := by
  rcases lt_rowMap_or_rowMap_lt D x with e | e
  · exact prod_eq_zero (mem_leftEnds.2 e) (by rw [← h, BracketMonomial.bracket_self])
  · refine prod_eq_zero (i := rowMap D x) (mem_leftEnds.2 (by rwa [rowMap_rowMap])) ?_
    rw [rowMap_rowMap, ← h, BracketMonomial.bracket_self]

/-- Two matchings of a row with the same left ends are equal. -/
theorem eq_of_leftEnds_eq {D D' : PlanarMatching 0 n} (h : leftEnds D = leftEnds D') : D = D' := by
  by_contra hne
  have hsome : ((leftEnds D).filter fun x => rowMap D x ≠ rowMap D' x).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hempty
    refine hne (rowMap_injective (funext fun x => ?_))
    rcases lt_rowMap_or_rowMap_lt D x with e | e
    · exact not_not.1 (hempty (mem_leftEnds.2 e))
    · have hz := not_not.1 (hempty (x := rowMap D x) (mem_leftEnds.2 (by rwa [rowMap_rowMap])))
      rw [rowMap_rowMap] at hz
      conv_rhs => rw [hz, rowMap_rowMap]
  -- the last left end at which they differ
  set x := _root_.Finset.max' _ hsome with hx
  obtain ⟨hxL, hxne⟩ := mem_filter.1 (max'_mem _ hsome)
  rw [← hx] at hxL hxne
  have hxL' : x ∈ leftEnds D' := h ▸ hxL
  have key : ∀ E E' : PlanarMatching 0 n, leftEnds E = leftEnds E' → x ∈ leftEnds E →
      x ∈ leftEnds E' → (∀ z ∈ leftEnds E, x < z → rowMap E z = rowMap E' z) →
      ¬rowMap E x < rowMap E' x := by
    intro E E' he hE hE' hlater hlt
    rw [mem_leftEnds] at hE hE'
    set y := rowMap E x
    have hyR : y ∉ leftEnds E' := by
      rw [← he, mem_leftEnds, rowMap_rowMap]
      exact not_lt.2 hE.le
    set z := rowMap E' y
    have hzy : z < y := by
      rcases lt_rowMap_or_rowMap_lt E' y with e | e
      · exact absurd (mem_leftEnds.2 e) hyR
      · exact e
    have hxz := (rowMap_mem_of_mem E' hE hlt).1
    have hz : z ∈ leftEnds E := by
      rw [he, mem_leftEnds, rowMap_rowMap]
      exact hzy
    have e := hlater z hz hxz
    rw [rowMap_rowMap] at e
    have e' := congrArg (rowMap E) e
    rw [rowMap_rowMap, rowMap_rowMap] at e'
    exact hxz.ne e'.symm
  have hlater : ∀ z ∈ leftEnds D, x < z → rowMap D z = rowMap D' z := fun z hz hxz => by
    by_contra e
    exact absurd (le_max' _ z (mem_filter.2 ⟨hz, e⟩)) (not_le.2 hxz)
  rcases lt_or_gt_of_ne hxne with e | e
  · exact key D D' h hxL hxL' hlater e
  · exact key D' D h.symm hxL' hxL (fun z hz hxz => (hlater z (h ▸ hz) hxz).symm) e

/-- In a block without arcs the right ends come before the left ends. -/
theorem right_before_left (hblk : Monotone blk) {D : PlanarMatching 0 n}
    (hD : ∀ x, blk x ≠ blk (rowMap D x)) {x z : Fin n} (hxz : blk x = blk z)
    (hx : x ∈ leftEnds D) (hz : z ∉ leftEnds D) : z < x := by
  rw [mem_leftEnds] at hx hz
  have hz' : rowMap D z < z := ((lt_rowMap_or_rowMap_lt D z).resolve_left hz)
  rcases lt_trichotomy z x with e | e | e
  · exact e
  · exact absurd (e ▸ hx) hz
  exfalso
  have squeeze : ∀ w, x ≤ w → w ≤ z → blk w = blk x := fun w h₁ h₂ =>
    le_antisymm (hxz.symm ▸ hblk h₂) (hblk h₁)
  rcases le_or_gt x (rowMap D z) with h | h
  · exact hD z (by rw [squeeze _ h hz'.le, hxz])
  · have hnc := rowMap_mem_of_mem D (x := rowMap D z) (y := x) h (by rwa [rowMap_rowMap])
    rw [rowMap_rowMap] at hnc
    exact hD x (squeeze _ hx.le hnc.2.le).symm

/-- The monomial of the leading term of a matching without arcs inside blocks. -/
noncomputable def leadExponent (blk : Fin n → Fin g) (D : PlanarMatching 0 n) :
    Fin g × Bool →₀ ℕ :=
  ∑ x ∈ leftEnds D, (Finsupp.single (blk x, false) 1 + Finsupp.single (blk (rowMap D x), true) 1)

theorem leadExponent_apply_false (blk : Fin n → Fin g) (D : PlanarMatching 0 n) (j : Fin g) :
    leadExponent blk D (j, false) = ((leftEnds D).filter fun x => blk x = j).card := by
  rw [card_filter]
  simp [leadExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem leadExponent_injOn (hblk : Monotone blk) {D D' : PlanarMatching 0 n}
    (hD : ∀ x, blk x ≠ blk (rowMap D x)) (hD' : ∀ x, blk x ≠ blk (rowMap D' x))
    (h : leadExponent blk D = leadExponent blk D') : D = D' := by
  refine eq_of_leftEnds_eq ?_
  by_contra hne
  -- in each block the left ends are a final segment with as many points
  have key : ∀ E E' : PlanarMatching 0 n, (∀ x, blk x ≠ blk (rowMap E x)) →
      (∀ x, blk x ≠ blk (rowMap E' x)) → leadExponent blk E = leadExponent blk E' →
      leftEnds E ⊆ leftEnds E' := by
    intro E E' hE hE' he x hx
    by_contra hx'
    have hsub : {z ∈ leftEnds E' | blk z = blk x} ⊂ {z ∈ leftEnds E | blk z = blk x} := by
      refine (ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, mem_filter.2 ⟨hx, rfl⟩, fun hm =>
        hx' (mem_filter.1 hm).1⟩
      obtain ⟨hzL, hzj⟩ := mem_filter.1 hz
      refine mem_filter.2 ⟨?_, hzj⟩
      by_contra hzE
      exact absurd (right_before_left hblk hE hzj.symm hx hzE)
        (not_lt.2 (right_before_left hblk hE' hzj hzL hx').le)
    have := card_lt_card hsub
    rw [← leadExponent_apply_false, ← leadExponent_apply_false, he] at this
    exact lt_irrefl _ this
  exact hne (Subset.antisymm (key D D' hD hD' h) (key D' D hD' hD h.symm))

/-- The total label of the right ends. -/
noncomputable def rightWeight (blk : Fin n → Fin g) (D : PlanarMatching 0 n) : ℕ :=
  ∑ x ∈ leftEnds D, (blk (rowMap D x) : ℕ)

/-- The substitution that weights the second variable of a label by the label. -/
noncomputable def weighted (κ : Type*) [CommRing κ] (g : ℕ) :
    MvPolynomial (Fin g × Bool) κ →ₐ[κ] (MvPolynomial (Fin g × Bool) κ)[X] :=
  MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * X ^ (if i.2 then (i.1 : ℕ) else 0)

/-- The coefficient of a product at the sum of bounds of the degrees. -/
theorem coeff_prod_sum {ι R : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X]) (d : ι → ℕ)
    (h : ∀ x ∈ s, (f x).natDegree ≤ d x) :
    (∏ x ∈ s, f x).coeff (∑ x ∈ s, d x) = ∏ x ∈ s, (f x).coeff (d x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ x ∈ s, (f x).natDegree ≤ d x := fun x hx => h x (mem_insert_of_mem hx)
    rw [prod_insert ha, sum_insert ha, prod_insert ha, ← ih hs]
    exact coeff_mul_add_eq_of_natDegree_le (h a (mem_insert_self a s))
      ((natDegree_prod_le _ _).trans (sum_le_sum hs))

/-- The leading part of the value of a matching without arcs inside blocks. -/
theorem coeff_weighted_rowBracket (hblk : Monotone blk) {D : PlanarMatching 0 n}
    (hD : ∀ x, blk x ≠ blk (rowMap D x)) :
    (weighted κ g (rowBracket κ blk D)).natDegree ≤ rightWeight blk D ∧
      (weighted κ g (rowBracket κ blk D)).coeff (rightWeight blk D) =
        MvPolynomial.monomial (leadExponent blk D) 1 := by
  classical
  have hf : ∀ x ∈ leftEnds D,
      (weighted κ g (BracketMonomial.bracket (fstVar κ) (sndVar κ) (blk x)
          (blk (rowMap D x)))).natDegree ≤ (blk (rowMap D x) : ℕ) ∧
        (weighted κ g (BracketMonomial.bracket (fstVar κ) (sndVar κ) (blk x)
          (blk (rowMap D x)))).coeff (blk (rowMap D x) : ℕ) =
        MvPolynomial.monomial
          (Finsupp.single (blk x, false) 1 + Finsupp.single (blk (rowMap D x), true) 1) 1 := by
    intro x hx
    have hlt : (blk x : ℕ) < (blk (rowMap D x) : ℕ) :=
      lt_of_le_of_ne (hblk (mem_leftEnds.1 hx).le) (Fin.val_ne_of_ne (hD x))
    have e : weighted κ g (BracketMonomial.bracket (fstVar κ) (sndVar κ) (blk x)
        (blk (rowMap D x))) =
        Polynomial.C (MvPolynomial.X (blk x, false) * MvPolynomial.X (blk (rowMap D x), true)) *
            X ^ (blk (rowMap D x) : ℕ) -
          Polynomial.C (MvPolynomial.X (blk x, true) * MvPolynomial.X (blk (rowMap D x), false)) *
            X ^ (blk x : ℕ) := by
      simp [weighted, BracketMonomial.bracket, fstVar, sndVar]
      ring
    rw [e]
    refine ⟨(natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _)
      ((natDegree_C_mul_X_pow_le _ _).trans hlt.le)), ?_⟩
    rw [coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow, if_pos rfl, if_neg hlt.ne', sub_zero]
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  rw [rowBracket, map_prod]
  refine ⟨(natDegree_prod_le _ _).trans (sum_le_sum fun x hx => (hf x hx).1), ?_⟩
  rw [rightWeight, coeff_prod_sum _ _ _ fun x hx => (hf x hx).1,
    prod_congr rfl fun x hx => (hf x hx).2, leadExponent, MvPolynomial.monomial_sum_one]

/-- **The values are independent.** If a combination of values vanishes, so does every weighting
of the matchings that vanishes on those with an arc inside a block. -/
theorem sum_mul_eq_zero_of_sum_rowBracket (hblk : Monotone blk) (τ : PlanarMatching 0 n → κ)
    (hτ : ∀ D x, blk x = blk (rowMap D x) → τ D = 0) (y : PlanarMatching 0 n → κ)
    (hy : ∑ D, MvPolynomial.C (y D) * rowBracket κ blk D = 0) : ∑ D, y D * τ D = 0 := by
  classical
  suffices H : ∀ D, (∀ x, blk x ≠ blk (rowMap D x)) → y D = 0 by
    refine sum_eq_zero fun D _ => ?_
    by_cases hD : ∀ x, blk x ≠ blk (rowMap D x)
    · rw [H D hD, zero_mul]
    · push Not at hD
      obtain ⟨x, hx⟩ := hD
      rw [hτ D x hx, mul_zero]
  intro D₀ hD₀
  by_contra hy₀
  set S : Finset (PlanarMatching 0 n) :=
    {D | (∀ x, blk x ≠ blk (rowMap D x)) ∧ y D ≠ 0}
  obtain ⟨Dm, hDm, hmax⟩ := S.exists_max_image (rightWeight blk) ⟨D₀, by simp [S, hD₀, hy₀]⟩
  simp only [S, mem_filter, mem_univ, true_and] at hDm
  have h := congrArg (fun q => MvPolynomial.coeff (leadExponent blk Dm)
    ((weighted κ g q).coeff (rightWeight blk Dm))) hy
  simp only [map_sum, map_mul, map_zero, coeff_zero, MvPolynomial.coeff_zero,
    Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum] at h
  rw [sum_eq_single Dm ?_ (by simp)] at h
  · rw [show weighted κ g (MvPolynomial.C (y Dm)) = Polynomial.C (MvPolynomial.C (y Dm)) by
        simp [weighted], Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      (coeff_weighted_rowBracket hblk hDm.1).2] at h
    exact hDm.2 (by simpa using h)
  · intro D _ hne
    have hC : weighted κ g (MvPolynomial.C (y D)) = Polynomial.C (MvPolynomial.C (y D)) := by
      simp [weighted]
    rw [hC, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
    by_cases hyD : y D = 0
    · rw [hyD, zero_mul]
    by_cases hD : ∀ x, blk x ≠ blk (rowMap D x)
    · obtain ⟨hdeg, hlead⟩ := coeff_weighted_rowBracket (κ := κ) hblk hD
      rcases (hmax D (by simp [S, hD, hyD])).lt_or_eq with e | e
      · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt e)]
        simp
      · rw [← e, hlead, MvPolynomial.coeff_monomial,
          if_neg fun he => hne (leadExponent_injOn hblk hD hDm.1 he), mul_zero]
    · push Not at hD
      obtain ⟨x, hx⟩ := hD
      simp [rowBracket_eq_zero hx]

end Canon.PlanarMatching
