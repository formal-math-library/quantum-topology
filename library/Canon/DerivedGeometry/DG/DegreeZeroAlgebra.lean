import Canon.DerivedGeometry.DG.Algebra
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Commutative algebras as commutative dg algebras

A commutative algebra sits in degree zero with zero differential.  The polynomial algebras are
semifree, on their variables in degree zero: they model the affine spaces.

## Main definitions

* `CommDGAlgCat.ofAlgebra k A`: the algebra `A` in degree zero;
* `DerivedGeometry.polynomialDGAlgebra k n`: the polynomials in `n` variables, as a semifree
  algebra.
-/

universe u

open CategoryTheory

namespace CommDGAlgCat

variable (k : Type u) [CommRing k]

section Ring

variable (A : Type u) [Ring A] [Algebra k A]

/-- The grading of an algebra that is concentrated in degree zero. -/
def degreeZeroDeg (n : ℤ) : Submodule k A := if n = 0 then ⊤ else ⊥

variable {k A}

theorem eq_zero_of_mem_degreeZeroDeg {n : ℤ} (hn : n ≠ 0) {x : A}
    (hx : x ∈ degreeZeroDeg k A n) : x = 0 := by
  simpa [degreeZeroDeg, hn] using hx

theorem mem_degreeZeroDeg_zero (x : A) : x ∈ degreeZeroDeg k A 0 := by
  simp [degreeZeroDeg]

variable (k A)

instance degreeZeroDeg.gradedMonoid : SetLike.GradedMonoid (degreeZeroDeg k A) where
  one_mem := mem_degreeZeroDeg_zero _
  mul_mem i j a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · rw [hi, hj, add_zero]
        exact mem_degreeZeroDeg_zero _
      · simp [eq_zero_of_mem_degreeZeroDeg hj hb]
    · simp [eq_zero_of_mem_degreeZeroDeg hi ha]

theorem isInternal_degreeZeroDeg : DirectSum.IsInternal (degreeZeroDeg k A) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_)
    (eq_top_iff.2 (le_iSup_of_le 0 (by simp [degreeZeroDeg])))
  by_cases hi : i = 0
  · subst hi
    have : ⨆ (j : ℤ) (_ : j ≠ 0), degreeZeroDeg k A j = ⊥ := by
      simp only [iSup_eq_bot]
      intro j hj
      simp [degreeZeroDeg, hj]
    simp [this]
  · simp [degreeZeroDeg, hi]

noncomputable instance degreeZeroDeg.gradedAlgebra : GradedAlgebra (degreeZeroDeg k A) :=
  { degreeZeroDeg.gradedMonoid k A with
    toDecomposition := (isInternal_degreeZeroDeg k A).chooseDecomposition }

/-- An algebra in degree zero, with zero differential, as a dg algebra. -/
noncomputable abbrev degreeZeroDGAlgCat : DGAlgCat.{u} k where
  carrier := A
  deg := degreeZeroDeg k A
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_mul _ _ := by simp

end Ring

variable (A : Type u) [CommRing A] [Algebra k A]

/-- A commutative algebra as a commutative dg algebra: it sits in degree zero and the
differential vanishes.

See more: standard textbooks -/
noncomputable abbrev ofAlgebra : CommDGAlgCat.{u} k :=
  ⟨degreeZeroDGAlgCat k A, fun {m n x y} hx hy => by
    by_cases hm : m = 0
    · simp [hm, mul_comm x y]
    · simp [eq_zero_of_mem_degreeZeroDeg hm hx]⟩

end CommDGAlgCat

namespace DerivedGeometry

variable (k : Type u) [CommRing k] (n : ℕ)

/-- A polynomial algebra in finitely many variables is semifree, on its variables. -/
theorem isSemifree_ofAlgebra_mvPolynomial :
    IsSemifree (CommDGAlgCat.ofAlgebra k (MvPolynomial (Fin n) k)) := by
  refine ⟨ULift.{u} (Fin n), inferInstance, fun i => MvPolynomial.X i.down, fun _ => 0,
    fun _ => CommDGAlgCat.mem_degreeZeroDeg_zero _, fun _ h => (Nat.not_odd_zero h).elim, ?_⟩
  let r : (Fin n →₀ ℕ) ≃
      {e : ULift.{u} (Fin n) →₀ ℕ // ∀ i, Odd (0 : ℕ) → e i ≤ 1} :=
    (Finsupp.domCongr Equiv.ulift.symm).toEquiv.trans
      (Equiv.subtypeUnivEquiv fun e i h => absurd h (by decide)).symm
  refine ⟨(MvPolynomial.basisMonomials (Fin n) k).reindex r, fun e => ?_⟩
  rw [Module.Basis.reindex_apply, MvPolynomial.coe_basisMonomials]
  show MvPolynomial.monomial (r.symm e) 1 = orderedMonomial _ e.1
  rw [orderedMonomial, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
  show Finsupp.prod (Finsupp.domCongr Equiv.ulift e.1) _ = Finsupp.prod e.1 _
  exact Finsupp.prod_equivMapDomain _ _ _

/-- The polynomial algebra in `n` variables as a semifree commutative dg algebra in degree zero:
the algebra of functions on affine `n`-space.

See more: standard textbooks -/
noncomputable abbrev polynomialDGAlgebra : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  ⟨CommDGAlgCat.ofAlgebra k (MvPolynomial (Fin n) k), isSemifree_ofAlgebra_mvPolynomial k n⟩

end DerivedGeometry
