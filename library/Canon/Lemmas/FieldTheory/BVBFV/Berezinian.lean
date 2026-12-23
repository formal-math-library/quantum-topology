/-
The Berezinian of changes of graded bases.
-/
import Canon.FieldTheory.BVBFV.OddSymplectic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Berezinians of changes of graded bases

On a graded space concentrated in finitely many degrees the Berezinian is multiplicative along
changes of bases (`BVBFV.berezinian_mul_berezinian`), so a value at one basis extends to exactly
one half-density (`BVBFV.isHalfDensity_extend`, `BVBFV.IsHalfDensity.eq_of_apply_eq`).
-/

open Module

noncomputable section

namespace BVBFV

variable {V : ℤ → Type*} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- The Berezinian is the product over the degrees of a finite set containing all non-zero
ones. -/
theorem berezinian_eq_prod (e e' : GradedBasis V) {s : Finset ℤ}
    (hs : ∀ g, Nontrivial (V g) → g ∈ s) :
    berezinian e e' = ∏ g ∈ s, (e g).det (e' g) ^ ((g.negOnePow : ℤˣ) : ℤ) := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun g hg => ?_
  by_contra hgs
  have : Subsingleton (V g) := not_nontrivial_iff_subsingleton.1 fun h => hgs (hs g h)
  have : IsEmpty (Fin (finrank ℝ (V g))) :=
    ⟨fun i => (e g).ne_zero i (Subsingleton.elim _ _)⟩
  exact hg (by simp)

/-- A Berezinian is not zero. -/
theorem berezinian_ne_zero (hfin : {g | Nontrivial (V g)}.Finite) (e e' : GradedBasis V) :
    berezinian e e' ≠ 0 := by
  rw [berezinian_eq_prod e e' (s := hfin.toFinset) fun g hg => hfin.mem_toFinset.2 hg]
  refine Finset.prod_ne_zero_iff.2 fun g _ => zpow_ne_zero _ fun h => ?_
  exact ((e g).isUnit_det (e' g)).ne_zero h

/-- **The Berezinian is multiplicative.** -/
theorem berezinian_mul_berezinian (hfin : {g | Nontrivial (V g)}.Finite)
    (e e' e'' : GradedBasis V) :
    berezinian e e' * berezinian e' e'' = berezinian e e'' := by
  have hs : ∀ g, Nontrivial (V g) → g ∈ hfin.toFinset := fun g hg => hfin.mem_toFinset.2 hg
  rw [berezinian_eq_prod e e' hs, berezinian_eq_prod e' e'' hs, berezinian_eq_prod e e'' hs,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [← mul_zpow, Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_mul,
    Basis.toMatrix_mul_toMatrix]

/-- The Berezinian of no change is one. -/
theorem berezinian_self (hfin : {g | Nontrivial (V g)}.Finite) (e : GradedBasis V) :
    berezinian e e = 1 :=
  mul_left_cancel₀ (berezinian_ne_zero hfin e e) ((berezinian_mul_berezinian hfin e e e).trans (mul_one _).symm)

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- **The half-density with a given value at a basis.** -/
theorem isHalfDensity_extend (hfin : {g | Nontrivial (V g)}.Finite) (e₀ : GradedBasis V) (x : X) :
    IsHalfDensity fun e => |berezinian e₀ e| ^ (1 / 2 : ℝ) • x := fun e e' => by
  change _ = _ • _ • x
  rw [smul_smul, mul_comm, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul,
    berezinian_mul_berezinian hfin]

/-- A half-density is determined by its value at a basis. -/
theorem IsHalfDensity.eq_of_apply_eq {Ψ Ψ' : GradedBasis V → X} (h : IsHalfDensity Ψ)
    (h' : IsHalfDensity Ψ') {e : GradedBasis V} (he : Ψ e = Ψ' e) : Ψ = Ψ' :=
  funext fun e' => by rw [h e e', h' e e', he]

end BVBFV
