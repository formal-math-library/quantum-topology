/-
Riemann–Roch for the two-chart complex of a glued line.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Places.Glue
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch

/-!
# The Euler characteristic of a glued line

The lattice family of a line glued by a unit `t` on two affine sets of places is the family of the
divisor that is `0` on the first set and `-ord t` off it, so the kernel and the cokernel of
`(a, b) ↦ a - t b` are finite-dimensional and their dimensions differ by Riemann–Roch.

## Main results

* `CurveField.glueFamily_eq_divisorLattice`, `CurveField.finrank_glueDifference`.
-/

noncomputable section

universe u

open AlgebraicSet Module

namespace CurveField

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {A₀ A₁ : Set (Place k K)}
  {t : regularOn (k := k) (A₀ ∩ A₁)}

open scoped Classical in
/-- The divisor of a glued line: minus the order of the transition off the first chart. -/
def glueDivisor (h₀ : IsAffineSet A₀) (t : K) : Place k K →₀ ℤ :=
  Finsupp.ofSupportFinite (fun x ↦ if x ∈ A₀ then 0 else -ord x t)
    (h₀.finite_compl.subset fun x hx h ↦ hx (by simp [h]))

/-- The coefficients of the divisor on the first chart. -/
theorem glueDivisor_of_mem (h₀ : IsAffineSet A₀) (t : K) {x : Place k K} (hx : x ∈ A₀) :
    glueDivisor h₀ t x = 0 := by
  classical
  exact if_pos hx

/-- The coefficients of the divisor off the first chart. -/
theorem glueDivisor_of_notMem (h₀ : IsAffineSet A₀) (t : K) {x : Place k K} (hx : x ∉ A₀) :
    glueDivisor h₀ t x = -ord x t := by
  classical
  exact if_neg hx

/-- The degree of the divisor of a glued line. -/
theorem degree_glueDivisor (h₀ : IsAffineSet A₀) (t : K) :
    degree (glueDivisor h₀ t) = -∑ x ∈ h₀.finite_compl.toFinset, ord x t := by
  rw [degree, Finsupp.sum_of_support_subset (glueDivisor h₀ t) ?_ _ (fun _ _ ↦ rfl),
    ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun x hx ↦ glueDivisor_of_notMem h₀ t (by simpa using hx)
  · intro x hx
    rw [Finsupp.mem_support_iff] at hx
    simpa using fun h ↦ hx (glueDivisor_of_mem h₀ t h)

/-- The family of a glued line is that of its divisor. -/
theorem glueFamily_eq_divisorLattice (h₀ : IsAffineSet A₀) (ht0 : (t : K) ≠ 0) :
    glueFamily A₀ A₁ t = divisorLattice (glueDivisor h₀ t) := by
  funext x
  ext f
  rw [divisorLattice, mem_ordGE]
  by_cases hx : x ∈ A₀
  · rw [mem_glueFamily_of_mem _ _ _ hx, glueDivisor_of_mem h₀ _ hx, neg_zero]
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    · simp [hf, mem_ring_iff x hf]
  · rw [mem_glueFamily_of_notMem _ _ _ hx ht0, glueDivisor_of_notMem h₀ _ hx, neg_neg]
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    · rw [mem_ring_iff x (mul_ne_zero (inv_ne_zero ht0) hf), ord_mul x (inv_ne_zero ht0) hf,
        ord_inv, or_iff_right hf]
      omega

/-- **Riemann–Roch for a glued line.** -/
theorem finrank_glueDifference [IsAlgClosed k] [IsCurveField k K] (h₀ : IsAffineSet A₀)
    (h₁ : IsAffineSet A₁) (hcov : A₀ ∪ A₁ = Set.univ)
    (ht : ∀ x ∈ A₀ ∩ A₁, (t : K)⁻¹ ∈ x.ring) (ht0 : (t : K) ≠ 0) :
    FiniteDimensional k (LinearMap.ker (glueDifference A₀ A₁ t)) ∧
      FiniteDimensional k
        (regularOn (k := k) (A₀ ∩ A₁) ⧸ LinearMap.range (glueDifference A₀ A₁ t)) ∧
      (finrank k (regularOn (k := k) (A₀ ∩ A₁) ⧸
          LinearMap.range (glueDifference A₀ A₁ t)) : ℤ) -
        finrank k (LinearMap.ker (glueDifference A₀ A₁ t)) =
          (genus k K : ℤ) - 1 - degree (glueDivisor h₀ (t : K)) := by
  have e := glueFamily_eq_divisorLattice (A₁ := A₁) h₀ ht0
  have hfin : IsFiniteFamily (glueFamily A₀ A₁ t) :=
    e ▸ (isLatticeFamily_divisorLattice _).isFiniteFamily
  have := hfin.1
  have := hfin.2
  refine ⟨Module.Finite.equiv (kerGlueEquiv hcov ht ht0).symm,
    Module.Finite.equiv (cokerGlueEquiv h₀ h₁ hcov ht ht0).symm, ?_⟩
  have hchi := chi_divisorLattice (k := k) (glueDivisor h₀ (t : K))
  rw [← e, chi] at hchi
  rw [(kerGlueEquiv hcov ht ht0).finrank_eq, (cokerGlueEquiv h₀ h₁ hcov ht ht0).finrank_eq]
  linarith

end CurveField
