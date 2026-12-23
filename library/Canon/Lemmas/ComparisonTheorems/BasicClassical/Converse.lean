import Canon.Lemmas.ComparisonTheorems.BasicClassical.ExceptionalFamilies
import Canon.Lemmas.ComparisonTheorems.BasicClassical.MatrixFamilies
import Canon.Lemmas.LieAlgebra.Classification.EvenBridge
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# Basic simple Lie superalgebras are basic classical

A simple Lie algebra is metrized by its Killing form and has radical zero.  Together with the
listed families this shows that a basic simple Lie superalgebra has a nondegenerate even
supersymmetric invariant form and a reductive even part.

## Main results

* `ComparisonTheorems.BasicClassical.exists_isMetrized_of_isBasicSimple`
-/

namespace ComparisonTheorems.BasicClassical

open LieSuperalgebraB

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L}

/-- A simple finite-dimensional Lie superalgebra with zero odd part is metrized by its Killing
form, and its even part is reductive. -/
theorem exists_isMetrized_of_part_one_eq_bot [Module.Finite K L] (hs : g.IsSimple)
    (hodd : g.part 1 = ⊥) :
    (∃ B, g.IsMetrized B) ∧ LieAlgebra.HasCentralRadical K (g.part 0) := by
  have h2 : IsUnit (2 : K) := two_ne_zero.isUnit
  let _ := g.lieRing hodd h2
  let _ := g.lieAlgebra hodd h2
  have : LieAlgebra.IsSimple K L := (g.isSimple_iff_lieAlgebra_isSimple hodd h2).1 hs
  have h0 : ∀ x ∈ g.part 1, x = 0 := fun x hx ↦ (Submodule.mem_bot K).1 (hodd ▸ hx)
  refine ⟨⟨killingForm K L, LieAlgebra.IsKilling.killingForm_nondegenerate K L,
    fun x _ y hy ↦ ?_, fun i j x y hx hy ↦ ?_, LieModule.traceForm_apply_lie_apply K L L⟩, ?_⟩
  · rw [h0 y hy, map_zero, map_zero, LinearMap.zero_apply]
    exact ⟨rfl, rfl⟩
  · rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · rw [ZMod.val_zero, zero_mul, pow_zero, one_mul]
      exact LieModule.traceForm_comm K L L x y
    · rw [h0 x hx, map_zero, map_zero, LinearMap.zero_apply, mul_zero]
  · let e : L ≃ₗ⁅K⁆ g.part 0 :=
      { (Submodule.topEquiv (R := K) (M := L)).symm ≪≫ₗ
          LinearEquiv.ofEq _ _ (g.part_zero_eq_top hodd).symm with
        map_lie' := rfl }
    exact hasCentralRadical_of_lieEquiv e
      (LieAlgebra.hasCentralRadical_of_radical_le K L (by simp))

/-- **A basic simple Lie superalgebra is basic classical.**  A simple Lie algebra and every simple
member of the families `sl(m|n)` with `m ≠ n`, `psl(n|n)`, `osp(m|2n)`, `D(2,1;α)`, `F(4)` and
`G(3)` has a nondegenerate even supersymmetric invariant form and a reductive even part. -/
theorem exists_isMetrized_of_isBasicSimple [IsAlgClosed K] (h : g.IsBasicSimple) :
    (∃ B, g.IsMetrized B) ∧ LieAlgebra.HasCentralRadical K (g.part 0) := by
  obtain ⟨hfin, hs, hodd | ⟨m, n, hmn, hg⟩ | ⟨n, hg⟩ | ⟨m, n, hg⟩ | ⟨α, h0, h1, hg⟩ | hg | hg⟩ := h
  · exact exists_isMetrized_of_part_one_eq_bot hs hodd
  · exact exists_isMetrized_of_isSl hmn hg
  · refine exists_isMetrized_of_isPsl (Nat.pos_of_ne_zero ?_) hg
    rintro rfl
    obtain ⟨-, -, φ, hφ, -⟩ := hg
    obtain ⟨⟨x, y, hxy⟩, -⟩ := hs
    obtain ⟨x', rfl⟩ := hφ x
    have hx' : x' = 0 := Subtype.ext (Subsingleton.elim _ _)
    exact hxy (by rw [hx', map_zero, map_zero, LinearMap.zero_apply])
  · exact exists_isMetrized_of_isOsp hg
  · exact exists_isMetrized_of_isDTwoOneAlpha h0 h1 hg
  · exact exists_isMetrized_of_isFFour hg
  · exact exists_isMetrized_of_isGThree hg

end ComparisonTheorems.BasicClassical
