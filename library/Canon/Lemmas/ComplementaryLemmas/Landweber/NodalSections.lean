/-
A line bundle on a nodal cubic that is not trivial.
-/
import Mathlib.RingTheory.PicardGroup

/-!
# A line bundle on a nodal cubic

The polynomials over `ℚ` with equal values at `0` and `1` are the functions on a nodal cubic; those
with opposite values are the sections of a line bundle that is not trivial.
-/

noncomputable section

open Polynomial

namespace ComplementaryLemmas.Landweber

/-- The polynomials over `ℚ` with equal values at `0` and `1`. -/
def nodalFunctions : Subalgebra ℚ ℚ[X] := AlgHom.equalizer (aeval 0) (aeval 1 : ℚ[X] →ₐ[ℚ] ℚ)

/-- A polynomial lies in the ring if its values at `0` and `1` are equal. -/
theorem mem_nodalFunctions {f : ℚ[X]} : f ∈ nodalFunctions ↔ f.eval 0 = f.eval 1 := by
  rw [nodalFunctions, AlgHom.mem_equalizer, coe_aeval_eq_eval, coe_aeval_eq_eval]

/-- The polynomials over `ℚ` with opposite values at `0` and `1`. -/
def nodalSections : Submodule nodalFunctions ℚ[X] where
  carrier := {f | f.eval 1 = -f.eval 0}
  zero_mem' := by simp
  add_mem' hf hg := by
    simp only [Set.mem_ofPred_eq, eval_add] at hf hg ⊢
    rw [hf, hg]
    ring
  smul_mem' r f hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    rw [Subalgebra.smul_def, smul_eq_mul, eval_mul, eval_mul, hf, mem_nodalFunctions.mp r.2]
    ring

/-- A polynomial is a section if its values at `0` and `1` are opposite. -/
theorem mem_nodalSections {f : ℚ[X]} : f ∈ nodalSections ↔ f.eval 1 = -f.eval 0 := Iff.rfl

/-- The product of the module of sections with itself is the ring. -/
theorem nodalSections_mul_self : nodalSections * nodalSections = 1 := by
  refine le_antisymm (Submodule.mul_le.mpr fun f hf g hg ↦ ?_) (Submodule.one_le.mpr ?_)
  · rw [mem_nodalSections] at hf hg
    refine Submodule.mem_one.mpr ⟨⟨f * g, mem_nodalFunctions.mpr ?_⟩, rfl⟩
    rw [eval_mul, eval_mul, hf, hg]
    ring
  · have h : (1 : ℚ[X]) = (1 - 2 * X) * ((1 - 2 * X) * (1 + 4 * X * (1 - X))) +
        X * (1 - X) * (16 * X * (1 - X)) := by ring
    rw [h]
    refine add_mem (Submodule.mul_mem_mul ?_ ?_) (Submodule.mul_mem_mul ?_ ?_) <;>
    · rw [mem_nodalSections]
      norm_num

/-- The module of sections as an invertible submodule. -/
def nodalUnit : (Submodule nodalFunctions ℚ[X])ˣ :=
  ⟨nodalSections, nodalSections, nodalSections_mul_self, nodalSections_mul_self⟩

/-- The module of sections is invertible. -/
instance : Module.Invertible nodalFunctions nodalSections :=
  inferInstanceAs (Module.Invertible nodalFunctions nodalUnit)

/-- The module of sections is not free. -/
theorem not_free_nodalSections : ¬ Module.Free nodalFunctions nodalSections := by
  intro h
  have h1 : nodalUnit ∈ (Submodule.unitsToPic nodalFunctions ℚ[X]).ker :=
    CommRing.Pic.mk_eq_one_iff_free.mpr h
  rw [Submodule.ker_unitsToPic] at h1
  obtain ⟨x, hx⟩ := h1
  obtain ⟨r, hr, hrx⟩ := Polynomial.isUnit_iff.mp x.isUnit
  have h2 : (x : ℚ[X]) ∈ nodalSections := by
    have h3 : Submodule.span nodalFunctions {(x : ℚ[X])} = nodalSections := congrArg Units.val hx
    rw [← h3]
    exact Submodule.mem_span_singleton_self _
  rw [mem_nodalSections, ← hrx, eval_C, eval_C] at h2
  exact hr.ne_zero (by linarith)

end ComplementaryLemmas.Landweber
