/-
Irrational classes on closed surfaces of every genus.
-/
import Canon.CGP.IrrationalClass
import Canon.Lemmas.CGP.SurfaceOfPeriods
import Canon.Lemmas.FurtherTheory.OddTheory.SurfaceHomology

/-!
# Irrational classes on closed surfaces of every genus

On a closed surface without marked points, of any genus, a class is irrational exactly when no
value on a non-zero homology class is an integer modulo `2`, which is the definition of
Subsection 6.4 of the source; for complex periods on a basis of the homology this says that no
non-trivial integral combination of the periods is rational.  Irrational classes are generic.

## Main statements

* `Checks.CGPState.isIrrational_surfaceOfPeriods_iff_forall_intCast`
* `Checks.CGPState.isIrrational_surfaceOfPeriods_iff`
* `Checks.CGPState.dense_setOf_isIrrational`
-/

open AlgebraicTopology BordismB CGP

noncomputable section

namespace Checks.CGPState

variable (r : ℕ) (F : ExtendedSurface) {n : ℕ} (b : Fin n → F.surface.carrier)
  (hb : ∀ x : F.surface.carrier, ∃! i, b i ∈ connectedComponent x)

/-- The class of the surface with the periods `ψ` is irrational exactly when no value of `ψ` on a
non-zero homology class is rational. -/
theorem isIrrational_surfaceOfPeriods_iff_forall
    (ψ : FirstHomology F.surface.carrier →ₗ[ℤ] ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (surfaceOfPeriods r F b hb ψ).IsIrrational ↔ ∀ x, x ≠ 0 → ∀ q : ℚ,
      ψ x ≠ ((q : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
  forall_periodHom_ne_iff r F b hb ψ

/-- **The definition of Subsection 6.4.**  On a closed surface of any genus a class is irrational
exactly when no value on a non-zero homology class is an integer modulo `2`. -/
theorem isIrrational_surfaceOfPeriods_iff_forall_intCast
    (ψ : FirstHomology F.surface.carrier →ₗ[ℤ] ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (surfaceOfPeriods r F b hb ψ).IsIrrational ↔ ∀ x, x ≠ 0 → ∀ k : ℤ,
      ψ x ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  rw [isIrrational_surfaceOfPeriods_iff_forall]
  refine ⟨fun h x hx k hk => h x hx k (by rw [hk, Rat.cast_intCast]), fun h x hx q hq => ?_⟩
  have : IsAddTorsionFree (FirstHomology F.surface.carrier) :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.1
      (FurtherTheory.OddTheory.isTorsionFree_homologyGroup F.surface 1)
  refine h (q.den • x) (fun h0 => hx (IsAddTorsionFree.nsmul_right_injective q.den_nz
    (h0.trans (nsmul_zero _).symm))) q.num ?_
  rw [map_nsmul, hq, ← QuotientAddGroup.mk_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  exact_mod_cast Rat.den_mul_eq_num q

variable {ι : Type*} [Fintype ι] (e : Module.Basis ι ℤ (FirstHomology F.surface.carrier))

/-- For complex periods `α` on a basis of the homology, the class is irrational exactly when no
non-trivial integral combination of the periods is rational. -/
theorem isIrrational_surfaceOfPeriods_iff (α : ι → ℂ) :
    (surfaceOfPeriods r F b hb (periods F e α)).IsIrrational ↔
      ∀ c : ι → ℤ, c ≠ 0 → ∀ q : ℚ, ∑ i, (c i : ℂ) * α i ≠ q :=
  forall_periodHom_surfaceOfPeriods_ne_iff r F b hb e α

/-- **Irrational classes are generic**: they are dense among the classes given by their complex
periods on a basis of the homology. -/
theorem dense_setOf_isIrrational :
    Dense {α : ι → ℂ | (surfaceOfPeriods r F b hb (periods F e α)).IsIrrational} := by
  simpa only [isIrrational_surfaceOfPeriods_iff] using dense_setOf_forall_sum_ne

end Checks.CGPState
