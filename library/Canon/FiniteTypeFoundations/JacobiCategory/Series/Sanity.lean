import Canon.FiniteTypeFoundations.JacobiCategory.Series
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Degree

/-!
# Tests for the series of coloured diagrams

A series has one term of each degree, its product is the disjoint union, and it is the completion
of the space of diagrams for the degree.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace JacobiCategorySeriesSanity

open DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C C' : Type}

/-- Any choice of one term in each degree is a series, and the terms determine the series. -/
theorem existsUnique_series (a : ∀ d, degreePart k C d) :
    ∃! x : JacobiSeries k C, ∀ d, GradedCompletion.component _ d x = a d :=
  ⟨GradedCompletion.mk _ a, GradedCompletion.component_mk a, fun _ hy =>
    GradedCompletion.ext fun d => (hy d).trans (GradedCompletion.component_mk a d).symm⟩

/-- The product of series is the disjoint union, degree by degree. -/
theorem series_component_mul (x y : JacobiSeries k C) (d : ℕ) :
    GradedCompletion.component _ d (x * y) = ∑ p ∈ Finset.antidiagonal d,
      mulHom k C (GradedCompletion.component _ p.1 x) (GradedCompletion.component _ p.2 y) :=
  GradedCompletion.component_mul d x y

/-- The completion has the same terms as the library's completed space of based diagrams. -/
theorem exists_linearEquiv_completed :
    ∃ e : JacobiSeries k C ≃ₗ[k] BasedSpace.Completed k (Empty.elim : Empty → Bool) C,
      ∀ x d, (e x).1 d = GradedCompletion.component _ d x :=
  ⟨{ toFun := fun x => ⟨fun d => GradedCompletion.component (degreePart k C) d x,
      fun d => GradedCompletion.component_mem d x⟩
     map_add' := fun x y => Subtype.ext (funext fun _ => map_add _ x y)
     map_smul' := fun r x => Subtype.ext (funext fun _ => map_smul _ r x)
     invFun := fun a => GradedCompletion.mk _ fun d => ⟨a.1 d, a.2 d⟩
     left_inv := fun _ => GradedCompletion.ext fun d => GradedCompletion.component_mk _ d
     right_inv := fun a => Subtype.ext (funext fun d => GradedCompletion.component_mk
      (fun e => (⟨a.1 e, a.2 e⟩ : degreePart k C e)) d) },
    fun _ _ => rfl⟩

/-- The series `∑ d, (d!)⁻¹ • (x — y)^d` of powers of one strut, its term of degree `d` being the
disjoint union of `d` struts over `d!`. -/
def strutPowers (x y : C) : JacobiSeries ℚ C :=
  GradedCompletion.mk _ fun d => ⟨(d.factorial : ℚ)⁻¹ • strut ℚ x y ^ d,
    Submodule.smul_mem _ _ (by simpa using SetLike.pow_mem_graded d (strut_mem_degreePart x y))⟩

/-- **The exponential of a strut is a series whose term in degree `d` is `d` struts over `d!`:**
a strut counts one degree, and there is a non-zero term in every degree. -/
theorem strutPowers_terms (d : ℕ) :
    GradedCompletion.component _ d (strutPowers (0 : Fin 2) 1) =
        (d.factorial : ℚ)⁻¹ • strut ℚ 0 1 ^ d ∧
      GradedCompletion.component _ d (strutPowers (0 : Fin 2) 1) ≠ 0 := by
  have h : GradedCompletion.component _ d (strutPowers (0 : Fin 2) 1) =
      (d.factorial : ℚ)⁻¹ • strut ℚ 0 1 ^ d := GradedCompletion.component_mk _ d
  refine ⟨h, fun h0 => ?_⟩
  have h' := congrArg (crossEval ℚ fun (_ : Fin 2) a => if a = 0 then (1 : ℚ) else 0)
    (h.symm.trans h0)
  have hpow : ∀ n : ℕ, crossEval ℚ (fun (_ : Fin 2) a => if a = 0 then (1 : ℚ) else 0)
      (strut ℚ (0 : Fin 2) 1 ^ n) = 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero, crossEval_one]
    | succ n ih =>
      rw [pow_succ, crossEval_mul, ih, crossEval_strut]
      simp
  rw [map_zero, map_smul, hpow] at h'
  simp [Nat.factorial_ne_zero] at h'

/-- A strut sits in degree one of a series and in no other: as the coefficient of degree two it
gives no series. -/
theorem monomial_mem_iff :
    PowerSeries.monomial 1 (strut ℚ (0 : Fin 2) 1) ∈ JacobiSeries ℚ (Fin 2) ∧
      PowerSeries.monomial 2 (strut ℚ (0 : Fin 2) 1) ∉ JacobiSeries ℚ (Fin 2) := by
  refine ⟨GradedCompletion.mem_iff.mpr fun d => ?_, fun h => ?_⟩
  · rw [PowerSeries.coeff_monomial]
    split_ifs with hd
    · subst hd
      exact strut_mem_degreePart _ _
    · exact Submodule.zero_mem _
  · have h2 := GradedCompletion.mem_iff.mp h 2
    rw [PowerSeries.coeff_monomial, if_pos rfl] at h2
    have h1 := congrArg (crossEval ℚ fun _ a => if a = 0 then (1 : ℚ) else 0)
      (eq_zero_of_mem_degreePart_of_ne h2 (strut_mem_degreePart _ _) (by decide))
    simp [crossEval_strut] at h1

/-- The constant power series of a strut is no series: its term of degree zero has degree one. -/
theorem C_strut_notMem :
    PowerSeries.C (strut ℚ (0 : Fin 2) 1) ∉ JacobiSeries ℚ (Fin 2) := by
  intro h
  have h0 : strut ℚ (0 : Fin 2) 1 ∈ degreePart ℚ (Fin 2) 0 := by
    simpa using GradedCompletion.mem_iff.mp h 0
  have h1 := congrArg (crossEval ℚ fun _ a => if a = 0 then (1 : ℚ) else 0)
    (eq_zero_of_mem_degreePart_of_ne h0 (strut_mem_degreePart _ _) (by decide))
  simp [crossEval_strut] at h1

/-- The identity has the empty diagram in degree zero and nothing in the other degrees. -/
theorem component_one (d : ℕ) :
    GradedCompletion.component _ d (1 : JacobiSeries k C) =
      if d = 0 then of k (Diagram.nil (Fin 0) (Fin 0)) Fin.elim0 else 0 :=
  (GradedCompletion.component_one d).trans (by rw [one_def])

end JacobiCategorySeriesSanity

end FiniteTypeFoundations

end
