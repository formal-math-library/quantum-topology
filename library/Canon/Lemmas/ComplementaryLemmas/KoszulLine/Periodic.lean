import Canon.Lemmas.ComplementaryLemmas.DerivedDGModules
import Canon.Lemmas.ComplementaryLemmas.KoszulLine.Series

/-!
# The periodic module

The Laurent polynomials `k[x, x⁻¹]` are a module over `k[x]` on which `x` acts invertibly, so their
tensor product with `k` is zero.

## Main definitions and results

All names are in `ComplementaryLemmas.KoszulLine`.

* `periodic k`: the module `k[x, x⁻¹]`.
* `isZero_tensorAug_periodic`: the functor `- ⊗_S k` takes it to zero.
* `not_homologyVanishes_periodic`: it is not zero itself.
-/

universe u

open CategoryTheory DerivedGeometry Limits

noncomputable section

namespace ComplementaryLemmas.KoszulLine

variable (k : Type u) [Field k]

/-- The degree `-2 n` of `x ^ n`. -/
abbrev laurentDegree : ℤ →+ ℤ :=
  AddMonoidHom.mulLeft (-2)

/-- The module `k[x, x⁻¹]` over `k[x]`. -/
def periodic : DGModule (polynomialAlgebra k) :=
  ofOperator (V := AddMonoidAlgebra k ℤ) (AddMonoidAlgebra.gradeBy k laurentDegree)
    (d := 0) (X := LinearMap.mulLeft k (AddMonoidAlgebra.single 1 1))
    (AddMonoidAlgebra.gradeBy.isInternal laurentDegree)
    (fun _ _ _ => zero_mem _) (fun _ => rfl)
    (fun n v hv => by
      have h := SetLike.mul_mem_graded (A := AddMonoidAlgebra.gradeBy k laurentDegree)
        (AddMonoidAlgebra.single_mem_gradeBy laurentDegree 1 (1 : k)) hv
      rwa [show laurentDegree 1 + n = n - 2 by change -2 * 1 + n = n - 2; ring] at h)
    fun _ => (mul_zero _).symm

variable {k}

/-- If `x` acts invertibly on `M`, the complex `M ⊗_S k` is acyclic. -/
theorem homologyVanishes_tensorObj {M : DGModule (polynomialAlgebra k)}
    (hM : ∀ n, ∀ a ∈ M.deg n, ∃ b ∈ M.deg (n + 2), x k • b = a)
    (hM' : ∀ a : M.carrier, x k • a = 0 → a = 0) (n : ℤ) : (tensorObj M).HomologyVanishes n := by
  rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, h⟩
  obtain ⟨c, hc, rfl⟩ := hM n a ha
  have hcb : x k • (M.d c + b) = 0 := by
    rw [smul_add, ← d_x_smul]
    exact congrArg Prod.fst h
  refine ⟨(0, c), ⟨zero_mem _, ?_⟩, Prod.ext ?_ ?_⟩
  · rwa [add_assoc]
  · exact (congrArg (· + _) (map_zero M.d)).trans (zero_add _)
  · exact neg_eq_of_add_eq_zero_right (hM' _ hcb)

theorem single_mul_single_mul (n : ℤ) (a : AddMonoidAlgebra k ℤ) :
    AddMonoidAlgebra.single n 1 * (AddMonoidAlgebra.single (-n) 1 * a) = a := by
  rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
  exact one_mul a

/-- The complex `k[x, x⁻¹] ⊗_S k` is acyclic. -/
theorem homologyVanishes_tensorObj_periodic (n : ℤ) :
    (tensorObj (periodic k)).HomologyVanishes n := by
  have hx (a : AddMonoidAlgebra k ℤ) : (operatorModule (LinearMap.mulLeft k
      (AddMonoidAlgebra.single (1 : ℤ) (1 : k)))).smul (AddMonoidAlgebra.single 1 1) a =
        AddMonoidAlgebra.single 1 1 * a :=
    x_smul_ofOperator _ a
  refine homologyVanishes_tensorObj (fun n a ha => ?_) (fun a h => ?_) n
  · refine ⟨(AddMonoidAlgebra.single (-1) 1 * (show AddMonoidAlgebra k ℤ from a) :
      AddMonoidAlgebra k ℤ), ?_, (hx _).trans (single_mul_single_mul 1 _)⟩
    have h := SetLike.mul_mem_graded (A := AddMonoidAlgebra.gradeBy k laurentDegree)
      (AddMonoidAlgebra.single_mem_gradeBy laurentDegree (-1) (1 : k)) ha
    rwa [show laurentDegree (-1) + n = n + 2 by change -2 * -1 + n = n + 2; ring] at h
  · have h' : AddMonoidAlgebra.single (1 : ℤ) (1 : k) * (show AddMonoidAlgebra k ℤ from a) = 0 :=
      (hx _).symm.trans h
    refine (single_mul_single_mul (-1) (show AddMonoidAlgebra k ℤ from a)).symm.trans ?_
    rw [neg_neg, h', mul_zero]
    rfl

/-- The module `k[x, x⁻¹]` is not acyclic. -/
theorem not_homologyVanishes_periodic : ¬ (periodic k).HomologyVanishes 0 := fun h => by
  obtain ⟨a, -, ha⟩ := h (x := (1 : AddMonoidAlgebra k ℤ))
    ⟨SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy k laurentDegree), rfl⟩
  exact zero_ne_one (α := AddMonoidAlgebra k ℤ) ha

end ComplementaryLemmas.KoszulLine
