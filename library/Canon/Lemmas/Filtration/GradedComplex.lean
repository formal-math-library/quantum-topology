/-
The cochain complex of a differential module with a grading by submodules.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# A graded differential module as a cochain complex

If an endomorphism `d` of square zero carries the submodule `G i` into `G (i + 1)`, the family
`G` with the restrictions of `d` is a cochain complex, `FilteredComplex.ofGrading`.
-/

namespace FilteredComplex

open CategoryTheory

universe u v

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The cochain complex whose module in degree `i` is the submodule `G i` and whose differential
is the restriction of the endomorphism `d`, which has square zero and carries `G i` into
`G (i + 1)`. -/
noncomputable def ofGrading (G : ℤ → Submodule R M) (d : M →ₗ[R] M)
    (hG : ∀ i, ∀ x ∈ G i, d x ∈ G (i + 1)) (hd : d ∘ₗ d = 0) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X i := ModuleCat.of R (G i)
  d i j := if h : i + 1 = j then
      ModuleCat.ofHom ((d ∘ₗ (G i).subtype).codRestrict (G j) fun x => h ▸ hG i x.1 x.2)
    else 0
  shape i j h := dif_neg h
  d_comp_d' i j k hij hjk := by
    rw [dif_pos (show i + 1 = j from hij), dif_pos (show j + 1 = k from hjk)]
    ext x
    exact LinearMap.congr_fun hd x.1

variable (G : ℤ → Submodule R M) (d : M →ₗ[R] M) (hG : ∀ i, ∀ x ∈ G i, d x ∈ G (i + 1))
  (hd : d ∘ₗ d = 0)

/-- The value of the differential from degree `i` to degree `i + 1` is the value of `d`. -/
theorem ofGrading_d_succ_eq (i : ℤ) (x : G i) :
    ((ofGrading G d hG hd).d i (i + 1)).hom x = (⟨d x.1, hG i x.1 x.2⟩ : G (i + 1)) := by
  simp only [ofGrading, dif_pos]
  rfl

/-- The differential from degree `i` to degree `i + 1` is `d`. -/
theorem ofGrading_d_succ_apply (i : ℤ) (x : G i) :
    Subtype.val (p := fun y => y ∈ G (i + 1)) (((ofGrading G d hG hd).d i (i + 1)).hom x) =
      d x.1 :=
  congrArg (Subtype.val (p := fun y => y ∈ G (i + 1))) (ofGrading_d_succ_eq G d hG hd i x)

/-- The traces on the degrees of a submodule that `d` carries into itself are carried into one
another by the differentials. -/
theorem map_ofGrading_submoduleOf_le (N : Submodule R M) (hN : ∀ x ∈ N, d x ∈ N) (i j : ℤ) :
    (N.submoduleOf (G i)).map ((ofGrading G d hG hd).d i j).hom ≤ N.submoduleOf (G j) := by
  rintro _ ⟨x, hx, rfl⟩
  by_cases h : i + 1 = j
  · subst h
    erw [ofGrading_d_succ_eq]
    exact hN _ hx
  · erw [(ofGrading G d hG hd).shape i j h, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact zero_mem _

end FilteredComplex
