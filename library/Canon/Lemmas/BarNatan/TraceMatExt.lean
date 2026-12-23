import Canon.Topology.Knot.Khovanov.TraceGroup.Trace
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# A trace on the matrix category is determined by its values on one-by-one matrices

For a trace `σ` on `Mat_ C` and an endomorphism `f` of `M : Mat_ C`, the value `σ f` is the sum of
the values of `σ` on the diagonal entries `f i i`, each regarded as a one-by-one matrix.  Hence two
traces on `Mat_ C` that agree on one-by-one matrices are equal.

## Main results

* `CategoryTheory.Preadditive.Trace.toFun_eq_sum_diag`: `σ f = ∑ i, σ (f i i)`.
* `CategoryTheory.Preadditive.Trace.mat_ext`: a trace on `Mat_ C` is determined by its values on
  one-by-one matrices.
-/

noncomputable section

open CategoryTheory

universe w v u

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C]

open scoped Classical in
/-- The projection of `M : Mat_ C` to its `i`-th entry, as a column matrix. -/
def summandProj (M : Mat_ C) (i : M.ι) : M ⟶ (Mat_.embedding C).obj (M.X i) :=
  fun j _ => if h : j = i then eqToHom (congr_arg M.X h) else 0

open scoped Classical in
/-- The inclusion of the `i`-th entry of `M : Mat_ C`, as a row matrix. -/
def summandIncl (M : Mat_ C) (i : M.ι) : (Mat_.embedding C).obj (M.X i) ⟶ M :=
  fun _ j => if h : i = j then eqToHom (congr_arg M.X h) else 0

/-- The entries of a finite sum of matrices are the sums of the entries. -/
theorem sum_hom_apply {M N : Mat_ C} {α : Type*} (s : Finset α) (f : α → (M ⟶ N)) (i : M.ι)
    (j : N.ι) : (∑ a ∈ s, f a : M ⟶ N) i j = ∑ a ∈ s, f a i j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Mat_.add_apply, ih]

/-- The projections and inclusions of the entries of `M` decompose the identity of `M`. -/
theorem sum_summandProj_comp_summandIncl (M : Mat_ C) :
    ∑ i, M.summandProj i ≫ M.summandIncl i = 𝟙 M := by
  classical
  ext a b
  rw [Mat_.id_apply, sum_hom_apply]
  simp only [Mat_.comp_apply, summandProj, summandIncl]
  rw [Finset.sum_eq_single a]
  · change (∑ _j : PUnit, _) = _
    rw [Fintype.sum_unique]
    by_cases h : a = b
    · subst h
      rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
      exact Category.comp_id (𝟙 (M.X a))
    · simp [h]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

/-- Cutting an endomorphism `f` of `M` down to the `i`-th entry gives the one-by-one matrix with
entry `f i i`. -/
theorem summandIncl_comp_comp_summandProj (M : Mat_ C) (f : M ⟶ M) (i : M.ι) :
    M.summandIncl i ≫ f ≫ M.summandProj i = (Mat_.embedding C).map (f i i) := by
  classical
  refine Mat_.hom_ext _ _ fun x y => ?_
  rw [Mat_.comp_apply]
  simp only [Mat_.comp_apply, summandProj, summandIncl]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · rw [dif_pos rfl, dif_pos rfl]
    exact (Category.id_comp _).trans (Category.comp_id (f i i))
  · intro c _ hc
    simp [hc]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

end CategoryTheory.Mat_

namespace CategoryTheory.Preadditive.Trace

variable {C : Type u} [Category.{v} C] [Preadditive C] {A : Type w} [AddCommGroup A]

/-- The value of a trace on an endomorphism of an object of `Mat_ C` is the sum of its values on
the diagonal entries. -/
theorem toFun_eq_sum_diag (σ : Trace (Mat_ C) A) (M : Mat_ C) (f : M ⟶ M) :
    σ.toFun M f =
      ∑ i, σ.toFun ((Mat_.embedding C).obj (M.X i)) ((Mat_.embedding C).map (f i i)) := by
  calc σ.toFun M f = σ.toFun M (∑ i, (f ≫ M.summandProj i) ≫ M.summandIncl i) := by
        congr 1
        simp_rw [Category.assoc]
        rw [← Preadditive.comp_sum, Mat_.sum_summandProj_comp_summandIncl, Category.comp_id]
    _ = ∑ i, σ.toFun M ((f ≫ M.summandProj i) ≫ M.summandIncl i) := map_sum _ _ _
    _ = ∑ i, σ.toFun _ (M.summandIncl i ≫ f ≫ M.summandProj i) :=
        Finset.sum_congr rfl fun i _ => σ.comp_comm _ _
    _ = _ := by simp_rw [Mat_.summandIncl_comp_comp_summandProj]

/-- A trace on `Mat_ C` is determined by its values on one-by-one matrices. -/
theorem mat_ext (σ σ' : Trace (Mat_ C) A)
    (h : ∀ (X : C) (f : X ⟶ X), σ.toFun ((Mat_.embedding C).obj X) ((Mat_.embedding C).map f) =
      σ'.toFun ((Mat_.embedding C).obj X) ((Mat_.embedding C).map f)) : σ = σ' := by
  have key : ∀ (M : Mat_ C) (f : M ⟶ M), σ.toFun M f = σ'.toFun M f := fun M f => by
    rw [toFun_eq_sum_diag, toFun_eq_sum_diag]
    exact Finset.sum_congr rfl fun i _ => h _ _
  cases σ with | mk t _ => cases σ' with | mk t' _ =>
  have : t = t' := funext fun M => AddMonoidHom.ext (key M)
  subst this
  rfl

end CategoryTheory.Preadditive.Trace
