import Canon.Export.Higher.SegalAlong
import Canon.Lemmas.Export.Higher.ReedyFibrantExamples
import Canon.Lemmas.HigherCat.DiscreteSegal

/-!
# Examples for the Segal condition along a direction

An n-uple simplicial space pulled back along the `i`-th projection satisfies the condition along
`i` exactly when the simplicial space is a Reedy fibrant Segal space.  So the discrete nerve of a
category satisfies it, the discrete inner horn does not, and neither does a constant space that
is a Segal space without being Reedy fibrant; in the constant direction discrete data always
satisfy it.

## Main results

* `Export.isSegalAlong_eval_iff`
* `Export.isSegalAlong_eval_nerve`, `Export.not_isSegalAlong_eval_horn`
* `Export.isSegalAlong_of_ne`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Export

/-- The slice in direction `i` of a simplicial space pulled back along the `i`-th projection. -/
theorem slice_eval_comp {n : ℕ} (i : Fin n) (Y : SimplicialObject SSet.{u})
    (k : Fin n → SimplexCategory) :
    HigherCat.NUpleSimplicialSpace.slice
      ((Pi.eval (fun _ : Fin n ↦ SimplexCategory) i).op ⋙ Y) i k = Y := by
  have h : HigherCat.sliceFunctor i k ⋙ Pi.eval (fun _ : Fin n ↦ SimplexCategory) i = 𝟭 _ := by
    rw [HigherCat.sliceFunctor, Functor.pi'_eval, if_pos rfl]
  exact congrArg (fun G : SimplexCategory ⥤ SimplexCategory ↦ G.op ⋙ Y) h

/-- The slice in a direction `j ≠ i` of a simplicial space pulled back along the `i`-th
projection is constant. -/
theorem slice_eval_comp_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (Y : SimplicialObject SSet.{u})
    (k : Fin n → SimplexCategory) :
    HigherCat.NUpleSimplicialSpace.slice
      ((Pi.eval (fun _ : Fin n ↦ SimplexCategory) i).op ⋙ Y) j k =
      (Functor.const SimplexCategoryᵒᵖ).obj (Y.obj (op (k i))) := by
  have h : HigherCat.sliceFunctor j k ⋙ Pi.eval (fun _ : Fin n ↦ SimplexCategory) i =
      (Functor.const SimplexCategory).obj (k i) := by
    rw [HigherCat.sliceFunctor, Functor.pi'_eval, if_neg hij]
  exact (congrArg (fun G : SimplexCategory ⥤ SimplexCategory ↦ G.op ⋙ Y) h).trans
    (Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Y.map_id _))

/-- A simplicial space pulled back along the `i`-th projection satisfies the Segal condition
along `i` exactly when it is Reedy fibrant and a Segal space. -/
theorem isSegalAlong_eval_iff {n : ℕ} (i : Fin n) (Y : SimplicialObject SSet.{u}) :
    IsSegalAlong {i} ((Pi.eval (fun _ : Fin n ↦ SimplexCategory) i).op ⋙ Y) ↔
      IsReedyFibrant Y ∧ HigherCat.IsSegalSpace Y := by
  refine ⟨fun h ↦ ?_, fun h j hj k ↦ ?_⟩
  · simpa only [slice_eval_comp] using h i rfl fun _ ↦ ⦋0⦌
  · obtain rfl : j = i := hj
    simpa only [slice_eval_comp] using h

/-- The discrete nerve of a category in direction `i` satisfies the Segal condition along `i`. -/
theorem isSegalAlong_eval_nerve {n : ℕ} (i : Fin n) (C : Type) [SmallCategory C] :
    IsSegalAlong {i}
      ((Pi.eval (fun _ : Fin n ↦ SimplexCategory) i).op ⋙ nerve C ⋙ SimplicialObject.const Type) :=
  (isSegalAlong_eval_iff i _).2 ⟨isReedyFibrant_comp_const _, fun _ ↦ HigherCat.discrete_kanComplex _,
    (HigherCat.forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal (nerve C)).2 inferInstance⟩

/-- The discrete inner horn `Λ[2, 1]` in direction `i` is levelwise Reedy fibrant and does not
satisfy the Segal condition along `i`: its two edges have no composite. -/
theorem not_isSegalAlong_eval_horn {n : ℕ} (i : Fin n) :
    ¬ IsSegalAlong {i} ((Pi.eval (fun _ : Fin n ↦ SimplexCategory) i).op ⋙
      (Λ[2, 1] : SSet.{0}) ⋙ SimplicialObject.const Type) := fun h ↦
  HigherCat.not_isStrictSegal_horn_two_one
    ((HigherCat.forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal _).1
      ((isSegalAlong_eval_iff i _).1 h).2.2)

/-- A Segal space that is not Reedy fibrant, pulled back along the `i`-th projection, does not
satisfy the Segal condition along `i`. -/
theorem exists_isSegalSpace_and_not_isSegalAlong {n : ℕ} (i : Fin n) :
    ∃ Y : SimplicialObject SSet.{0}, HigherCat.IsSegalSpace Y ∧
      ¬ IsSegalAlong {i} ((Pi.eval (fun _ : Fin n ↦ SimplexCategory) i).op ⋙ Y) := by
  obtain ⟨Y, hY, h⟩ := exists_isSegalSpace_and_not_isReedyFibrant
  exact ⟨Y, hY, fun h' ↦ h ((isSegalAlong_eval_iff i Y).1 h').1⟩

/-- Discrete data varying in direction `i` only satisfy the Segal condition in every other
direction. -/
theorem isSegalAlong_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (K : SSet.{0}) :
    IsSegalAlong {j}
      ((Pi.eval (fun _ : Fin n ↦ SimplexCategory) i).op ⋙ K ⋙ SimplicialObject.const Type) := by
  intro _ hl k
  obtain rfl := hl
  rw [slice_eval_comp_of_ne hij]
  have hK := HigherCat.discrete_kanComplex (K.obj (op (k i)))
  refine ⟨isReedyFibrant_comp_const ((Functor.const SimplexCategoryᵒᵖ).obj (K.obj (op (k i)))),
    fun _ ↦ hK, fun a b ↦ ?_⟩
  have (m : ℕ) : SSet.KanComplex (((Functor.const SimplexCategoryᵒᵖ).obj
      ((K ⋙ SimplicialObject.const Type).obj (op (k i))) :
        SimplicialObject SSet.{0}) _⦋m⦌) := hK
  exact .of_isWeakEquivalence_lift rfl
    (HigherCat.isWeakEquivalence_hoPullback_lift_of_isWeakEquivalence _
      (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_id _))

end Export
