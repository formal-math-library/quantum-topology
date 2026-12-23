import Canon.HigherCat.Duals
import Canon.HigherCat.Truncation

/-!
# Duals in a target with its top morphisms discarded

The `(∞, m)`-category underlying an `(∞, m + 1)`-category has the same morphisms of dimension up
to `m` and keeps all adjunctions whose units and counits are among them.  So for `m ≥ 1` it has
duals when the given category has them.  For `m = 0` it need not, as an object has a dual in an
`∞`-groupoid only if it is invertible.

## Main results

* `CobordismGeneral.Slices.cells_truncation`: morphisms in dimensions below the last are unchanged.
* `CobordismGeneral.Slices.hasDuals_truncation`: truncation keeps duals.
-/

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace

namespace CobordismGeneral.Slices

universe u

variable {m : ℕ}

/-- The index of a pair of cells of dimension below the last is not moved by appending a zero. -/
theorem cellIndexFunctor_comp_appendZero {j : ℕ} (hj : j < m) :
    cellIndexFunctor j m ⋙ appendZeroFunctor m 1 = cellIndexFunctor j (m + 1) := by
  refine Functor.pi_ext _ _ fun i ↦ ?_
  induction i using Fin.lastCases with
  | last =>
    rw [Functor.assoc, appendZeroFunctor_comp_eval_last, cellIndexFunctor, cellIndexFunctor,
      Functor.pi'_eval, if_neg (by simp; omega), if_neg (by simp; omega),
      if_neg (by simp; omega)]
    rfl
  | cast i =>
    rw [Functor.assoc, appendZeroFunctor_comp_eval_castSucc, cellIndexFunctor, cellIndexFunctor,
      Functor.pi'_eval, Functor.pi'_eval]
    rfl

/-- Below the last dimension the cells of the truncation are those of the space. -/
theorem cells_truncation {j : ℕ} (hj : j < m) (X : NUpleSimplicialSpace.{u} (m + 1)) :
    ((truncation m 1).obj X).cells j = X.cells j := by
  change Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
      (cellIndexFunctor j m ⋙ appendZeroFunctor m 1).op ⋙ X) = _
  rw [cellIndexFunctor_comp_appendZero hj]
  rfl

/-- The later entries of the index of cells of a bar construction are not moved by appending a
zero. -/
theorem cellIndexFunctor_succ_comp_appendZero (hm : 1 ≤ m) :
    (cellIndexFunctor 1 (m + 1) ⋙
        Functor.pi' fun j : Fin m ↦ Pi.eval (fun _ : Fin (m + 1) ↦ SimplexCategory) j.succ) ⋙
        appendZeroFunctor m 1 =
      cellIndexFunctor 1 (m + 2) ⋙
        Functor.pi' fun j : Fin (m + 1) ↦
          Pi.eval (fun _ : Fin (m + 2) ↦ SimplexCategory) j.succ := by
  refine Functor.pi_ext _ _ fun i ↦ ?_
  induction i using Fin.lastCases with
  | last =>
    rw [Functor.assoc, appendZeroFunctor_comp_eval_last, Functor.assoc, Functor.assoc,
      Functor.pi'_eval, cellIndexFunctor, cellIndexFunctor, Functor.pi'_eval, if_neg (by simp),
      if_neg (by simp), if_neg (by simp; omega)]
    rfl
  | cast i =>
    rw [Functor.assoc, appendZeroFunctor_comp_eval_castSucc, Functor.assoc, Functor.assoc,
      Functor.pi'_eval, Functor.pi'_eval, cellIndexFunctor, cellIndexFunctor, Functor.pi'_eval,
      Functor.pi'_eval]
    rfl

/-- The first two dimensions of the bar construction are not moved by truncation. -/
theorem cells_one_deloopingSpace_truncation (hm : 1 ≤ m)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (m + 1)) :
    (deloopingSpace (C ⋙ truncation m 1)).cells 1 = (deloopingSpace C).cells 1 := by
  change Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
      ((cellIndexFunctor 1 (m + 1) ⋙ unconsFunctor m) ⋙
        (𝟭 _).prod (appendZeroFunctor m 1)).op ⋙
      (prodOpEquiv SimplexCategory).functor ⋙
        Functor.uncurry.obj (SegalGamma.ofSimplex ⋙ C)) = _
  rw [show (cellIndexFunctor 1 (m + 1) ⋙ unconsFunctor m) ⋙ (𝟭 _).prod (appendZeroFunctor m 1) =
      cellIndexFunctor 1 (m + 2) ⋙ unconsFunctor (m + 1) from
    congrArg (Functor.prod' (cellIndexFunctor 1 (m + 1) ⋙ Pi.eval _ 0))
      (cellIndexFunctor_succ_comp_appendZero hm)]
  rfl

/-- **Truncation keeps duals** from `m + 1` directions to `m ≥ 1`. -/
theorem hasDuals_truncation (hm : 1 ≤ m) {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (m + 1)}
    (hd : HasDuals C) : HasDuals (C ⋙ truncation m 1) := by
  refine ⟨?_, fun j hj hjm ↦ ?_⟩
  · have h := hd.1
    unfold AdmitsAdjoints at h ⊢
    rw [cells_one_deloopingSpace_truncation hm]
    exact h
  · have h := hd.2 j hj (by omega)
    unfold AdmitsAdjoints at h ⊢
    change ∀ f, _
    rw [show ((C ⋙ truncation m 1).obj (1 : ℕ)).cells j = (C.obj (1 : ℕ)).cells j from
      cells_truncation hjm _]
    exact h

end CobordismGeneral.Slices
