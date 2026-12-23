import Canon.CobordismLurie.RecursiveAdjoints
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable

/-!
# Duals of objects and the underlying category of the first direction

Let `C` be a symmetric monoidal complete n-fold Segal space, `n ≥ 0`. The Γ-object of the levels
`(a, 0, …, 0)` has a bar construction with the same 1- and 2-morphisms as that of `C`. So the
bar construction of `C` has adjoints for its 1-morphisms exactly when every object has a dual in
the symmetric monoidal homotopy category of the first direction. For `n = 0` that Γ-object is
constant in its only direction, and its homotopy category is the fundamental groupoid.

## Main results

* `CobordismLurie.cells_one_deloopingSpace_underlyingOne`
* `CobordismLurie.admitsAdjoints_one_deloopingSpace_iff_isDualizable`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLurie

variable {n : ℕ}

/-- The index of the 1- and 2-morphisms of the bar construction does not see the later
directions. -/
theorem cellIndexFunctor_succ_comp_firstIndexFunctor (n : ℕ) :
    (cellIndexFunctor 1 2 ⋙
        Functor.pi' fun j : Fin 1 => Pi.eval (fun _ : Fin 2 => SimplexCategory) j.succ) ⋙
          firstIndexFunctor n =
      cellIndexFunctor 1 (n + 1) ⋙
        Functor.pi' fun j : Fin n => Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ := by
  refine Functor.pi_ext _ _ fun i => ?_
  cases n with
  | zero => exact i.elim0
  | succ m => induction i using Fin.cases <;> rfl

/-- The bar construction of the first direction has the 1- and 2-morphisms of that of `C`. -/
theorem cells_one_deloopingSpace_underlyingOne (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (deloopingSpace (C ⋙ underlyingOne n)).cells 1 = (deloopingSpace C).cells 1 := by
  change Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
      ((cellIndexFunctor 1 2 ⋙ unconsFunctor 1) ⋙ (𝟭 _).prod (firstIndexFunctor n)).op ⋙
      (prodOpEquiv SimplexCategory).functor ⋙
        Functor.uncurry.obj (SegalGamma.ofSimplex ⋙ C)) = _
  rw [show (cellIndexFunctor 1 2 ⋙ unconsFunctor 1) ⋙ (𝟭 _).prod (firstIndexFunctor n) =
      cellIndexFunctor 1 (n + 1) ⋙ unconsFunctor n from
    congrArg (Functor.prod' (cellIndexFunctor 1 2 ⋙ Pi.eval _ 0))
      (cellIndexFunctor_succ_comp_firstIndexFunctor n)]
  rfl

/-- The bar construction admits adjoints for 1-morphisms exactly when every object has a dual in
the homotopy category of the first direction. -/
theorem admitsAdjoints_one_deloopingSpace_iff_isDualizable
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hC : IsSymmetricMonoidalComplete C) :
    AdmitsAdjoints 1 (deloopingSpace C) ↔
      ∀ x, CobordismLow.IsDualizable (isSymmetricMonoidal_comp_underlyingOne hC) x := by
  rw [← CobordismLow.DualLink.hasDuals_iff_forall_isDualizable]
  unfold AdmitsAdjoints HasDuals HasAdjoints
  rw [AdmitsAdjoints, cells_one_deloopingSpace_underlyingOne]
  exact ⟨fun h => ⟨h, fun j hj hj' => absurd hj' (by omega)⟩, fun h => h.1⟩

end CobordismLurie
