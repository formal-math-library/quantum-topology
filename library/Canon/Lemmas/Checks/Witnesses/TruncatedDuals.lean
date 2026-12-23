import Canon.HigherCat.KDualizableObject
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherCat.Truncation.Sanity

/-!
# Duals and adjoints in the underlying (∞, k)-category

The truncation of an n-fold Segal space to its first `k` directions is the underlying
(∞, k)-category. It has the same `j`-morphisms for `j ≤ k`, so for a symmetric monoidal n-fold
Segal space duals of objects and adjoints of the `j`-morphisms with `j < k` are the same as all
duals and adjoints of the truncation.

## Main results

* `Checks.DualizableDegrees.isKDualizable_iff_hasDuals_truncation`: `k`-dualizable means that the
  truncation to `k` directions has duals.
* `Checks.DualizableDegrees.isFullyDualizable_truncation_of_isKDualizableObject`: the same
  direction for objects.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace Checks.DualizableDegrees

variable {j k : ℕ}

/-- The multi-index of `j`-morphisms and `(j + 1)`-morphisms vanishes after the place `j`. -/
theorem cellIndexFunctor_comp_eval {N : ℕ} (i : Fin N) (hi : j < i) :
    cellIndexFunctor j N ⋙ Pi.eval (fun _ => SimplexCategory) i = (Functor.const _).obj ⦋0⦌ := by
  rw [cellIndexFunctor, Functor.pi'_eval, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

variable (m : ℕ)

/-- The multi-index of `j`-morphisms and `(j + 1)`-morphisms, for `j < k`, does not see the
directions after the first `k`. -/
theorem cellIndexFunctor_comp_appendZeroFunctor (hj : j < k) :
    cellIndexFunctor j k ⋙ appendZeroFunctor k m = cellIndexFunctor j (k + m) := by
  refine Functor.pi_ext _ _ fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact congrArg (cellIndexFunctor j k ⋙ ·) (appendZeroFunctor_comp_eval_castAdd k m i)
  · exact (congrArg (cellIndexFunctor j k ⋙ ·)
      (appendZeroFunctor_comp_eval_natAdd k m i)).trans
        (cellIndexFunctor_comp_eval (Fin.natAdd k i) (by simp only [Fin.val_natAdd]; omega)).symm

/-- The truncation to `k` directions keeps the `j`-morphisms and `(j + 1)`-morphisms, `j < k`. -/
theorem cells_truncation (hj : j < k) (X : NUpleSimplicialSpace.{u} (k + m)) :
    ((truncation k m).obj X).cells j = X.cells j :=
  congrArg (fun F : SimplexCategory × SimplexCategory ⥤ (Fin (k + m) → SimplexCategory) =>
    Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ F.op ⋙ X))
    (cellIndexFunctor_comp_appendZeroFunctor m hj)

/-- The bar construction of the truncation to `k` directions has the `j`-morphisms and
`(j + 1)`-morphisms of the bar construction, for `j ≤ k`. -/
theorem cells_deloopingSpace_truncation (hj : j ≤ k)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (k + m)) :
    (deloopingSpace (A ⋙ truncation k m)).cells j = (deloopingSpace A).cells j := by
  show Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
      ((cellIndexFunctor j (k + 1) ⋙ unconsFunctor k) ⋙ (𝟭 _).prod (appendZeroFunctor k m)).op ⋙
        (prodOpEquiv SimplexCategory).functor ⋙
          Functor.uncurry.obj (SegalGamma.ofSimplex ⋙ A)) = _
  rw [show (cellIndexFunctor j (k + 1) ⋙ unconsFunctor k) ⋙ (𝟭 _).prod (appendZeroFunctor k m) =
      cellIndexFunctor j (k + m + 1) ⋙ unconsFunctor (k + m) from
    congrArg (Functor.prod' (cellIndexFunctor j (k + 1) ⋙ Pi.eval _ 0))
      (Functor.pi_ext
        (cellIndexFunctor j (k + 1) ⋙ unconsFunctor k ⋙
          CategoryTheory.Prod.snd _ _ ⋙ appendZeroFunctor k m)
        (cellIndexFunctor j (k + m + 1) ⋙ unconsFunctor (k + m) ⋙ CategoryTheory.Prod.snd _ _)
        (fun i => ?_))]
  · rfl
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact congrArg (cellIndexFunctor j (k + 1) ⋙ unconsFunctor k ⋙
          CategoryTheory.Prod.snd _ _ ⋙ ·) (appendZeroFunctor_comp_eval_castAdd k m i)
    · exact (congrArg (cellIndexFunctor j (k + 1) ⋙ unconsFunctor k ⋙
          CategoryTheory.Prod.snd _ _ ⋙ ·) (appendZeroFunctor_comp_eval_natAdd k m i)).trans
        (cellIndexFunctor_comp_eval (Fin.natAdd k i).succ
          (by simp only [Fin.val_succ, Fin.val_natAdd]; omega)).symm

/-- **Degrees of dualizability.** A symmetric monoidal n-fold Segal space is `k`-dualizable
exactly when its truncation to `k` directions, the underlying `(∞, k)`-category, has duals. -/
theorem isKDualizable_iff_hasDuals_truncation (hk : 1 ≤ k)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (k + m)) :
    IsKDualizable k A ↔ HasDuals (A ⋙ truncation k m) := by
  unfold IsKDualizable HasDuals HasAdjoints AdmitsAdjoints
  rw [cells_deloopingSpace_truncation m hk]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun _ =>
    forall_congr' fun hj => ?_
  rw [show (A ⋙ truncation k m).obj (1 : ℕ) = (truncation k m).obj (A.obj (1 : ℕ)) from rfl,
    cells_truncation m hj]

/-- The truncation of an n-fold Segal space to `k` directions is a k-fold Segal space. -/
theorem isNFoldSegal_truncation_obj_add :
    ∀ (m : ℕ) {X : NUpleSimplicialSpace.{u} (k + m)},
      IsNFoldSegal X → IsNFoldSegal ((truncation k m).obj X)
  | 0, X, h => by
    rw [truncation_zero]
    exact h
  | m + 1, X, h => by
    rw [truncation_succ]
    exact isNFoldSegal_truncation_obj_add m (isNFoldSegal_truncation_obj h)

variable {m} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (k + m)}

/-- The truncation of a symmetric monoidal n-fold Segal space is symmetric monoidal. -/
theorem isSymmetricMonoidal_truncation (hA : IsSymmetricMonoidal A) :
    IsSymmetricMonoidal (A ⋙ truncation k m) :=
  ⟨fun r => isNFoldSegal_truncation_obj_add m (hA.1 r),
    fun r K => hA.2 r (op ((appendZeroFunctor k m).obj K.unop))⟩

/-- The truncation of a symmetric monoidal complete n-fold Segal space is one. -/
theorem isSymmetricMonoidalComplete_truncation (hA : IsSymmetricMonoidalComplete A) :
    IsSymmetricMonoidalComplete (A ⋙ truncation k m) :=
  ⟨isSymmetricMonoidal_truncation hA.1,
    fun r => isCompleteNFoldSegal_truncation_obj_add k m (hA.2 r)⟩

/-- An object of an n-uple simplicial space as an object of its truncation to `k` directions. -/
def truncationObj (X : NUpleSimplicialSpace.{u} (k + m)) (x : X.Obj) :
    ((truncation k m).obj X).Obj :=
  (X.map (toZero ((appendZeroFunctor k m).obj (zeroIndex k))).op).app (op ⦋0⦌) x

/-- Maps send objects of the truncation to the images of the objects. -/
theorem truncationObj_map {X Y : NUpleSimplicialSpace.{u} (k + m)} (f : X ⟶ Y) (x : X.Obj) :
    objMap ((truncation k m).map f) (truncationObj X x) = truncationObj Y (objMap f x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x)
    (f.naturality (toZero ((appendZeroFunctor k m).obj (zeroIndex k))).op)

/-- An object in a `k`-dualizable subcategory is fully dualizable in the underlying
`(∞, k)`-category. -/
theorem isFullyDualizable_truncation_of_isKDualizableObject (hk : 1 ≤ k)
    (hA : IsSymmetricMonoidalComplete A) {x : (A.obj (1 : ℕ)).Obj}
    (h : IsKDualizableObject k A x) :
    IsFullyDualizable (A ⋙ truncation k m) (truncationObj (A.obj (1 : ℕ)) x) := by
  obtain ⟨D, ι, d, -, hD, hDk, he⟩ := h
  refine ⟨D ⋙ truncation k m, Functor.whiskerRight ι (truncation k m),
    truncationObj (D.obj (1 : ℕ)) d, isSymmetricMonoidal_truncation hD,
    (isKDualizable_iff_hasDuals_truncation m hk D).1 hDk, ?_⟩
  rw [isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _)] at he
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_truncation_obj_add k m (hA.2 _)) _ _).2 ?_
  refine (congrArg SSet.π₀.mk (truncationObj_map (ι.app (1 : ℕ)) d)).trans ?_
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) he).trans (SSet.mapπ₀_mk _ _))

end Checks.DualizableDegrees
