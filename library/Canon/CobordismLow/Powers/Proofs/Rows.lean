import Canon.CobordismLow.DimensionOne.Proofs.Power.Duals
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable

/-!
# Rows of diagrams of `(n + 1)`-fold Segal spaces

Letting the first index vary and fixing the others turns a symmetric monoidal `(n + 1)`-fold Segal
space into a symmetric monoidal Segal space, its row.  The bar construction of the row at the
zero index has the same cells of dimensions one and two, so it has duals for objects when the
diagram has duals, and a fully dualizable object is dualizable in the row.

## Main definitions and results

* `CobordismLow.Powers.rowSpace`: the row at a multi-index.
* `CobordismLow.Powers.isDualizable_rowSpace_of_isFullyDualizable`.
-/

open CategoryTheory Simplicial Opposite

namespace CobordismLow.Powers

open Canon Canon.GammaSpace HigherCat.Bridge
open Canon.MultiSimplicialSpace (directionFunctor)

variable {N : ℕ}

/-- The indices of the row at a multi-index. -/
def rowIndex (k : MultiSimplex (N + 1)) :
    SegalGamma × (MultiSimplex 1)ᵒᵖ ⥤ SegalGamma × (MultiSimplex (N + 1))ᵒᵖ :=
  (𝟭 SegalGamma).prod
    (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙ directionFunctor 0 k).op

/-- The row of a diagram at a multi-index. -/
abbrev rowSpace (k : MultiSimplex (N + 1)) (Z : GammaSpace.{0} (N + 1)) : GammaSpace.{0} 1 :=
  rowIndex k ⋙ Z

variable {Z E : GammaSpace.{0} (N + 1)}

/-- The rows of a symmetric monoidal `(n + 1)`-fold Segal space are symmetric monoidal Segal
spaces. -/
theorem isSymmetricMonoidalNFoldSegalSpace_rowSpace (hZ : Z.IsSymmetricMonoidalNFoldSegalSpace)
    (k : MultiSimplex (N + 1)) : (rowSpace k Z).IsSymmetricMonoidalNFoldSegalSpace where
  isNFold m :=
    { isKan := fun l => (hZ.isNFold m).isKan _
      isSegal := fun i l => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact (hZ.isNFold m).isSegal 0 k
      essentiallyConstant := fun i l _ => by
        have e : l = MultiSimplicialSpace.zeroAbove i l :=
          funext fun j => (if_neg (by simp [Subsingleton.elim i j])).symm
        have : MultiSimplicialSpace.toZeroAbove i l = eqToHom e := funext fun j => by
          rw [Functor.eqToHom_proj]
          exact dif_neg (by simp [Subsingleton.elim i j])
        rw [this]
        exact IsWeakEquivalence.of_isIso _ }
  segal m l := by
    have e : ∀ β : Fin m, ((rowSpace k Z).levelMap (SegalGamma.proj m β)).app l =
        (Z.levelMap (SegalGamma.proj m β)).app ((rowIndex k).obj (SegalGamma.mk m, l)).2 :=
      fun β => congrArg Z.map (Prod.ext rfl
        ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙ directionFunctor 0 k).op.map_id l))
    rw [GammaSpace.segalMap, funext e]
    exact hZ.segal m _

/-- The row at the zero index of a functor from Segal's category. -/
abbrev rowFunctor (D : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (N + 1)) :
    HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} 1 :=
  D ⋙ (Functor.whiskeringLeft _ _ _).obj
    (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙
      directionFunctor 0 (HigherCat.zeroIndex (N + 1))).op

variable {D : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (N + 1)}

/-- The row of a symmetric monoidal functor is symmetric monoidal. -/
theorem isSymmetricMonoidal_rowFunctor (hD : HigherCat.IsSymmetricMonoidal D) :
    HigherCat.IsSymmetricMonoidal (rowFunctor D) :=
  ⟨fun m => (HigherCat.NUpleSimplicialSpace.isNFoldSegal_ofSimplicial_iff _).2
      ((hD.1 m).1 0 (HigherCat.zeroIndex (N + 1))),
    fun m l => hD.2 m ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙
      directionFunctor 0 (HigherCat.zeroIndex (N + 1))).op.obj l)⟩

/-- The bar construction of a row has the same cells of dimensions one and two. -/
theorem cells_deloopingSpace_rowFunctor :
    (HigherCat.deloopingSpace (rowFunctor D)).cells 1 =
      (HigherCat.deloopingSpace D).cells 1 := by
  let Φ : (SimplexCategory × SimplexCategory ⥤ (Fin (N + 1) → SimplexCategory)) →
      SimplicialObject (SimplicialObject SSet.{0}) := fun T =>
    Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
      (Functor.prod' (CategoryTheory.Prod.fst _ _) T).op ⋙
        (prodOpEquiv SimplexCategory).functor ⋙
          Functor.uncurry.obj (HigherCat.SegalGamma.ofSimplex ⋙ D))
  change Φ (Functor.pi' fun j => (HigherCat.cellIndexFunctor 1 2 ⋙
      Pi.eval (fun _ : Fin 2 => SimplexCategory) 1) ⋙
        if j = 0 then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj ⦋0⦌) =
    Φ (Functor.pi' fun j : Fin (N + 1) => HigherCat.cellIndexFunctor 1 (N + 2) ⋙
      Pi.eval (fun _ : Fin (N + 2) => SimplexCategory) j.succ)
  refine congrArg Φ (congrArg Functor.pi' (funext fun j => ?_))
  induction j using Fin.cases <;> rfl

/-- The row of a functor with duals has duals. -/
theorem hasDuals_rowFunctor (h : HigherCat.HasDuals D) : HigherCat.HasDuals (rowFunctor D) := by
  refine ⟨?_, fun j hj hj' => absurd hj' (by omega)⟩
  unfold HigherCat.AdmitsAdjoints
  rw [cells_deloopingSpace_rowFunctor]
  exact h.1

/-- A natural map into a diagram restricts to the rows at the zero index. -/
def rowTransformation (F : D ⟶ ofGammaSpace E) :
    rowFunctor D ⟶ ofGammaSpace (rowSpace (HigherCat.zeroIndex (N + 1)) E) where
  app m := Functor.whiskerLeft _ (F.app m)
  naturality m m' f := by
    refine NatTrans.ext (funext fun l => ?_)
    refine (NatTrans.congr_app (F.naturality f) _).trans ?_
    exact congrArg ((F.app m).app _ ≫ ·) (congrArg E.map (Prod.ext rfl
      ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙
        directionFunctor 0 (HigherCat.zeroIndex (N + 1))).op.map_id l).symm))

/-- A fully dualizable object is dualizable in the row at the zero index. -/
theorem isDualizable_rowSpace_of_isFullyDualizable
    (hE : E.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    {y : ((ofGammaSpace E).obj (1 : ℕ)).Obj} (hy : HigherCat.IsFullyDualizable (ofGammaSpace E) y)
    (v : (directionFunctor 0 (HigherCat.zeroIndex (N + 1))).obj ⦋0⦌ ⟶
      HigherCat.zeroIndex (N + 1)) :
    IsDualizable (isSymmetricMonoidal_ofGammaSpace
        (isSymmetricMonoidalNFoldSegalSpace_rowSpace hE.toIsSymmetricMonoidalNFoldSegalSpace
          (HigherCat.zeroIndex (N + 1))))
      ((((ofGammaSpace E).obj (1 : ℕ)).map v.op).app (op ⦋0⦌) y) := by
  obtain ⟨D, F, d, hD, hd, he⟩ := hy
  have hπ := (HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal
    ((isSymmetricMonoidalComplete_ofGammaSpace hE).2 (1 : ℕ)) _ _).1 he
  have hrow := isSymmetricMonoidal_ofGammaSpace
    (isSymmetricMonoidalNFoldSegalSpace_rowSpace hE.toIsSymmetricMonoidalNFoldSegalSpace
      (HigherCat.zeroIndex (N + 1)))
  have hD' := isSymmetricMonoidal_rowFunctor hD
  have h₁ := DimensionOne.isDualizable_objMap hD' hrow (rowTransformation F)
    ((DualLink.hasDuals_iff_forall_isDualizable hD').1 (hasDuals_rowFunctor hd)
      (((D.obj (1 : ℕ)).map v.op).app (op ⦋0⦌) d))
  refine (DimensionOne.mem_dualizableClasses hrow _).1 (Eq.mp (congrArg
    (· ∈ DimensionOne.dualizableClasses hrow) ?_)
      ((DimensionOne.mem_dualizableClasses hrow _).2 h₁))
  refine (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((F.app (1 : ℕ)).naturality v.op) (op ⦋0⦌)) d)).trans ?_
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg
    (SSet.mapπ₀ (((ofGammaSpace E).obj (1 : ℕ)).map v.op)) hπ).trans (SSet.mapπ₀_mk _ _))

end CobordismLow.Powers
