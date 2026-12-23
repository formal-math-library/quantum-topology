/-
The comparison of a family of arrows with values along a homotopy.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LoopedReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.ReadPaths

/-!
# Comparisons along homotopies

Let a family of pinned edges at an object be the edges of a family of arrows, and let a homotopy
move the images of these arrows in the loops to given values.  At each parameter the comparison of
the arrows with the loops, followed by the morphism of the homotopy there, compares the arrow with
the value.  This comparison is natural along paths of parameters and, unlike a comparison which is
only known to exist, its value at a parameter is that of the path of the homotopy.

## Main definitions and results

* `FusionFieldTheory.Handles.pathTheta`: the comparison.
* `FusionFieldTheory.Handles.comp_pathTheta`: **it is natural along paths.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd comp_lift)
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells edgeFunctor arrFunctor pairPins)

noncomputable section

namespace FusionFieldTheory.Handles

variable {K A : SSet.{0}}

/-- The path of a homotopy at a parameter. -/
def homotopyPath (H : K ⊗ Δ[1] ⟶ A) (c : K _⦋0⦌) : Δ[1] ⟶ A :=
  lift (SSet.const c) (𝟙 Δ[1]) ≫ H

/-- The ends of the path of a homotopy at a parameter. -/
theorem intervalVertex_comp_homotopyPath (H : K ⊗ Δ[1] ⟶ A) (c : K _⦋0⦌) (i : Fin 2)
    {h : K ⟶ A} (hh : lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H = h) :
    intervalVertex i ≫ homotopyPath H c = SSet.const (h.app (op ⦋0⦌) c) := by
  rw [← hh, homotopyPath, ← SSet.const_comp, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ H) ?_
  simp [comp_lift, intervalVertex]

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} {hX : IsCompleteNFoldSegal X} {x : X.Obj}
  {Y : NUpleSimplicialSpace.{0} (n + 1)} {L : (pt hX x ⟶ pt hX x) ⥤ hoCat Y}
  {T : X.homSpace x x ⟶ Y} (N : arrFunctor hX x x ⋙ L ≅ hoCat.map T)
  {Q : K ⟶ ((pinned (X.cells 1)).obj (op ⦋1⦌)).obj (op ⦋0⦌)}
  {σ : K ⟶ (X.homSpace x x).obj (op (zeroIndex (n + 1)))}
  (hσ : σ ≫ objLevel _ ≫ (pairPins X x x).app (op ⦋0⦌) = Q)
  {g : K ⟶ Y.obj (op (zeroIndex (n + 1)))} (H : K ⊗ Δ[1] ⟶ Y.obj (op (zeroIndex (n + 1))))
  (hH₀ : SSet.ι₀ ≫ H = σ ≫ T.app (op (zeroIndex (n + 1)))) (hH₁ : SSet.ι₁ ≫ H = g)
  (f : K _⦋0⦌ → (pt hX x ⟶ pt hX x)) (hf : ∀ c, (f c).edge = Q.app (op ⦋0⦌) c)

include hσ hf in
/-- The arrows of the family are those of the edges. -/
theorem arrFunctor_obj_family (c : K _⦋0⦌) :
    (arrFunctor hX x x).obj (hoCat.mk (σ.app (op ⦋0⦌) c)) = f c :=
  MarkedArr.ext' ((congrArg (fun t => t.app (op ⦋0⦌) c) hσ).trans (hf c).symm)

/-- **The comparison of the arrow of a parameter with its value**, along the homotopy. -/
def pathTheta (c : K _⦋0⦌) : L.obj (f c) ⟶ hoCat.mk (show Y.Obj from g.app (op ⦋0⦌) c) :=
  eqToHom (congrArg L.obj (arrFunctor_obj_family hσ f hf c).symm) ≫
    N.hom.app (hoCat.mk (σ.app (op ⦋0⦌) c)) ≫
      pathHom (a := objMap T (σ.app (op ⦋0⦌) c)) (homotopyPath H c)
        ((intervalVertex_comp_homotopyPath H c 0 hH₀).trans rfl)
        (intervalVertex_comp_homotopyPath H c 1 hH₁)

/-- The comparison is invertible. -/
theorem isIso_pathTheta (c : K _⦋0⦌) : IsIso (pathTheta N hσ H hH₀ hH₁ f hf c) := by
  unfold pathTheta
  have := isIso_pathHom (a := objMap T (σ.app (op ⦋0⦌) c)) (homotopyPath H c)
    ((intervalVertex_comp_homotopyPath H c 0 hH₀).trans rfl)
    (intervalVertex_comp_homotopyPath H c 1 hH₁)
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance this)

/-- **The comparison is natural along paths of parameters.** -/
theorem comp_pathTheta (c c' : K _⦋0⦌) (δ : Δ[1] ⟶ K) (u₀ : intervalVertex 0 ≫ δ = SSet.const c)
    (u₁ : intervalVertex 1 ≫ δ = SSet.const c') (η : f c ⟶ f c')
    (hη : HoPoint.arrow (hZ := (isMarked_cells hX).isPinned.segal 1) η =
      (pathArrow (δ ≫ Q)).map (constMap _))
    (e₀ : intervalVertex 0 ≫ δ ≫ g = SSet.const (g.app (op ⦋0⦌) c))
    (e₁ : intervalVertex 1 ≫ δ ≫ g = SSet.const (g.app (op ⦋0⦌) c')) :
    L.map η ≫ pathTheta N hσ H hH₀ hH₁ f hf c' =
      pathTheta N hσ H hH₀ hH₁ f hf c ≫ pathHom (δ ≫ g) e₀ e₁ := by
  obtain rfl : f = fun d => (arrFunctor hX x x).obj (hoCat.mk (σ.app (op ⦋0⦌) d)) :=
    funext fun d => (arrFunctor_obj_family hσ f hf d).symm
  subst hσ
  have d₀ := intervalVertex_comp_family σ u₀
  have d₁ := intervalVertex_comp_family σ u₁
  obtain rfl : η = (arrFunctor hX x x).map (pathHom (δ ≫ σ) d₀ d₁) :=
    HoPoint.arrow_injective (hη.trans ((arrow_edgeFunctor_map_pathHom hX (δ ≫ σ) d₀ d₁).trans
      (congrArg (fun t => (pathArrow t).map (constMap _)) (Category.assoc _ _ _))).symm)
  simp only [pathTheta, eqToHom_refl, Category.id_comp]
  have hn := N.hom.naturality (pathHom (δ ≫ σ) d₀ d₁)
  rw [map_pathHom T (δ ≫ σ) d₀ d₁
    ((congrArg (intervalVertex 0 ≫ ·) (Category.assoc _ _ _)).trans
      (intervalVertex_comp_family _ u₀))
    ((congrArg (intervalVertex 1 ≫ ·) (Category.assoc _ _ _)).trans
      (intervalVertex_comp_family _ u₁))] at hn
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hn)).trans
    ((Category.assoc _ _ _).trans (Eq.trans (congrArg (N.hom.app _ ≫ ·) ?_)
      (Category.assoc _ _ _).symm))
  refine pathHom_comp_pathHom_of_square ((δ ▷ Δ[1]) ≫ H) ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _
  all_goals simp only [homotopyPath, Category.assoc, ← hH₀, ← hH₁]
  all_goals simp only [← Category.assoc]
  all_goals refine congrArg (· ≫ H) ?_
  all_goals
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.const_comp]
  all_goals
    first
    | exact congrArg SSet.const (eq_of_const_eq ((SSet.const_comp _ δ).symm.trans u₀))
    | exact congrArg SSet.const (eq_of_const_eq ((SSet.const_comp _ δ).symm.trans u₁))

end FusionFieldTheory.Handles
