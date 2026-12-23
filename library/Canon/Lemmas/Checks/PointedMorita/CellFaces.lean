import Canon.Lemmas.Checks.PointedMorita.Cells

/-!
# The faces of the cells of a Morita category

The faces of a cell of a Morita category that is given by an algebra are given by the restrictions
of this algebra.

## Main results

* `Checks.PointedMorita.firstAlgebra_map`: the first algebra of a restriction.
* `Checks.PointedMorita.IsCellOf.map`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat HigherCat NUpleSimplicialSpace ComparisonTheorems.TCPresentation StrongArrows

namespace Checks.PointedMorita

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}

/-- The value at a vertex of the first component of a family of maps is natural. -/
theorem lift_const_uncurry_fst {A A' G V W N : SSet.{u}} (v : G _⦋0⦌) (θ : A ⟶ A') (φ : V ⟶ W)
    (z : A' ⟶ (ihom G).obj V ⊗ N) : lift (SSet.const v) (𝟙 A) ≫
      MonoidalClosed.uncurry ((θ ≫ z ≫ (ihom G).map φ ▷ N) ≫ fst _ _) =
        θ ≫ (lift (SSet.const v) (𝟙 A') ≫ MonoidalClosed.uncurry (z ≫ fst _ _)) ≫ φ := by
  have e : (θ ≫ z ≫ (ihom G).map φ ▷ N) ≫ fst _ _ = θ ≫ (z ≫ fst _ _) ≫ (ihom G).map φ := by
    simp only [Category.assoc, whiskerRight_fst]
  rw [e, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
  simp only [← Category.assoc]
  refine congrArg (fun z => (z ≫ _) ≫ _) ?_
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- The first algebra of a chain is natural for maps of multi-indices that keep the first algebra. -/
theorem firstAlgebra_map {K K' : Fin (n + 1 + m) → SimplexCategory} (g : K ⟶ K')
    (hg : ((takeFunctor (n + 1) m).map g (Fin.last n)).toOrderHom 0 = 0)
    (x : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K')) _⦋0⦌) :
    firstAlgebra ((((rowsAmbient 𝒱 n).obj (1 : ℕ)).map g.op).app _ x) =
      (NDelta.overFunctor.{u} n).map ((initFunctor n).map ((takeFunctor (n + 1) m).map g)) ≫
        firstAlgebra x ≫ 𝒱.map ((dropFunctor (n + 1) m).map g).op := by
  have h₁ {L : Fin (n + 1 + m) → SimplexCategory}
      (y : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op L)) _⦋0⦌) :
      firstAlgebra y = lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫
        MonoidalClosed.uncurry ((homVertexEquiv _ _).symm ((chainMap y).app _
          (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) ≫ fst _ _) := rfl
  have h₂ : (stdSimplex.{u}.map ((takeFunctor (n + 1) m).map g (Fin.last n))).app (op ⦋0⦌)
      (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) =
        stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) :=
    stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (by ext i; exact congrArg Fin.val hg))
  have h₃ : (homVertexEquiv _ _).symm ((chainMap
      ((((rowsAmbient 𝒱 n).obj (1 : ℕ)).map g.op).app _ x)).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) =
      (NDelta.overFunctor.{u} n).map ((initFunctor n).map ((takeFunctor (n + 1) m).map g)) ≫
        (homVertexEquiv _ _).symm ((chainMap x).app _
          (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) ≫
        (ihom (gammaUnder.{u}.obj (op (1 : ℕ)))).map
          (𝒱.map ((dropFunctor (n + 1) m).map g).op) ▷ NDelta.{u} n := by
    rw [chainMap_map]
    refine (StrongArrows.homVertexEquiv_symm_pre_app _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (homVertexEquiv_symm_map_app _ _).trans (congrArg (· ≫ _) ?_)
    exact congrArg (fun v => (homVertexEquiv _ _).symm ((chainMap x).app _ v)) h₂
  exact (congrArg (fun z => lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫
    MonoidalClosed.uncurry (z ≫ fst _ _)) h₃).trans (lift_const_uncurry_fst _ _ _ _)

variable {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}
  {i : Y ⋙ underlyingSegal (n + 1 + m) ⟶ B} {K L : Fin (n + 1 + m) → SimplexCategory}
  {M : NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) ⟶
    𝒱.obj (op (zeroIndex m))} {f : ((B.obj (1 : ℕ)).obj (op K)) _⦋0⦌}

/-- The restriction of a cell that is given by the algebra `M` is given by the restriction of `M`.
-/
theorem IsCellOf.map (h : IsCellOf ι i M f) (φ : L ⟶ K)
    (hφ : ((takeFunctor (n + 1) m).map φ (Fin.last n)).toOrderHom 0 = 0) :
    IsCellOf ι i ((NDelta.overFunctor.{u} n).map
      ((initFunctor n).map ((takeFunctor (n + 1) m).map φ)) ≫ M)
      (((B.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) f) := by
  obtain ⟨y, hy, hf⟩ := h
  refine ⟨(((Y ⋙ underlyingSegal (n + 1 + m)).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) y, ?_, ?_⟩
  · have e₁ := congrArg (fun ψ => ψ.app (op ⦋0⦌) y)
      (((underlyingSegalCounit (n + 1 + m)).app (Y.obj (1 : ℕ)) ≫ ι.app (1 : ℕ)).naturality φ.op)
    have e₂ : 𝒱.map (toZero ((dropFunctor (n + 1) m).obj K)).op ≫
        𝒱.map ((dropFunctor (n + 1) m).map φ).op =
          𝒱.map (toZero ((dropFunctor (n + 1) m).obj L)).op := by
      rw [← 𝒱.map_comp, ← op_comp]
      exact congrArg (fun g => 𝒱.map (Quiver.Hom.op g)) (hom_zeroIndex_ext _ _)
    refine (congrArg firstAlgebra e₁).trans ((firstAlgebra_map φ hφ _).trans
      ((congrArg (fun a => _ ≫ a ≫ _) hy).trans ?_))
    exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (M ≫ ·) e₂))).trans
      (Category.assoc _ _ _).symm
  · have e₁ := congrArg (fun ψ => ψ.app (op ⦋0⦌) y) ((i.app (1 : ℕ)).naturality φ.op)
    refine (congrArg SSet.π₀.mk e₁).trans ?_
    exact congrArg (SSet.mapπ₀ ((B.obj (1 : ℕ)).map φ.op)) hf

end Checks.PointedMorita
