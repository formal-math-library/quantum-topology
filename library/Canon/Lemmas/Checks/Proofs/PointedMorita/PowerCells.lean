import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.AmbientPoints
import Canon.Lemmas.Checks.PointedMorita.Cells

/-!
# The objects of the powers of a Morita category

Let `B` be a Morita `Γ`-object of the rows `π`, with `n` multiplications.  A composite algebra in
the `r`-th power of the row at `(0, …, 0)`, a family of `r` algebras together with all their tensor
products, gives an object of `B⟨r⟩`, and the maps of `Γ` take the object to the values of the
algebra.

## Main results

* `Checks.PointedMorita.exists_obj_isCellOf`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat HigherCat NUpleSimplicialSpace ComparisonTheorems.TCPresentation StrongArrows

namespace Checks.PointedMorita

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- The first algebra of the image, under a map `ψ` to `⟨1⟩`, of an algebra in a power of the
rows. -/
theorem firstAlgebra_gammaMap {r : SegalGamma} {K : Fin (n + 1 + m) → SimplexCategory}
    (ψ : r ⟶ (1 : ℕ))
    {b : (rowAlg π n r ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
      ((dropFunctor (n + 1) m).obj K) : SSet.{u}) _⦋0⦌}
    {c : NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) ⟶
      (deltaPower (π.app (op (zeroIndex m))) n r : SSet.{u})}
    (hb : rowValue b = degenerate _ c) :
    firstAlgebra ((((rowsAmbient 𝒱 n).map ψ).app (op K)).app (op ⦋0⦌)
        (chainMap.symm (SSet.const b ≫ rowMaps _ _ _ _ _))) =
      (lift (SSet.const (gammaVertex (FinPtd.ofGamma.{u}.map ψ))) (𝟙 _) ≫
        MonoidalClosed.uncurry (c ≫ (deltaPower _ n r).ι ≫ fst _ _)) ≫ 𝒱.map (toZero _).op := by
  have h₁ (x : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) : firstAlgebra x =
      lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫
        MonoidalClosed.uncurry ((homVertexEquiv _ _).symm ((chainMap x).app _
          (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) ≫ fst _ _) := rfl
  have h₀ : (homVertexEquiv _ _).symm ((chainMap ((((rowsAmbient 𝒱 n).map ψ).app (op K)).app
      (op ⦋0⦌) (chainMap.symm (SSet.const b ≫ rowMaps π n r _ _)))).app _
        (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) = degenerate _ c ≫
          (MonoidalClosed.pre (gammaUnder.{u}.map ψ.op)).app _ ▷ NDelta.{u} n := by
    rw [chainMap_gammaMap, Equiv.apply_symm_apply]
    exact (congrArg (fun z => (homVertexEquiv _ _).symm (((ihom _).map
      ((MonoidalClosed.pre (gammaUnder.{u}.map ψ.op)).app _ ▷ NDelta.{u} n)).app _
        ((rowMaps π n r _ _).app _ z))) (InfinityCat.const_app_vertex b _)).trans
          ((homVertexEquiv_symm_map_app _ _).trans (congrArg (· ≫ _) hb))
  have h₂ : (degenerate ((dropFunctor (n + 1) m).obj K) c ≫
      (MonoidalClosed.pre (gammaUnder.{u}.map ψ.op)).app _ ▷ NDelta.{u} n) ≫ fst _ _ =
        ((c ≫ (deltaPower (π.app (op (zeroIndex m))) n r).ι ≫ fst _ _) ≫
          (ihom (gammaUnder.{u}.obj (op r))).map (𝒱.map (toZero _).op)) ≫
            (MonoidalClosed.pre (gammaUnder.{u}.map ψ.op)).app _ := by
    simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
  rw [h₁, h₀, h₂, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_right,
    CartesianMonoidalCategory.lift_whiskerRight_assoc, const_gammaVertex_comp, Category.assoc]

variable {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}

/-- An algebra in the `r`-th power of the row at `(0, …, 0)` gives an object of `B⟨r⟩`, whose image
under every map to `⟨1⟩` is given by the value of the algebra there. -/
theorem exists_obj_isCellOf (hι : IsAlgRowsEmbedding π ι) (i : Y ⋙ underlyingSegal (n + 1 + m) ⟶ B)
    {r : SegalGamma}
    {c : NDelta.over.{u} (zeroIndex n) ⟶ (deltaPower (π.app (op (zeroIndex m))) n r : SSet.{u})}
    (hc : DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n r) (zeroIndex n) c) :
    ∃ x : (B.obj r).Obj, ∀ ψ : r ⟶ (1 : ℕ), IsCellOf (K := zeroIndex (n + 1 + m)) ι i
      (lift (SSet.const (gammaVertex (FinPtd.ofGamma.{u}.map ψ))) (𝟙 _) ≫
        MonoidalClosed.uncurry (c ≫ (deltaPower _ n r).ι ≫ fst _ _))
      (((B.map ψ).app (op (zeroIndex _))).app (op ⦋0⦌) x) := by
  obtain ⟨b, hb⟩ := exists_rowAlg_degenerate hι (zeroIndex (n + 1 + m)) hc
  obtain ⟨y, hy⟩ := (exists_cell_iff (K := zeroIndex (n + 1 + m)) hι
    (chainMap.symm (SSet.const b ≫ rowMaps _ _ _ _ _))).2
      ⟨SSet.const b, (chainMap.apply_symm_apply _).symm⟩
  obtain ⟨z, hz⟩ := exists_underlyingSegalCounit_app_eq_of_degenerate (Y.obj r) (x := y)
    fun L f g d _ _ => by rw [hom_zeroIndex_ext f g]
  refine ⟨((i.app r).app _).app _ z, fun ψ =>
    ⟨(((Y ⋙ underlyingSegal (n + 1 + m)).map ψ).app _).app _ z, ?_, ?_⟩⟩
  · have e : (underlyingSegal (n + 1 + m)).map (Y.map ψ) ≫
        (underlyingSegalCounit (n + 1 + m)).app (Y.obj (1 : ℕ)) ≫ ι.app (1 : ℕ) =
          ((underlyingSegalCounit (n + 1 + m)).app (Y.obj r) ≫ ι.app r) ≫
            (rowsAmbient 𝒱 n).map ψ := by
      rw [← Category.assoc, (underlyingSegalCounit (n + 1 + m)).naturality, Category.assoc,
        Functor.id_map, ι.naturality, Category.assoc]
    refine Eq.trans (congrArg firstAlgebra ((congrArg (fun t => (t.app _).app (op ⦋0⦌) z) e).trans
      (congrArg ((((rowsAmbient 𝒱 n).map ψ).app _).app (op ⦋0⦌))
        ((congrArg (((ι.app r).app _).app (op ⦋0⦌)) hz).trans hy)))) ?_
    exact firstAlgebra_gammaMap ψ hb
  · exact congrArg SSet.π₀.mk (congrArg (fun t => (t.app _).app (op ⦋0⦌) z) (i.naturality ψ))

end Checks.PointedMorita
