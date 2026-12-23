import Canon.Bridge.Proofs.HigherBord.Embedded.Pull
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.PathConjugation

/-!
# The class of an element whose times can be pulled to a product-ended embedding

When the times of an element can be pulled so that it becomes the element of a product-ended
embedding of a bordism, the functor of closed manifolds takes the class of the bordism to that of
the element, between the manifolds at the midpoints of the two intervals.

## Main results

* `Canon.Bordism.IsPull.bordismFunctor_map_comp_midIso`.
-/

open CategoryTheory Simplicial Opposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open SimplicialSpace.HomotopyCategory (imageEdge imageEdge_comp_pathHom pathHom)

attribute [local instance] kanComplex_segalSpaces_pBordOfDim

variable {d : ℕ} (hP : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace)
  {M N : UnorientedBord d} {W : UnorientedBordism M.manifold N.manifold}
  {v : ((segalSpaceOne d) _⦋1⦌) _⦋0⦌} {e₀ : M.manifold.carrier → ℕ → ℝ}
  {e₁ : N.manifold.carrier → ℕ → ℝ} {G : ℝ → ℝ}
  {J : IntervalGrid (stepIndex ⦋1⦌) (⦋0⦌ : SimplexCategory).len} {u u' η : ℝ}
  {f : W.carrier → (ℕ → ℝ) × ℝ}

/-- An element which can be pulled to the element of a product-ended embedding of a bordism has
the class of the bordism. -/
theorem IsPull.bordismFunctor_map_comp_midIso (hG : IsPull v G J)
    (h₀ : IsMidSlice (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) v) M.manifold e₀)
    (h₁ : IsMidSlice (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) v) N.manifold e₁)
    (hf : IsProductEnded W e₀ e₁ u u' η f) (hJ : IsInEnds u u' η J)
    (hend : hG.pulledEnd = elementFamily (hf.isElementData hJ.mem_zone)) :
    (bordismFunctor hP).map (UnorientedBord.homMk W) ≫ (midIso hP N _ e₁ h₁).hom =
      (midIso hP M _ e₀ h₀).hom ≫
        imageEdge (hP.isSegalSpace_segalSpaces (SegalGamma.mk 1)) (segalSpaceOneId d) v := by
  have t₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) hG.pulledEnd)
      M.manifold e₀ := by
    rw [hend]
    exact isThickening_vertexMap_zero (hf.isElementData hJ.mem_zone) fun s ↦ (hJ s).1.le
  have t₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) hG.pulledEnd)
      N.manifold e₁ := by
    rw [hend]
    exact isThickening_vertexMap_one (hf.isElementData hJ.mem_zone) fun s ↦ (hJ s).2.le
  have hnormal : bordismClass hP W = normalClass hP t₀ t₁ :=
    (bordismClass_eq hP W hf hJ).trans (normalClass_congr hP hend.symm _ _ t₀ t₁)
  have hp₀ := midIso_hom_comp_pathHom_of_edge hP M h₀ (hG.within_vertex 0)
    (hG.edge.map ((segalSpaceOne d).vertexMap ⦋1⦌ 0)) (hG.map_vertexMap_edge 0) t₀
  have hp₁ := midIso_hom_comp_pathHom_of_edge hP N h₁ (hG.within_vertex 1)
    (hG.edge.map ((segalSpaceOne d).vertexMap ⦋1⦌ 1)) (hG.map_vertexMap_edge 1) t₁
  have hmap : (bordismFunctor hP).map (UnorientedBord.homMk W) ≫
      (bordismFunctorIso hP N _ e₁ t₁).hom = (bordismFunctorIso hP M _ e₀ t₀).hom ≫
        imageEdge (hP.isSegalSpace_segalSpaces (SegalGamma.mk 1)) (segalSpaceOneId d)
          hG.pulledEnd :=
    (congrArg (fun z ↦ CategoryStruct.comp z _) hnormal).trans
      (normalClass_comp_thickeningObjIso hP t₀ t₁)
  have hpath := imageEdge_comp_pathHom (hP.isSegalSpace_segalSpaces (SegalGamma.mk 1))
    (segalSpaceOneId d) hG.edge
  refine (cancel_mono (pathHom (hX := hP.isSegalSpace_segalSpaces (SegalGamma.mk 1))
    (hG.edge.map ((segalSpaceOne d).vertexMap ⦋1⦌ 1)))).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp _) hp₁).trans (hmap.trans ?_))
  refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp _) hpath).trans ?_))
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun z ↦ CategoryStruct.comp z _) hp₀)

end Canon.Bordism
