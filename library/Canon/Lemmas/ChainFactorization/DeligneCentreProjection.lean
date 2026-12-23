import Canon.ChainFactorization.DeligneCentre

/-!
# The pointed finite sets under the product of grids with families of cubes

The product of grids with families of cubes lies over the smash product of the cells and the
members, as does the map to families of module colours.

## Main results

* `ChainFactorization.gridProduct_comp_proj`
* `ChainFactorization.gridModules_whiskerRight_smashProj`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet InfinityCat
  FactorizationHomology

noncomputable section

namespace ChainFactorization

variable {d : ℕ}

/-- The product of grids with families lies over the smash product of cells and members. -/
theorem gridProduct_comp_proj (d : ℕ) :
    gridProduct.{u} d ≫ cubeFamilies.proj (d + 1) =
      smashProj (nerveMap (Grid.cells : CubeGrid.{u} 1 ⥤ _)) (cubeFamilies.proj d) := by
  ext Δ p
  obtain ⟨x, S⟩ := p
  change CoherentNerve.toNerveApp (FrFam.isConstantOnEdges_indexFunctor (d + 1)) Δ.unop.len
      (gridProductSimplex x S) =
    CategoryTheory.Functor.prod' ((x : ComposableArrows (CubeGrid.{u} 1) Δ.unop.len) ⋙ Grid.cells)
      (CoherentNerve.toNerveApp (FrFam.isConstantOnEdges_indexFunctor d) Δ.unop.len S.1) ⋙
        FinPtd.smash
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
  let p₀ : (⟨⟨i⟩⟩ : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))) ⟶ ⟨⟨j⟩⟩ :=
    CoherentNerve.edgePath (⟨i⟩ : ULift (Fin (Δ.unop.len + 1))) ⟨j⟩ (leOfHom h)
  have hf := FrFam.homEquiv'_symm_eq
    ((S.1.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app _ (SimplicialCategory.homEquiv' _ _ p₀))
  have hF := FrFam.homEquiv'_symm_eq
    (((gridProductSimplex x S).map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app _ (SimplicialCategory.homEquiv' _ _ p₀))
  change (FrFam.indexFunctor (d + 1)).map
    ((CoherentNerve.underlying (gridProductSimplex x S)).map p₀) = _
  refine (congrArg (FrFam.indexFunctor (d + 1)).map
    ((CoherentNerve.underlying_map _ _).trans hF)).trans ?_
  refine (index_prodHom _ _ _).trans ?_
  unfold prodIndex
  exact congrArg (fun f => FinPtd.smash.map
    ((Grid.cells.map ((x : ComposableArrows (CubeGrid.{u} 1) Δ.unop.len).map (homOfLE (leOfHom h))),
      (FrFam.indexFunctor d).map f) :
      (Grid.cells.obj ((x : ComposableArrows (CubeGrid.{u} 1) Δ.unop.len).obj i),
        (FrFam.indexFunctor d).obj (S.1.obj ⟨⟨i⟩⟩)) ⟶
      (Grid.cells.obj ((x : ComposableArrows (CubeGrid.{u} 1) Δ.unop.len).obj j),
        (FrFam.indexFunctor d).obj (S.1.obj ⟨⟨j⟩⟩))))
    (hf.symm.trans (CoherentNerve.underlying_map _ _).symm)

/-- The intervals as algebra colours, paired with families, lie over the same pointed sets as
their products. -/
theorem gridModules_whiskerRight_smashProj (d : ℕ) :
    (gridModules.{u} ▷ (cubeFamilies.{u} d : SSet.{u})) ≫
        smashProj moduleEnvelope (cubeFamilies.proj d) =
      gridProduct d ≫ cubeFamilies.proj (d + 1) :=
  (gridProduct_comp_proj d).symm

end ChainFactorization
