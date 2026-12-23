import Canon.Bordism.Higher.Structured

/-!
# Structured bordisms embedded in `ℝ^r × ℝ^d`

The structured simplices embedded in `ℝ^r × ℝ^d` as a `d`-uple simplicial space.

## Main definitions

* `AdditionalLemmas.StrSegal.PBordStrV F E r n d`
-/

open CategoryTheory Opposite Bundle HigherBord

namespace AdditionalLemmas.StrSegal

variable {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The `d`-uple simplicial space of the smooth families of `n`-dimensional bordisms with an
`(X, E)`-structure embedded in `ℝ^r × ℝ^d`. -/
noncomputable def PBordStrV (r n d : ℕ) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => StrSimplex F E r n d (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (StrSimplex.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext σ : 3
        exact StrSimplex.spatial_id σ
      map_comp := fun f g => by
        ext σ : 3
        exact StrSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom σ }
  map g :=
    { app := fun L => TypeCat.ofHom (StrSimplex.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext σ : 3
        exact (StrSimplex.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) σ).symm }
  map_id K := by
    ext L σ : 4
    exact StrSimplex.reindex_id σ
  map_comp g h := by
    ext L σ : 4
    exact (StrSimplex.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) σ).symm

end AdditionalLemmas.StrSegal
