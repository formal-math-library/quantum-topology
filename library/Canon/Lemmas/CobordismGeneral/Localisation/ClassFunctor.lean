import Canon.Lemmas.CobordismGeneral.Localisation.MappingSpaceHom

/-!
# Classes of maps into mapping spaces and functors of homotopy categories

A map of simplicial sets acts on homotopy categories. The class of a map into a mapping space
follows restriction along a map of sources, and a family of 2-simplices whose first edge is
constant turns it into a composite.

## Main definitions and results

* `CobordismGeneral.Localisation.hoMap`: the functor of homotopy categories of a map.
* `CobordismGeneral.Localisation.constMap`: objects as constant maps.
* `CobordismGeneral.Localisation.classOfMap_comp`: restriction of the class of a map.
* `CobordismGeneral.Localisation.classOfMap_comp_of_triangle`: composition.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet HigherCat SSet.KanHomotopy

namespace CobordismGeneral.Localisation

variable {X X' C C' K K' M : SSet.{u}}

/-- The homotopy category of a simplicial set. -/
abbrev HoCat (X : SSet.{u}) : Type u := ((truncation 2).obj X).HomotopyCategory

/-- The functor of homotopy categories of a map. -/
abbrev hoMap (f : X ⟶ X') : HoCat X ⥤ HoCat X' :=
  Truncated.mapHomotopyCategory ((truncation 2).map f)

/-- The object of the homotopy category of a vertex. -/
abbrev hoObj (x : X _⦋0⦌) : HoCat X := Truncated.HomotopyCategory.mk x

/-- Edges with one simplex and the same ends have one class up to the identifications of the
ends. -/
theorem homMk_eq_of_edge_eq {x x' y y' : X _⦋0⦌} (e : Edge x y) (e' : Edge x' y')
    (hx : x = x') (hy : y = y') (h : e.edge = e'.edge) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      eqToHom (congrArg hoObj hx) ≫ Truncated.HomotopyCategory.homMk e'.toTruncated ≫
        eqToHom (congrArg hoObj hy.symm) := by
  subst hx hy
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext h]

/-- A functor of homotopy categories sends the class of an edge to the class of its image. -/
theorem hoMap_map_homMk (f : X ⟶ X') {x y : X _⦋0⦌} (e : Edge x y) :
    (hoMap f).map (Truncated.HomotopyCategory.homMk e.toTruncated) =
      Truncated.HomotopyCategory.homMk (e.map f).toTruncated :=
  rfl

/-- An object as the constant map at it. -/
noncomputable def constMap (K C : SSet.{u}) : C ⟶ (ihom K).obj C :=
  curry (snd K C)

/-- The constant map sends an object to the vertex of the constant map at it. -/
theorem constMap_app_zero (x : C _⦋0⦌) :
    (constMap K C).app _ x = funVertex (SSet.const x : K ⟶ C) := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.surjective x
  rw [funVertex, constMap, ← SSet.yonedaEquiv_comp, ← curry_natural_left, whiskerLeft_snd]
  refine congrArg (fun t => SSet.yonedaEquiv (curry t)) ?_
  rw [SSet.comp_const, ← SSet.comp_const (snd K Δ[0]), ← SSet.yonedaEquiv_symm_zero,
    Equiv.symm_apply_apply]

/-- Postcomposition sends the vertex of a map to the vertex of the composite. -/
theorem ihom_map_app_funVertex (h : C ⟶ C') (f : K ⟶ C) :
    ((ihom K).map h).app _ (funVertex f) = funVertex (f ≫ h) := by
  rw [funVertex, funVertex, ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]

/-- Postcomposition sends the vertex of a constant map to that of the constant map at the
image. -/
theorem ihom_map_app_funVertex_const (h : C ⟶ C') (x : C _⦋0⦌) :
    ((ihom K).map h).app _ (funVertex (SSet.const x : K ⟶ C)) =
      funVertex (SSet.const (h.app _ x) : K ⟶ C') := by
  rw [ihom_map_app_funVertex, SSet.const_comp]

/-- Restriction sends the vertex of a map to the vertex of the composite. -/
theorem pre_app_funVertex (p : K' ⟶ K) (f : K ⟶ C) :
    ((MonoidalClosed.pre p).app C).app _ (funVertex f) = funVertex (p ≫ f) := by
  rw [funVertex, funVertex, ← SSet.yonedaEquiv_comp, curry_pre_app, whiskerRight_fst_assoc]

/-- The simplex of the class of a map into a mapping space. -/
theorem homotopyEdge_pathOfMap_edge {x y : C _⦋0⦌} (g : K ⟶ C.mapSpace x y) :
    (homotopyEdge (pathOfMap g)).edge = yonedaEquiv (curry ((β_ K Δ[1]).hom ≫ mapSpace.arrows g)) :=
  rfl

/-- Restricting a map into a mapping space restricts its class. -/
theorem classOfMap_comp {x y : C _⦋0⦌} (p : K' ⟶ K) (g : K ⟶ C.mapSpace x y) :
    (hoMap ((MonoidalClosed.pre p).app C)).map (classOfMap g) =
      eqToHom (congrArg hoObj ((pre_app_funVertex p _).trans (by rw [SSet.comp_const]))) ≫
        classOfMap (p ≫ g) ≫
      eqToHom (congrArg hoObj ((pre_app_funVertex p _).trans (by rw [SSet.comp_const])).symm) := by
  rw [classOfMap, hoMap_map_homMk]
  refine homMk_eq_of_edge_eq _ _ ((pre_app_funVertex p _).trans (by rw [SSet.comp_const]))
    ((pre_app_funVertex p _).trans (by rw [SSet.comp_const])) ?_
  rw [homotopyEdge_pathOfMap_edge, mapSpace.arrows_comp]
  change ((MonoidalClosed.pre p).app C).app _ (homotopyEdge (pathOfMap g)).edge = _
  rw [homotopyEdge_pathOfMap_edge, ← SSet.yonedaEquiv_comp, curry_pre_app,
    BraidedCategory.braiding_naturality_left_assoc]

/-- A family of triangles over a mapping space, with a constant first edge, turns classes into
composites: the third edges are the class of the first edge followed by the image of the
class. -/
theorem classOfMap_comp_of_triangle {x y : C _⦋0⦌} {x₀ : C' _⦋0⦌} {x₁ : C' _⦋0⦌} {y₁ : C' _⦋0⦌}
    (e : Edge x₀ x₁) (h : C ⟶ C') (hx : h.app _ x = x₁) (hy : h.app _ y = y₁)
    (φ : C.mapSpace x y ⟶ C'.mapSpace x₀ y₁) (s : Δ[2] ⊗ C.mapSpace x y ⟶ C')
    (h₂ : stdSimplex.δ 2 ▷ _ ≫ s = fst _ _ ≫ yonedaEquiv.symm e.edge)
    (h₀ : stdSimplex.δ 0 ▷ _ ≫ s = mapSpace.arrows (𝟙 _) ≫ h)
    (h₁ : stdSimplex.δ 1 ▷ _ ≫ s = mapSpace.arrows φ) (g : K ⟶ C.mapSpace x y) :
    classOfMap (g ≫ φ) =
      eqToHom (congrArg hoObj (constMap_app_zero x₀).symm) ≫
        (hoMap (constMap K C')).map (Truncated.HomotopyCategory.homMk e.toTruncated) ≫
          eqToHom (congrArg hoObj ((constMap_app_zero (K := K) x₁).trans
            ((ihom_map_app_funVertex_const (K := K) h x).trans
              (congrArg (fun z => funVertex (SSet.const z : K ⟶ C')) hx)).symm)) ≫
        (hoMap ((ihom K).map h)).map (classOfMap g) ≫
      eqToHom (congrArg hoObj ((ihom_map_app_funVertex_const (K := K) h y).trans
        (congrArg (fun z => funVertex (SSet.const z : K ⟶ C')) hy))) := by
  obtain rfl := hx
  obtain rfl := hy
  let σ : Δ[2] ⟶ (ihom K).obj C' := curry ((β_ K Δ[2]).hom ≫ Δ[2] ◁ g ≫ s)
  have hσ : ∀ i : Fin 3, ((ihom K).obj C').δ i (yonedaEquiv σ) =
      yonedaEquiv (curry ((β_ K Δ[1]).hom ≫ Δ[1] ◁ g ≫ stdSimplex.δ i ▷ _ ≫ s)) := by
    intro i
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left,
      BraidedCategory.braiding_naturality_right_assoc, whisker_exchange_assoc]
  let a : Edge (funVertex (SSet.const x₀ : K ⟶ C')) (funVertex (SSet.const (h.app _ x))) :=
    Edge.mk ((constMap K C').app _ e.edge)
      (by rw [← δ_naturality_apply, e.src_eq, constMap_app_zero])
      (by rw [← δ_naturality_apply, e.tgt_eq, constMap_app_zero])
  let b : Edge (funVertex (SSet.const (h.app _ x) : K ⟶ C')) (funVertex (SSet.const (h.app _ y))) :=
    Edge.mk (((ihom K).map h).app _ (homotopyEdge (pathOfMap g)).edge)
      (by rw [← δ_naturality_apply, Edge.src_eq, ihom_map_app_funVertex_const])
      (by rw [← δ_naturality_apply, Edge.tgt_eq, ihom_map_app_funVertex_const])
  have τ : Edge.CompStruct a b (homotopyEdge (pathOfMap (g ≫ φ))) :=
    Edge.CompStruct.mk (yonedaEquiv σ)
    (by
      rw [hσ, h₂, whiskerLeft_fst_assoc, braiding_hom_fst_assoc]
      change SSet.yonedaEquiv (curry (snd K Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)) =
        (constMap K C').app _ e.edge
      rw [← whiskerLeft_snd, curry_natural_left, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl)
    (by
      rw [hσ, h₀, ← Category.assoc (Δ[1] ◁ g), ← mapSpace.arrows_comp, Category.comp_id]
      change _ = ((ihom K).map h).app _ (homotopyEdge (pathOfMap g)).edge
      rw [homotopyEdge_pathOfMap_edge, ← SSet.yonedaEquiv_comp, ← curry_natural_right,
        Category.assoc])
    (by rw [hσ, h₁, ← mapSpace.arrows_comp, homotopyEdge_pathOfMap_edge])
  rw [classOfMap, ← Truncated.HomotopyCategory.homMk_comp_homMk τ.toTruncated, classOfMap,
    hoMap_map_homMk, hoMap_map_homMk,
    homMk_eq_of_edge_eq a (e.map (constMap K C')) (constMap_app_zero _).symm
      (constMap_app_zero _).symm rfl,
    homMk_eq_of_edge_eq b ((homotopyEdge (pathOfMap g)).map ((ihom K).map h))
      (ihom_map_app_funVertex_const _ _).symm (ihom_map_app_funVertex_const _ _).symm rfl]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rfl

end CobordismGeneral.Localisation
