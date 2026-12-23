import Canon.Export.Higher.FibreMappingSpace
import Canon.Lemmas.Export.Higher.FibreMappingSpaceExamples

/-!
# Tests for mapping spaces as strict fibres

* `exists_equiv_vertices`: the points are the points of level `1` with face `d₁` equal to the
  first and face `d₀` equal to the second point.
* `map_comp_fst`, `map_id_fst`, `map_comp_comp_fst`: the induced map is the map at level `1`,
  functorially.
* `exists_vertex_σ`: the degeneracy of a point gives a point from it to itself.
* `nonempty_equiv_hom`: in the discrete nerve of a category the points from `a` to `b` correspond
  to the arrows from `a` to `b`.
* `nonempty_nerve_iff`: in the discrete nerve of a category there is a point exactly when there
  is an arrow; `nonempty_zero_one`, `isEmpty_one_zero` for `0 ⟶ 1` fix the direction.
-/

namespace Export.FibreMappingSpaceSanity

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

universe u

/-- The points of `map_X(x, y)` are the points of `X₁` from `x` to `y`. -/
theorem exists_equiv_vertices (X : SimplicialObject SSet.{u}) (x y : (X _⦋0⦌) _⦋0⦌) :
    ∃ e : (fibreMappingSpace X x y) _⦋0⦌ ≃
        {f : (X _⦋1⦌) _⦋0⦌ // (X.δ (1 : Fin 2)).app _ f = x ∧ (X.δ (0 : Fin 2)).app _ f = y},
      ∀ p, (e p).1 = (pullback.fst _ _ : fibreMappingSpace X x y ⟶ _).app _ p :=
  exists_equiv_fibreMappingSpace_vertices X x y

/-- The induced map is the given map on level `1`. -/
theorem map_comp_fst {X Y : SimplicialObject SSet.{u}} (F : X ⟶ Y) (x y : (X _⦋0⦌) _⦋0⦌) :
    fibreMappingSpace.map F x y ≫ pullback.fst _ _ = pullback.fst _ _ ≫ F.app (op ⦋1⦌) :=
  fst_fibreMappingSpace_map F x y

/-- The identity induces the identity. -/
theorem map_id_fst (X : SimplicialObject SSet.{u}) (x y : (X _⦋0⦌) _⦋0⦌) :
    fibreMappingSpace.map (𝟙 X) x y = 𝟙 (fibreMappingSpace X x y) := by
  refine pullback.hom_ext ((fst_fibreMappingSpace_map (𝟙 X) x y).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)) ?_
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A composite induces the composite. -/
theorem map_comp_comp_fst {X Y Z : SimplicialObject SSet.{u}} (F : X ⟶ Y) (G : Y ⟶ Z)
    (x y : (X _⦋0⦌) _⦋0⦌) :
    fibreMappingSpace.map (F ≫ G) x y ≫ pullback.fst _ _ =
      fibreMappingSpace.map F x y ≫ fibreMappingSpace.map G _ _ ≫ pullback.fst _ _ :=
  (fst_fibreMappingSpace_map (F ≫ G) x y).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ G.app (op ⦋1⦌)) (fst_fibreMappingSpace_map F x y).symm).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fibreMappingSpace.map F x y ≫ ·) (fst_fibreMappingSpace_map G _ _).symm))))

/-- In the discrete nerve of a category the points are given by arrows. -/
theorem nonempty_nerve_iff (C : Type u) [Category.{u} C] (x y : C) :
    Nonempty ((fibreMappingSpace (nerve C ⋙ SimplicialObject.const (Type u))
      (ComposableArrows.mk₀ x) (ComposableArrows.mk₀ y)) _⦋0⦌) ↔ Nonempty (x ⟶ y) :=
  nonempty_fibreMappingSpace_nerve_iff C x y

/-- The degeneracy of a point is a point of the mapping space from it to itself. -/
theorem exists_vertex_σ (X : SimplicialObject SSet.{u}) (x : (X _⦋0⦌) _⦋0⦌) :
    ∃ p : (fibreMappingSpace X x x) _⦋0⦌,
      (pullback.fst _ _ : fibreMappingSpace X x x ⟶ _).app _ p = (X.σ (0 : Fin 1)).app _ x := by
  obtain ⟨e, he⟩ := exists_equiv_vertices X x x
  refine ⟨e.symm ⟨(X.σ (0 : Fin 1)).app _ x, ?_, ?_⟩, by rw [← he, Equiv.apply_symm_apply]⟩
  · exact ConcreteCategory.congr_hom
      (congr_app (X.δ_comp_σ_succ (i := 0)) (op ⦋0⦌)) x
  · exact ConcreteCategory.congr_hom
      (congr_app (X.δ_comp_σ_self (i := 0)) (op ⦋0⦌)) x

/-- In the discrete nerve of a category the points from `a` to `b` correspond to the arrows. -/
theorem nonempty_equiv_hom (C : Type u) [Category.{u} C] (a b : C) :
    Nonempty ((fibreMappingSpace (nerve C ⋙ SimplicialObject.const (Type u))
      (ComposableArrows.mk₀ a) (ComposableArrows.mk₀ b)) _⦋0⦌ ≃ (a ⟶ b)) := by
  obtain ⟨e, -⟩ := exists_equiv_vertices (nerve C ⋙ SimplicialObject.const (Type u))
    (ComposableArrows.mk₀ a) (ComposableArrows.mk₀ b)
  refine ⟨e.trans
    { toFun := fun f ↦
        eqToHom (congrArg (fun F : ComposableArrows C 0 ↦ F.obj 0) f.2.1).symm ≫
          (f.1 : ComposableArrows C 1).map' 0 1 ≫
            eqToHom (congrArg (fun F : ComposableArrows C 0 ↦ F.obj 0) f.2.2)
      invFun := fun φ ↦
        ⟨ComposableArrows.mk₁ φ, ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩
      left_inv := fun f ↦ Subtype.ext (ComposableArrows.ext₁
        (congrArg (fun F : ComposableArrows C 0 ↦ F.obj 0) f.2.1).symm
        (congrArg (fun F : ComposableArrows C 0 ↦ F.obj 0) f.2.2).symm rfl)
      right_inv := fun φ ↦ by
        change 𝟙 a ≫ φ ≫ 𝟙 b = φ
        rw [Category.id_comp, Category.comp_id] }⟩

/-- There is a point from `0` to `1` in the discrete nerve of `0 ⟶ 1`. -/
theorem nonempty_zero_one :
    Nonempty ((fibreMappingSpace (nerve (Fin 2) ⋙ SimplicialObject.const Type)
      (ComposableArrows.mk₀ 0) (ComposableArrows.mk₀ 1)) _⦋0⦌) :=
  nonempty_fibreMappingSpace_zero_one

/-- There is no point from `1` to `0` in the discrete nerve of `0 ⟶ 1`. -/
theorem isEmpty_one_zero :
    IsEmpty ((fibreMappingSpace (nerve (Fin 2) ⋙ SimplicialObject.const Type)
      (ComposableArrows.mk₀ 1) (ComposableArrows.mk₀ 0)) _⦋0⦌) :=
  isEmpty_fibreMappingSpace_one_zero

end Export.FibreMappingSpaceSanity
