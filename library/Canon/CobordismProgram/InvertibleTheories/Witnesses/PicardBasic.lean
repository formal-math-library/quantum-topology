import Canon.HigherCat.InvertibleTheory
import Canon.HigherCat.PicardSubgroupoid
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# Membership in the maximal Picard subgroupoid

The maximal Picard subgroupoid is full on its vertices, and its objects and morphisms are
invertible.

## Main statements

* `CobordismProgram.Picard.mem_range_inclusion_iff_forall_vertex`
* `CobordismProgram.Picard.isInvertibleTheory_postcomp_inclusion`
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace TensorCat

universe u

namespace CobordismProgram.Picard

variable {n : ℕ}

/-- A map of n-uple simplicial spaces on their simplicial spaces of `j`-morphisms. -/
def cellLineMap (j : ℕ) {X X' : NUpleSimplicialSpace.{u} n} (φ : X ⟶ X') :
    X.cellLine j ⟶ X'.cellLine j where
  app a := φ.app (op ((cellIndexFunctor j n).obj (a.unop, ⦋0⦌)))
  naturality _ _ _ := φ.naturality _

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The point cut out of a vertex, in terms of the structure maps. -/
theorem part_eq_app_map {k : SegalGamma} {m : (Fin n → SimplexCategory)ᵒᵖ}
    (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ)) {i : Fin n → SimplexCategory} (g : i ⟶ m.unop)
    (s : ((A.obj k).obj m) _⦋0⦌) :
    picardSubgroupoid.part A φ g (𝟙 ⦋0⦌) s =
      ((A.map φ).app (op i)).app (op ⦋0⦌) (((A.obj k).map g.op).app (op ⦋0⦌) s) := by
  unfold picardSubgroupoid.part
  rw [op_id, CategoryTheory.Functor.map_id]
  exact (congrArg (fun t => t.app (op ⦋0⦌) s) ((A.map φ).naturality g.op)).symm

/-- The point cut out by the identities is the vertex itself. -/
theorem part_id (i : Fin n → SimplexCategory) (s : ((A.obj (1 : ℕ)).obj (op i)) _⦋0⦌) :
    picardSubgroupoid.part A (𝟙 _) (𝟙 i) (𝟙 ⦋0⦌) s = s := by
  rw [part_eq_app_map, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- The image of the inclusion consists of the kept simplices. -/
theorem mem_range_inclusion_iff (k : SegalGamma) (m : (Fin n → SimplexCategory)ᵒᵖ)
    (Δ : SimplexCategoryᵒᵖ) (s : ((A.obj k).obj m).obj Δ) :
    s ∈ Set.range ((((picardSubgroupoid.inclusion A).app k).app m).app Δ) ↔
      s ∈ (picardSubgroupoid.level A k m).obj Δ :=
  ⟨fun ⟨t, ht⟩ => ht ▸ t.2, fun h => ⟨⟨s, h⟩, rfl⟩⟩

/-- A simplex is kept exactly when its vertices are. -/
theorem mem_range_inclusion_iff_forall_vertex (k : SegalGamma)
    (m : (Fin n → SimplexCategory)ᵒᵖ) {Δ : SimplexCategory} (s : ((A.obj k).obj m).obj (op Δ)) :
    s ∈ Set.range ((((picardSubgroupoid.inclusion A).app k).app m).app (op Δ)) ↔
      ∀ v : ⦋0⦌ ⟶ Δ, ((A.obj k).obj m).map v.op s ∈
        Set.range ((((picardSubgroupoid.inclusion A).app k).app m).app (op ⦋0⦌)) := by
  simp only [mem_range_inclusion_iff]
  refine ⟨fun h v => (picardSubgroupoid.level A k m).map v.op h, fun h φ v =>
    ⟨fun g => ?_, fun j hj hjn g => ?_⟩⟩
  · simpa only [picardSubgroupoid.part_map, Category.id_comp, Quiver.Hom.unop_op] using
      (h v φ (𝟙 ⦋0⦌)).1 g
  · simpa only [picardSubgroupoid.part_map, Category.id_comp, Quiver.Hom.unop_op] using
      (h v φ (𝟙 ⦋0⦌)).2 j hj hjn g

/-- The objects of the subgroupoid are invertible. -/
theorem isInvertibleObj_objMap_inclusion (y : ((picardSubgroupoid A).obj (1 : ℕ)).Obj) :
    IsInvertibleObj A (objMap ((picardSubgroupoid.inclusion A).app (1 : ℕ)) y) :=
  (congrArg (IsInvertibleObj A) (part_id A (zeroIndex n) y.1)).mp
    ((y.2 (𝟙 _) (𝟙 ⦋0⦌)).1 (𝟙 (zeroIndex n)))

/-- The morphisms of the subgroupoid are invertible. -/
theorem isInvertible_cellLineMap_inclusion {j : ℕ} (hj : 0 < j) (hjn : j ≤ n)
    (f : ((((picardSubgroupoid A).obj (1 : ℕ)).cellLine j) _⦋1⦌) _⦋0⦌) :
    IsInvertible ((A.obj (1 : ℕ)).cellLine j)
      (((cellLineMap j ((picardSubgroupoid.inclusion A).app (1 : ℕ))).app (op ⦋1⦌)).app
        (op ⦋0⦌) f) :=
  (congrArg (IsInvertible ((A.obj (1 : ℕ)).cellLine j))
    (part_id A ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)) f.1)).mp
      ((f.2 (𝟙 _) (𝟙 ⦋0⦌)).2 j hj hjn (𝟙 _))

/-- A symmetric monoidal functor into the subgroupoid gives an invertible theory. -/
theorem isInvertibleTheory_postcomp_inclusion {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Z : (symmMonoidalFun B (picardSubgroupoid A)).Obj) :
    symmMonoidalFun.IsInvertibleTheory
      (((coherentNat.postcomp _ (Functor.uncurry.map (picardSubgroupoid.inclusion A)) :
        (symmMonoidalFun B (picardSubgroupoid A)).core ⟶ (symmMonoidalFun B A).core).app
          (op ⦋0⦌) Z : (symmMonoidalFun B A).Obj)) := by
  have key : ∀ (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((B.obj (1 : ℕ)).obj k) _⦋0⦌),
      (symmMonoidalFun.evalAt A k p).app (op ⦋0⦌)
        ((coherentNat.postcomp _ (Functor.uncurry.map (picardSubgroupoid.inclusion A)) :
          (symmMonoidalFun B (picardSubgroupoid A)).core ⟶ (symmMonoidalFun B A).core).app
            (op ⦋0⦌) Z) =
        (((picardSubgroupoid.inclusion A).app (1 : ℕ)).app k).app (op ⦋0⦌)
          ((symmMonoidalFun.evalAt (picardSubgroupoid A) k p).app (op ⦋0⦌) Z) := fun k p => by
    have e : (coherentNat.postcomp _ (Functor.uncurry.map (picardSubgroupoid.inclusion A)) :
          (symmMonoidalFun B (picardSubgroupoid A)).core ⟶ (symmMonoidalFun B A).core) ≫
        symmMonoidalFun.evalAt A k p =
          symmMonoidalFun.evalAt (picardSubgroupoid A) k p ≫
            ((picardSubgroupoid.inclusion A).app (1 : ℕ)).app k :=
      coherentNat.postcomp_evalAt _ _ _
    exact congrArg (fun t => t.app (op ⦋0⦌) Z) e
  refine ⟨fun x => ?_, fun j hj hjn f => ?_⟩
  · exact (congrArg (IsInvertibleObj A) (key _ x)).mpr (isInvertibleObj_objMap_inclusion A _)
  · exact (congrArg (IsInvertible _) (key _ f)).mpr
      (isInvertible_cellLineMap_inclusion A hj hjn _)

end CobordismProgram.Picard
