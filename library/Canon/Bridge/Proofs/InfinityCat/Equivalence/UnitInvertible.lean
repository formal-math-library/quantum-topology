import Canon.Bridge.Proofs.InfinityCat.Equivalence.ColimitGenerated
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.InfinityCat.Presentable.ReflectiveImage
import Canon.Lemmas.InfinityCat.UniversalArrowEdges

/-!
# Objects with invertible unit

Let `L ⊣ R` be an adjunction of infinity-categories and `t` an object of the source of `L`.  If
`L` is a homotopy equivalence on the mapping spaces from `R (L t)` and from `t` to `t`, the unit
at `t` is invertible: the edge over the counit at `L t` is its inverse.

See more: Lurie, *Higher topos theory*, Proposition 5.2.7.4 and proof of Proposition 5.3.5.11.

## Main results

* `InfinityCat.injective_map_of_isHomotopyEquivalence`: classes of edges with the same image.
* `InfinityCat.Adjunction.mem_unitInvertibleObjects_of_mapSpaceMap`: the criterion.
* `InfinityCat.Adjunction.mem_unitInvertibleObjects_of_iso`,
  `InfinityCat.Adjunction.isInvertibleEdge_counit_of_iso`: invariance under equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapSpace in
/-- A map that is a homotopy equivalence on a mapping space is injective on the classes of the
edges it parametrises. -/
theorem injective_map_of_isHomotopyEquivalence {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {F : C ⟶ D} {x y : C _⦋0⦌}
    (h : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x y)) :
    Function.Injective fun m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶
        Truncated.HomotopyCategory.mk y =>
      (Truncated.mapHomotopyCategory ((truncation 2).map F)).map m := by
  obtain ⟨ψ, hψ, -⟩ := (isHomotopyEquivalence_iff (mapSpaceMap F x y)).1 h
  have key : ∀ v, (vertexEdge v).map F = vertexEdge ((mapSpaceMap F x y).app _ v) := fun v => by
    refine Edge.ext ?_
    change F.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp]
    congr 1
    show _ = lift (SSet.const ((mapSpaceMap F x y).app _ v)) (𝟙 Δ[1]) ≫ _
    rw [← SSet.const_comp (X := Δ[1]) v (mapSpaceMap F x y), ← lift_whiskerRight, Category.assoc,
      Category.assoc]
    congr 1
    exact (whiskerRight_mapSpaceMap_mapSpaceEval F x y).symm
  intro a b hab
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq b
  obtain ⟨v, rfl⟩ := exists_vertexEdge_eq a
  obtain ⟨v', rfl⟩ := exists_vertexEdge_eq b
  have hv : Truncated.HomotopyCategory.homMk ((vertexEdge v).map F).toTruncated =
      Truncated.HomotopyCategory.homMk ((vertexEdge v').map F).toTruncated := hab
  rw [key, key] at hv
  have k := cls_comp_eq (cls_const_eq hv) ψ
  rw [← const_comp, ← const_comp, Category.assoc, Category.assoc, comp_cls_eq hψ,
    comp_cls_eq hψ, Category.comp_id, Category.comp_id] at k
  have := homMk_vertexEdge_eq k (stdSimplex.obj₀Equiv.symm 0)
  simpa using this

namespace Adjunction

attribute [local instance] quasicategory_obj

variable {P C : SSet.QCat.{u}} {L : P ⟶ C} {R : C ⟶ P} (adj : InfinityCat.Adjunction L R)

/-- The unit is invertible at an object exactly when the induced unit of homotopy categories
is. -/
theorem mem_unitInvertibleObjects_iff (x : P.obj _⦋0⦌) :
    x ∈ adj.unitInvertibleObjects ↔
      IsIso (adj.homotopyCategoryAdjunction.unit.app (Truncated.HomotopyCategory.mk x)) := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩
    (isInvertibleEdge_iff_isIso_class
      (TwoCells.componentEdge (f := 𝟙 P) (g := L ≫ R) adj.unit adj.ι₀_unit adj.ι₁_unit x))
  · exact isInvertibleEdge_of_edge_eq (by rfl) h
  · exact isInvertibleEdge_of_edge_eq (by rfl) h

/-- The counit is invertible at an object exactly when the induced counit of homotopy categories
is. -/
theorem isInvertibleEdge_counit_iff (y : C.obj _⦋0⦌) :
    IsInvertibleEdge
        (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ adj.counit))) ↔
      IsIso (adj.homotopyCategoryAdjunction.counit.app (Truncated.HomotopyCategory.mk y)) := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩
    (isInvertibleEdge_iff_isIso_class
      (TwoCells.componentEdge (f := R ≫ L) (g := 𝟙 C) adj.counit adj.ι₀_counit adj.ι₁_counit y))
  · exact isInvertibleEdge_of_edge_eq (by rfl) h
  · exact isInvertibleEdge_of_edge_eq (by rfl) h

/-- The objects with invertible unit are closed under equivalence. -/
theorem mem_unitInvertibleObjects_of_iso {x x' : P.obj _⦋0⦌}
    (e : Truncated.HomotopyCategory.mk (V := (truncation 2).obj P.obj) x ≅
      Truncated.HomotopyCategory.mk x') (hx : x ∈ adj.unitInvertibleObjects) :
    x' ∈ adj.unitInvertibleObjects := by
  have := (adj.mem_unitInvertibleObjects_iff _).1 hx
  exact (adj.mem_unitInvertibleObjects_iff _).2
    ((NatTrans.isIso_app_iff_of_iso adj.homotopyCategoryAdjunction.unit e).1 this)

/-- The objects with invertible counit are closed under equivalence. -/
theorem isInvertibleEdge_counit_of_iso {y y' : C.obj _⦋0⦌}
    (e : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) y ≅
      Truncated.HomotopyCategory.mk y')
    (hy : IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ adj.counit)))) :
    IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const y') (𝟙 Δ[1]) ≫ adj.counit))) := by
  have := (adj.isInvertibleEdge_counit_iff _).1 hy
  exact (adj.isInvertibleEdge_counit_iff _).2
    ((NatTrans.isIso_app_iff_of_iso adj.homotopyCategoryAdjunction.counit e).1 this)

/-- If the unit is invertible at `t`, the counit is invertible at the image of `t`. -/
theorem isInvertibleEdge_counit_app {t : P.obj _⦋0⦌} (ht : t ∈ adj.unitInvertibleObjects) :
    IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const (L.hom.app _ t)) (𝟙 Δ[1]) ≫ adj.counit))) := by
  have := (adj.mem_unitInvertibleObjects_iff _).1 ht
  refine (adj.isInvertibleEdge_counit_iff _).2 ?_
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _
    ((HoCat.functor L).mapIso (@asIso _ _ _ _ _ this)).isIso_hom (IsIso.id _)
    (adj.homotopyCategoryAdjunction.left_triangle_components (Truncated.HomotopyCategory.mk t))

/-- If `L` is a homotopy equivalence on the mapping spaces from `R (L t)` and from `t` to `t`, the
unit at `t` is invertible. -/
theorem mem_unitInvertibleObjects_of_mapSpaceMap {t : P.obj _⦋0⦌}
    (h₁ : InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap L.hom (R.hom.app _ (L.hom.app _ t)) t))
    (h₂ : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap L.hom t t)) :
    t ∈ adj.unitInvertibleObjects := by
  refine (adj.mem_unitInvertibleObjects_iff _).2 ?_
  let A := adj.homotopyCategoryAdjunction
  let X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj P.obj) t
  obtain ⟨g, hg⟩ := exists_edge_homMk_map_eq L.hom h₁
    (TwoCells.componentEdge (f := R ≫ L) (g := 𝟙 C) adj.counit adj.ι₀_counit adj.ι₁_counit
      (L.hom.app _ t))
  let g' : (HoCat.functor L ⋙ HoCat.functor R).obj X ⟶ X :=
    Truncated.HomotopyCategory.homMk g.toTruncated
  have hg' : (HoCat.functor L).map g' = A.counit.app ((HoCat.functor L).obj X) := hg
  refine ⟨g', ?_, ?_⟩
  · refine injective_map_of_isHomotopyEquivalence h₂ ?_
    show (HoCat.functor L).map (A.unit.app X ≫ g') = (HoCat.functor L).map (𝟙 X)
    rw [CategoryTheory.Functor.map_comp, hg', CategoryTheory.Functor.map_id]
    exact A.left_triangle_components X
  · have hnat := A.unit.naturality g'
    simp only [Functor.id_map, Functor.comp_map, hg'] at hnat
    exact hnat.trans (A.right_triangle_components _)

end Adjunction

end InfinityCat
