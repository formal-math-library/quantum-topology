import Canon.InfinityCat.ExteriorProduct
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.RightSelfTensored

/-!
# Families of squares of exterior products

A family of squares of exterior products over a family `b` of objects of `N(Δᵒᵖ)` is the same as a
family `M` of squares of edges over the two marked arrows and a family `l` of edges over the outer
arrow out of the corners of the squares, coCartesian where squares ask for it.  The constructors
here take these data as maps into the simplicial sets of edges.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.squareFamily`: the family of squares of the data.
* `FieldTheoryResults.SurfaceTFT.squareFamily_value`, `FieldTheoryResults.SurfaceTFT.squareFamily_sides`
* `FieldTheoryResults.SurfaceTFT.exteriorSquares_hom_ext`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1} {K : SSet.{u}}

/-- The underlying squares of a family of squares of exterior products. -/
abbrev squaresToPaths (qE : E ⟶ NDelta.{u} 1) :
    exteriorSquares qE ⟶ (ihom (Δ[1] : SSet.{u})).obj ((ihom (Δ[1] : SSet.{u})).obj E) :=
  pullback.snd _ _ ≫ (rightSelfTensored (selfTensored.toBase qE)).ι ≫
    (ihom (Δ[1] : SSet.{u})).map (selfTensored qE).ι

/-- The underlying edges to the values of a family of squares of exterior products. -/
abbrev squaresToArrows (qE : E ⟶ NDelta.{u} 1) :
    exteriorSquares qE ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
  pullback.fst _ _ ≫ (coCartesianArrows qE).ι

/-- Families of squares of exterior products agree if their squares and edges do. -/
theorem exteriorSquares_hom_ext {a b : K ⟶ exteriorSquares qE}
    (h : a ≫ squaresToPaths qE = b ≫ squaresToPaths qE)
    (h' : a ≫ squaresToArrows qE = b ≫ squaresToArrows qE) : a = b := by
  refine pullback.hom_ext ?_ ?_
  · rw [← cancel_mono (coCartesianArrows qE).ι]
    simpa only [Category.assoc] using h'
  · rw [← cancel_mono (rightSelfTensored (selfTensored.toBase qE)).ι]
    apply MonoidalClosed.uncurry_injective
    rw [← cancel_mono (selfTensored qE).ι, ← MonoidalClosed.uncurry_natural_right,
      ← MonoidalClosed.uncurry_natural_right]
    simpa only [Category.assoc] using congrArg MonoidalClosed.uncurry h

variable (b : K ⟶ NDelta.{u} 1)
  (M : K ⟶ (ihom (Δ[1] : SSet.{u})).obj ((ihom (Δ[1] : SSet.{u})).obj E))
  (l : K ⟶ (ihom (Δ[1] : SSet.{u})).obj E)

/-- The data of a family of squares of exterior products over `b`. -/
structure IsSquareData (qE : E ⟶ NDelta.{u} 1) : Prop where
  /-- The squares lie over the marked arrows. -/
  paths_map : M ≫ (ihom (Δ[1] : SSet.{u})).map ((ihom (Δ[1] : SSet.{u})).map qE) =
    b ≫ NDelta.markedFirstArrow ≫ (ihom (Δ[1] : SSet.{u})).map NDelta.markedArrow
  /-- The edges that drop the marked last entry are coCartesian. -/
  paths_end : ∀ (k : K _⦋0⦌) (i : Fin 2),
    IsCoCartesianEdge qE (ihomEdge ((M ≫ arrowEnd _ i).app _ k))
  /-- The edge between the sources, which drops the marked first entry, is coCartesian. -/
  paths_source : ∀ k : K _⦋0⦌,
    IsCoCartesianEdge qE (ihomEdge ((M ≫ (ihom (Δ[1] : SSet.{u})).map (arrowEnd E 0)).app _ k))
  /-- The edges to the values start at the corners of the squares. -/
  arrow_start : l ≫ arrowEnd E 0 = M ≫ arrowEnd _ 0 ≫ arrowEnd E 0
  /-- The edges to the values lie over the outer arrows. -/
  arrow_map : l ≫ (ihom (Δ[1] : SSet.{u})).map qE = b ≫ NDelta.outerArrow
  /-- The edges to the values are coCartesian. -/
  arrow : ∀ k : K _⦋0⦌, IsCoCartesianEdge qE (ihomEdge (l.app _ k))

variable {b M l} (h : IsSquareData b M l qE)

include h in
/-- The edges of the squares take values in the families with a marked last entry. -/
theorem range_uncurry_paths_le :
    Subcomplex.range (MonoidalClosed.uncurry M) ≤ selfTensored qE := by
  have hb : MonoidalClosed.uncurry M ≫ (ihom (Δ[1] : SSet.{u})).map qE =
      MonoidalClosed.uncurry (b ≫ NDelta.markedFirstArrow) ≫ NDelta.markedArrow := by
    rw [← MonoidalClosed.uncurry_natural_right, h.paths_map, ← Category.assoc,
      MonoidalClosed.uncurry_natural_right]
  refine selfTensored.range_le _ ?_ fun y => ?_
  · rw [hb]
    refine congrArg (· ≫ NDelta.markedArrow) ?_
    rw [← map_arrowEnd, reassoc_of% hb, NDelta.markedArrow_arrowEnd_one, Category.comp_id]
  · obtain ⟨t, k⟩ := y
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have hy := h.paths_end k i
    rw [← lift_const_uncurry] at hy
    have e : (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) : K ⟶ Δ[1] ⊗ K).app _ k =
        (stdSimplex.obj₀Equiv.symm i, k) :=
      Prod.ext (const_app_zero (X := K) (stdSimplex.obj₀Equiv.symm i) k) rfl
    exact e ▸ hy

/-- The edges between the families with a marked last entry. -/
def pathsEdge : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfTensored qE : SSet.{u}) :=
  MonoidalClosed.curry (Subcomplex.lift _ (range_uncurry_paths_le h))

theorem pathsEdge_map_ι : pathsEdge h ≫ (ihom (Δ[1] : SSet.{u})).map (selfTensored qE).ι = M := by
  rw [pathsEdge, ← MonoidalClosed.curry_natural_right, Subcomplex.lift_ι,
    MonoidalClosed.curry_uncurry]

theorem pathsEdge_map_toBase :
    pathsEdge h ≫ (ihom (Δ[1] : SSet.{u})).map (selfTensored.toBase qE) =
      b ≫ NDelta.markedFirstArrow := by
  have e : selfTensored.toBase qE =
      (selfTensored qE).ι ≫ (ihom (Δ[1] : SSet.{u})).map qE ≫ arrowEnd _ 1 := by
    rw [selfTensored.toBase, selfTensored.toOperad, Category.assoc, map_arrowEnd]
  rw [e, Functor.map_comp, Functor.map_comp, reassoc_of% pathsEdge_map_ι, reassoc_of% h.paths_map,
    ← Functor.map_comp, NDelta.markedArrow_arrowEnd_one, CategoryTheory.Functor.map_id,
    Category.comp_id]

theorem pathsEdge_end_toBase :
    pathsEdge h ≫ arrowEnd _ 1 ≫ selfTensored.toBase qE = b := by
  rw [← map_arrowEnd, reassoc_of% pathsEdge_map_toBase, NDelta.markedFirstArrow_arrowEnd_one,
    Category.comp_id]

theorem range_pathsEdge_le (hE : IsCoCartesianFibration qE) :
    Subcomplex.range (pathsEdge h) ≤ rightSelfTensored (selfTensored.toBase qE) := by
  refine rightSelfTensored.range_le _ ?_ fun k => ?_
  · rw [pathsEdge_map_toBase, pathsEdge_end_toBase]
  · refine selfTensored.isCoCartesianEdge_toBase hE ?_
    have e : M ≫ (ihom (Δ[1] : SSet.{u})).map (arrowEnd E 0) =
        pathsEdge h ≫ (ihom (Δ[1] : SSet.{u})).map (selfTensored.source qE) := by
      rw [selfTensored.source, Functor.map_comp, reassoc_of% pathsEdge_map_ι]
    have hk := h.paths_source k
    rw [e, NatTrans.comp_app_apply, ihomEdge_map_app] at hk
    exact hk

theorem range_arrow_le (h : IsSquareData b M l qE) :
    Subcomplex.range l ≤ coCartesianArrows qE :=
  range_le_fullSubcomplex _ h.arrow

/-- **The family of squares of exterior products of the data.** -/
def squareFamily (hE : IsCoCartesianFibration qE) : K ⟶ exteriorSquares qE :=
  pullback.lift (Subcomplex.lift l (range_arrow_le h))
    (Subcomplex.lift (pathsEdge h) (range_pathsEdge_le h hE)) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, Subcomplex.lift_ι_assoc, h.arrow_start,
          rightSelfTensored.source, selfTensored.source]
        rw [← reassoc_of% (map_arrowEnd (selfTensored qE).ι 0), reassoc_of% pathsEdge_map_ι]
      · simp only [Category.assoc, lift_snd, Subcomplex.lift_ι_assoc, h.arrow_map,
          rightSelfTensored.toBase, rightSelfTensored.toOperad]
        rw [reassoc_of% pathsEdge_end_toBase])

variable (hE : IsCoCartesianFibration qE)

theorem squareFamily_squaresToPaths : squareFamily h hE ≫ squaresToPaths qE = M := by
  rw [squareFamily, squaresToPaths, pullback.lift_snd_assoc, Subcomplex.lift_ι_assoc,
    pathsEdge_map_ι]

theorem squareFamily_squaresToArrows : squareFamily h hE ≫ squaresToArrows qE = l := by
  rw [squareFamily, squaresToArrows, pullback.lift_fst_assoc, Subcomplex.lift_ι]

/-- The values of the family. -/
theorem squareFamily_value : squareFamily h hE ≫ exteriorSquares.value qE = l ≫ arrowEnd E 1 := by
  rw [exteriorSquares.value, squareFamily, pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc]

/-- The sides of the family. -/
theorem squareFamily_sides : squareFamily h hE ≫ exteriorSquares.sides qE =
    CartesianMonoidalCategory.lift (M ≫ (ihom (Δ[1] : SSet.{u})).map (arrowEnd E 1))
      (M ≫ arrowEnd _ 1) := by
  rw [squareFamily, exteriorSquares.sides, pullback.lift_snd_assoc]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst, Subcomplex.lift_ι_assoc, selfTensored.toOperad,
      Functor.map_comp, reassoc_of% pathsEdge_map_ι]
  · simp only [Category.assoc, lift_snd, rightSelfTensored.toOperad, Subcomplex.lift_ι_assoc]
    rw [← map_arrowEnd, reassoc_of% pathsEdge_map_ι]

end FieldTheoryResults.SurfaceTFT

end
