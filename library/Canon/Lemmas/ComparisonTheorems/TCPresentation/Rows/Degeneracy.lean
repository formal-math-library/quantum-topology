/-
Maps between the rows of a bicategory keep coCartesian edges.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Rows.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianSameSource

/-!
# Maps between the rows of a bicategory keep coCartesian edges

If a bicategory over a category has enough universal 1-cells, then every coCartesian edge of a row
is the edge of a constant chain on a universal 1-cell, up to equivalence, and so its image in every
other row is coCartesian.

* `ComparisonTheorems.TCPresentation.isCoCartesianEdge_rows_map`.
-/

open CategoryTheory Bicategory Simplicial SSet InfinityCat Published2.DuskinNerve

universe u v w w'

namespace ComparisonTheorems.TCPresentation

/-- Maps between the rows of a bicategory with enough universal 1-cells keep coCartesian edges. -/
theorem isCoCartesianEdge_rows_map {B : Type v} [Bicategory.{w, w'} B]
    {D : Type (max v w w')} [Category.{0} D] (P : Pseudofunctor B (LocallyDiscrete D))
    (h : ∀ (x : B) {m : D} (φ : (P.obj x).as ⟶ m), ∃ (y : B) (e : x ⟶ y),
      ComposableArrows.mk₁ (baseMap P e) = ComposableArrows.mk₁ φ ∧ IsUniversalCell (baseMap P) e)
    {l l' : (Fin 1 → SimplexCategory)ᵒᵖ} (f : l ⟶ l') (e : ((rows B).obj l) _⦋1⦌)
    (he : IsCoCartesianEdge ((rowsProj P).app l : (rows B).obj l ⟶ nerve D) e) :
    IsCoCartesianEdge ((rowsProj P).app l' : (rows B).obj l' ⟶ nerve D)
      (((rows B).map f).app _ e) := by
  obtain ⟨x, y, F, rfl⟩ : ∃ (x y : B) (F : Fin ((l.unop 0).len + 1) ⥤ (x ⟶ y)),
      cellEdge (B := Chains B (l.unop 0)) (x := x) (y := y) F = e :=
    ⟨_, _, _, cellEdge_map (B := Chains B (l.unop 0)) e⟩
  obtain ⟨z, u, hu, hu'⟩ := h x (baseMap P (F.obj 0))
  have hc (l : (Fin 1 → SimplexCategory)ᵒᵖ) :
      IsCoCartesianEdge ((rowsProj P).app l : duskinNerve (Chains B (l.unop 0)) ⟶ nerve D)
        (cellEdge (Chains.const (l.unop 0) u)) :=
    (Chains.isUniversalCell_const (D := D) (π := fun {x y : B} (f : x ⟶ y) => baseMap P f)
      (fun θ => baseMap_eq P θ) hu' (l.unop 0)).isCoCartesianCell.isCoCartesianEdge
        (rowsProj_app_cellEdge P l)
  have (l : (Fin 1 → SimplexCategory)ᵒᵖ) : Quasicategory ((rows B).obj l) :=
    inferInstanceAs (Quasicategory (duskinNerve (Chains B (l.unop 0))))
  refine IsCoCartesianEdge.app_of_same_source (innerFibration_of_quasicategory_nerve _)
    (innerFibration_of_quasicategory_nerve _) ((rows B).map f) he (hc l)
    ((δ_one_cellEdge _).trans (δ_one_cellEdge _).symm)
    ((rowsProj_app_cellEdge P l _).trans (hu.trans (rowsProj_app_cellEdge P l F).symm)) ?_
  have : ((rows B).map f).app _ (cellEdge (Chains.const (l.unop 0) u)) =
      cellEdge (Chains.const (l'.unop 0) u) := by
    refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} _ _ h h' => by omega
    · fin_cases i <;> rfl
    · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
      rfl
  exact this ▸ hc l'

end ComparisonTheorems.TCPresentation
