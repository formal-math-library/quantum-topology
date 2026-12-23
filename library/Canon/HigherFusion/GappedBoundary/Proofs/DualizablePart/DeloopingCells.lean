import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Composites
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.UnderlyingSegalTwo
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClosedComponents

/-!
# Composites of cells of a bar construction with adjoints

In the bar construction of a symmetric monoidal complete threefold Segal space, cells of degree
one, two and three with adjoints up to paths are closed under composition along triangles in every
direction, the first being the tensor product.

## Main results

* `HigherFusion.DualizablePart.hasAdjointCells_triangle`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open Canon (MultiSimplex)
open Canon.MultiSimplicialSpace (directionFunctor ClosedComponents.triangleEdge)
open BraidedDualizability (levelOneIndexIso levelOneCellsMap)

namespace HigherFusion.DualizablePart

/-- Maps of simplices with the same values are equal. -/
theorem index_hom_ext {a b : SimplexCategory} {f g : a ⟶ b}
    (h : ∀ r, f.toOrderHom r = g.toOrderHom r) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))

/-- The entries of an edge of a triangle of indices. -/
theorem triangleEdge_apply {n : ℕ} {i : Fin n} {b : MultiSimplex n} (h : b i = ⦋1⦌) (e : Fin 3)
    (j : Fin n) : ClosedComponents.triangleEdge h e j =
      eqToHom (congrFun (Canon.MultiSimplicialSpace.ClosedComponents.eq_directionFunctor_obj h) j)
        ≫ (directionFunctor i b).map (SimplexCategory.δ e) j :=
  congrArg (· ≫ (directionFunctor i b).map (SimplexCategory.δ e) j) (Functor.eqToHom_proj _ j)

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)
include hD

/-- The bar construction is a fourfold Segal space. -/
theorem isNFoldSegal_bar : IsNFoldSegal (deloopingSpace D) :=
  hD.1.isNFoldSegal_deloopingSpace fun m K => (hD.2 m).2.1 K.unop

/-- Its levels in the first direction are complete. -/
theorem isCompleteNFoldSegal_bar_level (q : SimplexCategory) :
    IsCompleteNFoldSegal ((deloopingSpace D).curry.obj (op q)) :=
  (hD.2 _).of_iso (joinFirstCurryObjIso (V := SegalGamma.ofSimplex ⋙ D) q)

/-- The two halves of a pair of objects form a pair span. -/
theorem isPairSpan_bar :
    BraidedDualizability.Reading.IsPairSpan ((deloopingSpace D).curry.δ (2 : Fin 3))
      ((deloopingSpace D).curry.δ 0) := by
  refine ⟨(isCompleteNFoldSegal_bar_level hD _).1, isCompleteNFoldSegal_bar_level hD _,
    isCompleteNFoldSegal_bar_level hD _, fun K => ?_⟩
  let F : Bool → SSet.{0} := fun _ => (D.obj (1 : ℕ)).obj K
  let φ : ∀ b, (D.obj (2 : ℕ)).obj K ⟶ F b := fun b =>
    (D.map (SegalGamma.segalMorphism 2 (cond b 1 0))).app K
  let e : (∏ᶜ fun _ : Fin 2 => (D.obj (1 : ℕ)).obj K) ⟶ ∏ᶜ F :=
    Limits.Pi.lift fun b => Limits.Pi.π _ (cond b 1 0)
  have : IsIso e := ⟨Limits.Pi.lift fun i : Fin 2 => Limits.Pi.π F (i = 1),
    Limits.Pi.hom_ext _ _ fun i => by fin_cases i <;> simp [e],
    Limits.Pi.hom_ext _ _ fun b => by cases b <;> simp [e] <;> rfl⟩
  have h : IsWeakEquivalence (Limits.Pi.lift φ) := by
    have := (hD.1.2 2 K).comp (isWeakEquivalence_of_isIso e)
    refine (congrArg IsWeakEquivalence (Limits.Pi.hom_ext _ _ fun b => ?_)).mp this
    simp [φ, e]
  have face : ∀ (i : Fin 3) (b : Bool),
      SegalGamma.ofSimplex.map (SimplexCategory.δ i).op = SegalGamma.segalMorphism 2 (cond b 1 0) →
      ((deloopingSpace D).curry.δ i).app K = φ b := fun i b hi => by
    change (D.map (SegalGamma.ofSimplex.map (SimplexCategory.δ i).op)).app K ≫
      (D.obj (1 : ℕ)).map (𝟙 K) = _
    rw [hi, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have := isWeakEquivalence_lift_of_pi_lift_bool F φ h
  refine (congrArg IsWeakEquivalence ?_).mp this
  rw [← face 2 false (SegalGamma.hom_ext (by decide)),
    ← face 0 true (SegalGamma.hom_ext (by decide))]
  rfl

omit hD in
/-- A triangle edge of cells as a point of the cells of its degree. -/
theorem cellPoint_map {N k : ℕ} (X : NUpleSimplicialSpace.{0} N) {J : MultiSimplex N}
    (t : MultiSimplex.cell k N ⟶ J) (d : (X.obj (op J)) _⦋0⦌) :
    cellPoint ((X.map t.op).app (op ⦋0⦌) d) = (X.map (cellMor k N ≫ t).op).app (op ⦋0⦌) d :=
  map_map_app X t _ d

/-- Cells with adjoints up to paths compose along the direction of their degree. -/
theorem hasAdjointCells_vertical {k : ℕ} (hk : k + 1 ≤ 3) {J : MultiSimplex 4}
    (u : (cellIndexFunctor (k + 1) 4).obj (⦋2⦌, ⦋0⦌) ⟶ J)
    (d : ((deloopingSpace D).obj (op J)) _⦋0⦌)
    (f : Fin 3 → ((cellIndexFunctor (k + 1) 4).obj (⦋1⦌, ⦋0⦌) ⟶ J))
    (hf : ∀ e : Fin 3, (cellIndexFunctor (k + 1) 4).map
      ((SimplexCategory.δ e, 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌)) ≫ u = f e)
    (h₂ : HasAdjointCells ((deloopingSpace D).cells (k + 1))
      (((deloopingSpace D).map (f 2).op).app (op ⦋0⦌) d))
    (h₀ : HasAdjointCells ((deloopingSpace D).cells (k + 1))
      (((deloopingSpace D).map (f 0).op).app (op ⦋0⦌) d)) :
    HasAdjointCells ((deloopingSpace D).cells (k + 1))
      (((deloopingSpace D).map (f 1).op).app (op ⦋0⦌) d) := by
  let X := deloopingSpace D
  let s : levelPoint (X.cells (k + 1)) 2 := (X.map u.op).app (op ⦋0⦌) d
  have side : ∀ (a b : Fin 3) (e : Fin 3),
      SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left = SimplexCategory.δ e →
      edgeOf (X.cells (k + 1)) s a b = (X.map (f e).op).app (op ⦋0⦌) d := fun a b e he => by
    rw [← hf e, ← he]
    exact map_map_app X u _ d
  have hc : ∀ a, IsCompleteSegalSpace ((X.cells (k + 1)).obj a) :=
    CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega : k + 1 < 4)
      (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ
        (i := (⟨k, by omega⟩ : Fin 3)) fun m => (hD.2 m).2.2 _)
  rw [← side 0 2 1 (by decide)]
  exact hasAdjointCells_composite
    ((isNFoldSegal_bar hD).1.isSegalSpace_cells_row (by omega))
    ((isNFoldSegal_bar hD).1.isSegalSpace_cells_column (by omega) (by omega)) (hc _) (hc _)
    (side 0 1 2 (by decide) ▸ h₂) (side 1 2 0 (by decide) ▸ h₀)

omit hD in
/-- A face of a level `2` of the first direction as a cell. -/
theorem map_levelOne {n j : ℕ} (hj : 0 < j) (X : NUpleSimplicialSpace.{0} (n + 1))
    {J : MultiSimplex (n + 1)} (d : (X.obj (op J)) _⦋0⦌)
    (u : (consFunctor n).obj (⦋2⦌, (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)) ⟶ J)
    (t : (cellIndexFunctor (j + 1) (n + 1)).obj (⦋1⦌, ⦋0⦌) ⟶ J) (e : Fin 3)
    (ht : (levelOneIndexIso j n hj).inv.app (⦋1⦌, ⦋0⦌) ≫
      (consFunctor n).map (Prod.mkHom (SimplexCategory.δ e) (𝟙 _)) ≫ u = t) :
    mapPoint (levelOneCellsMap hj X) (mapPoint (Bridge.cellsMap j (X.curry.δ e))
      ((X.map u.op).app (op ⦋0⦌) d)) = (X.map t.op).app (op ⦋0⦌) d := by
  rw [← ht]
  exact (congrArg _ (map_map_app X u _ d)).trans (map_map_app X _ _ d)

omit hD in
/-- A face of a level `2` of the second direction as a cell. -/
theorem map_levelOne_two (X : NUpleSimplicialSpace.{0} 4) {J : MultiSimplex 4}
    (d : (X.obj (op J)) _⦋0⦌)
    (u : (consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj
      (⦋2⦌, (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌))) ⟶ J)
    (t : (cellIndexFunctor 3 4).obj (⦋1⦌, ⦋0⦌) ⟶ J) (e : Fin 3)
    (ht : (levelOneIndexIso 2 3 two_pos).inv.app (⦋1⦌, ⦋0⦌) ≫
      (consFunctor 3).map (Prod.mkHom (𝟙 _) ((levelOneIndexIso 1 2 one_pos).inv.app (⦋1⦌, ⦋0⦌) ≫
        (consFunctor 2).map (Prod.mkHom (SimplexCategory.δ e) (𝟙 _)))) ≫ u = t) :
    mapPoint (levelOneCellsMap two_pos X) (mapPoint (levelOneCellsMap one_pos (X.curry _⦋1⦌))
        (mapPoint (Bridge.cellsMap 1 ((X.curry _⦋1⦌).curry.δ e))
          ((X.map u.op).app (op ⦋0⦌) d))) = (X.map t.op).app (op ⦋0⦌) d := by
  let Y := X.curry _⦋1⦌
  let c : levelPoint (Y.cells 2) 1 :=
    (X.map ((consFunctor 3).map (Prod.mkHom (𝟙 _)
      ((levelOneIndexIso 1 2 one_pos).inv.app (⦋1⦌, ⦋0⦌) ≫
        (consFunctor 2).map (Prod.mkHom (SimplexCategory.δ e) (𝟙 _)))) ≫ u).op).app (op ⦋0⦌) d
  have inner : mapPoint (levelOneCellsMap one_pos Y)
      (mapPoint (Bridge.cellsMap 1 (Y.curry.δ e)) ((X.map u.op).app (op ⦋0⦌) d)) = c := by
    refine (map_map_app Y _ _ _).trans ?_
    exact map_map_app X u _ d
  rw [← ht]
  exact (congrArg _ inner).trans (map_map_app X _ _ d)

/-- Cells of degree two with adjoints up to paths have tensor products with them. -/
theorem hasAdjointCells_tensor_one {J : MultiSimplex 4}
    (u : (consFunctor 3).obj (⦋2⦌, (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌)) ⟶ J)
    (d : ((deloopingSpace D).obj (op J)) _⦋0⦌)
    (f : Fin 3 → ((cellIndexFunctor 2 4).obj (⦋1⦌, ⦋0⦌) ⟶ J))
    (hf : ∀ e : Fin 3, (levelOneIndexIso 1 3 one_pos).inv.app (⦋1⦌, ⦋0⦌) ≫
      (consFunctor 3).map (Prod.mkHom (SimplexCategory.δ e) (𝟙 _)) ≫ u = f e)
    (h₂ : HasAdjointCells ((deloopingSpace D).cells 2)
      (((deloopingSpace D).map (f 2).op).app (op ⦋0⦌) d))
    (h₀ : HasAdjointCells ((deloopingSpace D).cells 2)
      (((deloopingSpace D).map (f 0).op).app (op ⦋0⦌) d)) :
    HasAdjointCells ((deloopingSpace D).cells 2)
      (((deloopingSpace D).map (f 1).op).app (op ⦋0⦌) d) := by
  have key := fun e => map_levelOne one_pos (deloopingSpace D) d u (f e) e (hf e)
  rw [← key] at h₂ h₀ ⊢
  exact ((isPairSpan_bar hD).hasAdjointCells_third _ _
    (hasAdjointCells_levelOne one_pos h₂) (hasAdjointCells_levelOne one_pos h₀)).map _

/-- Cells of degree three with adjoints up to paths have tensor products with them. -/
theorem hasAdjointCells_tensor_two {J : MultiSimplex 4}
    (u : (consFunctor 3).obj (⦋2⦌, (cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌)) ⟶ J)
    (d : ((deloopingSpace D).obj (op J)) _⦋0⦌)
    (f : Fin 3 → ((cellIndexFunctor 3 4).obj (⦋1⦌, ⦋0⦌) ⟶ J))
    (hf : ∀ e : Fin 3, (levelOneIndexIso 2 3 two_pos).inv.app (⦋1⦌, ⦋0⦌) ≫
      (consFunctor 3).map (Prod.mkHom (SimplexCategory.δ e) (𝟙 _)) ≫ u = f e)
    (h₂ : HasAdjointCells ((deloopingSpace D).cells 3)
      (((deloopingSpace D).map (f 2).op).app (op ⦋0⦌) d))
    (h₀ : HasAdjointCells ((deloopingSpace D).cells 3)
      (((deloopingSpace D).map (f 0).op).app (op ⦋0⦌) d)) :
    HasAdjointCells ((deloopingSpace D).cells 3)
      (((deloopingSpace D).map (f 1).op).app (op ⦋0⦌) d) := by
  have key := fun e => map_levelOne two_pos (deloopingSpace D) d u (f e) e (hf e)
  rw [← key] at h₂ h₀ ⊢
  exact (hasAdjointCells_pairSpan_two (isPairSpan_bar hD)
    (isCompleteNFoldSegal_bar_level hD _) _ _
    (hasAdjointCells_levelOne two_pos h₂) (hasAdjointCells_levelOne two_pos h₀)).map _

/-- Cells of degree three with adjoints up to paths compose horizontally. -/
theorem hasAdjointCells_horizontal_bar {J : MultiSimplex 4}
    (u : (consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj
      (⦋2⦌, (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌))) ⟶ J)
    (d : ((deloopingSpace D).obj (op J)) _⦋0⦌)
    (f : Fin 3 → ((cellIndexFunctor 3 4).obj (⦋1⦌, ⦋0⦌) ⟶ J))
    (hf : ∀ e : Fin 3, (levelOneIndexIso 2 3 two_pos).inv.app (⦋1⦌, ⦋0⦌) ≫
      (consFunctor 3).map (Prod.mkHom (𝟙 _) ((levelOneIndexIso 1 2 one_pos).inv.app (⦋1⦌, ⦋0⦌) ≫
        (consFunctor 2).map (Prod.mkHom (SimplexCategory.δ e) (𝟙 _)))) ≫ u = f e)
    (h₂ : HasAdjointCells ((deloopingSpace D).cells 3)
      (((deloopingSpace D).map (f 2).op).app (op ⦋0⦌) d))
    (h₀ : HasAdjointCells ((deloopingSpace D).cells 3)
      (((deloopingSpace D).map (f 0).op).app (op ⦋0⦌) d)) :
    HasAdjointCells ((deloopingSpace D).cells 3)
      (((deloopingSpace D).map (f 1).op).app (op ⦋0⦌) d) := by
  have key := fun e => map_levelOne_two (deloopingSpace D) d u (f e) e (hf e)
  rw [← key] at h₂ h₀ ⊢
  exact ((hasAdjointCells_horizontal (isCompleteNFoldSegal_bar_level hD _) _
    (hasAdjointCells_levelOne one_pos (hasAdjointCells_levelOne two_pos h₂))
    (hasAdjointCells_levelOne one_pos (hasAdjointCells_levelOne two_pos h₀))).map _).map _

/-- The long side of a triangle of cells has adjoints up to paths when its short sides have. -/
theorem hasAdjointCells_triangle {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3) (i : Fin 4)
    (h : MultiSimplex.cell k 4 i = ⦋1⦌)
    (d : ((deloopingSpace D).obj
      (op ((directionFunctor i (MultiSimplex.cell k 4)).obj ⦋2⦌))) _⦋0⦌)
    (h₂ : HasAdjointCells ((deloopingSpace D).cells k) (cellPoint
      (((deloopingSpace D).map (ClosedComponents.triangleEdge h 2).op).app (op ⦋0⦌) d)))
    (h₀ : HasAdjointCells ((deloopingSpace D).cells k) (cellPoint
      (((deloopingSpace D).map (ClosedComponents.triangleEdge h 0).op).app (op ⦋0⦌) d))) :
    HasAdjointCells ((deloopingSpace D).cells k) (cellPoint
      (((deloopingSpace D).map (ClosedComponents.triangleEdge h 1).op).app (op ⦋0⦌) d)) := by
  have hi : i.val < k := by
    have e := congrArg SimplexCategory.len h
    rw [MultiSimplex.cell_len] at e
    by_contra hn
    simp [hn] at e
  rw [cellPoint_map] at h₂ h₀ ⊢
  interval_cases k <;> fin_cases i <;> (try (simp at hi; done))
  · exact hasAdjointCells_vertical hD (k := 0) (by norm_num)
      (fun j => eqToHom (by fin_cases j <;> rfl)) d
      (fun e => cellMor 1 4 ≫ ClosedComponents.triangleEdge h e)
      (fun e => funext fun j => by
        simp only [Pi.comp_apply, triangleEdge_apply]
        fin_cases j <;> fin_cases e <;> exact index_hom_ext fun r => by fin_cases r <;> rfl) h₂ h₀
  · exact hasAdjointCells_tensor_one hD
      (fun j => eqToHom (by fin_cases j <;> rfl)) d
      (fun e => cellMor 2 4 ≫ ClosedComponents.triangleEdge h e)
      (fun e => funext fun j => by
        simp only [Pi.comp_apply, triangleEdge_apply]
        fin_cases j <;> fin_cases e <;> exact index_hom_ext fun r => by fin_cases r <;> rfl) h₂ h₀
  · exact hasAdjointCells_vertical hD (k := 1) (by norm_num)
      (fun j => eqToHom (by fin_cases j <;> rfl)) d
      (fun e => cellMor 2 4 ≫ ClosedComponents.triangleEdge h e)
      (fun e => funext fun j => by
        simp only [Pi.comp_apply, triangleEdge_apply]
        fin_cases j <;> fin_cases e <;> exact index_hom_ext fun r => by fin_cases r <;> rfl) h₂ h₀
  · exact hasAdjointCells_tensor_two hD
      (fun j => eqToHom (by fin_cases j <;> rfl)) d
      (fun e => cellMor 3 4 ≫ ClosedComponents.triangleEdge h e)
      (fun e => funext fun j => by
        simp only [Pi.comp_apply, triangleEdge_apply]
        fin_cases j <;> fin_cases e <;> exact index_hom_ext fun r => by fin_cases r <;> rfl) h₂ h₀
  · exact hasAdjointCells_horizontal_bar hD
      (fun j => eqToHom (by fin_cases j <;> rfl)) d
      (fun e => cellMor 3 4 ≫ ClosedComponents.triangleEdge h e)
      (fun e => funext fun j => by
        simp only [Pi.comp_apply, triangleEdge_apply]
        fin_cases j <;> fin_cases e <;> exact index_hom_ext fun r => by fin_cases r <;> rfl) h₂ h₀
  · exact hasAdjointCells_vertical hD (k := 2) (by norm_num)
      (fun j => eqToHom (by fin_cases j <;> rfl)) d
      (fun e => cellMor 3 4 ≫ ClosedComponents.triangleEdge h e)
      (fun e => funext fun j => by
        simp only [Pi.comp_apply, triangleEdge_apply]
        fin_cases j <;> fin_cases e <;> exact index_hom_ext fun r => by fin_cases r <;> rfl) h₂ h₀

end HigherFusion.DualizablePart
