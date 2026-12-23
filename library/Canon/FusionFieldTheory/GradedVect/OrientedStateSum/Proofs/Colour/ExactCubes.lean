/-
Exact cubes of boxes from the equality of their values.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.BoxPaths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactColumns
import Canon.FusionFieldTheory.Proofs.Extension.RowHead

/-!
# Exact cubes of boxes

In the pinned space of an injectively fibrant diagram two boxes over one first side, with a square
between their second sides, are the ends of one slab over that square. When the value of the first
box is the square beside the first side followed by the value of the second, the long face of the
slab followed by the square of the second box composes, exactly, to the square of the first: a
triangle of squares closes the cube. When the columns of the two boxes' squares and the far column
of the square stand still at pins, so do the columns of the triangle.

## Main results

* `FusionFieldTheory.BicatCoslice.exists_pinned_slab_of_ends`: the slab with given sides and ends.
* `FusionFieldTheory.BicatCoslice.exists_exactCube`: **exact cubes**, with exact columns.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat.Bridge HomotopicalAlgebra
open HigherCat hiding cellIndex
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Extension
open CobordismGeneral.Algebras
open MonoidalCategory CartesianMonoidalCategory SSet.modelCategoryQuillen
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.BicatCoslice

section Columns

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {a : ℕ}

/-- The ends of a degenerate square are its row. -/
theorem rowAt_const_rowAt_σ (l : Fin 2) (x : levelPoint W a) :
    rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) (rowAt (SimplexCategory.σ (0 : Fin 1)) x) = x := by
  refine (congrArg (fun t => t.app (op ⦋0⦌) x) ((W _⦋a⦌).map_comp
    (SimplexCategory.σ (0 : Fin 1)).op (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op)).symm.trans ?_
  rw [← op_comp, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ l ≫
    SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌), op_id, CategoryTheory.Functor.map_id]
  rfl

end Columns

variable {Z : Local.Diagram 2} (hF : Canon.IsInjectivelyFibrant Z)
  (hrows : ∀ a, IsSegalSpace ((diagramCells Z).obj a))
  (hcols : ∀ b, IsSegalSpace (diagramCells Z ⋙ (evaluation _ _).obj b))

include hF in
/-- The vertices of the triangles of the rows at a fixed first index form a fibration. -/
theorem fibration_triangleVerticesMap_cells (a : ℕ) :
    Fibration (triangleVerticesMap (diagramCells Z _⦋a⦌)) := by
  have h := Boundary.fibration_vertexLeg_rows hF 1 a 2
  let A := (diagramCells Z _⦋a⦌) _⦋0⦌
  let φ : Fin 3 → ((diagramCells Z _⦋a⦌) _⦋2⦌ ⟶ A) := fun v =>
    (diagramCells Z _⦋a⦌).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op
  let π : Fin 3 → ((vertexPower.obj (op ⦋2⦌)).obj A ⟶ A) := fun v =>
    vertexPower.π (op ⦋2⦌) A v
  have : IsIso (lift (π 0) (lift (π 1) (π 2))) := by
    refine ⟨vertexPower.lift (op ⦋2⦌) (![fst _ _, snd _ _ ≫ fst _ _, snd _ _ ≫ snd _ _] :
      Fin 3 → (A ⊗ (A ⊗ A) ⟶ A)), vertexPower.hom_ext fun v => ?_, ?_⟩
    · rw [Category.assoc, Category.id_comp, vertexPower.lift_π]
      change Fin 3 at v
      fin_cases v <;> simp [π]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        <;> simp [π, vertexPower.lift_π]
  have : Fibration (vertexPower.lift (op ⦋2⦌) φ) := h
  have e : triangleVerticesMap (diagramCells Z _⦋a⦌) =
      vertexPower.lift (op ⦋2⦌) φ ≫ lift (π 0) (lift (π 1) (π 2)) := by
    rw [comp_lift, comp_lift, vertexPower.lift_π, vertexPower.lift_π, vertexPower.lift_π]
  rw [e]
  infer_instance

/-- A pinned triangle is determined by its image and its short sides. -/
theorem pinned_triangle_ext {Y : SimplicialObject (SimplicialObject SSet.{0})}
    {s t : levelPoint (pinned Y) 2} (h : mapPoint (pinnedι Y) s = mapPoint (pinnedι Y) t)
    (h₂ : levelMap (SimplexCategory.δ (2 : Fin 3)) s = levelMap (SimplexCategory.δ (2 : Fin 3)) t)
    (h₀ : levelMap (SimplexCategory.δ (0 : Fin 3)) s =
      levelMap (SimplexCategory.δ (0 : Fin 3)) t) : s = t := by
  have key : ∀ (j : Fin 3) (u : Fin 2) (w : Fin 3),
      SimplexCategory.const ⦋0⦌ ⦋1⦌ u ≫ SimplexCategory.δ j = SimplexCategory.const ⦋0⦌ ⦋2⦌ w →
        levelMap (SimplexCategory.δ j) s = levelMap (SimplexCategory.δ j) t →
        levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ w) s =
          levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ w) t := fun j u w e hj =>
    (IsPinned.levelMap_levelMap e s).symm.trans
      ((congrArg (levelMap _) hj).trans (IsPinned.levelMap_levelMap e t))
  refine pinned_point_ext h fun w => ?_
  fin_cases w
  · exact key 2 0 0 (by decide) h₂
  · exact key 2 1 1 (by decide) h₂
  · exact key 0 1 2 (by decide) h₀

/-- A slab over the images of two pinned squares with a common column is the image of a pinned
slab over them. -/
theorem exists_pinned_slab {Y : SimplicialObject (SimplicialObject SSet.{0})}
    (t : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌) {D θ : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (h₂ : faceAt (SimplexCategory.δ (2 : Fin 3)) t = imageAt (pinnedι Y) D)
    (h₀ : faceAt (SimplexCategory.δ (0 : Fin 3)) t = imageAt (pinnedι Y) θ)
    (h : columnAt (0 : Fin 2) θ = columnAt (1 : Fin 2) D) :
    ∃ T : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌, imageAt (pinnedι Y) T = t ∧
      faceAt (SimplexCategory.δ (2 : Fin 3)) T = D ∧
      faceAt (SimplexCategory.δ (0 : Fin 3)) T = θ := by
  let x : Fin 3 → ((pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌ :=
    ![columnAt (0 : Fin 2) D, columnAt (1 : Fin 2) D, columnAt (1 : Fin 2) θ]
  obtain ⟨T, hT, hTv⟩ := exists_pinned_columns (a := op ⦋2⦌) (b := op ⦋1⦌) t x fun v => by
    change Fin 3 at v
    have key : ∀ (j : Fin 3) (u : Fin 2) (w : Fin 3) (K : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌),
        (SimplexCategory.δ j).toOrderHom u = w →
        faceAt (SimplexCategory.δ j) t = imageAt (pinnedι Y) K →
        imageAt (pinnedι Y) (columnAt u K) = columnAt w t := fun j u w K e hK =>
      (columnAt_imageAt _ _ _).symm.trans
        ((congrArg (columnAt u) hK.symm).trans
          ((columnAt_faceAt _ u t).trans (congrArg (columnAt · t) e)))
    fin_cases v
    · exact key 2 0 0 D (by decide) h₂
    · exact key 2 1 1 D (by decide) h₂
    · exact key 0 1 2 θ (by decide) h₀
  have hTf : ∀ (j : Fin 3) (u : Fin 2) (w : Fin 3), (SimplexCategory.δ j).toOrderHom u = w →
      columnAt u (faceAt (SimplexCategory.δ j) T) = x w := fun j u w e =>
    (columnAt_faceAt _ u T).trans ((congrArg (columnAt · T) e).trans (hTv w))
  refine ⟨T, hT, ?_, ?_⟩
  · refine pinned_columns_ext (((faceAt_imageAt _ _ T).symm.trans
      (congrArg (faceAt _) hT)).trans h₂) fun u => ?_
    change Fin 2 at u
    fin_cases u
    · exact hTf 2 0 0 (by decide)
    · exact hTf 2 1 1 (by decide)
  · refine pinned_columns_ext (((faceAt_imageAt _ _ T).symm.trans
      (congrArg (faceAt _) hT)).trans h₀) fun u => ?_
    change Fin 2 at u
    fin_cases u
    · exact (hTf 0 0 1 (by decide)).trans h.symm
    · exact hTf 0 1 2 (by decide)

include hF hcols in
/-- **Slabs between two triangles.** Two pinned triangles with the same first side and a square
between their second sides are exactly the ends of a slab over the square and the degenerate
square of that side. -/
theorem exists_pinned_slab_of_ends (F : levelPoint (pinned (diagramCells Z)) 1)
    (θ : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hθ : columnAt (0 : Fin 2) θ =
      columnAt (1 : Fin 2) (rowAt (SimplexCategory.σ (0 : Fin 1)) F))
    (ω : Fin 2 → levelPoint (pinned (diagramCells Z)) 2)
    (h₂ : ∀ l, levelMap (SimplexCategory.δ (2 : Fin 3)) (ω l) = F)
    (h₀ : ∀ l, levelMap (SimplexCategory.δ (0 : Fin 3)) (ω l) =
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) θ) :
    ∃ T : ((pinned (diagramCells Z) _⦋2⦌) _⦋1⦌) _⦋0⦌,
      faceAt (SimplexCategory.δ (2 : Fin 3)) T = rowAt (SimplexCategory.σ (0 : Fin 1)) F ∧
      faceAt (SimplexCategory.δ (0 : Fin 3)) T = θ ∧
      ∀ l : Fin 2, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) T = ω l := by
  let ι := pinnedι (diagramCells Z)
  let D := rowAt (SimplexCategory.σ (0 : Fin 1)) F
  -- a slab over the two squares, with some ends
  obtain ⟨t, ht⟩ := exists_slab hF (hcols (op ⦋1⦌)) ![imageAt ι D, imageAt ι θ]
    ((columnAt_imageAt ι (1 : Fin 2) D).trans
      ((congrArg (imageAt ι) hθ.symm).trans (columnAt_imageAt ι (0 : Fin 2) θ).symm))
  obtain ⟨T, hT, hT₂, hT₀⟩ := exists_pinned_slab t (ht 0) (ht 1) hθ
  let e : Fin 2 → levelPoint (pinned (diagramCells Z)) 2 := fun l =>
    rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) T
  have he₂ : ∀ l, levelMap (SimplexCategory.δ (2 : Fin 3)) (e l) = F := fun l =>
    (rowAt_faceAt _ _ T).symm.trans ((congrArg (rowAt _) hT₂).trans (rowAt_const_rowAt_σ l F))
  have he₀ : ∀ l, levelMap (SimplexCategory.δ (0 : Fin 3)) (e l) =
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) θ := fun l =>
    (rowAt_faceAt _ _ T).symm.trans (congrArg (rowAt _) hT₀)
  -- its ends are moved to the given triangles
  have hpath := fun l => exists_trianglePath hF hcols (e l) (ω l)
    ((h₂ l).trans (he₂ l).symm) ((h₀ l).trans (he₀ l).symm)
  choose Θ hΘ₀ hΘ₁ hΘ₂ hΘθ using hpath
  let γ : Fin 2 → (Δ[1] ⟶ Z.obj (Local.Index.mk 1 (DualPart.cellIndex 2 0))) := fun l =>
    Θ l ≫ ((pinnedι (diagramCells Z)).app (op ⦋2⦌)).app (op ⦋0⦌)
  have hside : ∀ l (i : Fin 2), ∃ x, γ l ≫
      Z.map (cellHom (SimplexCategory.δ (![2, 0] i : Fin 3)) (𝟙 ⦋0⦌)) = SSet.const x := by
    intro l i
    have h : ∀ j : Fin 3, j = 2 ∨ j = 0 → ∃ x, γ l ≫
        ((diagramCells Z).map (SimplexCategory.δ j).op).app (op ⦋0⦌) = SSet.const x := by
      intro j hj
      have hΘj : Θ l ≫ ((pinned (diagramCells Z)).map (SimplexCategory.δ j).op).app (op ⦋0⦌) =
          SSet.const (levelMap (SimplexCategory.δ j) (e l)) := by
        rcases hj with rfl | rfl
        exacts [hΘ₂ l, hΘθ l]
      exact ⟨_, (Category.assoc _ _ _).trans ((congrArg (Θ l ≫ ·) (congrArg
        (fun q => q.app (op ⦋0⦌)) (ι.naturality (SimplexCategory.δ j).op)).symm).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hΘj).trans (SSet.const_comp _ _))))⟩
    fin_cases i
    · exact h 2 (.inl rfl)
    · exact h 0 (.inr rfl)
  obtain ⟨t', hs, hends⟩ := exists_slab_of_paths hF t γ (fun l => by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hΘ₀ l)).trans
      ((SSet.const_comp _ _).trans ((congrArg SSet.const ((rowAt_imageAt ι _ T).symm.trans
        (congrArg (rowAt _) hT))).trans (SSet.const_comp _ _).symm)))) hside
  obtain ⟨T', hT', hT'₂, hT'₀⟩ := exists_pinned_slab t' ((hs 0).trans (ht 0))
    ((hs 1).trans (ht 1)) hθ
  refine ⟨T', hT'₂, hT'₀, fun l => pinned_triangle_ext ?_ ?_ ?_⟩
  · refine ((rowAt_imageAt ι _ T').symm.trans (congrArg (rowAt _) hT')).trans ?_
    refine eq_of_const_eq ((hends l).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hΘ₁ l)).trans (SSet.const_comp _ _))
  · exact (rowAt_faceAt _ _ T').symm.trans ((congrArg (rowAt _) hT'₂).trans
      ((rowAt_const_rowAt_σ l F).trans (h₂ l).symm))
  · exact (rowAt_faceAt _ _ T').symm.trans ((congrArg (rowAt _) hT'₀).trans (h₀ l).symm)

include hF hrows hcols in
/-- **Exact cubes.** When the value of a first box is a square beside the common first side
followed by the value of a second box, a slab over the square has exactly the two boxes' triangles
as ends, and its long face with the squares of the boxes is the boundary of a triangle of squares
in the diagram, whose columns stand still where those of the squares do. -/
theorem exists_exactCube (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {o b p : MarkedBicat (isMarked_pinned hrows hcols)} {Fa : o ⟶ b}
    {f₀ g₀ : b ⟶ p} {Fb : o ⟶ p} (θ : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hθs : edgeSource (pinned (diagramCells Z) _⦋1⦌) θ = f₀.edge)
    (hθt : edgeTarget (pinned (diagramCells Z) _⦋1⦌) θ = g₀.edge)
    (hθ : columnAt (0 : Fin 2) θ =
      columnAt (1 : Fin 2) (rowAt (SimplexCategory.σ (0 : Fin 1)) Fa.edge))
    (ω₀ ω₁ : levelPoint (pinned (diagramCells Z)) 2)
    (k₀ k₁ : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (a₀ : edgeOf _ ω₀ 0 1 = Fa.edge) (b₀ : edgeOf _ ω₀ 1 2 = f₀.edge)
    (hs₀ : edgeSource (pinned (diagramCells Z) _⦋1⦌) k₀ = edgeOf _ ω₀ 0 2)
    (ht₀ : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k₀ = Fb.edge)
    (a₁ : edgeOf _ ω₁ 0 1 = Fa.edge) (b₁ : edgeOf _ ω₁ 1 2 = g₀.edge)
    (hs₁ : edgeSource (pinned (diagramCells Z) _⦋1⦌) k₁ = edgeOf _ ω₁ 0 2)
    (ht₁ : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k₁ = Fb.edge)
    (x : Fin 2 → levelPoint (pinned (diagramCells Z)) 0)
    (hFa : columnAt (0 : Fin 2) (rowAt (SimplexCategory.σ (0 : Fin 1)) Fa.edge) =
      degenerateColumn 1 (x 0))
    (hθ₁ : columnAt (1 : Fin 2) θ = degenerateColumn 1 (x 1))
    (hk₀ : ∀ i, columnAt i k₀ = degenerateColumn 1 (x i))
    (hk₁ : ∀ i, columnAt i k₁ = degenerateColumn 1 (x i))
    (h : triangleValue (F := Fa) (g := f₀) (F' := Fb) (ω := ω₀) (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (eqToHom (congrArg HoPoint.mk a₀))
        (eqToHom (congrArg HoPoint.mk b₀))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k₀ hs₀ ht₀) =
      Bicategory.whiskerLeft Fa
          (HoPoint.edgeHom (p := f₀.point) (q := g₀.point) θ hθs hθt : f₀ ⟶ g₀) ≫
        triangleValue (F := Fa) (g := g₀) (F' := Fb) (ω := ω₁) (i := 0) (j := 1) (k := 2)
          (by decide) (by decide) (eqToHom (congrArg HoPoint.mk a₁))
          (eqToHom (congrArg HoPoint.mk b₁))
          (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k₁ hs₁ ht₁)) :
    ∃ (Θ : ((diagramCells Z _⦋2⦌) _⦋1⦌) _⦋0⦌) (τ : ((diagramCells Z _⦋1⦌) _⦋2⦌) _⦋0⦌),
      faceAt (SimplexCategory.δ (2 : Fin 3)) Θ =
        rowAt (SimplexCategory.σ (0 : Fin 1)) (mapPoint (pinnedι (diagramCells Z)) Fa.edge) ∧
      faceAt (SimplexCategory.δ (0 : Fin 3)) Θ = imageAt (pinnedι (diagramCells Z)) θ ∧
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) Θ = mapPoint (pinnedι (diagramCells Z)) ω₀ ∧
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) Θ = mapPoint (pinnedι (diagramCells Z)) ω₁ ∧
      rowAt (SimplexCategory.δ (2 : Fin 3)) τ = faceAt (SimplexCategory.δ (1 : Fin 3)) Θ ∧
      rowAt (SimplexCategory.δ (0 : Fin 3)) τ = imageAt (pinnedι (diagramCells Z)) k₁ ∧
      rowAt (SimplexCategory.δ (1 : Fin 3)) τ = imageAt (pinnedι (diagramCells Z)) k₀ ∧
      ∀ i, columnAt i τ = degenerateColumn 2 (imageAt (pinnedι (diagramCells Z)) (x i)) := by
  let P := pinned (diagramCells Z)
  let ι := pinnedι (diagramCells Z)
  let hM := isMarked_pinned hrows hcols
  have hd₂ : ∀ t : levelPoint P 2, edgeOf P t 0 1 = levelMap (SimplexCategory.δ (2 : Fin 3)) t :=
    fun t => congrArg (levelMap · t) (by decide)
  have hd₀ : ∀ t : levelPoint P 2, edgeOf P t 1 2 = levelMap (SimplexCategory.δ (0 : Fin 3)) t :=
    fun t => congrArg (levelMap · t) (by decide)
  obtain ⟨T, hT₂, hT₀, hTl⟩ := exists_pinned_slab_of_ends hF hcols Fa.edge θ hθ ![ω₀, ω₁]
    (Fin.forall_fin_two.2 ⟨(hd₂ ω₀).symm.trans a₀, (hd₂ ω₁).symm.trans a₁⟩)
    (Fin.forall_fin_two.2 ⟨((hd₀ ω₀).symm.trans b₀).trans hθs.symm,
      ((hd₀ ω₁).symm.trans b₁).trans hθt.symm⟩)
  -- the long face composes with the second square to the first
  let w : hM.isPinned.Cell (triangleOf P ω₀ 0 1 2) (triangleOf P ω₁ 0 1 2) :=
    HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) T ((hTl 0).trans (triangleOf_self ω₀).symm)
      ((hTl 1).trans (triangleOf_self ω₁).symm)
  let w₀ := hM.isPinned.face _ (IsPinned.levelMap_δ_two ω₀ 0 1 2)
    (IsPinned.levelMap_δ_two ω₁ 0 1 2) w
  let w₁ := hM.isPinned.face _
    (IsPinned.levelMap_δ_zero ω₀ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2))
    (IsPinned.levelMap_δ_zero ω₁ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)) w
  let wl := hM.isPinned.face _
    (IsPinned.levelMap_δ_one ω₀ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2))
    (IsPinned.levelMap_δ_one ω₁ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)) w
  have hw₀ : w₀ ≫ eqToHom (congrArg HoPoint.mk a₁) = eqToHom (congrArg HoPoint.mk a₀) := by
    simp only [w₀, w]
    rw [face_edgeHom (h := hM)]
    obtain ⟨hpq, hid⟩ := edgeHom_idle (hZ := hM.isPinned.segal 1) (x := Fa.edge) hT₂
      (p := ⟨edgeOf P ω₀ 0 1⟩) (q := ⟨edgeOf P ω₁ 0 1⟩) _ _
    rw [hid]
    exact eqToHom_trans _ _
  have hw₁ : w₁ ≫ eqToHom (congrArg HoPoint.mk b₁) = eqToHom (congrArg HoPoint.mk b₀) ≫
      (HoPoint.edgeHom (p := f₀.point) (q := g₀.point) θ hθs hθt : f₀ ⟶ g₀) := by
    simp only [w₁, w]
    rw [face_edgeHom (h := hM)]
    have key : ∀ (K : ((P _⦋1⦌) _⦋1⦌) _⦋0⦌) (hs : edgeSource (P _⦋1⦌) K = edgeOf P ω₀ 1 2)
        (ht : edgeTarget (P _⦋1⦌) K = edgeOf P ω₁ 1 2), K = θ →
        CategoryStruct.comp (obj := HoPoint (hM.isPinned.segal 1))
            (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) K hs ht) (eqToHom (congrArg HoPoint.mk b₁)) =
          eqToHom (congrArg HoPoint.mk b₀) ≫
            HoPoint.edgeHom (p := f₀.point) (q := g₀.point) θ hθs hθt := by
      rintro K hs ht rfl
      exact (edgeHom_comp_eqToHom _ _ _ _ (ht.trans b₁)).trans
        (eqToHom_comp_edgeHom _ _ _ _ hs).symm
    exact key _ _ _ hT₀
  let v₀ : hM.isPinned.Cell (edgeOf P ω₀ 0 2) Fb.edge :=
    HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k₀ hs₀ ht₀
  let v₁ : hM.isPinned.Cell (edgeOf P ω₁ 0 2) Fb.edge :=
    HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k₁ hs₁ ht₁
  have hval := triangleValue_eq_whiskerLeft (h := hM) (i := 0) (j := 1) (k := 2) (i' := 0)
    (j' := 1) (k' := 2) (by decide) (by decide) (by decide) (by decide)
    (eqToHom (congrArg HoPoint.mk a₀)) (eqToHom (congrArg HoPoint.mk b₀))
    (wl ≫ v₁) (eqToHom (congrArg HoPoint.mk a₁)) (eqToHom (congrArg HoPoint.mk b₁)) v₁ w₀ w₁
    (η := (HoPoint.edgeHom (p := f₀.point) (q := g₀.point) θ hθs hθt : f₀ ⟶ g₀)) hw₀ hw₁
    (congrArg (· ≫ v₁) (paste_eq_face hM.isPinned w rfl rfl))
  have hv : wl ≫ v₁ = v₀ :=
    (bracket_comp_triangleValue (F := Fa) (g := f₀) (F' := Fb) (by decide) (by decide)
      (eqToHom (congrArg HoPoint.mk a₀)) (eqToHom (congrArg HoPoint.mk b₀)) _).symm.trans
      ((congrArg _ (hval.trans h.symm)).trans
        (bracket_comp_triangleValue (by decide) (by decide) _ _ _))
  have hwl : wl = HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩)
      (squareImage (SimplexCategory.δ (1 : Fin 3)) T) _ _ :=
    face_edgeHom (h := hM) _ T _ _ _ _
  -- in the diagram a triangle of squares witnesses this
  let A := faceAt (SimplexCategory.δ (1 : Fin 3)) T
  have hcP : HoArrow.IsComposite (HoArrow.ofEdge (X := P _⦋1⦌) A) (HoArrow.ofEdge k₁)
      (HoArrow.ofEdge k₀) := by
    have := HoPoint.isComposite_arrow wl v₁
    rw [hv, hwl, HoPoint.arrow_edgeHom, HoPoint.arrow_edgeHom, HoPoint.arrow_edgeHom] at this
    exact this
  have hc : HoArrow.IsComposite (HoArrow.ofEdge (imageAt ι A)) (HoArrow.ofEdge (imageAt ι k₁))
      (HoArrow.ofEdge (imageAt ι k₀)) := by
    have := HoArrow.IsComposite.map (ι.app (op ⦋1⦌)) hcP
    rw [HoArrow.map_ofEdge, HoArrow.map_ofEdge, HoArrow.map_ofEdge] at this
    exact this
  have := fibration_triangleVerticesMap_cells hF 1
  have := fibration_arrowEndsMap_cells hF 1
  obtain ⟨t, e₂, e₀, e₁⟩ := (isComposite_iff_exists_triangle _ _ _).1 hc
  let X := diagramCells Z _⦋1⦌
  let K : Fin 3 → ((P _⦋1⦌) _⦋1⦌) _⦋0⦌ := ![k₁, k₀, A]
  have hside : ∀ j, ∃ γ : SSet.Edge ((X.δ j).app (op ⦋0⦌) t) (imageAt ι (K j)),
      FixesEnds X γ := by
    intro j
    refine ofEdge_eq_ofEdge_iff.1 ?_
    fin_cases j
    exacts [e₀.symm, e₁.symm, e₂.symm]
  choose γ hγ using hside
  let π : Fin 3 → (Δ[1] ⟶ Z.obj (Local.Index.mk 1 (DualPart.cellIndex 1 1))) := fun j =>
    SSet.yonedaEquiv.symm (γ j).edge
  have hπ : ∀ j, intervalVertex 0 ≫ π j = SSet.const t ≫ Z.map (triangleHom 1 j) := fun j => by
    change intervalVertex 0 ≫ SSet.yonedaEquiv.symm (γ j).edge = _
    rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, (γ j).src_eq, SSet.yonedaEquiv_symm_zero]
    exact (SSet.const_comp _ _).symm
  have hfix : ∀ j (u : Fin 2), π j ≫ Z.map (rowHom 1 u) = SSet.const
      ((Z.map (cellHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌
        ((SimplexCategory.δ j).toOrderHom u)))).app (op ⦋0⦌) t) := fun j u => by
    have h₁ : π j ≫ Z.map (rowHom 1 u) = SSet.const
        ((Z.map (rowHom 1 u)).app (op ⦋0⦌) ((Z.map (triangleHom 1 j)).app (op ⦋0⦌) t)) := by
      refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
      rw [show SSet.yonedaEquiv (π j) = (γ j).edge from Equiv.apply_symm_apply _ _]
      fin_cases u
      exacts [(hγ j).1, (hγ j).2]
    refine h₁.trans (congrArg SSet.const ((congrArg (fun q : Z.obj _ ⟶ Z.obj _ =>
      q.app (op ⦋0⦌) t) (Z.map_comp (triangleHom 1 j) (rowHom 1 u))).symm.trans
        (congrArg (fun g => (Z.map g).app (op ⦋0⦌) t) ?_)))
    rw [cellHom_comp, Category.id_comp]
    exact congrArg (cellHom _) (SimplexCategory.const_comp _ _ _)
  obtain ⟨l, -, hl⟩ := exists_path_of_faces (Y := Z) hF (triangleHom 1) (triangleDeg 1)
    (triangleDeg_triangleHom 1) π (fun g i j hi hj => by
      rcases eq_or_ne i j with rfl | hij
      · rfl
      exact comp_triangleDeg_eq hij _ _ (fun u w he => by rw [hfix i u, hfix j w, he]) hi hj) t hπ
  have hτ : ∀ j, rowAt (SimplexCategory.δ j) (SSet.yonedaEquiv (intervalVertex 1 ≫ l)) =
      imageAt ι (K j) := fun j => by
    refine (SSet.yonedaEquiv_comp (intervalVertex 1 ≫ l) (Z.map (triangleHom 1 j))).symm.trans ?_
    rw [Category.assoc, hl j]
    change SSet.yonedaEquiv (intervalVertex 1 ≫ SSet.yonedaEquiv.symm (γ j).edge) = _
    rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, (γ j).tgt_eq, Equiv.apply_symm_apply]
  -- it can be chosen with columns standing still
  have hA : ∀ i, columnAt i A = degenerateColumn 1 (x i) := fun i => by
    refine (columnAt_faceAt _ i T).trans ?_
    fin_cases i
    · exact ((columnAt_faceAt (SimplexCategory.δ (2 : Fin 3)) (0 : Fin 2) T).symm.trans
        (congrArg (columnAt (0 : Fin 2)) hT₂)).trans hFa
    · exact ((columnAt_faceAt (SimplexCategory.δ (0 : Fin 3)) (1 : Fin 2) T).symm.trans
        (congrArg (columnAt (1 : Fin 2)) hT₀)).trans hθ₁
  obtain ⟨τ, hτK, hτc⟩ := exists_exactColumns hF hrows hZ x K (fun j i => by
    fin_cases j
    exacts [hk₁ i, hk₀ i, hA i]) hcP _ hτ
  exact ⟨imageAt ι T, τ,
    (faceAt_imageAt ι _ T).trans ((congrArg (imageAt ι) hT₂).trans (rowAt_imageAt ι _ _).symm),
    (faceAt_imageAt ι _ T).trans (congrArg (imageAt ι) hT₀),
    (rowAt_imageAt ι _ T).trans (congrArg (imageAt ι) (hTl 0)),
    (rowAt_imageAt ι _ T).trans (congrArg (imageAt ι) (hTl 1)),
    (hτK 2).trans (faceAt_imageAt ι _ T).symm, hτK 0, hτK 1, hτc⟩

end FusionFieldTheory.BicatCoslice

end
