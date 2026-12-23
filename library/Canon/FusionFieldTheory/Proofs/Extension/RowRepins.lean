/-
Rows with prescribed pins and their triangles.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.FusionFieldTheory.Proofs.Extension.RowArrow

/-!
# Rows with prescribed pins

Pins of the cuts of a curve give a row over it and, with the boundaries at its two cuts, a value.
So the triangle of a curve cut in two is the composite of those of its parts as soon as the pins
agree.

## Main results

* `FusionFieldTheory.Extension.exists_rowWithPins`, `exists_boundaryAt`: rows and boundaries.
* `FusionFieldTheory.Extension.IsRowValue.homMk_comp_of_pins`: composites with given pins.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

open SimplexCategory (σ δ const)

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m n : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a b c : LabelBicat hM m}
  {u : levelPoint (pinned (labelCells M m)) 0}

/-- Pins over the values at the cuts give the rows. -/
theorem exists_gridWithPins (κ : (F.obj (lineIndex m ⦋n⦌)) _⦋0⦌)
    (g : Fin (n + 1) → levelPoint (pinned (labelCells M m)) 0)
    (hg : ∀ i, imageAt (pinnedι _) (g i) =
      (curveCells φ m 0 0).app (op ⦋0⦌) (cutsAt (const ⦋0⦌ ⦋n⦌ i) κ)) :
    ∃ K : levelPoint (pinned (labelCells M m)) n,
      mapPoint (pinnedι _) K = (curveCells φ m n 0).app (op ⦋0⦌) κ ∧
      ∀ i, levelMap (const ⦋0⦌ ⦋n⦌ i) K = g i :=
  exists_pinned_gridFamily (Y := labelCells M m) ((curveCells φ m n 0).app (op ⦋0⦌) κ) g fun i ↦
    (hg i).trans (congrArg (fun t ↦ t.app (op ⦋0⦌) κ)
      (curveCells_map φ (const ⦋0⦌ ⦋n⦌ i) (𝟙 ⦋0⦌))).symm

/-- The ends of an edge are its two vertices. -/
theorem levelMap_const_edge (r : levelPoint (pinned (labelCells M m)) 1) :
    levelMap (const ⦋0⦌ ⦋1⦌ 0) r = startOf r ∧ levelMap (const ⦋0⦌ ⦋1⦌ 1) r = endOf r :=
  ⟨congrArg (levelMap · r) (by decide), congrArg (levelMap · r) (by decide)⟩

/-- The pins of the ends of a row lie over the values at the cuts. -/
theorem imageAt_ends_of_row {r : levelPoint (pinned (labelCells M m)) 1}
    {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
    (hr : mapPoint (pinnedι _) r = (curveCells φ m 1 0).app (op ⦋0⦌) κ) :
    imageAt (pinnedι _) (startOf r) =
        (curveCells φ m 0 0).app (op ⦋0⦌) (cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ) ∧
      imageAt (pinnedι _) (endOf r) =
        (curveCells φ m 0 0).app (op ⦋0⦌) (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ) := by
  obtain ⟨h₀, h₁⟩ := levelMap_const_edge r
  exact ⟨(congrArg (imageAt _) h₀.symm).trans (imageAt_vertex_of_row hr 0),
    (congrArg (imageAt _) h₁.symm).trans (imageAt_vertex_of_row hr 1)⟩

/-- Pins of the two cuts give a row between their marks. -/
theorem exists_rowWithPins (κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌)
    {x y : levelPoint (pinned (labelCells M m)) 0}
    (hx : imageAt (pinnedι _) x =
      (curveCells φ m 0 0).app (op ⦋0⦌) (cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ))
    (hy : imageAt (pinnedι _) y =
      (curveCells φ m 0 0).app (op ⦋0⦌) (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ))
    (hxa : markOf (pinnedMark _) x = a.mark) (hyb : markOf (pinnedMark _) y = b.mark) :
    ∃ R : a ⟶ b, mapPoint (pinnedι _) R.edge = (curveCells φ m 1 0).app (op ⦋0⦌) κ ∧
      startOf R.edge = x ∧ endOf R.edge = y := by
  obtain ⟨r, hr, hv⟩ := exists_gridWithPins (φ := φ) κ ![x, y] (Fin.forall_fin_two.2 ⟨hx, hy⟩)
  have hr₀ : startOf r = x := (levelMap_const_edge r).1.symm.trans (hv 0)
  have hr₁ : endOf r = y := (levelMap_const_edge r).2.symm.trans (hv 1)
  exact ⟨⟨r, (congrArg (markOf _) hr₀).trans hxa, (congrArg (markOf _) hr₁).trans hyb⟩,
    hr, hr₀, hr₁⟩

/-- At every cut there is a pin with a mark, and a boundary to it. -/
theorem exists_boundaryAt (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) (hue : markOf (pinnedMark _) u = e.mark)
    (κ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌) :
    ∃ (a : LabelBicat hM m) (x : levelPoint (pinned (labelCells M m)) 0) (Fa : e ⟶ a),
      imageAt (pinnedι _) x = (curveCells φ m 0 0).app (op ⦋0⦌) κ ∧
      markOf (pinnedMark _) x = a.mark ∧ IsBoundary W u κ x Fa.edge := by
  let v : levelPoint (labelCells M m) 0 := (curveCells φ m 0 0).app (op ⦋0⦌) κ
  have hv : imageAt (pinnedι _) (pinPoint v) = v := mapPoint_pinnedι_pinPoint v
  obtain ⟨Fa, hFa⟩ := exists_isBoundary (a := (⟨v⟩ : LabelBicat hM m)) (e := e) hW hu hue
    (x := pinPoint v) (κ := κ) hv (markOf_pinPoint v)
  exact ⟨⟨v⟩, pinPoint v, Fa, hv, markOf_pinPoint v, hFa⟩

/-- An edge of a grid of rows is the row over its cuts with the pins of its two ends. -/
theorem edgeOf_eq_of_grid {κ : (F.obj (lineIndex m ⦋n⦌)) _⦋0⦌}
    {K : levelPoint (pinned (labelCells M m)) n}
    (hK : mapPoint (pinnedι _) K = (curveCells φ m n 0).app (op ⦋0⦌) κ)
    {i j : Fin (n + 1)} (hij : i ≤ j) (θ : ⦋1⦌ ⟶ ⦋n⦌)
    (hθ : SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left = θ)
    {r : levelPoint (pinned (labelCells M m)) 1}
    (hr : mapPoint (pinnedι _) r = (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt θ κ))
    (h₀ : levelMap (const ⦋0⦌ ⦋n⦌ i) K = startOf r)
    (h₁ : levelMap (const ⦋0⦌ ⦋n⦌ j) K = endOf r) : edgeOf _ K i j = r := by
  subst hθ
  refine pinned_gridFamily_ext ((levelMap_mapPoint (pinnedι _) _ K).symm.trans
    ((congrArg (levelMap _) hK).trans ((congrArg (fun t : F.obj (lineIndex m ⦋n⦌) ⟶ _ ↦
      t.app (op ⦋0⦌) κ) (curveCells_map φ _ (𝟙 ⦋0⦌))).trans hr.symm))) fun v ↦ ?_
  obtain ⟨e₀, e₁⟩ := IsPinned.levelMap_edge_vertex K hij
  fin_cases v
  · exact (levelMap_const_edge _).1.trans ((e₀.trans h₀).trans (levelMap_const_edge r).1.symm)
  · exact (levelMap_const_edge _).2.trans ((e₁.trans h₁).trans (levelMap_const_edge r).2.symm)

/-- **The triangle of a curve cut in two**, for rows with agreeing pins. -/
theorem IsRowValue.homMk_comp_of_pins (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) (κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌)
    {f : a ⟶ b} {g : b ⟶ c} {l : a ⟶ c}
    (hf : mapPoint (pinnedι _) f.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ))
    (hg : mapPoint (pinnedι _) g.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ))
    (hl : mapPoint (pinnedι _) l.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (1 : Fin 3)) κ))
    (hfg : endOf f.edge = startOf g.edge) (hfl : startOf f.edge = startOf l.edge)
    (hgl : endOf g.edge = endOf l.edge) {F₀ : e ⟶ a} {F₁ : e ⟶ b} {F₂ : e ⟶ c}
    {Vf : F₀ ≫ f ⟶ F₁} {Vg : F₁ ≫ g ⟶ F₂} {Vl : F₀ ≫ l ⟶ F₂}
    (hVf : IsRowValue W u (cutsAt (δ (2 : Fin 3)) κ) Vf)
    (hVg : IsRowValue W u (cutsAt (δ (0 : Fin 3)) κ) Vg)
    (hVl : IsRowValue W u (cutsAt (δ (1 : Fin 3)) κ) Vl) :
    BicatCoslice.homMk (X := (⟨a, F₀⟩ : BicatCoslice e)) (Y := ⟨c, F₂⟩) l Vl =
      BicatCoslice.homMk (X := (⟨a, F₀⟩ : BicatCoslice e)) (Y := ⟨b, F₁⟩) f Vf ≫
        BicatCoslice.homMk (X := (⟨b, F₁⟩ : BicatCoslice e)) (Y := ⟨c, F₂⟩) g Vg := by
  have hc : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) (v : Fin 2) (i : Fin 3),
      const ⦋0⦌ ⦋1⦌ v ≫ θ = const ⦋0⦌ ⦋2⦌ i →
      cutsAt (const ⦋0⦌ ⦋1⦌ v) (cutsAt θ κ) = cutsAt (const ⦋0⦌ ⦋2⦌ i) κ :=
    fun θ v i h ↦ (cutsAt_cutsAt _ _ κ).trans (congrArg (cutsAt · κ) h)
  obtain ⟨P, hP, hv⟩ := exists_gridWithPins (φ := φ) κ
    ![startOf f.edge, startOf g.edge, endOf g.edge] (by
      intro i
      fin_cases i
      · exact (imageAt_ends_of_row hf).1.trans (congrArg _ (hc _ 0 0 (by decide)))
      · exact (imageAt_ends_of_row hg).1.trans (congrArg _ (hc _ 0 1 (by decide)))
      · exact (imageAt_ends_of_row hg).2.trans (congrArg _ (hc _ 1 2 (by decide))))
  exact IsRowValue.homMk_comp hW hu hP
    (edgeOf_eq_of_grid hP (by decide) _ (by decide) hf (hv 0) ((hv 1).trans hfg.symm))
    (edgeOf_eq_of_grid hP (by decide) _ (by decide) hg (hv 1) (hv 2))
    (edgeOf_eq_of_grid hP (by decide) _ (by decide) hl ((hv 0).trans hfl) ((hv 2).trans hgl))
    hVf hVg hVl

end FusionFieldTheory.Extension
