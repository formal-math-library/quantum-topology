import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapExistence
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerAdjoint
import Canon.FusionFieldTheory.Proofs.Caps.CornerSquare
import Canon.FusionFieldTheory.Proofs.Caps.UnitTransport

/-!
# Caps over boundaries with adjoint short edges

A boundary of the corner whose bottom and columns are read from no label carries a cap that is
a unit as soon as the two short edges of its triangle are adjoint through the 1-morphisms read
from no label between their outer ends.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_unit_leftColumns`: pins read from no label.
* `CobordismLow.DimensionTwo.DualPart.exists_isUnitCorner_of_adjunction`: the cap of a unit.
* `CobordismLow.DimensionTwo.DualPart.exists_isUnitCorner_over`: the cap.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2}

/-- Left sides whose bottom and columns are read from no label have pins read from no label. -/
theorem exists_unit_leftColumns (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌)
    {b₀ : levelPoint (labelCells Z 0) 1}
    (hb : mapPoint (Bridge.cellsMap 1 ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel)))
        b₀ =
      leftBottom o)
    {w : Fin 2 → ((labelCells Z 0 _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (hw : ∀ i : Fin 2, imageAt (Bridge.cellsMap 1
        ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel))) (w i) =
      cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.δ (2 : Fin 3))
        (columnFace_mem_cornerLeft i (by decide))) :
    ∃ (a : LabelBicat hZ noLabel) (t : levelPoint (pinned (diagramCells Z)) 1)
      (φ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
        (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell t
          (idArr ((labelMap hZ (SegalGamma.unitHom oneLabel)).obj a)).edge)
      (c : Fin 2 → ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌)
      (top : Fin 2 → levelPoint (pinned (labelCells Z 0)) 0),
      IsIso φ ∧ mapPoint (pinnedι (diagramCells Z)) t = leftBottom o ∧
      (∀ i : Fin 2, imageAt (pinnedι (diagramCells Z)) (c i) = cellValue o
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.δ (2 : Fin 3))
        (columnFace_mem_cornerLeft i (by decide))) ∧
      (∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) t =
        ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app
          (op ⦋0⦌) (c i)) ∧
      (∀ i : Fin 2, ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
          (op ⦋0⦌) (c i) = mapPoint (pinnedMap (Bridge.cellsMap 1
            ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel)))) (top i)) ∧
      ∀ i : Fin 2, markOf (pinnedMark (labelCells Z 0)) (top i) = a.mark := by
  let T := Bridge.cellsMap 1 ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel))
  have := subsingleton_π₀_gammaZero hZ (op (cellIndex 1 0))
  obtain ⟨a, t, φ, hφ, ht, hta, htb⟩ := exists_unit_edge (isSegalSpace_cells_row hZ noLabel)
    (isSegalSpace_cells_column hZ noLabel)
    (Subsingleton.elim (α := SSet.π₀ (((Functor.curry.obj Z).obj (0 : ℕ)).obj (op (cellIndex 1 0))))
      (SSet.π₀.mk b₀) (SSet.π₀.mk (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) (startOf b₀))))
  have hrow : ∀ (r : Fin 2) (u : ((labelCells Z 0 _⦋0⦌) _⦋1⦌) _⦋0⦌),
      mapPoint T (((labelCells Z 0 _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app (op ⦋0⦌)
          u) = ((diagramCells Z _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app (op ⦋0⦌)
            (imageAt T u) := fun r u =>
    (rowAt_imageAt T (SimplexCategory.const ⦋0⦌ ⦋1⦌ r) u).symm
  have hv : ∀ i : Fin 2, mapPoint (pinnedι (labelCells Z 0))
      (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) t) =
        ((labelCells Z 0 _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) (w i) :=
    fun i => injective_mapPoint_unitHom _ (((congrArg (mapPoint T)
      ((levelMap_mapPoint _ _ t).symm.trans (congrArg (Bridge.levelMap _) ht))).trans
        ((levelMap_mapPoint T _ b₀).symm.trans ((congrArg (Bridge.levelMap _) hb).trans
          (levelMap_leftBottom o i)))).trans
            ((hrow 0 (w i)).trans (congrArg _ (hw i))).symm)
  choose c hc hcb using fun i : Fin 2 => exists_pinned_column (Y := labelCells Z 0)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (rlp_map_column (m := 0) hF hZ _ (Function.injective_of_subsingleton (α := Fin 1) _))
    (w i) (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) t) (hv i)
  let F := labelMap hZ (SegalGamma.unitHom oneLabel)
  let f : a ⟶ a := ⟨t, hta, htb⟩
  let I : F.map f ≅ 𝟙 (F.obj a) := F.map₂Iso (isoOfCell (f := f) (g := idArr a) (asIso φ)) ≪≫
    F.mapId a
  have hι : ∀ {p q : SimplexCategoryᵒᵖ} (x : ((pinned (labelCells Z 0)).obj p).obj q _⦋0⦌),
      (((pinnedι (diagramCells Z)).app p).app q).app (op ⦋0⦌)
          ((((pinnedMap T).app p).app q).app (op ⦋0⦌) x) =
        ((T.app p).app q).app (op ⦋0⦌)
          ((((pinnedι (labelCells Z 0)).app p).app q).app (op ⦋0⦌) x) := fun {p q} x =>
    congrArg (fun k => ((k.app p).app q).app (op ⦋0⦌) x) (pinnedMap_comp_pinnedι T)
  have hrow' : ∀ (r : Fin 2) (u : ((pinned (labelCells Z 0) _⦋0⦌) _⦋1⦌) _⦋0⦌),
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app (op ⦋0⦌)
          (imageAt (pinnedMap T) u) =
        mapPoint (pinnedMap T) (((pinned (labelCells Z 0) _⦋0⦌).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app (op ⦋0⦌) u) := fun r u =>
    rowAt_imageAt (pinnedMap T) (SimplexCategory.const ⦋0⦌ ⦋1⦌ r) u
  refine ⟨a, mapPoint (pinnedMap T) t, I.hom, fun i => imageAt (pinnedMap T) (c i),
    fun i => ((pinned (labelCells Z 0) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
      (op ⦋0⦌) (c i), ⟨⟨I.inv, I.hom_inv_id, I.inv_hom_id⟩⟩,
    (hι t).trans ((congrArg (mapPoint T) ht).trans hb),
    fun i => (hι (c i)).trans ((congrArg (imageAt T) (hc i)).trans (hw i)),
    fun i => (levelMap_mapPoint _ _ t).trans
      ((congrArg (mapPoint (pinnedMap T)) (hcb i).symm).trans (hrow' 0 (c i)).symm),
    fun i => hrow' 1 (c i), fun i => ?_⟩
  refine (markOf_column (Y := labelCells Z 0) (c i) 1 0).trans
    ((congrArg (markOf (pinnedMark (labelCells Z 0))) (hcb i)).trans ?_)
  have e : ∀ i : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ i =
      SimplexCategory.δ ((![1, 0] : Fin 2 → Fin 2) i) := by decide
  rw [e i]
  fin_cases i
  exacts [hta, htb]

/-- **The corner of a unit.** The unit of an adjunction between pinned edges over the short edges
of the top of a boundary, read on given pins of its bottom and columns, is the square of a corner
with that boundary, and this corner is a universal cap. -/
theorem exists_isUnitCorner_of_adjunction (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (β : (mapSpace (Local.part Local.cornerBoundary).toDiagram Z) _⦋0⦌)
    {L : levelPoint (pinned (diagramCells Z)) 2} {t : levelPoint (pinned (diagramCells Z)) 1}
    {c : Fin 2 → ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (hL : mapPoint (pinnedι (diagramCells Z)) L = boundaryTop β)
    (ht : mapPoint (pinnedι (diagramCells Z)) t = cellValue β
      (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
      (pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inl (by decide))
        (Or.inr (Or.inr (by decide)))))
    (hc : ∀ i : Fin 2, imageAt (pinnedι (diagramCells Z)) (c i) =
      cellValue β (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.δ (2 : Fin 3))
        (pairFace_mem_cornerBoundary (by fin_cases i <;> decide) (by decide)
          (Or.inl (by fin_cases i <;> decide))
          (Or.inl (by fin_cases i; exacts [Or.inr (by decide), Or.inl (by decide)]))))
    (hbot : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) t =
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) (c i))
    (htop : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (c i))
    {a b : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))} {f : a ⟶ b} {g : b ⟶ a}
    (i₀₁ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells Z)) L 0 1) f.edge) [IsIso i₀₁]
    (i₁₂ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells Z)) L 1 2) g.edge) [IsIso i₁₂]
    (φ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells Z)) t 0 1) (idArr a).edge) [IsIso φ]
    (adj : f ⊣ g) :
    ∃ (y : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌)
      (k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (w : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
        (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
          (edgeOf (pinned (diagramCells Z)) t 0 1) (edgeOf (pinned (diagramCells Z)) L 0 2)),
      (cornerBoundaryMap Z).app (op ⦋0⦌) y = β ∧
        imageAt (pinnedι (diagramCells Z)) k = cornerBox y ∧
        (∀ i, (vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k = c i) ∧
        HoPoint.arrow w = HoArrow.ofEdge k ∧
        w ≫ bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide) i₀₁ i₁₂ =
          φ ≫ adj.unit ∧
        IsUnitCorner y hZ := by
  let h := isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
  let m : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 0 2) (compArr f g).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide) i₀₁ i₁₂
  have : IsIso m := isIso_bracket _ _
  let η : h.isPinned.Cell (idArr a).edge (compArr f g).edge := adj.unit
  obtain ⟨y, k, hy, hLk, hk, hkc, hwk⟩ :=
    exists_corner_with_columns hF hZ β hL ht hc hbot htop (φ ≫ η ≫ inv m)
  have hm : (φ ≫ η ≫ inv m) ≫ m = φ ≫ η := by
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact ⟨y, k, φ ≫ η ≫ inv m, hy, hk, hkc, hwk, hm, L, t, k, φ ≫ η ≫ inv m, a, b, f, g, i₀₁, i₁₂, φ,
    adj, hLk, hk, hwk, inferInstance, inferInstance, inferInstance, hm⟩

/-- **Caps over a given boundary.** A boundary of the corner whose bottom and columns are read from
no label and whose short edges are adjoint through every 1-morphism read from no label between
their outer ends bounds a corner with a universal cap. -/
theorem exists_isUnitCorner_over (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (β : (mapSpace (Local.part Local.cornerBoundary).toDiagram Z) _⦋0⦌)
    {b₀ : levelPoint (labelCells Z 0) 1}
    (hb : mapPoint (Bridge.cellsMap 1 ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel)))
        b₀ =
      leftBottom ((boundaryLeftMap Z).app (op ⦋0⦌) β))
    {w : Fin 2 → ((labelCells Z 0 _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (hw : ∀ i : Fin 2, imageAt (Bridge.cellsMap 1
        ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel))) (w i) =
      cellValue ((boundaryLeftMap Z).app (op ⦋0⦌) β) (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i))
        (SimplexCategory.δ (2 : Fin 3)) (columnFace_mem_cornerLeft i (by decide)))
    {qs qt : levelPoint (labelCells Z 0) 0} {y : levelPoint (diagramCells Z) 0}
    (hs : startOf (edgeOf (diagramCells Z) (boundaryTop β) 0 1) =
      mapPoint (Bridge.cellsMap 1 ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel))) qs)
    (hm : endOf (edgeOf (diagramCells Z) (boundaryTop β) 0 1) = y)
    (hm' : startOf (edgeOf (diagramCells Z) (boundaryTop β) 1 2) = y)
    (ht : endOf (edgeOf (diagramCells Z) (boundaryTop β) 1 2) =
      mapPoint (Bridge.cellsMap 1 ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel))) qt)
    (hadj : ∀ ε : (⟨qt⟩ : LabelBicat hZ noLabel) ⟶ ⟨qs⟩, Nonempty
      (valueArr (isSegalSpace_cells_row hZ (1 : ℕ)) (isSegalSpace_cells_column hZ (1 : ℕ))
          (edgeOf (diagramCells Z) (boundaryTop β) 0 1) hs hm ⊣
        valueArr (isSegalSpace_cells_row hZ (1 : ℕ)) (isSegalSpace_cells_column hZ (1 : ℕ))
          (edgeOf (diagramCells Z) (boundaryTop β) 1 2) hm' ht ≫
            (labelMap hZ (SegalGamma.unitHom oneLabel)).map ε)) :
    ∃ z, (cornerBoundaryMap Z).app (op ⦋0⦌) z = β ∧ IsUnitCorner z hZ := by
  let h := isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
  let T := Bridge.cellsMap 1 ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel))
  let F := labelMap hZ (SegalGamma.unitHom oneLabel)
  obtain ⟨a₀, T₀, φ, c, top₀, hφ, hT, hc, hcb, htop₀, hmark₀⟩ :=
    exists_unit_leftColumns hF hZ ((boundaryLeftMap Z).app (op ⦋0⦌) β) hb hw
  let a : MarkedBicat h := F.obj a₀
  let top : Fin 2 → levelPoint (pinned (diagramCells Z)) 0 := fun i =>
    ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (c i)
  have htopm : ∀ i, markOf (pinnedMark (diagramCells Z)) (top i) = a.mark := fun i =>
    (congrArg (markOf _) (htop₀ i)).trans
      ((marksOf_mapPoint (ψ := T) (top₀ i) 0).trans (congrArg (mapPoint T) (hmark₀ i)))
  let z := boundaryTop β
  have hrest : ∀ {p q : ℕ} {α : ⦋p⦌ ⟶ ⦋3⦌} {γ : ⦋q⦌ ⟶ ⦋2⦌} (h₁ h₂),
      cellValue ((boundaryLeftMap Z).app (op ⦋0⦌) β) α γ h₁ = cellValue β α γ h₂ :=
    fun _ _ => rfl
  -- pins of the triangle on the top over those of the columns
  have hpin : ∀ i : Fin 2, mapPoint (pinnedι (diagramCells Z)) (top i) =
      Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) z := fun i =>
    have hm' : Local.face (d := Local.Index.mk 1 (cellIndex 0 0)) (pairFace
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈
          Local.cornerBoundary :=
      pairFace_mem_cornerBoundary (by fin_cases i <;> decide) (by decide)
        (Or.inl (by fin_cases i <;> decide))
        (Or.inl (by fin_cases i; exacts [Or.inr (by decide), Or.inl (by decide)]))
    have e : SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i) ≫
        SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide) =
          SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i) := by
      fin_cases i <;> decide
    ((rowAt_imageAt (pinnedι (diagramCells Z)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (c i)).symm.trans
      ((congrArg (rowAt (W := diagramCells Z) (a := 0) _) (hc i)).trans (map_leftColumn _ i))).trans
      ((hrest _ hm').trans ((cellValue_congr β e.symm rfl (h' := e.symm ▸ hm')).trans
        (map_fst_cellValue β _ (h' := e.symm ▸ hm')).symm))
  obtain ⟨y₁, hy₁⟩ := exists_pinned_vertex (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
    (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)) z)
  obtain ⟨L, hL, hLv⟩ := exists_pinned_point z ![top 0, y₁, top 1] fun v => by
    fin_cases v
    exacts [hpin 0, hy₁, hpin 1]
  let b : MarkedBicat h := ⟨markOf (pinnedMark (diagramCells Z)) y₁⟩
  obtain ⟨hv₀, hv₁⟩ := IsPinned.levelMap_edge_vertex L (i := (0 : Fin 3)) (j := 1) (by decide)
  obtain ⟨hv₁', hv₂⟩ := IsPinned.levelMap_edge_vertex L (i := (1 : Fin 3)) (j := 2) (by decide)
  let f : a ⟶ b := ⟨edgeOf (pinned (diagramCells Z)) L 0 1,
    (congrArg (markOf _) (hv₀.trans (hLv 0))).trans (htopm 0),
    congrArg (markOf _) (hv₁.trans (hLv 1))⟩
  let g : b ⟶ a := ⟨edgeOf (pinned (diagramCells Z)) L 1 2,
    congrArg (markOf _) (hv₁'.trans (hLv 1)),
    (congrArg (markOf _) (hv₂.trans (hLv 2))).trans (htopm 1)⟩
  let i₀₁ : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 0 1) f.edge := 𝟙 _
  let i₁₂ : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 1 2) g.edge := 𝟙 _
  -- the pinned edges are conjugates of the constant ones
  have hLz : mapPoint (pinnedι (diagramCells Z)) L =
      mapPoint (pinnedι (diagramCells Z)) (pinAt z) := hL.trans (mapPoint_pinnedι_pinAt z).symm
  have hv : ∀ u : Fin 3,
      mapPoint (pinnedι _) (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ u) L) =
        mapPoint (pinnedι _) (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ u) (pinAt z)) :=
    fun u => by rw [← levelMap_mapPoint, ← levelMap_mapPoint, hLz]
  have hmark : ∀ u : Fin 3, markAt (pinnedMark (diagramCells Z)) (pinAt z) u =
      Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ u) z := markAt_pinAt z
  have hx : Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3)) z = mapPoint T qs :=
    (IsPinned.levelMap_edge_vertex z (by decide : (0 : Fin 3) ≤ 1)).1.symm.trans hs
  have hy : Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)) z = y :=
    (IsPinned.levelMap_edge_vertex z (by decide : (0 : Fin 3) ≤ 1)).2.symm.trans hm
  have hw' : Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3)) z = mapPoint T qt :=
    (IsPinned.levelMap_edge_vertex z (by decide : (1 : Fin 3) ≤ 2)).2.symm.trans ht
  have hι : ∀ x : levelPoint (pinned (labelCells Z 0)) 0,
      mapPoint (pinnedι (diagramCells Z)) (mapPoint (pinnedMap T) x) =
        mapPoint T (mapPoint (pinnedι (labelCells Z 0)) x) := fun x =>
    congrArg (fun k => ((k.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x) (pinnedMap_comp_pinnedι T)
  have hq₀ : ∀ i, mapPoint (pinnedι (labelCells Z 0)) (top₀ i) =
      mapPoint (pinnedι (labelCells Z 0)) (pinPoint (![qs, qt] i)) := fun i => by
    refine injective_mapPoint_unitHom _ ?_
    rw [mapPoint_pinnedι_pinPoint, ← hι, ← htop₀ i]
    refine (hpin i).trans ?_
    fin_cases i
    exacts [hx, hw']
  obtain ⟨p₀, p₀', ⟨i₀⟩, ⟨j₀⟩, hp₀, -⟩ := exists_equivalence_of_pins
    (hrows := isSegalSpace_cells_row hZ noLabel) (hcols := isSegalSpace_cells_column hZ noLabel)
    (a := a₀) (a' := (⟨qs⟩ : LabelBicat hZ noLabel)) (hq₀ 0) (hmark₀ 0) (markOf_pinPoint qs)
  obtain ⟨o₀, o₀', ⟨k₀⟩, ⟨l₀⟩, -, ho₀'⟩ := exists_equivalence_of_pins
    (hrows := isSegalSpace_cells_row hZ noLabel) (hcols := isSegalSpace_cells_column hZ noLabel)
    (a := a₀) (a' := (⟨qt⟩ : LabelBicat hZ noLabel)) (hq₀ 1) (hmark₀ 1) (markOf_pinPoint qt)
  let p : a ⟶ F.obj ⟨qs⟩ := F.map p₀
  let p' : F.obj ⟨qs⟩ ⟶ a := F.map p₀'
  let o : a ⟶ F.obj ⟨qt⟩ := F.map o₀
  let o' : F.obj ⟨qt⟩ ⟶ a := F.map o₀'
  let i := (F.mapId a₀).symm ≪≫ F.map₂Iso i₀ ≪≫ F.mapComp p₀ p₀'
  let j := (F.mapComp p₀' p₀).symm ≪≫ F.map₂Iso j₀ ≪≫ F.mapId _
  let i₂ := (F.mapId a₀).symm ≪≫ F.map₂Iso k₀ ≪≫ F.mapComp o₀ o₀'
  let j₂ := (F.mapComp o₀' o₀).symm ≪≫ F.map₂Iso l₀ ≪≫ F.mapId _
  have hp : IsPinPath (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) L)
      (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pinAt z)) p.edge := by
    have h := hp₀.map T
    rw [mapPoint_pinnedMap_pinPoint, ← htop₀ 0] at h
    rw [hLv 0, levelMap_const_pinAt, hx]
    exact h
  have ho' : IsPinPath (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pinAt z))
      (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) L) o'.edge := by
    have h := ho₀'.map T
    rw [mapPoint_pinnedMap_pinPoint, ← htop₀ 1] at h
    rw [hLv 2, levelMap_const_pinAt, hw']
    exact h
  obtain ⟨q, q', ⟨k⟩, ⟨l⟩, hq, hq'⟩ := exists_equivalence_of_pins
    (hrows := isSegalSpace_cells_row hZ (1 : ℕ)) (hcols := isSegalSpace_cells_column hZ (1 : ℕ))
    (a := b) (a' := valueObj _ _ y) (hv 1)
    (congrArg (markOf _) (hLv 1)) ((hmark 1).trans hy)
  obtain ⟨ef⟩ := exists_conj_iso (hrows := isSegalSpace_cells_row hZ (1 : ℕ))
    (hcols := isSegalSpace_cells_column hZ (1 : ℕ)) hLz (by decide : (0 : Fin 3) ≤ 1) (f := f)
    (f₀ := valueArr _ _ (edgeOf (diagramCells Z) z 0 1) hs hm) hp hq' i₀₁
    (eqToHom (congrArg HoPoint.mk (levelMap_pinAt _ z)))
  obtain ⟨eg⟩ := exists_conj_iso (hrows := isSegalSpace_cells_row hZ (1 : ℕ))
    (hcols := isSegalSpace_cells_column hZ (1 : ℕ)) hLz (by decide : (1 : Fin 3) ≤ 2) (f := g)
    (f₀ := valueArr _ _ (edgeOf (diagramCells Z) z 1 2) hm' ht) hq ho' i₁₂
    (eqToHom (congrArg HoPoint.mk (levelMap_pinAt _ z)))
  obtain ⟨adj⟩ := hadj (o₀' ≫ p₀)
  let ee := F.mapComp o₀' p₀
  obtain ⟨adjp⟩ := Bicategory.nonempty_adjunction_of_iso_id i j
  obtain ⟨adjq⟩ := Bicategory.nonempty_adjunction_of_iso_id l.symm k.symm
  let adj' : f ⊣ g := ((adjp.comp (adj.comp adjq)).ofIsoLeft ef.symm).ofIsoRight
    (Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso q
        (Bicategory.whiskerLeftIso _ ee)) p' ≪≫ α_ _ _ _ ≪≫
      Bicategory.whiskerLeftIso q (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _
        (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso o' i.symm ≪≫ ρ_ o')) ≪≫ eg.symm)
  -- the square of the unit
  let φ' : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) T₀ 0 1) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk (edgeOf_self T₀)) ≫ φ
  obtain ⟨Y, -, -, hY, -, -, -, -, hU⟩ := exists_isUnitCorner_of_adjunction hF hZ β (L := L)
      (t := T₀)
    (c := c) hL (hT.trans (hrest _ _)) (fun v => (hc v).trans (hrest _ _)) hcb (fun v => by
      fin_cases v
      exacts [hLv 0, hLv 2]) i₀₁ i₁₂ φ' adj'
  exact ⟨Y, hY, hU⟩

end CobordismLow.DimensionTwo.DualPart
