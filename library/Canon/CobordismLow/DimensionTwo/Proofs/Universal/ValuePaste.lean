import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Configuration
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PairClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaste

/-!
# The long box of a configuration as a pasting with a unit

Over old data which form a unit configuration, pins of the sides of the upper left box and of the
long box can be chosen so that, for every extension to the configuration, the cell of the long box
is the image of the cell of the upper left box under one bijection.

## Main results

* `CobordismLow.DimensionTwo.DualPart.IsUnitConfiguration.exists_bijective_boxCell`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

section Grid

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {a a' b b' : ℕ}

/-- The columns of a face of a grid in the first direction are columns of the grid. -/
theorem vertexApp_fstMap (θ : ⦋a'⦌ ⟶ ⦋a⦌) (v : Fin (a' + 1)) (k : ((Y _⦋a⦌) _⦋b⦌) _⦋0⦌) :
    (vertexApp Y (op ⦋a'⦌) (op ⦋b⦌) v).app (op ⦋0⦌)
        (((Y.map θ.op).app (op ⦋b⦌)).app (op ⦋0⦌) k) =
      (vertexApp Y (op ⦋a⦌) (op ⦋b⦌) (θ.toOrderHom v)).app (op ⦋0⦌) k :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (face_vertexApp (a := op ⦋a⦌) (op ⦋b⦌) (a' := op ⦋a'⦌) θ Y v) (op ⦋0⦌)) k

/-- The columns of a face of a grid in the second direction are the faces of the columns. -/
theorem vertexApp_sndMap (θ : ⦋b'⦌ ⟶ ⦋b⦌) (v : Fin (a + 1)) (k : ((Y _⦋a⦌) _⦋b⦌) _⦋0⦌) :
    (vertexApp Y (op ⦋a⦌) (op ⦋b'⦌) v).app (op ⦋0⦌) (((Y _⦋a⦌).map θ.op).app (op ⦋0⦌) k) =
      ((Y _⦋0⦌).map θ.op).app (op ⦋0⦌) ((vertexApp Y (op ⦋a⦌) (op ⦋b⦌) v).app (op ⦋0⦌) k) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Y.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).naturality θ.op) (op ⦋0⦌)) k

/-- Forgetting pins commutes with faces in the first direction. -/
theorem pinnedι_fstMap (θ : ⦋a'⦌ ⟶ ⦋a⦌) (k : ((pinned Y _⦋a⦌) _⦋b⦌) _⦋0⦌) :
    (((pinnedι Y).app (op ⦋a'⦌)).app (op ⦋b⦌)).app (op ⦋0⦌)
        ((((pinned Y).map θ.op).app (op ⦋b⦌)).app (op ⦋0⦌) k) =
      ((Y.map θ.op).app (op ⦋b⦌)).app (op ⦋0⦌)
        ((((pinnedι Y).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) k) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    ((pinnedι Y).naturality θ.op) (op ⦋b⦌)) (op ⦋0⦌)) k

/-- Forgetting pins commutes with faces in the second direction. -/
theorem pinnedι_sndMap (θ : ⦋b'⦌ ⟶ ⦋b⦌) (k : ((pinned Y _⦋a⦌) _⦋b⦌) _⦋0⦌) :
    (((pinnedι Y).app (op ⦋a⦌)).app (op ⦋b'⦌)).app (op ⦋0⦌)
        (((pinned Y _⦋a⦌).map θ.op).app (op ⦋0⦌) k) =
      ((Y _⦋a⦌).map θ.op).app (op ⦋0⦌)
        ((((pinnedι Y).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) k) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (((pinnedι Y).app (op ⦋a⦌)).naturality θ.op) (op ⦋0⦌)) k

end Grid

/-- The faces in one level of the second direction lie in the old data. -/
theorem pairFace_mem_old_level {a : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋0⦌ ⟶ ⦋2⦌) :
    Local.face (d := Local.Index.mk 1 (cellIndex a 0)) (pairFace α β) ∈ Local.pairOld := by
  obtain ⟨j, rfl⟩ : ∃ j, β = SimplexCategory.const ⦋0⦌ ⦋2⦌ j :=
    ⟨β.toOrderHom 0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q => by
      rw [Subsingleton.elim (α := Fin 1) q 0]
      rfl))⟩
  refine pairFace_mem_old (pairFace_mem (Or.inr ?_) (Or.inr ?_)) (Or.inr ?_) (Or.inr ?_)
    (Or.inr ?_) <;> revert j <;> decide

variable {Z : Local.Diagram 2}

/-- The first direction of the upper left box. -/
abbrev boxEdge₂ : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)

/-- The first direction of the long box. -/
abbrev boxEdge₃ : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)

/-- The columns of the upper slab cut out of pins of the two long columns and the middle one. -/
noncomputable abbrev upperColumns {Y : SimplicialObject (SimplicialObject SSet.{0})}
    (l r : ((pinned Y _⦋0⦌) _⦋2⦌) _⦋0⦌) (m : ((pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌) :
    Fin 3 → ((pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌ :=
  ![((pinned Y _⦋0⦌).map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) l, m,
    ((pinned Y _⦋0⦌).map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) r]

/-- An end of a grid is the point with the ends of its image and of its columns. -/
theorem end_eq_of_columns {Y : SimplicialObject (SimplicialObject SSet.{0})} {n : ℕ} (i : Fin 2)
    {m : ((pinned Y _⦋n⦌) _⦋1⦌) _⦋0⦌} {R : levelPoint (pinned Y) n}
    (h : ((Y _⦋n⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
      ((((pinnedι Y).app (op ⦋n⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) m) = mapPoint (pinnedι Y) R)
    (hv : ∀ v, ((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
        ((vertexApp (pinned Y) (op ⦋n⦌) (op ⦋1⦌) v).app (op ⦋0⦌) m) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) R) :
    ((pinned Y _⦋n⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) m = R :=
  pinned_point_ext ((pinnedι_sndMap _ m).trans h) fun v => (vertexApp_sndMap _ v m).trans (hv v)

section Slabs

variable {W : SimplicialObject (SimplicialObject SSet.{0})} (hW : IsPinned W)

/-- A face of a cell is the edge of the face of its grid. -/
theorem arrow_face_of_eq {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} {x' y' : levelPoint W c}
    (h₁ : levelMap θ x = x') (h₂ : levelMap θ y = y') {w : hW.Cell x y}
    {k : ((W _⦋a⦌) _⦋1⦌) _⦋0⦌} (hw : HoPoint.arrow w = HoArrow.ofEdge k) :
    HoPoint.arrow (hW.face θ h₁ h₂ w) =
      HoArrow.ofEdge (((W.map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌) k) := by
  rw [hW.arrow_face, hw, HoArrow.map_ofEdge]

/-- For two slabs and the composite `kT` of their long boxes: pasting the short boxes of the lower
slab, then those of the upper one, gives the long box of the composite. -/
theorem arrow_paste_comp_paste {L : levelPoint W 3} {P Q : levelPoint W 2}
    {w : hW.Cell (triangleOf W P 0 1 2) (triangleOf W L 0 1 3)}
    {wV : hW.Cell (triangleOf W L 0 2 3) (triangleOf W Q 0 1 2)}
    {kw kV : ((W _⦋2⦌) _⦋1⦌) _⦋0⦌} {kT : ((W _⦋1⦌) _⦋2⦌) _⦋0⦌}
    (hw : HoPoint.arrow w = HoArrow.ofEdge kw) (hwV : HoPoint.arrow wV = HoArrow.ofEdge kV)
    (hTl : ((W _⦋1⦌).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌) kT =
      ((W.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋1⦌)).app (op ⦋0⦌) kw)
    (hTu : ((W _⦋1⦌).map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) kT =
      ((W.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋1⦌)).app (op ⦋0⦌) kV)
    {α : hW.Cell (edgeOf W L 0 2) (edgeOf W Q 0 1)} {B : hW.Cell (edgeOf W L 2 3) (edgeOf W Q 1 2)}
    (hα : HoPoint.arrow α = HoArrow.ofEdge
      (((W.map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋1⦌)).app (op ⦋0⦌) kV))
    (hB : HoPoint.arrow B = HoArrow.ofEdge
      (((W.map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋1⦌)).app (op ⦋0⦌) kV)) :
    HoPoint.arrow
      (paste hW (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 3)
          (by decide) (by decide) (by decide) (by decide)
          (hW.face _ (IsPinned.levelMap_δ_two P 0 1 2) (IsPinned.levelMap_δ_two L 0 1 3) w)
          (hW.face _ (IsPinned.levelMap_δ_zero P (by decide) (by decide))
            (IsPinned.levelMap_δ_zero L (by decide) (by decide)) w) ≫
        paste hW (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 1) (k' := 2)
          (by decide) (by decide) (by decide) (by decide) α B) =
      HoArrow.ofEdge (((W _⦋1⦌).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) kT) := by
  rw [paste_eq_face hW w rfl rfl, paste_eq_face hW wV
    (HoPoint.arrow_injective ((arrow_face_of_eq hW _ _ _ hwV).trans hα.symm))
    (HoPoint.arrow_injective ((arrow_face_of_eq hW _ _ _ hwV).trans hB.symm))]
  refine HoArrow.IsComposite.unique (hW.segal 1) ?_ (HoArrow.isComposite_of_triangle kT)
  exact (congrArg₂ (fun u v => HoArrow.IsComposite u v _)
    ((arrow_face_of_eq hW _ _ _ hw).trans (congrArg HoArrow.ofEdge hTl.symm))
    ((arrow_face_of_eq hW _ _ _ hwV).trans (congrArg HoArrow.ofEdge hTu.symm))).mp
    (HoPoint.isComposite_arrow _ _)

end Slabs

/-- Pins over old data: a lifted lower slab with the middle level, pins of the columns which extend
it, and the top. -/
structure OldPins (o : (mapSpace (Local.part Local.pairOld).toDiagram Z) _⦋0⦌) where
  /-- The middle level. -/
  middle : levelPoint (pinned (diagramCells Z)) 3
  /-- The bottom. -/
  bottom : levelPoint (pinned (diagramCells Z)) 2
  /-- The top. -/
  top : levelPoint (pinned (diagramCells Z)) 2
  /-- The lower slab. -/
  lower : ((pinned (diagramCells Z) _⦋2⦌) _⦋1⦌) _⦋0⦌
  /-- The leftmost column. -/
  left : ((pinned (diagramCells Z) _⦋0⦌) _⦋2⦌) _⦋0⦌
  /-- The rightmost column. -/
  right : ((pinned (diagramCells Z) _⦋0⦌) _⦋2⦌) _⦋0⦌
  /-- The column of the upper cut. -/
  cut : ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌
  ι_middle : mapPoint (pinnedι (diagramCells Z)) middle = oldMiddle o
  ι_lower : (((pinnedι (diagramCells Z)).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) lower =
    oldLowerSlab o
  lower_source : edgeSource (pinned (diagramCells Z) _⦋2⦌) lower =
    triangleOf (pinned (diagramCells Z)) bottom 0 1 2
  lower_target : edgeTarget (pinned (diagramCells Z) _⦋2⦌) lower =
    triangleOf (pinned (diagramCells Z)) middle 0 1 3
  left_lower : ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌)
    left = (vertexApp (pinned (diagramCells Z)) (op ⦋2⦌) (op ⦋1⦌) (0 : Fin 3)).app (op ⦋0⦌) lower
  right_lower : ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.δ (2 : Fin 3)).op).app
    (op ⦋0⦌) right =
      (vertexApp (pinned (diagramCells Z)) (op ⦋2⦌) (op ⦋1⦌) (2 : Fin 3)).app (op ⦋0⦌) lower
  cut_middle : ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋0⦌)
    cut = levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) middle
  ι_left : (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋2⦌)).app (op ⦋0⦌) left =
    cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (𝟙 ⦋2⦌)
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))
  ι_right : (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋2⦌)).app (op ⦋0⦌) right =
    cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (𝟙 ⦋2⦌)
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))
  ι_cut : (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) cut =
    cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))
  ι_top : mapPoint (pinnedι (diagramCells Z)) top =
    cellValue o (SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem_old_level _ _)
  top_vertex : ∀ u, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ u) top =
    ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)
      (upperColumns left right cut u)

section

variable (hF : Canon.IsInjectivelyFibrant Z)
  (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  {o : (mapSpace (Local.part Local.pairOld).toDiagram Z) _⦋0⦌}

include hF hZ in
/-- A lift of the lower slab extends to pins over the old data. -/
theorem exists_oldPins {L : levelPoint (pinned (diagramCells Z)) 3}
    {P : levelPoint (pinned (diagramCells Z)) 2}
    {k : ((pinned (diagramCells Z) _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hL : mapPoint (pinnedι (diagramCells Z)) L = oldMiddle o)
    (hk : (((pinnedι (diagramCells Z)).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = oldLowerSlab o)
    (hs : edgeSource (pinned (diagramCells Z) _⦋2⦌) k =
      triangleOf (pinned (diagramCells Z)) P 0 1 2)
    (ht : edgeTarget (pinned (diagramCells Z) _⦋2⦌) k =
      triangleOf (pinned (diagramCells Z)) L 0 1 3) :
    ∃ p : OldPins o, p.middle = L ∧ p.bottom = P ∧ p.lower = k := by
  let Y := diagramCells Z
  let κ := fun (u : Fin 3) => (vertexApp (pinned Y) (op ⦋2⦌) (op ⦋1⦌) u).app (op ⦋0⦌) k
  have hκ : ∀ u, (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (κ u) =
      cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![0, 1, 3] u)) (SimplexCategory.δ (2 : Fin 3))
        (pairFace_mem_old (pairFace_mem (by revert u; decide) (by revert u; decide))
          (by revert u; decide) (by revert u; decide) (by revert u; decide)) := fun u => by
    refine (pinnedι_fstMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ u) k).trans ?_
    rw [hk, oldLowerSlab]
    refine (map_fst_cellValue o (SimplexCategory.const ⦋0⦌ ⦋2⦌ u)
      (h' := pairFace_mem_old (pairFace_mem (by revert u; decide) (by revert u; decide))
        (by revert u; decide) (by revert u; decide) (by revert u; decide))).trans ?_
    exact cellValue_congr o (by revert u; decide) rfl
  obtain ⟨c₀, hc₀, hc₀'⟩ := exists_pinned_column (Y := Y) (SimplexCategory.δ (2 : Fin 3))
    (rlp_map_column hF hZ _ (by decide))
    (cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (𝟙 ⦋2⦌)
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))
    (κ 0) ((hκ 0).trans ((map_snd_cellValue o (SimplexCategory.δ (2 : Fin 3))
      (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
        (by decide))).trans (cellValue_congr o rfl (Category.comp_id _))).symm)
  obtain ⟨c₃, hc₃, hc₃'⟩ := exists_pinned_column (Y := Y) (SimplexCategory.δ (2 : Fin 3))
    (rlp_map_column hF hZ _ (by decide))
    (cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (𝟙 ⦋2⦌)
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))
    (κ 2) ((hκ 2).trans ((map_snd_cellValue o (SimplexCategory.δ (2 : Fin 3))
      (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
        (by decide))).trans (cellValue_congr o rfl (Category.comp_id _))).symm)
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_pinned_column (Y := Y) (SimplexCategory.δ (1 : Fin 2))
    (rlp_map_column hF hZ _ (by decide))
    (cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))
    (levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) L) (by
      refine (levelMap_mapPoint (pinnedι Y) _ L).symm.trans ((congrArg (levelMap _) hL).trans ?_)
      exact (map_fst_cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2)
        (h' := pairFace_mem_old_level _ _)).trans ((cellValue_congr o (Category.comp_id _)
          (by decide)).trans (map_snd_cellValue o (SimplexCategory.δ (1 : Fin 2))
            (h' := pairFace_mem_old_level _ _)).symm))
  obtain ⟨Q, hQ, hQ'⟩ := exists_pinned_point (Y := Y)
    (cellValue o (SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem_old_level _ _))
    (fun u => ((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)
      (upperColumns c₀ c₃ c₂ u))
    fun u => by
      refine (pinnedι_sndMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) _).trans ?_
      refine Eq.trans ?_ (map_fst_cellValue o (SimplexCategory.const ⦋0⦌ ⦋2⦌ u)
        (h' := pairFace_mem_old_level _ _)).symm
      fin_cases u
      · refine (congrArg _ ((pinnedι_sndMap (SimplexCategory.δ (0 : Fin 3)) c₀).trans
          ((congrArg _ hc₀).trans (map_snd_cellValue o _ (h' := pairFace_mem_old
            (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))))).trans ?_
        exact (map_snd_cellValue o _ (h' := pairFace_mem_old_level _ _)).trans
          (cellValue_congr o (by decide) (by decide))
      · refine (congrArg _ hc₂).trans ?_
        exact (map_snd_cellValue o _ (h' := pairFace_mem_old_level _ _)).trans
          (cellValue_congr o (by decide) (by decide))
      · refine (congrArg _ ((pinnedι_sndMap (SimplexCategory.δ (0 : Fin 3)) c₃).trans
          ((congrArg _ hc₃).trans (map_snd_cellValue o _ (h' := pairFace_mem_old
            (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))))).trans ?_
        exact (map_snd_cellValue o _ (h' := pairFace_mem_old_level _ _)).trans
          (cellValue_congr o (by decide) (by decide))
  exact ⟨⟨L, P, Q, k, c₀, c₃, c₂, hL, hk, hs, ht, hc₀', hc₃', hc₂', hc₀, hc₃, hc₂, hQ, hQ'⟩,
    rfl, rfl, rfl⟩

end

namespace OldPins

variable {o : (mapSpace (Local.part Local.pairOld).toDiagram Z) _⦋0⦌} (p : OldPins o)

/-- The columns of the upper slab. -/
noncomputable abbrev upper : Fin 3 → ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌ :=
  upperColumns p.left p.right p.cut

/-- Faces of faces of a column. -/
theorem map_map_column (c : ((pinned (diagramCells Z) _⦋0⦌) _⦋2⦌) _⦋0⦌) {b b' : ℕ}
    (θ : ⦋b⦌ ⟶ ⦋b'⦌) (θ' : ⦋b'⦌ ⟶ ⦋2⦌) :
    ((pinned (diagramCells Z) _⦋0⦌).map θ.op).app (op ⦋0⦌)
        (((pinned (diagramCells Z) _⦋0⦌).map θ'.op).app (op ⦋0⦌) c) =
      ((pinned (diagramCells Z) _⦋0⦌).map (θ ≫ θ').op).app (op ⦋0⦌) c := by
  rw [op_comp, Functor.map_comp]
  rfl

/-- The images of the columns of the upper slab. -/
theorem ι_upper (u : Fin 3) :
    (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (p.upper u) =
      cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![0, 2, 3] u)) (SimplexCategory.δ (0 : Fin 3))
        (pairFace_mem_old (pairFace_mem (by revert u; decide) (by revert u; decide))
          (by revert u; decide) (by revert u; decide) (by revert u; decide)) := by
  fin_cases u
  · refine (pinnedι_sndMap (SimplexCategory.δ (0 : Fin 3)) p.left).trans ?_
    rw [p.ι_left]
    exact (map_snd_cellValue o _ (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide))
      (by decide) (by decide) (by decide))).trans (cellValue_congr o rfl (Category.comp_id _))
  · exact p.ι_cut
  · refine (pinnedι_sndMap (SimplexCategory.δ (0 : Fin 3)) p.right).trans ?_
    rw [p.ι_right]
    exact (map_snd_cellValue o _ (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide))
      (by decide) (by decide) (by decide))).trans (cellValue_congr o rfl (Category.comp_id _))

/-- The upper ends of the columns of the lower slab. -/
theorem lower_column_one (u : Fin 3) :
    ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)
        ((vertexApp (pinned (diagramCells Z)) (op ⦋2⦌) (op ⦋1⦌) u).app (op ⦋0⦌) p.lower) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![0, 1, 3] u)) p.middle :=
  (vertexApp_sndMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) u p.lower).symm.trans
    ((congrArg (levelMap _) p.lower_target).trans
      (IsPinned.levelMap_levelMap (by revert u; decide) p.middle))

/-- The lower ends of the columns of the lower slab. -/
theorem lower_column_zero (u : Fin 3) :
    ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)
        ((vertexApp (pinned (diagramCells Z)) (op ⦋2⦌) (op ⦋1⦌) u).app (op ⦋0⦌) p.lower) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ u) p.bottom :=
  (vertexApp_sndMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) u p.lower).symm.trans
    ((congrArg (levelMap _) p.lower_source).trans
      (IsPinned.levelMap_levelMap (by revert u; decide) p.bottom))

/-- The lower ends of the columns of the upper slab. -/
theorem upper_zero (u : Fin 3) :
    ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)
      (p.upper u) = levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![0, 2, 3] u)) p.middle := by
  fin_cases u
  · refine (map_map_column _ _ _).trans (Eq.trans ?_ ((congrArg _ p.left_lower).trans
      (p.lower_column_one 0)))
    rw [map_map_column]
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋2⦌ =>
      ((pinned (diagramCells Z) _⦋0⦌).map θ.op).app (op ⦋0⦌) p.left) (by decide)
  · rw [← (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)]
    exact p.cut_middle
  · refine (map_map_column _ _ _).trans (Eq.trans ?_ ((congrArg _ p.right_lower).trans
      (p.lower_column_one 2)))
    rw [map_map_column]
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋2⦌ =>
      ((pinned (diagramCells Z) _⦋0⦌).map θ.op).app (op ⦋0⦌) p.right) (by decide)

/-- The columns of the upper left box. -/
noncomputable abbrev boxColumns : Fin 2 → ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌ :=
  ![p.upper 0, p.upper 1]

/-- The columns of the long box. -/
noncomputable abbrev longColumns : Fin 2 → ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌ :=
  ![((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) p.left,
    ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) p.right]

/-- The rows of the upper left box. -/
noncomputable abbrev boxRows : Fin 2 → levelPoint (pinned (diagramCells Z)) 1 :=
  ![edgeOf (pinned (diagramCells Z)) p.middle 0 2, edgeOf (pinned (diagramCells Z)) p.top 0 1]

/-- The rows of the long box. -/
noncomputable abbrev longRows : Fin 2 → levelPoint (pinned (diagramCells Z)) 1 :=
  ![edgeOf (pinned (diagramCells Z)) p.bottom 0 2, edgeOf (pinned (diagramCells Z)) p.top 0 2]

/-- The images of the columns of the long box. -/
theorem ι_longColumns (v : Fin 2) :
    (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (p.longColumns v) =
      cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![0, 3] v)) (SimplexCategory.δ (1 : Fin 3))
        (pairFace_mem_old (pairFace_mem (by revert v; decide) (by revert v; decide))
          (by revert v; decide) (by revert v; decide) (by revert v; decide)) := by
  fin_cases v
  · refine (pinnedι_sndMap (SimplexCategory.δ (1 : Fin 3)) p.left).trans ?_
    rw [p.ι_left]
    exact (map_snd_cellValue o _ (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide))
      (by decide) (by decide) (by decide))).trans (cellValue_congr o rfl (Category.comp_id _))
  · refine (pinnedι_sndMap (SimplexCategory.δ (1 : Fin 3)) p.right).trans ?_
    rw [p.ι_right]
    exact (map_snd_cellValue o _ (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide))
      (by decide) (by decide) (by decide))).trans (cellValue_congr o rfl (Category.comp_id _))

/-- The images of the rows of the upper left box. -/
theorem ι_boxRows (i : Fin 2) :
    mapPoint (pinnedι (diagramCells Z)) (p.boxRows i) =
      cellValue o boxEdge₂ (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![1, 2] i))
        (pairFace_mem_old_level _ _) := by
  fin_cases i
  · refine (IsPinned.mapPoint_edgeOf _ p.middle 0 2).trans
      ((congrArg (edgeOf _ · 0 2) p.ι_middle).trans ?_)
    exact (map_fst_cellValue o (SimplexCategory.mkOfLe (n := 3) 0 (0 ⊔ 2) le_sup_left)
      (h' := pairFace_mem_old_level _ _)).trans (cellValue_congr o (by decide) rfl)
  · refine (IsPinned.mapPoint_edgeOf _ p.top 0 1).trans
      ((congrArg (edgeOf _ · 0 1) p.ι_top).trans ?_)
    exact (map_fst_cellValue o (SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 1) le_sup_left)
      (h' := pairFace_mem_old_level _ _)).trans (cellValue_congr o (by decide) rfl)

/-- The images of the rows of the long box. -/
theorem ι_longRows (i : Fin 2) :
    mapPoint (pinnedι (diagramCells Z)) (p.longRows i) =
      cellValue o boxEdge₃ (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i))
        (pairFace_mem_old_level _ _) := by
  fin_cases i
  · refine (congrArg (mapPoint (pinnedι (diagramCells Z))) ((IsPinned.levelMap_δ_one p.bottom
      (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)).symm.trans
        (congrArg (levelMap _) p.lower_source.symm))).trans ?_
    refine (levelMap_mapPoint _ _ _).symm.trans ((congrArg (levelMap _)
      ((pinnedι_sndMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) p.lower).trans
        ((congrArg _ p.ι_lower).trans
        (map_snd_cellValue o _ (h' := pairFace_mem_old_level _ _))))).trans ?_)
    exact (map_fst_cellValue o (SimplexCategory.δ (1 : Fin 3))
      (h' := pairFace_mem_old_level _ _)).trans (cellValue_congr o (by decide) (by decide))
  · refine (IsPinned.mapPoint_edgeOf _ p.top 0 2).trans
      ((congrArg (edgeOf _ · 0 2) p.ι_top).trans ?_)
    exact (map_fst_cellValue o (SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 2) le_sup_left)
      (h' := pairFace_mem_old_level _ _)).trans (cellValue_congr o (by decide) rfl)

/-- The corners of the upper left box. -/
theorem boxCorner (i v : Fin 2) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (p.boxRows i) =
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
        (p.boxColumns v) := by
  fin_cases i <;> fin_cases v
  · exact (IsPinned.levelMap_levelMap (by decide) p.middle).trans (p.upper_zero 0).symm
  · exact (IsPinned.levelMap_levelMap (by decide) p.middle).trans (p.upper_zero 1).symm
  · exact (IsPinned.levelMap_levelMap (by decide) p.top).trans (p.top_vertex 0)
  · exact (IsPinned.levelMap_levelMap (by decide) p.top).trans (p.top_vertex 1)

/-- The corners of the long box. -/
theorem longCorner (i v : Fin 2) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (p.longRows i) =
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
        (p.longColumns v) := by
  have h : ∀ {c : ((pinned (diagramCells Z) _⦋0⦌) _⦋2⦌) _⦋0⦌} {κ up}
      (_ : ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌) c
        = κ) (_ : ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.δ (0 : Fin 3)).op).app
          (op ⦋0⦌) c = up),
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)
          (((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) c) =
        ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) κ ∧
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)
          (((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) c) =
        ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)
          up := by
    rintro c _ _ rfl rfl
    rw [map_map_column, map_map_column, map_map_column, map_map_column]
    exact ⟨congrArg (fun θ : ⦋0⦌ ⟶ ⦋2⦌ => ((pinned (diagramCells Z) _⦋0⦌).map θ.op).app (op ⦋0⦌) c)
        (by decide),
      congrArg (fun θ : ⦋0⦌ ⟶ ⦋2⦌ => ((pinned (diagramCells Z) _⦋0⦌).map θ.op).app (op ⦋0⦌) c)
        (by decide)⟩
  fin_cases i <;> fin_cases v
  · exact (IsPinned.levelMap_levelMap (by decide) p.bottom).trans
      ((h p.left_lower rfl).1.trans (p.lower_column_zero 0)).symm
  · exact (IsPinned.levelMap_levelMap (by decide) p.bottom).trans
      ((h p.right_lower rfl).1.trans (p.lower_column_zero 2)).symm
  · exact (IsPinned.levelMap_levelMap (by decide) p.top).trans ((p.top_vertex 0).trans
      (h p.left_lower rfl).2.symm)
  · exact (IsPinned.levelMap_levelMap (by decide) p.top).trans ((p.top_vertex 2).trans
      (h p.right_lower rfl).2.symm)

/-- A grid over the upper slab with the pins of its columns starts at the middle level. -/
theorem upperGrid_source {n : ℕ} {θ : ⦋n⦌ ⟶ ⦋2⦌}
    {s : LowerSet (Local.Face 1 Local.pairIndex)}
    {y : (mapSpace (Local.part s).toDiagram Z) _⦋0⦌}
    {m : ((pinned (diagramCells Z) _⦋n⦌) _⦋1⦌) _⦋0⦌} {h}
    (hm : (((pinnedι (diagramCells Z)).app (op ⦋n⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) m =
      cellValue y (θ ≫ SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide))
        (SimplexCategory.δ (0 : Fin 3)) h)
    (hv : ∀ v, (vertexApp (pinned (diagramCells Z)) (op ⦋n⦌) (op ⦋1⦌) v).app (op ⦋0⦌) m =
      p.upper (θ.toOrderHom v)) (hs : ∀ {α : ⦋n⦌ ⟶ ⦋3⦌} {β : ⦋0⦌ ⟶ ⦋2⦌},
        Local.face (d := Local.Index.mk 1 (cellIndex n 0)) (pairFace α β) ∈ s)
    (hy : ∀ {α : ⦋n⦌ ⟶ ⦋3⦌} {β : ⦋0⦌ ⟶ ⦋2⦌},
      cellValue y α β hs = cellValue o α β (pairFace_mem_old_level α β)) :
    edgeSource (pinned (diagramCells Z) _⦋n⦌) m =
      levelMap θ (triangleOf (pinned (diagramCells Z)) p.middle 0 2 3) := by
  refine end_eq_of_columns 0 ?_ fun v => ?_
  · rw [hm]
    refine (map_snd_cellValue y _ (h' := hs)).trans (hy.trans (Eq.symm ?_))
    refine (levelMap_mapPoint _ θ _).symm.trans ((congrArg (levelMap θ)
      ((IsPinned.mapPoint_triangleOf _ p.middle 0 2 3).trans
        ((congrArg (triangleOf _ · 0 2 3) p.ι_middle).trans (map_fst_cellValue o
          (SimplexCategory.mkOfLeComp (n := 3) 0 (0 ⊔ 2) (0 ⊔ 2 ⊔ 3) le_sup_left le_sup_left)
          (h' := pairFace_mem_old_level _ _))))).trans ?_)
    exact (map_fst_cellValue o θ (h' := pairFace_mem_old_level _ _)).trans
      (cellValue_congr o (congrArg (θ ≫ ·) (by decide)) (by decide))
  · rw [hv, p.upper_zero]
    refine Eq.trans ?_ (vertexApp_fstMap θ v (triangleOf _ p.middle 0 2 3)).symm
    exact (IsPinned.levelMap_levelMap (by generalize θ.toOrderHom v = u; revert u; decide)
      p.middle).symm

/-- A grid over the upper slab with the pins of its columns ends at the top. -/
theorem upperGrid_target {n : ℕ} {θ : ⦋n⦌ ⟶ ⦋2⦌}
    {s : LowerSet (Local.Face 1 Local.pairIndex)}
    {y : (mapSpace (Local.part s).toDiagram Z) _⦋0⦌}
    {m : ((pinned (diagramCells Z) _⦋n⦌) _⦋1⦌) _⦋0⦌} {h}
    (hm : (((pinnedι (diagramCells Z)).app (op ⦋n⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) m =
      cellValue y (θ ≫ SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide))
        (SimplexCategory.δ (0 : Fin 3)) h)
    (hv : ∀ v, (vertexApp (pinned (diagramCells Z)) (op ⦋n⦌) (op ⦋1⦌) v).app (op ⦋0⦌) m =
      p.upper (θ.toOrderHom v)) (hs : ∀ {α : ⦋n⦌ ⟶ ⦋3⦌} {β : ⦋0⦌ ⟶ ⦋2⦌},
        Local.face (d := Local.Index.mk 1 (cellIndex n 0)) (pairFace α β) ∈ s)
    (hy : ∀ {α : ⦋n⦌ ⟶ ⦋3⦌} {β : ⦋0⦌ ⟶ ⦋2⦌},
      cellValue y α β hs = cellValue o α β (pairFace_mem_old_level α β)) :
    edgeTarget (pinned (diagramCells Z) _⦋n⦌) m = levelMap θ p.top := by
  refine end_eq_of_columns 1 ?_ fun v => ?_
  · rw [hm]
    refine (map_snd_cellValue y _ (h' := hs)).trans (hy.trans (Eq.symm ?_))
    refine (levelMap_mapPoint _ θ _).symm.trans ((congrArg (levelMap θ) p.ι_top).trans ?_)
    exact (map_fst_cellValue o θ (h' := pairFace_mem_old_level _ _)).trans
      (cellValue_congr o rfl (by decide))
  · rw [hv]
    exact ((vertexApp_fstMap θ v p.top).trans (p.top_vertex _)).symm

/-- The upper right box with the pins of its columns. -/
theorem exists_rightBox :
    ∃ kB : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌,
      (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) kB =
        cellValue o (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
          (SimplexCategory.δ (0 : Fin 3))
          (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
            (by decide)) ∧
      (∀ v, (vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) v).app (op ⦋0⦌) kB =
        p.upper ((SimplexCategory.δ (0 : Fin 3)).toOrderHom v)) ∧
      edgeSource (pinned (diagramCells Z) _⦋1⦌) kB = edgeOf (pinned (diagramCells Z)) p.middle 2 3 ∧
      edgeTarget (pinned (diagramCells Z) _⦋1⦌) kB =
        edgeOf (pinned (diagramCells Z)) p.top 1 2 := by
  obtain ⟨kB, hkB, hkB'⟩ := exists_pinned_grid (Y := diagramCells Z) (a := 1) (b := 1)
    (cellValue o (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))
    (fun v => p.upper ((SimplexCategory.δ (0 : Fin 3)).toOrderHom v)) fun v => by
      refine (p.ι_upper _).trans (Eq.symm ?_)
      exact (map_fst_cellValue o (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
        (h' := pairFace_mem_old (pairFace_mem (by revert v; decide) (by revert v; decide))
          (by revert v; decide) (by revert v; decide) (by revert v; decide))).trans
          (cellValue_congr o (by revert v; decide) rfl)
  have hm := hkB.trans (cellValue_congr o (α' := SimplexCategory.δ (0 : Fin 3) ≫
    SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide)) (by decide) rfl
    (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
      (by decide)))
  exact ⟨kB, hkB, hkB',
    (p.upperGrid_source hm hkB' (pairFace_mem_old_level _ _) rfl).trans
      (IsPinned.levelMap_δ_zero p.middle (by decide) (by decide)),
    (p.upperGrid_target hm hkB' (pairFace_mem_old_level _ _) rfl).trans
      (congrArg (levelMap · p.top) (by decide))⟩

end OldPins

/-- The identity operator fixes the points. -/
theorem levelMap_id {W : SimplicialObject (SimplicialObject SSet.{0})} {a : ℕ}
  (x : levelPoint W a) :
    levelMap (𝟙 ⦋a⦌) x = x := by
  show ((W.map (𝟙 (⦋a⦌ : SimplexCategory)).op).app (op ⦋0⦌)).app (op ⦋0⦌) x = x
  rw [op_id, W.map_id]
  rfl

namespace OldPins

variable {o : (mapSpace (Local.part Local.pairOld).toDiagram Z) _⦋0⦌} (p : OldPins o)

/-- Over an extension, the two boxes with their pins and the two slabs composing to the long
box. -/
theorem exists_lifts {y : (mapSpace (Local.part Local.pairRegion).toDiagram Z) _⦋0⦌}
    (hy : ((mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.pairLong_le)) Z ≫
      mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.pairOld_le_long)) Z).app
        (op ⦋0⦌)) y = o) :
    ∃ (kV : ((pinned (diagramCells Z) _⦋2⦌) _⦋1⦌) _⦋0⦌)
      (kT : ((pinned (diagramCells Z) _⦋1⦌) _⦋2⦌) _⦋0⦌),
      (((pinnedι (diagramCells Z)).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) kV =
        cellValue y (SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide))
          (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide)) ∧
      (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋2⦌)).app (op ⦋0⦌) kT =
        cellValue y boxEdge₃ (𝟙 ⦋2⦌) (pairFace_mem (by decide) (by decide)) ∧
      (∀ v, (vertexApp (pinned (diagramCells Z)) (op ⦋2⦌) (op ⦋1⦌) v).app (op ⦋0⦌) kV =
        p.upper v) ∧
      (∀ v, (vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋2⦌) v).app (op ⦋0⦌) kT =
        ![p.left, p.right] v) ∧
      edgeSource (pinned (diagramCells Z) _⦋2⦌) kV =
        triangleOf (pinned (diagramCells Z)) p.middle 0 2 3 ∧
      edgeTarget (pinned (diagramCells Z) _⦋2⦌) kV = p.top ∧
      ((pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌) kT =
        (((pinned (diagramCells Z)).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋1⦌)).app
          (op ⦋0⦌) p.lower ∧
      ((pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) kT =
        (((pinned (diagramCells Z)).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋1⦌)).app
          (op ⦋0⦌) kV := by
  subst hy
  obtain ⟨kV, hkV, hkV'⟩ := exists_pinned_grid (Y := diagramCells Z) (a := 2) (b := 1)
    (cellValue y (SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide))
      (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide))) p.upper fun v => by
      refine (p.ι_upper v).trans (Eq.symm ?_)
      exact (map_fst_cellValue y (SimplexCategory.const ⦋0⦌ ⦋2⦌ v)
        (h' := pairFace_mem (by revert v; decide) (by revert v; decide))).trans
        (cellValue_congr y (by revert v; decide) rfl)
  obtain ⟨kT, hkT, hkT'⟩ := exists_pinned_grid (Y := diagramCells Z) (a := 1) (b := 2)
    (cellValue y boxEdge₃ (𝟙 ⦋2⦌) (pairFace_mem (by decide) (by decide))) ![p.left, p.right]
    fun v => by
      refine Eq.trans ?_ (map_fst_cellValue y (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
        (h' := pairFace_mem (by revert v; decide) (by revert v; decide))).symm
      fin_cases v
      · exact p.ι_left.trans (cellValue_congr y (by decide) rfl
          (h' := pairFace_mem (by decide) (by decide)))
      · exact p.ι_right.trans (cellValue_congr y (by decide) rfl
          (h' := pairFace_mem (by decide) (by decide)))
  have hm := hkV.trans (cellValue_congr y (Category.id_comp _).symm rfl
    (h' := pairFace_mem (by decide) (by decide)))
  have hlev : ∀ {a : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋0⦌ ⟶ ⦋2⦌},
      Local.face (d := Local.Index.mk 1 (cellIndex a 0)) (pairFace α β) ∈ Local.pairRegion :=
    (pairFace_mem_old_level _ _).1.1.1
  refine ⟨kV, kT, hkV, hkT, hkV', hkT', ?_, ?_, ?_, ?_⟩
  · exact (p.upperGrid_source hm hkV' hlev rfl).trans (levelMap_id _)
  · exact (p.upperGrid_target hm hkV' hlev rfl).trans (levelMap_id _)
  · refine pinned_grid_ext ?_ fun v => ?_
    · rw [pinnedι_sndMap, hkT, pinnedι_fstMap, p.ι_lower]
      exact (map_snd_cellValue y (a := 1) (b := 2) _
        (h' := pairFace_mem (by decide) (by decide))).trans
        ((cellValue_congr y (α' := SimplexCategory.δ (1 : Fin 3) ≫
            SimplexCategory.mkOfLeComp (n := 3) 0 1 3 (by decide) (by decide)) (by decide)
          (Category.comp_id _) (h' := pairFace_mem (by decide) (by decide))).trans
          (map_fst_cellValue y (SimplexCategory.δ (1 : Fin 3))
            (α := SimplexCategory.mkOfLeComp (n := 3) 0 1 3 (by decide) (by decide))
            (h := pairFace_mem (by decide) (by decide))).symm)
    · rw [vertexApp_sndMap, hkT', vertexApp_fstMap]
      fin_cases v
      exacts [p.left_lower, p.right_lower]
  · refine pinned_grid_ext ?_ fun v => ?_
    · rw [pinnedι_sndMap, hkT, pinnedι_fstMap, hkV]
      exact (map_snd_cellValue y _ (h' := pairFace_mem (by decide) (by decide))).trans
        ((cellValue_congr y (by decide) (Category.comp_id _)
          (h' := pairFace_mem (by decide) (by decide))).trans (map_fst_cellValue y
            (SimplexCategory.δ (1 : Fin 3)) (h := pairFace_mem (by decide) (by decide))).symm)
    · rw [vertexApp_sndMap, hkT', vertexApp_fstMap, hkV']
      fin_cases v <;> rfl

/-- The first vertices of the middle and of the top have one mark. -/
theorem markAt_top (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    markAt (pinnedMark (diagramCells Z)) p.top 0 =
      markAt (pinnedMark (diagramCells Z)) p.middle 0 := by
  let h := isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
  obtain ⟨c, -⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 0)
    (HoArrow.ofEdge (p.upper 0))
    (p := ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) p.middle⟩)
    (q := ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) p.top⟩) (p.upper_zero 0)
    (p.top_vertex 0).symm
  exact (IsMarked.mark_eq_of_π₀_eq _ (h.π₀_eq_of_cell c)).symm

/-- The upper right box is the last box of the upper slab over an extension. -/
theorem rightBox_eq {y : (mapSpace (Local.part Local.pairRegion).toDiagram Z) _⦋0⦌}
    (hy : ((mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.pairLong_le)) Z ≫
      mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.pairOld_le_long)) Z).app
        (op ⦋0⦌)) y = o)
    {kB : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {kV : ((pinned (diagramCells Z) _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hkB : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) kB =
      cellValue o (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
        (SimplexCategory.δ (0 : Fin 3))
        (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
          (by decide)))
    (hkB' : ∀ v, (vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) v).app (op ⦋0⦌) kB =
      p.upper ((SimplexCategory.δ (0 : Fin 3)).toOrderHom v))
    (hV : (((pinnedι (diagramCells Z)).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) kV =
      cellValue y (SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide))
        (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide)))
    (hV' : ∀ v, (vertexApp (pinned (diagramCells Z)) (op ⦋2⦌) (op ⦋1⦌) v).app (op ⦋0⦌) kV =
      p.upper v) :
    kB = (((pinned (diagramCells Z)).map (SimplexCategory.δ (0 : Fin 3)).op).app
      (op ⦋1⦌)).app (op ⦋0⦌) kV := by
  subst hy
  refine pinned_grid_ext ?_ fun v => ?_
  · rw [hkB, pinnedι_fstMap, hV]
    exact ((map_fst_cellValue y (SimplexCategory.δ (0 : Fin 3))
      (h' := pairFace_mem (by decide) (by decide))).trans
      (cellValue_congr y (by decide) rfl (h' := pairFace_mem (by decide) (by decide)))).symm
  · rw [hkB', vertexApp_fstMap, hV']

end OldPins

/-- **The long box is the upper left box pasted with a unit.**  For old data forming a unit
configuration there are pins of the columns and the rows of the two boxes, and a bijection between
their cells, carrying the cell of the pinned upper left box of an extension to that of its pinned
long box. -/
theorem IsUnitConfiguration.exists_bijective_boxCell (hF : Canon.IsInjectivelyFibrant Z)
    {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
    {o : (mapSpace (Local.part Local.pairOld).toDiagram Z) _⦋0⦌} (ho : IsUnitConfiguration o hZ) :
    ∃ (cU cL : Fin 2 → ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌)
      (pU pL : Fin 2 → levelPoint (pinned (diagramCells Z)) 1)
      (Φ : (isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
          (isSegalSpace_cells_column hZ (1 : ℕ))).Cell (pU 0) (pU 1) →
        (isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
          (isSegalSpace_cells_column hZ (1 : ℕ))).Cell (pL 0) (pL 1)),
      Function.Bijective Φ ∧
      (∀ v, (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (cU v) =
        cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![0, 2] v)) (SimplexCategory.δ (0 : Fin 3))
          (pairFace_mem_old (pairFace_mem (by revert v; decide) (by revert v; decide))
            (by revert v; decide) (by revert v; decide) (by revert v; decide))) ∧
      (∀ v, (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (cL v) =
        cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![0, 3] v)) (SimplexCategory.δ (1 : Fin 3))
          (pairFace_mem_old (pairFace_mem (by revert v; decide) (by revert v; decide))
            (by revert v; decide) (by revert v; decide) (by revert v; decide))) ∧
      (∀ i, mapPoint (pinnedι (diagramCells Z)) (pU i) =
        cellValue o boxEdge₂ (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![1, 2] i))
          (pairFace_mem_old_level _ _)) ∧
      (∀ i, mapPoint (pinnedι (diagramCells Z)) (pL i) =
        cellValue o boxEdge₃ (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i))
          (pairFace_mem_old_level _ _)) ∧
      (∀ i v, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (pU i) =
        ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
          (cU v)) ∧
      (∀ i v, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (pL i) =
        ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
          (cL v)) ∧
      ∀ y : (mapSpace (Local.part Local.pairRegion).toDiagram Z) _⦋0⦌,
        ((mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.pairLong_le)) Z ≫
          mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.pairOld_le_long)) Z).app
            (op ⦋0⦌)) y = o →
        ∃ kU kL : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌,
          (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) kU =
            cellValue y boxEdge₂ (SimplexCategory.δ (0 : Fin 3))
              (pairFace_mem (by decide) (by decide)) ∧
          (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) kL =
            cellValue y boxEdge₃ (SimplexCategory.δ (1 : Fin 3))
              (pairFace_mem (by decide) (by decide)) ∧
          (∀ v, (vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) v).app (op ⦋0⦌) kU =
            cU v) ∧
          (∀ v, (vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) v).app (op ⦋0⦌) kL =
            cL v) ∧
          edgeSource (pinned (diagramCells Z) _⦋1⦌) kU = pU 0 ∧
          edgeTarget (pinned (diagramCells Z) _⦋1⦌) kU = pU 1 ∧
          edgeSource (pinned (diagramCells Z) _⦋1⦌) kL = pL 0 ∧
          edgeTarget (pinned (diagramCells Z) _⦋1⦌) kL = pL 1 ∧
          ∀ α, HoPoint.arrow α = HoArrow.ofEdge kU → HoPoint.arrow (Φ α) = HoArrow.ofEdge kL := by
  obtain ⟨⟨L, P, k, w, a, b, f, g, i₁₂, i₂₃, φ, adj, hL, hk, hw, hi, hj, hφ, hA, hη⟩, hB⟩ := ho
  obtain ⟨p, rfl, rfl, rfl⟩ := exists_oldPins hF hZ hL hk (congrArg HoArrow.src hw).symm
    (congrArg HoArrow.tgt hw).symm
  have hrows := isSegalSpace_cells_row hZ (1 : ℕ)
  have hcols := isSegalSpace_cells_column hZ (1 : ℕ)
  let hW := (isMarked_pinned hrows hcols).isPinned
  obtain ⟨kB, hkB, hkB', hBs, hBt⟩ := p.exists_rightBox
  obtain ⟨B, hBarr⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1) (HoArrow.ofEdge kB)
    (p := ⟨edgeOf _ p.middle 2 3⟩) (q := ⟨edgeOf _ p.top 1 2⟩) hBs hBt
  have : IsIso B := isIso_of_isIso_image hrows hcols B (by
    rw [pinnedImage, hBarr, HoArrow.map_ofEdge, hkB]
    exact hB)
  have hmark := p.markAt_top hZ
  let A := hW.face _ (IsPinned.levelMap_δ_two p.bottom 0 1 2)
    (IsPinned.levelMap_δ_two p.middle 0 1 3) w
  let η₀ := hW.face _ (IsPinned.levelMap_δ_zero p.bottom (by decide) (by decide))
    (IsPinned.levelMap_δ_zero p.middle (by decide) (by decide)) w
  refine ⟨p.boxColumns, p.longColumns, p.boxRows, p.longRows,
    fun ε₀ => paste hW (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 3)
        (by decide) (by decide) (by decide) (by decide) A η₀ ≫
      paste hW (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 1) (k' := 2)
        (by decide) (by decide) (by decide) (by decide) ε₀ B,
    bijective_paste_unit_comp_paste hmark i₁₂ i₂₃ A η₀ B adj φ hη,
    fun v => by fin_cases v <;> [exact p.ι_upper 0; exact p.ι_upper 1], p.ι_longColumns,
    p.ι_boxRows, p.ι_longRows, p.boxCorner, p.longCorner, fun y hy => ?_⟩
  obtain ⟨kV, kT, hV, hT, hV', hT', hVs, hVt, hTl, hTu⟩ := p.exists_lifts hy
  obtain ⟨wV, hwV⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 2) (HoArrow.ofEdge kV)
    (p := ⟨triangleOf _ p.middle 0 2 3⟩) (q := ⟨triangleOf _ p.top 0 1 2⟩) hVs
    (hVt.trans (triangleOf_self p.top).symm)
  have hkBV := p.rightBox_eq hy hkB hkB' hV hV'
  subst hy
  let kU := (((pinned (diagramCells Z)).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋1⦌)).app
    (op ⦋0⦌) kV
  let kL := ((pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) kT
  have hUs : edgeSource (pinned (diagramCells Z) _⦋1⦌) kU = p.boxRows 0 :=
    (congrArg HoArrow.src (arrow_face_of_eq hW _ (IsPinned.levelMap_δ_two p.middle 0 2 3)
      (IsPinned.levelMap_δ_two p.top 0 1 2) hwV)).symm
  have hUt : edgeTarget (pinned (diagramCells Z) _⦋1⦌) kU = p.boxRows 1 :=
    (congrArg HoArrow.tgt (arrow_face_of_eq hW _ (IsPinned.levelMap_δ_two p.middle 0 2 3)
      (IsPinned.levelMap_δ_two p.top 0 1 2) hwV)).symm
  have hlong := fun α (hα : HoPoint.arrow α = HoArrow.ofEdge kU) =>
    arrow_paste_comp_paste hW hw hwV hTl hTu hα (hBarr.trans (congrArg HoArrow.ofEdge hkBV))
  obtain ⟨α, hα⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1) (HoArrow.ofEdge kU)
    (p := ⟨p.boxRows 0⟩) (q := ⟨p.boxRows 1⟩) hUs hUt
  refine ⟨kU, kL, ?_, ?_, fun v => ?_, fun v => ?_, hUs, hUt,
    (congrArg HoArrow.src (hlong α hα)).symm, (congrArg HoArrow.tgt (hlong α hα)).symm, hlong⟩
  · rw [pinnedι_fstMap, hV]
    exact (map_fst_cellValue y (SimplexCategory.δ (2 : Fin 3))
      (h' := pairFace_mem (by decide) (by decide))).trans
      (cellValue_congr y (by decide) rfl (h' := pairFace_mem (by decide) (by decide)))
  · rw [pinnedι_sndMap, hT]
    exact (map_snd_cellValue y (SimplexCategory.δ (1 : Fin 3))
      (h' := pairFace_mem (by decide) (by decide))).trans
      (cellValue_congr y rfl (Category.comp_id _) (h' := pairFace_mem (by decide) (by decide)))
  · rw [vertexApp_fstMap, hV']
    fin_cases v <;> rfl
  · rw [vertexApp_sndMap, hT']
    fin_cases v <;> rfl

end CobordismLow.DimensionTwo.DualPart
