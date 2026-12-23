/-
Pinned squares of members with an idle row.
-/
import Canon.FusionFieldTheory.Proofs.Extension.MemberPins
import Canon.FusionFieldTheory.Proofs.Extension.PinnedPoints
import Canon.FusionFieldTheory.Proofs.Extension.RowHead
import Canon.FusionFieldTheory.Proofs.Extension.RowIdle

/-!
# Pinned squares with an idle row

Let a row of a square of members lie in the component of a degenerate row. Then the square has
pins with one mark at all four vertices such that the pinned row is joined to a pinned degenerate
one. Such a row is isomorphic to the identity of its mark and the values on it are invertible.

## Main results

* `FusionFieldTheory.Extension.RowMembers.exists_idleSquare`: **pins with an idle row**.
* `FusionFieldTheory.Extension.RowMembers.nonempty_iso_id_of_idleRow`: idle rows are identities.
* `FusionFieldTheory.Extension.RowMembers.isIso_of_idleRow`: values on idle rows are invertible.
* `FusionFieldTheory.Extension.RowMembers.exists_π₀_mk_mark_eq`: marks of pinned rows are values.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (cellMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension.RowMembers

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {F : Local.Diagram 1} {φ : forgetLast ⋙ F ⟶ Z} (D : RowMembers φ 1)

/-- The degenerate rows at pinned vertices. -/
abbrev idleRow : D.Pins 0 0 ⟶ D.Pins 1 0 :=
  D.pinMap (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)

/-- A degenerate row stands still at its pin. -/
theorem fst_idleRow (x : (D.Pins 0 0) _⦋0⦌) :
    (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) (D.idleRow.app (op ⦋0⦌) x) =
      levelMap (SimplexCategory.σ (0 : Fin 1))
        ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) x) :=
  (D.fst_pinMap_app _ _ x).trans (congrArg (fun t ↦ t.app (op ⦋0⦌)
    (faceAt (SimplexCategory.σ (0 : Fin 1)) ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) x)))
      ((pinned (labelCells Z 1) _⦋1⦌).map_id (op ⦋0⦌)))

/-- Both ends of a degenerate row are its pin. -/
theorem levelMap_fst_idleRow (d : Fin 2) (x : (D.Pins 0 0) _⦋0⦌) :
    levelMap (SimplexCategory.δ d)
        ((pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) (D.idleRow.app (op ⦋0⦌) x)) =
      (pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) x :=
  (congrArg (levelMap _) (D.fst_idleRow x)).trans
    ((IsPinned.levelMap_levelMap (by fin_cases d <;> decide) _).trans (levelMap_const_self _))

include hZ in
/-- Pinned vertices in one component have one mark. -/
theorem markOf_eq_of_π₀_eq {x y : (D.Pins 0 0) _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    markOf (pinnedMark _) ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) x) =
      markOf (pinnedMark _) ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) y) := by
  have := D.kanComplex_pins hZ 0 0
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  let Γ := (pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋1⦌) γ.edge
  have hd : ∀ d : Fin 2, columnMark ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌)
      ((D.Pins 0 0).δ d γ.edge)) = columnMark Γ := fun d ↦
    (congrArg columnMark (SSet.δ_naturality_apply _ d γ.edge)).trans
      (columnMark_map (SimplexCategory.δ d) Γ)
  have h₁ := hd 1
  have h₀ := hd 0
  rw [γ.src_eq] at h₁
  rw [γ.tgt_eq] at h₀
  exact h₁.trans h₀.symm

include hZ in
/-- **A row joined to a degenerate one is the identity of its mark.** -/
theorem nonempty_iso_id_of_idleRow {r : (D.Pins 1 0) _⦋0⦌} {x : (D.Pins 0 0) _⦋0⦌}
    (h : SSet.π₀.mk r = SSet.π₀.mk (D.idleRow.app (op ⦋0⦌) x)) {a : LabelBicat hZ oneLabel}
    (ha : markOf (pinnedMark _) ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) x) = a.mark)
    {f : a ⟶ a} (hf : f.edge = (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) r) :
    Nonempty (f ≅ 𝟙 a) := by
  let p := (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) (D.idleRow.app (op ⦋0⦌) x)
  have hst := fun d ↦ D.levelMap_fst_idleRow d x
  let f₀ : a ⟶ a := ⟨p, (congrArg (markOf _) (hst 1)).trans ha,
    (congrArg (markOf _) (hst 0)).trans ha⟩
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq
    (hZ := (isMarked_label hZ oneLabel).isPinned.segal 1) (p := f.point) (q := f₀.point) (by
      have h' := congrArg (SSet.mapπ₀ (pullback.fst _ _ : D.Pins 1 0 ⟶ _)) h
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← hf] at h'
      exact h')
  exact ⟨isoOfCell i ≪≫ idleIso f₀ (x := (pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) x)
    (D.fst_idleRow x)⟩

section Values

variable {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}
  (hW : IsStrictBoundary φ W 1 h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)

include hW hu in
/-- **Values on rows joined to degenerate ones are invertible.** -/
theorem isIso_of_idleRow {r : (D.Pins 1 0) _⦋0⦌} {x : (D.Pins 0 0) _⦋0⦌}
    (h : SSet.π₀.mk r = SSet.π₀.mk (D.idleRow.app (op ⦋0⦌) x))
    {e a : LabelBicat hZ oneLabel} (hue : markOf (pinnedMark _) u = e.mark)
    (ha : markOf (pinnedMark _) ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) x) = a.mark)
    {P Q : e ⟶ a} {f : a ⟶ a}
    (hf : f.edge = (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) r) {V : P ≫ f ⟶ Q}
    (hV : IsRowValue W u ((D.curve 1).app (op ⦋0⦌) r) V) : IsIso V := by
  let v := D.idleRow.app (op ⦋0⦌) x
  let k := (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) v
  have hst := fun d ↦ D.levelMap_fst_idleRow d x
  let f₀ : a ⟶ a := ⟨k, (congrArg (markOf _) (hst 1)).trans ha,
    (congrArg (markOf _) (hst 0)).trans ha⟩
  have hκ : mapPoint (pinnedι _) f₀.edge =
      (curveCells φ 1 1 0).app (op ⦋0⦌) ((D.curve 1).app (op ⦋0⦌) v) := D.imageAt_fst v
  have hv : ∀ d : Fin 2, levelMap (SimplexCategory.δ d) k =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.rev d)) k := fun d ↦ by
    fin_cases d <;> exact congrArg (levelMap · k) (by decide)
  obtain ⟨P₀, hP₀⟩ := exists_isBoundary (e := e) (a := a) hW hu hue (x := startOf f₀.edge)
    ((congrArg (imageAt _) (hv 1)).trans (imageAt_vertex_of_row hκ 0)) f₀.start_eq
  obtain ⟨Q₀, hQ₀⟩ := exists_isBoundary (e := e) (a := a) hW hu hue (x := endOf f₀.edge)
    ((congrArg (imageAt _) (hv 0)).trans (imageAt_vertex_of_row hκ 1)) f₀.end_eq
  obtain ⟨V₀, hV₀⟩ := exists_isRowValue hW hu hκ hP₀ hQ₀
  have : IsIso V₀ := IsRowValue.isIso_of_idle (by rwa [curve_pinMap] at hV₀)
  obtain ⟨t⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := D.isSegalSpace_pins hZ 1 0)
    (p := ⟨v⟩) (q := ⟨r⟩) h.symm
  obtain ⟨wa, η, wb, -, -, -, he⟩ :=
    D.exists_value_natural hW hu hZ t.hom (R := f₀) (R' := f) rfl hf hV₀ hV
  have : IsIso (wa.hom ▷ f₀ ≫ P ◁ η.hom ≫ V) := he ▸ inferInstance
  have h' : IsIso (P ◁ η.hom ≫ V) := IsIso.of_isIso_comp_left (wa.hom ▷ f₀) _
  exact IsIso.of_isIso_comp_left (P ◁ η.hom) V

end Values

/-- **Pins with an idle row.** A square of members with a row in the component of a degenerate one
has pins with one mark such that the pinned row is joined to a pinned degenerate one. -/
theorem exists_idleSquare (hF : Canon.IsInjectivelyFibrant Z) (j : Fin 2)
    (g : (D.members.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌)
    (d : (D.members.obj (Local.Index.mk 1 (cellIndex 0 0))) _⦋0⦌)
    (h : SSet.π₀.mk ((D.members.map (cellMap 1 (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).app (op ⦋0⦌) g) =
      SSet.π₀.mk ((D.members.map (cellMap 1 (SimplexCategory.σ (0 : Fin 1))
        (𝟙 ⦋0⦌))).app (op ⦋0⦌) d))
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    ∃ (z : (D.Pins 1 1) _⦋0⦌) (x : (D.Pins 0 0) _⦋0⦌) (a : LabelBicat hZ oneLabel)
      (f₀ f₁ : a ⟶ a),
      (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z = g ∧
      SSet.π₀.mk ((D.squareRow j).app (op ⦋0⦌) z) = SSet.π₀.mk (D.idleRow.app (op ⦋0⦌) x) ∧
      markOf (pinnedMark _) ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) x) = a.mark ∧
      edgeSource (pinned (diagramCells Z) _⦋1⦌)
        ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = f₀.edge ∧
      edgeTarget (pinned (diagramCells Z) _⦋1⦌)
        ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = f₁.edge := by
  let Y := labelCells Z 1
  obtain ⟨x, -, hx⟩ := D.exists_pins (k := pinPoint ((D.value.app _).app (op ⦋0⦌) d)) (g := d)
    (mapPoint_pinnedι_pinPoint _)
  obtain ⟨r, hr, hxr⟩ := D.exists_pins_of_π₀_eq hZ (D.idleRow.app (op ⦋0⦌) x)
    ((congrArg SSet.π₀.mk ((D.snd_pinMap_app _ _ x).trans (congrArg _ hx))).trans h.symm)
  let pin := fun v : Fin 2 ↦ (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)).app (op ⦋0⦌) r
  have hpin : ∀ v, columnMark ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) (pin v)) =
      columnMark ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) x) := fun v ↦ by
    refine D.markOf_eq_of_π₀_eq (hZ := hZ) ((SSet.mapπ₀_mk _ r).symm.trans ((congrArg
      (SSet.mapπ₀ (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌))) hxr.symm).trans
        ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_))))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (D.pinMap_comp
      (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌))
      (op ⦋0⦌)) x).trans ?_
    rw [Category.comp_id, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), pinMap_id]
    rfl
  let U := (D.value.app _).app (op ⦋0⦌) g
  have hmap : ∀ {a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋1⦌) (θ' : ⦋b'⦌ ⟶ ⦋1⦌),
      (D.value.app _).app (op ⦋0⦌) ((D.members.map (cellMap 1 θ θ')).app (op ⦋0⦌) g) =
        rowAt (W := Y) θ' (faceAt θ U) := fun θ θ' ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (D.value.naturality (cellMap 1 θ θ'))
      (op ⦋0⦌)) g).trans (congrArg (fun k ↦ k.app (op ⦋0⦌) U) (labelCells_map θ θ').symm)
  have hc : ∀ v : Fin 2, imageAt (pinnedι Y)
      ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) (pin v)) =
        rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (columnAt v U) := fun v ↦ by
    refine ((D.imageAt_fst_eq_value (pin v)).trans (congrArg ((D.value.app _).app (op ⦋0⦌))
      ((D.snd_pinMap_app _ _ r).trans (congrArg _ hr)))).trans ?_
    refine (congrArg ((D.value.app _).app (op ⦋0⦌))
      (congrArg (fun k ↦ k.app (op ⦋0⦌) g) (D.members.map_comp
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))
        (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌))).symm)).trans ?_
    rw [cellMap_comp, Category.comp_id, Category.id_comp, hmap]
  choose col hcol hcol' using fun v ↦ exists_pinned_column (Y := Y)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
    (rlp_map_column hF hZ _ (Function.injective_of_subsingleton (α := Fin 1) _))
    (columnAt v U) ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) (pin v)) (hc v)
  obtain ⟨K, hK, hKv⟩ := exists_pinned_grid (Y := Y) U col hcol
  obtain ⟨z, hz, hz'⟩ := D.exists_pins (k := K) (g := g) hK
  have hrow : (D.squareRow j).app (op ⦋0⦌) z = r := by
    refine D.pins_ext ?_ ((D.snd_pinMap_app _ _ z).trans ((congrArg _ hz').trans hr.symm))
    rw [D.fst_pinMap_app, hz]
    refine pinned_grid_ext ?_ fun v ↦ ?_
    · refine (rowAt_imageAt (pinnedι Y) _ _).symm.trans ?_
      refine (congrArg (rowAt _) ((faceAt_imageAt (pinnedι Y) _ _).symm.trans
        (congrArg (faceAt _) hK))).trans ?_
      refine Eq.trans ?_ ((D.imageAt_fst_eq_value r).trans
        (congrArg ((D.value.app _).app (op ⦋0⦌)) hr)).symm
      exact (hmap _ _).symm
    · refine Eq.trans ?_ ((hcol' v).trans ?_)
      · refine (columnAt_rowAt _ v _).trans (congrArg (rowAt _) ?_)
        exact ((columnAt_faceAt _ v K).trans rfl).trans (hKv v)
      · exact (D.fst_pinMap_app _ _ r).trans (congrArg (fun t ↦ t.app (op ⦋0⦌)
          (faceAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
            ((pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) r)))
              ((pinned Y _⦋0⦌).map_id (op ⦋0⦌)))
  let a : LabelBicat hZ oneLabel :=
    ⟨markOf (pinnedMark _) ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) x)⟩
  have hmk : ∀ v : Fin 2, columnMark (columnAt v K) = a.mark := fun v ↦
    (congrArg columnMark (hKv v)).trans (((columnMark_rowAt _ (col v)).symm.trans
      (congrArg columnMark (hcol' v))).trans (hpin v))
  refine ⟨z, x, a, rowArr (C := Functor.curry.obj Z) (m := oneLabel) (a := a) (b := a) K 0
      (hmk 0) (hmk 1),
    rowArr (C := Functor.curry.obj Z) (m := oneLabel) (a := a) (b := a) K 1 (hmk 0) (hmk 1),
    hz', ?_, rfl, ?_, ?_⟩
  · rw [hrow]
    exact hxr.symm
  · rw [hz]
    rfl
  · rw [hz]
    rfl

/-- **The marks of pinned rows are values.** The mark at the start of an edge which is a pinned
row of members is in the component of the value at a point member. -/
theorem exists_π₀_mk_mark_eq {a b : LabelBicat hZ oneLabel} (f : a ⟶ b) (x : (D.Pins 1 0) _⦋0⦌)
    (hx : (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) x = f.edge) :
    ∃ d, SSet.π₀.mk a.mark =
      SSet.π₀.mk ((D.value.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) d) := by
  let y := (D.pinMap (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)).app (op ⦋0⦌) x
  have hy : (pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) y =
      levelMap (SimplexCategory.δ (1 : Fin 2)) f.edge :=
    ((D.fst_pinMap_app _ _ x).trans (congrArg (fun t ↦ t.app (op ⦋0⦌)
      (faceAt (SimplexCategory.δ (1 : Fin 2))
        ((pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) x)))
        ((pinned (labelCells Z 1) _⦋0⦌).map_id (op ⦋0⦌)))).trans
      (congrArg (levelMap (SimplexCategory.δ (1 : Fin 2))) hx)
  have h := (isMarked_label hZ oneLabel).π₀_eq_of_mark_eq
    (((congrArg (markOf _) hy).trans f.start_eq).trans (markOf_pinPoint a.mark).symm)
  refine ⟨(pullback.snd _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) y, ?_⟩
  exact ((congrArg SSet.π₀.mk (D.imageAt_fst_eq_value y)).symm.trans
    ((π₀_mk_app_eq (((pinnedι _).app (op ⦋0⦌)).app (op ⦋0⦌)) h).trans
      (congrArg SSet.π₀.mk (mapPoint_pinnedι_pinPoint a.mark)))).symm

end FusionFieldTheory.Extension.RowMembers
