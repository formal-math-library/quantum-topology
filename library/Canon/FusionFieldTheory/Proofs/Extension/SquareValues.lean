/-
Two different arrows between the values on the rows of a pinned square of members.
-/
import Canon.FusionFieldTheory.Proofs.Extension.MemberComponents

/-!
# Two different arrows across a square of members

A pinned square of members has curves as rows, so its rows have values, and the boundaries at the
lower ends of its columns are carried to those at the upper ends by the transport. So it makes
sense that two different arrows pass from the value on the lower row, read at the upper
boundaries, to the value on the upper row across the square. This depends on the pinned square
alone, and only on its component among the pinned squares of members.

## Main definitions

* `FusionFieldTheory.Extension.RowMembers.HasSquareTwoCells`: the property of a pinned square.

## Main results

* `FusionFieldTheory.Extension.RowMembers.exists_squareValues`: the values exist.
* `FusionFieldTheory.Extension.RowMembers.hasSquareTwoCells_iff`: any values compute it.
* `FusionFieldTheory.Extension.RowMembers.hasSquareTwoCells_iff_of_π₀_eq`: it depends on the
  component alone.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

namespace RowMembers

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {F : Local.Diagram 1} {φ : forgetLast ⋙ F ⟶ Z} (D : RowMembers φ 1)
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}

/-- The rows of pinned squares lie over their curves. -/
theorem fst_squareRow_curve (j : Fin 2) :
    pullback.fst _ _ ≫ (pinned (labelCells Z 1) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op ≫ ((pinnedι _).app (op ⦋1⦌)).app (op ⦋0⦌) =
      (D.squareRow j ≫ D.curve 1) ≫ curveCells φ 1 1 0 := by
  refine Eq.symm ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans ?_)
  refine ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (D.pinMap _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans (D.fst_pinnedι 1).symm)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (D.pinMap_fst _ _)).trans ?_)))))
  simp only [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  exact Category.assoc _ _ _

variable (hW : IsStrictBoundary φ W 1 h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  (hF : Canon.IsInjectivelyFibrant Z)

/-- The values on the rows of a pinned square of members, read at the upper boundaries through
the transports of its columns. -/
structure SquareValues (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (c : (D.Pins 1 1) _⦋0⦌) (e : LabelBicat hZ oneLabel) where
  /-- The mark of the first column. -/
  x : LabelBicat hZ oneLabel
  /-- The mark of the last column. -/
  y : LabelBicat hZ oneLabel
  /-- The lower row. -/
  f : x ⟶ y
  /-- The upper row. -/
  g : x ⟶ y
  hf : edgeSource (pinned (diagramCells Z) _⦋1⦌)
    ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) = f.edge
  hg : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
    ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) = g.edge
  /-- The lower boundary of the first column. -/
  P : e ⟶ x
  /-- The lower boundary of the last column. -/
  Q : e ⟶ y
  /-- The upper boundary of the first column. -/
  P' : e ⟶ x
  /-- The upper boundary of the last column. -/
  Q' : e ⟶ y
  /-- The value on the lower row. -/
  lower : P ≫ f ⟶ Q
  /-- The value on the upper row. -/
  upper : P' ≫ g ⟶ Q'
  isRowValue_lower : IsRowValue W u ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) c) lower
  isRowValue_upper : IsRowValue W u ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) c) upper
  /-- The transport along the first column. -/
  ω : P ≅ P'
  /-- The transport along the last column. -/
  η : Q ≅ Q'
  isTransport_first : D.IsTransport hW hu hZ hF ((D.squareColumn 0).app (op ⦋0⦌) c) ω
  isTransport_last : D.IsTransport hW hu hZ hF ((D.squareColumn 1).app (op ⦋0⦌) c) η

/-- **The values exist.** -/
theorem exists_squareValues (c : (D.Pins 1 1) _⦋0⦌) {e : LabelBicat hZ oneLabel}
    (hue : markOf (pinnedMark _) u = e.mark) : Nonempty (D.SquareValues hW hu hF hZ c e) := by
  let k := (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c
  let x : LabelBicat hZ oneLabel := ⟨columnMark (columnAt 0 k)⟩
  let y : LabelBicat hZ oneLabel := ⟨columnMark (columnAt 1 k)⟩
  let R : Fin 2 → (x ⟶ y) := fun j ↦
    rowArr (C := Functor.curry.obj Z) (m := oneLabel) (a := x) (b := y) k j rfl rfl
  have hR : ∀ j, mapPoint (pinnedι _) (R j).edge =
      (curveCells φ 1 1 0).app (op ⦋0⦌) ((D.squareRow j ≫ D.curve 1).app (op ⦋0⦌) c) :=
    fun j ↦ congrArg (fun t ↦ t.app (op ⦋0⦌) c) (D.fst_squareRow_curve j)
  have hs : ∀ (r : levelPoint (pinned (labelCells Z 1)) 1),
      startOf r = levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) r ∧
      endOf r = levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) r := fun r ↦
    ⟨congrArg (levelMap · r) (by decide), congrArg (levelMap · r) (by decide)⟩
  have bd : ∀ (j : Fin 2),
      (∃ P : e ⟶ x, IsBoundary W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
          ((D.squareRow j ≫ D.curve 1).app (op ⦋0⦌) c)) (startOf (R j).edge) P.edge) ∧
      (∃ Q : e ⟶ y, IsBoundary W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
          ((D.squareRow j ≫ D.curve 1).app (op ⦋0⦌) c)) (endOf (R j).edge) Q.edge) := fun j ↦
    ⟨exists_isBoundary hW hu hue ((congrArg (imageAt _) (hs _).1).trans
        (imageAt_vertex_of_row (hR j) 0)) (R j).start_eq,
      exists_isBoundary hW hu hue ((congrArg (imageAt _) (hs _).2).trans
        (imageAt_vertex_of_row (hR j) 1)) (R j).end_eq⟩
  obtain ⟨⟨P, hP⟩, Q, hQ⟩ := bd 0
  obtain ⟨⟨P', hP'⟩, Q', hQ'⟩ := bd 1
  obtain ⟨V, hV⟩ := exists_isRowValue hW hu (hR 0) hP hQ
  obtain ⟨B, hB⟩ := exists_isRowValue hW hu (hR 1) hP' hQ'
  have tr : ∀ (v j : Fin 2) {a : LabelBicat hZ oneLabel} {P₀ : e ⟶ a} {r : levelPoint
      (pinned (labelCells Z 1)) 0}, r = levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (R j).edge →
      IsBoundary W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
          ((D.squareRow j ≫ D.curve 1).app (op ⦋0⦌) c)) r P₀.edge →
      IsBoundary W u ((D.colEnd j ≫ D.curve 0).app (op ⦋0⦌)
          ((D.squareColumn v).app (op ⦋0⦌) c))
        ((D.colEnd j ≫ pullback.fst _ _).app (op ⦋0⦌) ((D.squareColumn v).app (op ⦋0⦌) c))
        P₀.edge := fun v j {a P₀ r} hr h ↦ by
    rw [squareColumn_curve, squareColumn_fst]
    subst hr
    exact h
  obtain ⟨ω, hω⟩ := D.exists_isTransport hW hu hZ hF _ (tr 0 0 (hs _).1 hP) (tr 0 1 (hs _).1 hP')
  obtain ⟨η, hη⟩ := D.exists_isTransport hW hu hZ hF _ (tr 1 0 (hs _).2 hQ) (tr 1 1 (hs _).2 hQ')
  exact ⟨⟨x, y, R 0, R 1, rfl, rfl, P, Q, P', Q', V, B, hV, hB, ω, η, hω, hη⟩⟩

variable {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _)

variable {D hW hu hF} in
/-- Two different arrows from the lower value to the upper one across the square. -/
def SquareValues.HasTwoArrows {c : (D.Pins 1 1) _⦋0⦌} {e : LabelBicat hZ oneLabel}
    (V : D.SquareValues hW hu hF hZ c e) : Prop :=
  HasTwoCells hA hs ht (V.ω.inv ▷ V.f ≫ V.lower ≫ V.η.hom)
    (V.P' ◁ (HoPoint.edgeHom (p := V.f.point) (q := V.g.point)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) V.hf V.hg : V.f ⟶ V.g) ≫ V.upper)

/-- **Two different arrows across a pinned square of members**: between the values on its rows,
read at the upper boundaries through the transports of its columns. -/
def HasSquareTwoCells (c : (D.Pins 1 1) _⦋0⦌) (e : LabelBicat hZ oneLabel) : Prop :=
  ∃ V : D.SquareValues hW hu hF hZ c e, V.HasTwoArrows (hA := hA) hs ht

/-- **Any values compute it.** -/
theorem hasSquareTwoCells_iff {c : (D.Pins 1 1) _⦋0⦌} {e : LabelBicat hZ oneLabel}
    (V : D.SquareValues hW hu hF hZ c e) :
    D.HasSquareTwoCells (hA := hA) hW hu hF hs ht c e ↔ V.HasTwoArrows (hA := hA) hs ht := by
  refine ⟨fun ⟨V', h⟩ ↦ ?_, fun h ↦ ⟨V, h⟩⟩
  obtain ⟨⟨mx⟩, ⟨my⟩, f, g, hf, hg, P, Q, P', Q', lo, up, hlo, hup, ω, η, hω, hη⟩ := V
  obtain ⟨⟨mx'⟩, ⟨my'⟩, f', g', hf', hg', P₂, Q₂, P₂', Q₂', lo', up', hlo', hup', ω', η', hω',
    hη'⟩ := V'
  obtain ⟨E, hs₁, ht₁⟩ := f
  obtain ⟨E', hs₂, ht₂⟩ := f'
  obtain rfl : E = E' := hf.symm.trans hf'
  obtain rfl : mx = mx' := hs₁.symm.trans hs₂
  obtain rfl : my = my' := ht₁.symm.trans ht₂
  obtain ⟨G, hs₃, ht₃⟩ := g
  obtain ⟨G', hs₄, ht₄⟩ := g'
  obtain rfl : G = G' := hg.symm.trans hg'
  obtain rfl : P = P₂ := hlo.isBoundary.1.eq hlo'.isBoundary.1
  obtain rfl : Q = Q₂ := hlo.isBoundary.2.eq hlo'.isBoundary.2
  obtain rfl : P' = P₂' := hup.isBoundary.1.eq hup'.isBoundary.1
  obtain rfl : Q' = Q₂' := hup.isBoundary.2.eq hup'.isBoundary.2
  obtain rfl : lo = lo' := hlo.unique hlo'
  obtain rfl : up = up' := hup.unique hup'
  obtain rfl : ω = ω' := hω.unique D hW hu hZ hω'
  obtain rfl : η = η' := hη.unique D hW hu hZ hη'
  exact h

variable {D hW hu hF} in
/-- The marks of the values are those of the columns of the square. -/
theorem SquareValues.mark_eq {c : (D.Pins 1 1) _⦋0⦌} {e : LabelBicat hZ oneLabel}
    (V : D.SquareValues hW hu hF hZ c e) :
    V.x.mark = columnMark (columnAt 0 ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c)) ∧
      V.y.mark = columnMark (columnAt 1 ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c)) := by
  refine ⟨?_, ?_⟩
  · refine V.f.start_eq.symm.trans ((congrArg (fun r ↦ markOf (pinnedMark _) (startOf r))
      V.hf.symm).trans ((congrArg (markOf _) (congrArg (levelMap · _) ?_)).trans
        (markOf_edgeRow 0 0 rfl)))
    decide
  · refine V.f.end_eq.symm.trans ((congrArg (fun r ↦ markOf (pinnedMark _) (endOf r))
      V.hf.symm).trans ((congrArg (markOf _) (congrArg (levelMap · _) ?_)).trans
        (markOf_edgeRow 0 1 rfl)))
    decide

/-- **Invariance in components**: two different arrows pass across a pinned square of members
exactly when they pass across any square in its component. -/
theorem hasSquareTwoCells_iff_of_π₀_eq {e : LabelBicat hZ oneLabel}
    (hue : markOf (pinnedMark _) u = e.mark) {z z' : (D.Pins 1 1) _⦋0⦌}
    (hz : SSet.π₀.mk z = SSet.π₀.mk z') :
    D.HasSquareTwoCells (hA := hA) hW hu hF hs ht z e ↔
      D.HasSquareTwoCells (hA := hA) hW hu hF hs ht z' e := by
  obtain ⟨V⟩ := D.exists_squareValues hW hu hF z hue
  obtain ⟨V'⟩ := D.exists_squareValues hW hu hF z' hue
  rw [D.hasSquareTwoCells_iff hW hu hF hs ht V, D.hasSquareTwoCells_iff hW hu hF hs ht V']
  have := D.kanComplex_pins hZ 1 1
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq hz
  let Γ := (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋1⦌) γ.edge
  have hmark : ∀ (v d : Fin 2), columnMark (columnAt v
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) ((D.Pins 1 1).δ d γ.edge))) =
        columnMark (columnAt v Γ) := fun v d ↦
    (congrArg (fun r ↦ columnMark (columnAt v r)) (SSet.δ_naturality_apply _ d γ.edge)).trans
      ((congrArg columnMark (SSet.δ_naturality_apply _ d Γ)).trans
        (columnMark_map (SimplexCategory.δ d) (columnAt v Γ)))
  have h₀ : ∀ v, columnMark (columnAt v ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) =
      columnMark (columnAt v Γ) := fun v ↦ by rw [← hmark v 1, γ.src_eq]
  have h₁ : ∀ v, columnMark (columnAt v ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z')) =
      columnMark (columnAt v Γ) := fun v ↦ by rw [← hmark v 0, γ.tgt_eq]
  obtain ⟨hx, hy⟩ := V.mark_eq
  obtain ⟨hx', hy'⟩ := V'.mark_eq
  rw [h₀] at hx hy
  rw [h₁] at hx' hy'
  obtain ⟨⟨mx⟩, ⟨my⟩, f, g, hf, hg, P, Q, P', Q', lo, up, hlo, hup, ω, η, hω, hη⟩ := V
  obtain ⟨⟨mx'⟩, ⟨my'⟩, f', g', hf', hg', P₂, Q₂, P₂', Q₂', lo', up', hlo', hup', ω', η', hω',
    hη'⟩ := V'
  obtain rfl : mx' = mx := hx'.trans hx.symm
  obtain rfl : my' = my := hy'.trans hy.symm
  exact hasTwoCells_iff_of_π₀_eq (hA := hA) D hW hu hs ht hz rfl rfl hf hg hf' hg'
    hlo hup hlo' hup' hω hω' hη hη'

end RowMembers

end FusionFieldTheory.Extension
