/-
The pinned triangle and square of a row of curves.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowPins

/-!
# The boxes of a row

A curve cut at `p` and at `q` gives strict boundaries a pinned triangle at the cuts `[p, p, q]` and
a pinned square at `[p, q, q]`, with given pins of the head and of the two cuts. The short sides of
the triangle are the boundary at `p` and the row itself, and the square runs from its long side to
the boundary at `q`.

## Main definitions

* `FusionFieldTheory.Extension.IsBoundary`: the pinned edge of a vertex.
* `FusionFieldTheory.Extension.IsRowBoxes`: the pinned triangle and square of a row.

## Main results

* `FusionFieldTheory.Extension.IsPinnedBox.face`, `IsPinnedBox.row`: faces, in terms of the cuts.
* `FusionFieldTheory.Extension.exists_isRowBoxes`, `IsRowBoxes.unique`: existence and uniqueness.
* `FusionFieldTheory.Extension.IsRowBoxes.first`, `second`, `source`, `target`: the sides.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex joinMap inRight lineIndex
  lineMap)
open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

namespace FusionFieldTheory.Extension

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m a b n : ℕ}
  {h₀ : 𝟙_ SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}

/-- Curves cut at some of their cuts. -/
abbrev cutsAt {p q : SimplexCategory} (α : p ⟶ q) (κ : (F.obj (lineIndex m q)) _⦋n⦌) :
    (F.obj (lineIndex m p)) _⦋n⦌ :=
  (F.map (lineMap m α)).app (op ⦋n⦌) κ

/-- Cutting twice is cutting along the composite. -/
theorem cutsAt_cutsAt {p q r : SimplexCategory} (α : p ⟶ q) (β : q ⟶ r)
    (κ : (F.obj (lineIndex m r)) _⦋n⦌) : cutsAt α (cutsAt β κ) = cutsAt (α ≫ β) κ :=
  congrArg (fun t ↦ t.app (op ⦋n⦌) κ) (map_lineMap_comp F m α β)

/-- Cutting at all cuts changes nothing. -/
theorem cutsAt_id {p : SimplexCategory} (κ : (F.obj (lineIndex m p)) _⦋n⦌) :
    cutsAt (𝟙 p) κ = κ := by
  rw [cutsAt, show lineMap m (𝟙 p) = 𝟙 _ from Prod.ext rfl (by
    show (Codiagonal.lineFunctor.map (𝟙 p)).op = _
    rw [CategoryTheory.Functor.map_id]
    rfl), F.map_id]
  rfl

/-- The face of the identity operator is the simplex. -/
theorem faceAt_id {Y : SimplicialObject (SimplicialObject SSet.{0})}
    (z : ((Y _⦋a⦌) _⦋b⦌) _⦋n⦌) : faceAt (𝟙 ⦋a⦌) z = z := by
  rw [faceAt, op_id, Y.map_id]
  rfl

/-- The row of the identity operator is the simplex. -/
theorem rowAt_id {Y : SimplicialObject (SimplicialObject SSet.{0})}
    (z : ((Y _⦋a⦌) _⦋b⦌) _⦋n⦌) : rowAt (𝟙 ⦋b⦌) z = z := by
  rw [rowAt, op_id, CategoryTheory.Functor.map_id]
  rfl

section Faces

variable {q : SimplexCategory} {α : join ⦋a⦌ ⦋b⦌ ⟶ q} {κ : (F.obj (lineIndex m q)) _⦋n⦌}
  {K : ((pinned (labelCells M m) _⦋a + 1⦌) _⦋b⦌) _⦋n⦌}
  {x : Fin (a + 2) → ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋n⦌}

/-- A face of a box is the box at the cuts of the face. -/
theorem IsPinnedBox.face (h : IsPinnedBox W K (cutsAt α κ) x) {a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    {α' : join ⦋a'⦌ ⦋b⦌ ⟶ q} (hα : joinMap θ (𝟙 ⦋b⦌) ≫ α = α')
    {x' : Fin (a' + 2) → ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋n⦌}
    (hx : ∀ i, x ((shiftMap θ).toOrderHom i) = x' i) :
    IsPinnedBox W (faceAt (shiftMap θ) K) (cutsAt α' κ) x' := by
  have h' := h.map θ (𝟙 ⦋b⦌)
  rw [rowAt_id] at h'
  exact ⟨h'.image.trans (congrArg _ ((cutsAt_cutsAt _ _ κ).trans (hα ▸ rfl))),
    fun i ↦ (h'.column i).trans (congrArg (degenerateColumn b) (hx i))⟩

/-- A row of a box is the box at the cuts of the row. -/
theorem IsPinnedBox.row (h : IsPinnedBox W K (cutsAt α κ) x) {b' : ℕ} (θ : ⦋b'⦌ ⟶ ⦋b⦌)
    {α' : join ⦋a⦌ ⦋b'⦌ ⟶ q} (hα : joinMap (𝟙 ⦋a⦌) θ ≫ α = α')
    {x' : Fin (a + 2) → ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋n⦌} (hx : ∀ i, x i = x' i) :
    IsPinnedBox W (rowAt θ K) (cutsAt α' κ) x' := by
  have h' := h.map (𝟙 ⦋a⦌) θ
  have e : shiftMap (𝟙 ⦋a⦌) = 𝟙 ⦋a + 1⦌ := HigherCat.shiftUp.map_id _
  rw [e, faceAt_id] at h'
  exact ⟨h'.image.trans (congrArg _ ((cutsAt_cutsAt _ _ κ).trans (hα ▸ rfl))),
    fun i ↦ (h'.column i).trans (congrArg (degenerateColumn b') (hx i))⟩

end Faces

section Rows

variable {u x y : levelPoint (pinned (labelCells M m)) 0}

/-- The pinned edge from the head to a cut standing still. -/
def IsBoundary (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M)
    (u : levelPoint (pinned (labelCells M m)) 0) (κ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌)
    (x : levelPoint (pinned (labelCells M m)) 0) (E : levelPoint (pinned (labelCells M m)) 1) :
    Prop :=
  IsPinnedBox W (a := 0) (b := 0) E (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ) ![u, x]

/-- The pinned triangle and square of a row with given pins. -/
structure IsRowBoxes (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M)
    (u : levelPoint (pinned (labelCells M m)) 0) (κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌)
    (x y : levelPoint (pinned (labelCells M m)) 0) (ω : levelPoint (pinned (labelCells M m)) 2)
    (k : ((pinned (labelCells M m) _⦋1⦌) _⦋1⦌) _⦋0⦌) : Prop where
  triangle : IsPinnedBox W (a := 1) (b := 0) ω (cutsAt (SimplexCategory.σ (0 : Fin 2)) κ)
    ![u, x, y]
  square : IsPinnedBox W (a := 0) (b := 1) k (cutsAt (SimplexCategory.σ (1 : Fin 2)) κ) ![u, y]

variable {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {ω : levelPoint (pinned (labelCells M m)) 2}
  {k : ((pinned (labelCells M m) _⦋1⦌) _⦋1⦌) _⦋0⦌}

/-- The boxes of a row are unique. -/
theorem IsRowBoxes.unique {ω' : levelPoint (pinned (labelCells M m)) 2}
    {k' : ((pinned (labelCells M m) _⦋1⦌) _⦋1⦌) _⦋0⦌} (h : IsRowBoxes W u κ x y ω k)
    (h' : IsRowBoxes W u κ x y ω' k') : ω = ω' ∧ k = k' :=
  ⟨h.triangle.unique h'.triangle, h.square.unique h'.square⟩

/-- Pins over the cuts give the boxes of a row. -/
theorem exists_isRowBoxes (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0)
    (hx : imageAt (pinnedι _) x =
      (curveCells φ m 0 0).app (op ⦋0⦌) (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ))
    (hy : imageAt (pinnedι _) y =
      (curveCells φ m 0 0).app (op ⦋0⦌) (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) κ)) :
    ∃ ω k, IsRowBoxes W u κ x y ω k := by
  have cut : ∀ {a b : ℕ} (α : join ⦋a⦌ ⦋b⦌ ⟶ ⦋1⦌) (i : Fin (a + 1)) (j : Fin 2),
      SimplexCategory.const ⦋0⦌ ⦋a⦌ i ≫ inRight ⦋a⦌ ⦋b⦌ ≫ α = SimplexCategory.const ⦋0⦌ ⦋1⦌ j →
        cutValue φ i (cutsAt α κ) =
          (curveCells φ m 0 0).app (op ⦋0⦌) (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) κ) :=
    fun α i j e ↦ congrArg ((curveCells φ m 0 0).app (op ⦋0⦌))
      ((cutsAt_cutsAt _ _ κ).trans (congrArg (cutsAt · κ) ((Category.assoc _ _ _).trans e)))
  obtain ⟨ω, hω⟩ := exists_isPinnedBox (a := 1) (b := 0) hW
    (cutsAt (SimplexCategory.σ (0 : Fin 2)) κ) ![u, x, y] hu (Fin.forall_fin_two.2
      ⟨hx.trans (cut _ 0 0 (by decide)).symm, hy.trans (cut _ 1 1 (by decide)).symm⟩)
  obtain ⟨k, hk⟩ := exists_isPinnedBox (a := 0) (b := 1) hW
    (cutsAt (SimplexCategory.σ (1 : Fin 2)) κ) ![u, y] hu (Fin.forall_fin_one.2
      (hy.trans (cut _ 0 1 (by decide)).symm))
  exact ⟨ω, k, hω, hk⟩

/-- The first side of the triangle is the boundary at the first cut. -/
theorem IsRowBoxes.first (h : IsRowBoxes W u κ x y ω k) :
    IsBoundary W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ) x (edgeOf _ ω 0 1) := by
  have h' := h.triangle.face (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (α' := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (by decide)
    (x' := ![u, x]) (fun i ↦ by fin_cases i <;> rfl)
  rw [← cutsAt_cutsAt] at h'
  rw [show edgeOf _ ω 0 1 = faceAt (shiftMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ω from
    congrArg (faceAt · ω) (by decide : SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 1) le_sup_left = _)]
  exact h'

/-- The square runs from the long side of the triangle. -/
theorem IsRowBoxes.source (h : IsRowBoxes W u κ x y ω k) :
    edgeSource (pinned (labelCells M m) _⦋1⦌) k = edgeOf _ ω 0 2 := by
  refine (h.square.row (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (α' := 𝟙 ⦋1⦌) (by decide)
    (x' := ![u, y]) fun i ↦ rfl).unique ?_
  have h' := h.triangle.face (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (α' := 𝟙 ⦋1⦌) (by decide)
    (x' := ![u, y]) (fun i ↦ by fin_cases i <;> rfl)
  rw [show edgeOf _ ω 0 2 = faceAt (shiftMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ω from
    congrArg (faceAt · ω) (by decide : SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 2) le_sup_left = _)]
  exact h'

/-- The square runs to the boundary at the second cut. -/
theorem IsRowBoxes.target (h : IsRowBoxes W u κ x y ω k) :
    IsBoundary W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) κ) y
      (edgeTarget (pinned (labelCells M m) _⦋1⦌) k) := by
  have h' := h.square.row (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (α' := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (by decide)
    (x' := ![u, y]) (fun i ↦ rfl)
  rw [← cutsAt_cutsAt] at h'
  exact h'

/-- The second side of the triangle is the row, read between its pins. -/
theorem IsRowBoxes.second (hW : IsStrictBoundary φ W m h₀)
    {r : levelPoint (pinned (labelCells M m)) 1}
    (hr : mapPoint (pinnedι _) r = (curveCells φ m 1 0).app (op ⦋0⦌) κ)
    (h : IsRowBoxes W u κ (startOf r) (endOf r) ω k) : edgeOf _ ω 1 2 = r := by
  obtain ⟨hi, hc⟩ := h.triangle.tail hW
  refine (congrArg (faceAt · ω) (by decide : SimplexCategory.mkOfLe (n := 2) 1 (1 ⊔ 2) le_sup_left =
    SimplexCategory.δ (0 : Fin 3))).trans (pinned_gridFamily_ext (hi.trans ?_) fun i ↦ ?_)
  · refine Eq.trans ?_ hr.symm
    exact congrArg ((curveCells φ m 1 0).app (op ⦋0⦌)) ((cutsAt_cutsAt (inRight ⦋1⦌ ⦋0⦌) _ κ).trans
      ((congrArg (cutsAt · κ) (by decide : inRight ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (0 : Fin 2) =
        𝟙 ⦋1⦌)).trans (cutsAt_id κ)))
  · refine (hc i).trans ((degenerateColumn_zero _).trans ?_)
    fin_cases i
    · exact congrArg (levelMap · r) (by decide : SimplexCategory.δ (1 : Fin 2) =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    · exact congrArg (levelMap · r) (by decide : SimplexCategory.δ (0 : Fin 2) =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)

end Rows

end FusionFieldTheory.Extension
