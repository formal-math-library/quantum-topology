import Canon.Bridge.Proofs.ShadowStateSum.Rows.Regions
import Canon.Bridge.Proofs.ShadowStateSum.RowSum
import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Staples
import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.ShiftWord

/-!
# The blocks of a triangulated shadow in the colours of its regions

In a colouring of the triangles that is equal across the edges off the singular graph, the bundle
at a step of a germ has the legs of the germ in the order of the step, and the word of a block is
that of its shape on the colours and directions of its arcs.

## Main definitions

* `Canon.ShadowRow.legColour`, `Canon.ShadowRow.legEnd`: a strand in colours, as a leg and as an
  end.
* `Canon.ShadowRow.RowShape.slices`: the word of a shape.

## Main results

* `Canon.ShadowRow.legColour_legStrand`: the legs at a step.
* `Canon.ShadowRow.sideEnds_regionEnds`: the bundle at a side.
* `Canon.ShadowRow.slices_regionBlock`: the word of a block.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

universe v u w

/-- A sector passed at a step is a sector. -/
theorem passed_imp_sector (turned : Bool) (sectors : Fin 3 → Bool) {π : Fin 3 → Fin 3}
    (hπ : Function.Bijective π) :
    ∀ (j : Fin ((stepList turned sectors π).length + 1)) (i : Fin 3),
      (stateFrom (stepList turned sectors π) π j).passed i = true → sectors i = true := by
  revert turned sectors π; decide +kernel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]

/-- A strand as a leg in colours. -/
def legColour {ι : Type*} (col : Finset E → ι) (p : Triangle T × Bool) : ι × Bool :=
  (col p.1.1, p.2)

omit [Nonempty (Triangle T)] [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- A leg as the end of a strand coloured by an object. -/
def legEnd {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C] (a : SimpleClass C × Bool) :
    TangleEnd C :=
  (a.1.rep, a.2)

variable (hK : IsSpineComplex T)

include hK in
/-- The legs at a step of a germ are the legs of the germ in the order of the step. -/
theorem legColour_legStrand {ι : Type*} {col : Finset E → ι}
    (hcol : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
      T.IsOrderedFace ![v, y, b] → col {v, y, a} = col {v, y, b})
    (g : Germ T) {j : ℕ} (hj : j ≤ (germSteps ε F g.1.1 g.1.2).length) (k : Fin 3) :
    legColour col (legStrand ε F g (stateAt ε F g.1.1 g.1.2 j) k) =
      germLeg ε col g.1.1 g.1.2 (F.side g.1.1 g.1.2 ((stateAt ε F g.1.1 g.1.2 j).order k)) := by
  classical
  simp only [legColour, legStrand, germLeg, Prod.mk.injEq, and_true]
  have hf := F.isOrderedFace_side g.2 ((stateAt ε F g.1.1 g.1.2 j).order k)
  cases hp : (stateAt ε F g.1.1 g.1.2 j).passed ((stateAt ε F g.1.1 g.1.2 j).order k)
  · exact congrArg col (val_toTriangle hf)
  · have hs : HasSector ε F g.1.1 g.1.2 ((stateAt ε F g.1.1 g.1.2 j).order k) :=
      of_decide_eq_true (passed_imp_sector _ _ (bijective_edgeOrder F g)
        ⟨j, Nat.lt_succ_of_le hj⟩ _ hp)
    exact region_sectorTriangle ε hK hcol g.2 hs.1 le_rfl

namespace RowShape

/-- The fingers in use, from the left. -/
def fingerList : RowShape → List (Fin 5)
  | theta _ _ | cross _ _ _ | shift => [0, 1]
  | mid | circle | bar => [0, 1, 2]

theorem filter_fingers (s : RowShape) :
    (List.finRange 5).filter (· ∈ s.fingers) = s.fingerList := by
  cases s <;> rfl

/-- The arcs in use, the shallowest first. -/
def order : RowShape → List (Fin 10)
  | theta _ _ | cross _ _ _ | circle => [0, 1, 2]
  | mid | shift => [0, 1, 2, 3]
  | bar => [0, 2, 1, 3, 4]

theorem mergeSort_order (s : RowShape) :
    (((List.finRange 10).filter fun j : Fin 10 => decide ((j : ℕ) < s.arcCount)).mergeSort
      fun i j => decide (s.pattern.rank i ≤ s.pattern.rank j)) = s.order := by
  obtain ⟨L, hL⟩ : ∃ L, ((List.finRange 10).filter fun j : Fin 10 => decide ((j : ℕ) < s.arcCount))
      = L := ⟨_, rfl⟩
  rw [hL]
  rcases s with ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _, _ | _⟩ | _ | _ | _ | _ <;>
    (rw [← hL]; simp +decide [List.mergeSort, List.finRange_succ, order, arcCount])

theorem lt_arcCount_of_mem_order {s : RowShape} {j : Fin 10} (h : j ∈ s.order) :
    (j : ℕ) < s.arcCount := by
  cases s <;> simp [order] at h <;> rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp [arcCount]

/-- The word of a shape whose arcs start at given ends. -/
def slices {κ : Type*} {Coupon : List (TangleEnd κ) →
    List (TangleEnd κ) → Type*} (L : Fin 10 → TangleEnd κ) :
    RowShape → List (SlicedTangle.Slice κ Coupon)
  | theta _ _ => SlicedTangle.cupsWord [L 2, L 1, L 0]
  | cross false _ _ => crossLowSlices (L 2) (L 1) (L 0)
  | cross true _ _ => crossHighSlices (L 2) (L 1) (L 0)
  | mid => thetaMidSlices (L 3) (L 2) (L 0) (L 1)
  | circle => circleSlices (L 2) (L 0) (L 1)
  | bar => barSlices (L 4) (L 1) (L 0) (L 3) (L 2)
  | shift => shiftSlices (L 3) (L 2) (L 1) (L 0)

end RowShape

variable (n : Triangle T → ℤ) {C : Type u} [Category.{v} C] [Abelian C]
  {Q : Type} (region : Finset E → Q) (φ : Q → SimpleClass C)

/-- The bundle at a side of a given bundle, in colours. -/
theorem sideEnds_regionEnds {x : RowJoint ε F × Bool} {S : Finset (Fin 4)}
    {f : Fin 4 → Triangle T × Bool} (h : HasBundle ε F x S f) :
    sideEnds (regionEnds (rowData ε F hK n).threeEnds (rowData ε F hK n).doublePair
        (fun c => (rowData ε F hK n).dir (.inr c) 1) (fun Δ : Triangle T => region Δ.1) φ) x =
      ((List.finRange 4).filter (· ∈ S)).map fun m => legEnd (legColour (φ ∘ region) (f m)) := by
  have e : sideEnds (newEnds (rowData ε F hK n).ends fun Δ : Triangle T => (φ (region Δ.1)).rep) x =
      (sideEnds (rowData ε F hK n).ends x).map
        (Prod.map (fun Δ : Triangle T => (φ (region Δ.1)).rep) id) := by
    obtain ⟨c, _ | _⟩ := x
    · simp [sideEnds, newEnds, SlicedTangle.dualEnds, TangleEnd.flip,
        List.map_reverse, Function.comp_def, Prod.map_def]
    · rfl
  have e' : regionEnds (rowData ε F hK n).threeEnds (rowData ε F hK n).doublePair
      (fun c => (rowData ε F hK n).dir (.inr c) 1) (fun Δ : Triangle T => region Δ.1) φ =
      newEnds (rowData ε F hK n).ends fun Δ : Triangle T => (φ (region Δ.1)).rep :=
    congrArg (fun b => newEnds b fun Δ : Triangle T => (φ (region Δ.1)).rep)
      ((rowData ε F hK n).ends_eq_rowEnds (slots_rowData_inr ε F hK n)
        (dir_rowData_inr ε F hK n)).symm
  rw [e', e, RowData.sideEnds_eq, List.map_map]
  have hS : (rowData ε F hK n).sideSlots x = (List.finRange 4).filter (· ∈ S) :=
    List.filter_congr fun m _ => decide_eq_decide.2 (h.1 m)
  rw [hS, ← h.2]
  rfl

/-- The used fingers of a block, from the left. -/
theorem blockSides_rowData (ξ : RowBlock ε F) :
    (rowData ε F hK n).blockSides ξ = (blockShape ε F ξ).fingerList.map (blockSide ε F ξ) := by
  rw [RowData.blockSides, ← RowShape.filter_fingers]
  rfl

theorem arcOrder_rowData (ξ : RowBlock ε F) :
    (rowData ε F hK n).arcOrder ξ = (blockShape ε F ξ).order := by
  rw [RowData.arcOrder, ← RowShape.mergeSort_order, usedArcs_rowData]
  congr 1
  exact List.filter_congr fun j _ => by simp

/-- **The word of a block in colours** is that of its shape on the ends where its arcs start. -/
theorem slices_regionBlock [MonoidalCategory C] (ξ : RowBlock ε F) :
    ((rowData ε F hK n).regionBlock (slots_rowData_inr ε F hK n) (dir_rowData_inr ε F hK n)
        (fun Δ : Triangle T => region Δ.1) (fun Y => (φ Y).rep) ξ).slices =
      (blockShape ε F ξ).slices fun j => legEnd (legColour (φ ∘ region) (arcStrand ε F ξ j)) := by
  have hlab : ∀ j ∈ (blockShape ε F ξ).order,
      (rowData ε F hK n).arcLabel ξ j = (arcStrand ε F ξ j).1 := fun j hj =>
    arcLabel_rowData ε F hK n ξ (RowShape.lt_arcCount_of_mem_order hj)
  simp only [RowData.regionBlock, RowData.doubleBlock, newBlock, SlicedTangle.copy,
    SlicedTangle.colourStrands, RowData.block]
  erw [arcOrder_rowData ε F hK n ξ]
  rw [show (rowData ε F hK n).pattern ξ =
    (blockShape ε F ξ).pattern.turn fun j => (arcStrand ε F ξ j).2 from rfl]
  generalize hs : blockShape ε F ξ = s at hlab
  rcases s with ⟨a, c⟩ | ⟨_ | _, a, c⟩ | _ | _ | _ | _ <;>
    simp only [RowShape.pattern, RowShape.order, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hlab ⊢
  · rw [slices_stapleWord_theta]; simp only [turnedStart, hlab]; rfl
  · rw [slices_stapleWord_crossLow]; simp only [turnedStart, hlab]; rfl
  · rw [slices_stapleWord_crossHigh]; simp only [turnedStart, hlab]; rfl
  · rw [slices_stapleWord_thetaMid]; simp only [turnedStart, hlab]; rfl
  · rw [slices_stapleWord_circle]; simp only [turnedStart, hlab]; rfl
  · rw [slices_stapleWord_bar]; simp only [turnedStart, hlab]; rfl
  · rw [slices_stapleWord_shift]; simp only [turnedStart, hlab]; rfl

end Canon.ShadowRow
