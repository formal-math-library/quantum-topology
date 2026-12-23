/-
The word of places with colours and directions.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.PlaceBoundary
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network

/-!
# The word of places with colours and directions

The points, the word and the ends on the edges of a boundary of places in order.
-/

open CategoryTheory Set RibbonGraphB
open DefectTQFT.FrobeniusNetwork (edgePoints)

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} {n : ℕ} {a : Fin n → ℝ}

/-- The points of the places, in their order. -/
theorem pointList_placeBoundary (hinj : Function.Injective a) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (col : Fin n → C) (ε : Fin n → Bool) (hmono : StrictMono a) :
    (placeBoundary hinj ha col ε).pointList =
      List.ofFn fun i => (((1 / 2 : ℝ), a i), ((1 : ℝ), (0 : ℝ)), col i, ε i) := by
  refine (Boundary.eq_pointList _ (List.pairwise_ofFn.2 fun i j hij => Or.inl (hmono hij))
    fun p => ?_).symm
  rw [List.mem_ofFn]
  rfl

/-- The word of the places. -/
theorem colWord_placeBoundary (hinj : Function.Injective a) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (col : Fin n → C) (ε : Fin n → Bool) (hmono : StrictMono a) :
    (placeBoundary hinj ha col ε).colWord = List.ofFn fun i => (col i, ε i) := by
  rw [Boundary.colWord, pointList_placeBoundary hinj ha col ε hmono, List.map_ofFn]
  rfl

/-- The edge points of the places. -/
theorem edgePoints_placeBoundary [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (hinj : Function.Injective a) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (col : Fin n → C) (ε : Fin n → Bool) (hmono : StrictMono a) (top : Bool)
    (i : Fin (placeBoundary hinj ha col ε).colWord.length) :
    ∃ h : i.1 < n, edgePoints (placeBoundary hinj ha col ε) top i = (a ⟨i.1, h⟩, level top) := by
  have hi : i.1 < n := by
    have := i.2
    simpa [colWord_placeBoundary hinj ha col ε hmono] using this
  refine ⟨hi, ?_⟩
  simp only [edgePoints, List.get_eq_getElem, Fin.val_cast]
  simp only [pointList_placeBoundary hinj ha col ε hmono, List.getElem_ofFn]

end DefectTQFT.FRS
