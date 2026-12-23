/-
Places of rows of marked points on the top sheet of the handlebody, and their points of the cube.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.RowSphere
import Canon.RibbonGraph.Boundary

/-!
# Places of the rows of points

The marked points of the surface of the handlebody lie on a segment of the line `27/10` of the
top sheet, over the abscissas in `[-9/10, 9/10]`; in the cube they are points of the middle line
of the top face.

## Main definitions

* `DGGPR.StateSpace.Handlebody.Places n`: `n` increasing abscissas in the segment; `Places.even`.
* `DGGPR.StateSpace.Handlebody.xinv`: the first coordinate in the cube over an abscissa.
* `DGGPR.StateSpace.Handlebody.rowBoundary`: the points of a row on a face of the cube.
-/

open RibbonGraphB Set

noncomputable section

universe u

namespace DGGPR.StateSpace.Handlebody

/-- Increasing abscissas of `n` marked points in the segment for marked points. -/
structure Places (n : ℕ) where
  /-- The abscissas. -/
  pos : Fin n → ℝ
  strictMono : StrictMono pos
  mem_Icc : ∀ j, pos j ∈ Icc (-(9 / 10) : ℝ) (9 / 10)

/-- The evenly spread abscissas. -/
def Places.even (n : ℕ) : Places n where
  pos j := -(9 / 10) + 9 / 5 * Spanning.legPlace n j
  strictMono i j h := by
    show _ < _
    linarith [Spanning.strictMono_legPlace n h]
  mem_Icc j := by
    obtain ⟨h₁, h₂⟩ := Spanning.legPlace_mem_Ioo n j
    constructor <;> linarith

/-- The places at the increasing indices `f`. -/
def Places.comp {m n : ℕ} (p : Places n) (f : Fin m → Fin n) (hf : StrictMono f) :
    Places m where
  pos j := p.pos (f j)
  strictMono := p.strictMono.comp hf
  mem_Icc _ := p.mem_Icc _

variable (g : ℕ)

/-- The first coordinate in the cube of the points over the abscissa `q`. -/
def xinv (q : ℝ) : ℝ := (q + 3 / 2) / (3 * g + 6)

theorem strictMono_xinv : StrictMono (xinv g) := fun a b h => by
  show _ / _ < _ / _
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem xinv_mem_Ioo {q : ℝ} (hq : q ∈ Ioo (-(3 / 2) : ℝ) (3 * g + 9 / 2)) :
    xinv g q ∈ Ioo (0 : ℝ) 1 := by
  have hs : (0 : ℝ) < 3 * g + 6 := by positivity
  constructor
  · exact div_pos (by linarith [hq.1]) hs
  · rw [xinv, div_lt_one hs]; linarith [hq.2]

theorem xinv_place_mem_Ioo {n : ℕ} (p : Places n) (j : Fin n) :
    xinv g (p.pos j) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := p.mem_Icc j
  exact xinv_mem_Ioo g ⟨by linarith, by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]⟩

variable {C : Type u}

/-- The points of a row on a face of the cube, framed towards the front. -/
def rowBoundary (row : List (C × Bool)) (p : Places row.length) : Boundary C where
  pts := range fun j : Fin row.length =>
    ((xinv g (p.pos j), 1 / 2), ((0, -1) : ℝ × ℝ), (row.get j).1, (row.get j).2)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨j, rfl⟩
    exact ⟨xinv_place_mem_Ioo g p j, by norm_num, by norm_num⟩
  framing_ne_zero := by
    rintro _ ⟨j, rfl⟩ h
    exact neg_ne_zero.2 (one_ne_zero (α := ℝ)) (congrArg Prod.snd h)
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [((strictMono_xinv g).comp p.strictMono).injective (congrArg Prod.fst h)]

end DGGPR.StateSpace.Handlebody

end
