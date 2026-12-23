/-
Coordinates of cells.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.Columns
import Canon.Lemmas.DefectTQFT.Gray.Drawing.HeightSwitch

/-!
# Coordinates of cells

The coordinate of a cell moves the ends of the unit interval out of it inside a margin and fixes
everything else, so diagrams with this margin do not see it. Pictures that only see the nearest
point of a box are flat along grid frames whose coordinates leave the box near the faces.

## Main definitions and results

* `DefectTQFT.cellCoord`, `DefectTQFT.isLineCoord_cellCoord`, `DefectTQFT.isColumnTime_cellCoord`.
* `DefectTQFT.StepSequence.HasMargin.drawing_cellCoord`.
* `DefectTQFT.isFlat_gridPoint`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

/-- The coordinate of a cell with margin `η`: the identity outside the `η`-neighbourhoods of the
ends of the unit interval, moving the ends out of it. -/
def cellCoord (η x : ℝ) : ℝ := x - max 0 (η - |x|) / 2 + max 0 (η - |x - 1|) / 2

variable {η : ℝ}

theorem strictMono_cellCoord (η : ℝ) : StrictMono (cellCoord η) := fun x y hxy => by
  simp only [cellCoord]
  grind

theorem cellCoord_of_outside (h0 : 0 ≤ η) {x : ℝ} (hx : x ≤ -η ∨ 1 + η ≤ x) :
    cellCoord η x = x := by
  simp only [cellCoord]
  grind

theorem cellCoord_nonpos (h : η ≤ 1 / 4) {x : ℝ} (hx : x ≤ η / 3) : cellCoord η x ≤ 0 := by
  simp only [cellCoord]
  grind

theorem one_le_cellCoord (h : η ≤ 1 / 4) {x : ℝ} (hx : 1 - η / 3 ≤ x) : 1 ≤ cellCoord η x := by
  simp only [cellCoord]
  grind

/-- A margin does not see the coordinate of a cell. -/
theorem marginClamp_cellCoord (h0 : 0 ≤ η) (h : η ≤ 1 / 4) (x : ℝ) :
    marginClamp η (cellCoord η x) = marginClamp η x := by
  simp only [cellCoord, marginClamp]
  grind

/-- The coordinate of a cell is one across the surfaces or along the levels. -/
theorem isLineCoord_cellCoord (h0 : 0 < η) (h : η ≤ 1 / 4) : IsLineCoord 1 (cellCoord η) where
  pa := by
    have c : ∀ r : ℝ, IsPiecewiseAffine fun _ : ℝ => r := fun r => IsPiecewiseAffine.const r
    have habs : ∀ {g : ℝ → ℝ}, IsPiecewiseAffine g → IsPiecewiseAffine fun x => |g x| :=
      fun hg => hg.max ((c 0).sub hg) |> fun h => by simpa [abs_eq_max_neg] using h
    have half : ∀ {g : ℝ → ℝ}, IsPiecewiseAffine g → IsPiecewiseAffine fun x => g x / 2 :=
      fun hg => by simpa [div_eq_inv_mul] using hg.const_mul (1 / 2)
    exact (IsPiecewiseAffine.id.sub
      (half ((c 0).max ((c η).sub (habs IsPiecewiseAffine.id))))).add
      (half ((c 0).max ((c η).sub (habs (IsPiecewiseAffine.id.sub (c 1))))))
  mono := strictMono_cellCoord η
  surj := fun y => mem_range_of_exists_le_of_exists_ge
    (by unfold cellCoord; fun_prop)
    ⟨min y (-η),
      (cellCoord_of_outside h0.le (.inl (min_le_right _ _))).trans_le (min_le_left _ _)⟩
    ⟨max y (1 + η), (le_max_left _ _).trans
      (cellCoord_of_outside h0.le (.inr (le_max_right _ _))).ge⟩
  zero_lt := by simp only [cellCoord]; grind
  lt_one := by simp only [cellCoord]; grind

/-- The coordinate of a cell is the time of a single column. -/
theorem isColumnTime_cellCoord (h0 : 0 < η) (h : η ≤ 1 / 4) :
    IsColumnTime 0 fun p => cellCoord η p.1 where
  pa := (isLineCoord_cellCoord h0 h).pa.comp IsPiecewiseAffine.fst
  mono _ := strictMono_cellCoord η
  low y _ hy := cellCoord_of_outside h0.le (.inl (by linarith))
  high y _ hy := by simpa using cellCoord_of_outside h0.le (.inr (by linarith))
  ends _ _ _ _ := rfl
  zero_lt _ := (isLineCoord_cellCoord h0 h).zero_lt
  lt_one _ := by simpa using (isLineCoord_cellCoord h0 h).lt_one
  saturated _ _ := rfl

section Margin

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b} {X : StepSequence G f g}

/-- A diagram does not see the coordinate of a cell across the surfaces. -/
theorem StepSequence.HasMargin.drawing_cellCoord (hX : X.HasMargin glyph η) (h0 : 0 ≤ η)
    (h : η ≤ 1 / 4) (x y : ℝ) : X.drawing glyph (cellCoord η x) y = X.drawing glyph x y := by
  rw [hX, marginClamp_cellCoord h0 h, ← hX]

/-- A diagram does not see the coordinate of a cell along the middle coordinate. -/
theorem StepSequence.HasMargin.drawing_cellCoord_right (hX : X.HasMargin glyph η) (h0 : 0 ≤ η)
    (h : η ≤ 1 / 4) (x y : ℝ) : X.drawing glyph x (cellCoord η y) = X.drawing glyph x y := by
  rw [hX, marginClamp_cellCoord h0 h, ← hX]

/-- The first word does not see the coordinate of a cell. -/
theorem StepSequence.HasMargin.first_cellCoord (hX : X.HasMargin glyph η) (h0 : 0 ≤ η)
    (h : η ≤ 1 / 4) (x : ℝ) : f.drawing (cellCoord η x) = f.drawing x := by
  rw [← X.drawing_of_one_le glyph le_rfl, ← X.drawing_of_one_le glyph le_rfl,
    hX.drawing_cellCoord h0 h]

/-- The last word does not see the coordinate of a cell. -/
theorem StepSequence.HasMargin.last_cellCoord (hX : X.HasMargin glyph η) (h0 : 0 ≤ η)
    (h : η ≤ 1 / 4) (x : ℝ) : g.drawing (cellCoord η x) = g.drawing x := by
  rw [← X.drawing_of_nonpos glyph le_rfl, ← X.drawing_of_nonpos glyph le_rfl,
    hX.drawing_cellCoord h0 h]

end Margin

variable {D : DefectData.{u} 3} {a b : ℝ → ℝ} {τ : ℝ × ℝ → ℝ} {n : ℕ} {A C δ : ℝ}

/-- A picture that only sees the nearest point of a box is flat along grid coordinates that leave
the box near the faces and whose time does not move near the ends. -/
theorem isFlat_gridPoint {G : (Fin 3 → ℝ) → Mark D.Label}
    (hG : ∀ r, G (boxClamp 0 ![A, 2 * n + 1, C] r) = G r) (hδ : δ ≤ 1 / 4)
    (ha : StrictMono a) (ha₀ : a (2 * δ) ≤ 0) (ha₁ : A ≤ a (1 - 2 * δ)) (hb : StrictMono b)
    (hb₀ : b (2 * δ) ≤ 0) (hb₁ : C ≤ b (1 - 2 * δ)) (hτ : ∀ z, StrictMono fun y => τ (y, z))
    (hτ₀ : ∀ z, τ (2 * δ, z) ≤ 0) (hτ₁ : ∀ z, 2 * (n : ℝ) + 1 ≤ τ (1 - 2 * δ, z))
    (hτz : ∀ y z z', (z ≤ 2 * δ ∧ z' ≤ 2 * δ) ∨ (1 - 2 * δ ≤ z ∧ 1 - 2 * δ ≤ z') →
      τ (y, z) = τ (y, z')) :
    IsFlat δ fun q => G (gridPoint a τ b q) := by
  intro q _
  show G (gridPoint a τ b q) = G (gridPoint a τ b (flatPoint δ q))
  have key : ∀ {c : ℝ → ℝ} {H x : ℝ}, Monotone c → c (2 * δ) ≤ 0 → H ≤ c (1 - 2 * δ) →
      max 0 (min H (c x)) = max 0 (min H (c (max (2 * δ) (min (1 - 2 * δ) x)))) := by
    intro c H x hc h₀ h₁
    rcases le_total x (2 * δ) with h | h
    · rw [max_eq_left ((min_le_right _ x).trans h),
        max_eq_left ((min_le_right _ _).trans ((hc h).trans h₀)),
        max_eq_left ((min_le_right _ _).trans h₀)]
    rcases le_total (1 - 2 * δ) x with h' | h'
    · rw [min_eq_left h', max_eq_right (show 2 * δ ≤ 1 - 2 * δ by linarith),
        min_eq_left (h₁.trans (hc h')), min_eq_left h₁]
    · rw [min_eq_right h', max_eq_right h]
  rw [← hG, ← hG (gridPoint a τ b (flatPoint δ q))]
  refine congrArg G (funext fun i => ?_)
  have hz : τ (flatPoint δ q 1, flatPoint δ q 2) = τ (flatPoint δ q 1, q 2) := by
    simp only [flatPoint]
    rcases le_total (q 2) (2 * δ) with h | h
    · exact hτz _ _ _ (.inl ⟨by grind, h⟩)
    rcases le_total (1 - 2 * δ) (q 2) with h' | h'
    · exact hτz _ _ _ (.inr ⟨by grind, h'⟩)
    · rw [min_eq_right h', max_eq_right h]
  fin_cases i
  · simpa [boxClamp, gridPoint, flatPoint] using key ha.monotone ha₀ ha₁
  · have := key (x := q 1) (hτ (q 2)).monotone (hτ₀ _) (hτ₁ _)
    simp only [flatPoint] at hz
    simpa [boxClamp, gridPoint, flatPoint, hz] using this
  · simpa [boxClamp, gridPoint, flatPoint] using key hb.monotone hb₀ hb₁

end DefectTQFT

end
