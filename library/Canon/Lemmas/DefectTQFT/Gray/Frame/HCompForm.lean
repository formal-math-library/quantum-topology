/-
The ball of horizontal composition as a framed normal form.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.CellCoord
import Canon.Lemmas.DefectTQFT.Gray.Frame.Reframe
import Canon.Lemmas.DefectTQFT.Gray.Drawing.SphereFlat
import Canon.DefectTQFT.Gray.Presentation

/-!
# The ball of horizontal composition as a framed normal form

Along the grid of cell coordinates and the time of horizontal composition, the ball of horizontal
composition is in normal form in two cells of spheres side by side, the factor composed first in
the higher column, and shows the sphere of the two composites on the boundary.

## Main results

* `DefectTQFT.eqOn_sphereMark_of_faces`, `DefectTQFT.isCellData_sphereCell`.
* `DefectTQFT.exists_cellScale`, `DefectTQFT.hcompMark_cellScale`, `DefectTQFT.hcompMark_boxClamp`.
* `DefectTQFT.exists_flat_hcompCells`: the picture in two cells has the sphere of the composites.
* `DefectTQFT.isFrameNormal_hcomp_of_time`, `DefectTQFT.exists_isFrameNormal_hcomp`.
-/

noncomputable section

open Set CategoryTheory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g h : SurfaceWord A.data a b}

/-- A picture is the sphere of two sequences on the boundary of the cube if it is so on each
face. -/
theorem eqOn_sphereMark_of_faces {μ : (Fin 3 → ℝ) → Mark D.Label} (X X' : StepSequence G f g)
    (behind : ∀ q : Fin 3 → ℝ, q 0 = 0 → μ q = .bulk b)
    (front : ∀ q : Fin 3 → ℝ, q 0 = 1 → μ q = .bulk a)
    (low : ∀ q : Fin 3 → ℝ, q 1 = 0 → μ q = g.drawing (q 0))
    (high : ∀ q : Fin 3 → ℝ, q 1 = 1 → μ q = f.drawing (q 0))
    (below : ∀ q : Fin 3 → ℝ, q 2 = 0 → μ q = X.drawing glyph (q 0) (q 1))
    (above : ∀ q : Fin 3 → ℝ, q 2 = 1 → μ q = X'.drawing glyph (q 0) (q 1)) :
    EqOn μ (sphereMark glyph X X') cubeBoundary := by
  intro q hq
  conv_rhs => rw [← cubeClamp_of_mem ⟨fun i => (hq.1 i).1, fun i => (hq.1 i).2⟩]
  obtain ⟨i, hi⟩ := hq.2
  fin_cases i <;> simp at hi <;> rcases hi with hi | hi
  · rw [behind q hi, sphereMark_behind glyph X X' hi.le]
  · rw [front q hi, sphereMark_front glyph X X' hi.ge]
  · rw [low q hi, sphereMark_low glyph X X' hi.le]
  · rw [high q hi, sphereMark_high glyph X X' hi.ge]
  · rw [below q hi, sphereMark_below glyph X X' hi.le]
  · rw [above q hi, sphereMark_above glyph X X' hi.ge]

/-- A cell of a sphere with its boundary as incoming end is cell data of a single column. -/
theorem isCellData_sphereCell {Z : Type*} (X X' : StepSequence G f g) {π : Z → Fin 3 → ℝ}
    (hπ : ∀ z, π z ∈ cubeBoundary) :
    IsCellData ![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] (sphereCell glyph X X') offCube π := by
  have e : (![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = 1 := by
    funext i; fin_cases i <;> simp
  rw [e]
  refine ⟨fun r => ?_, fun r hr => ?_, fun z => ⟨fun i => ((hπ z).1 i).1, fun i => ((hπ z).1 i).2⟩⟩
  · exact sphereCell_clamp glyph X X' r
  · exact ⟨fun i => (notMem_offCube.1 hr i).1.le, fun i => (notMem_offCube.1 hr i).2.le⟩

/-- Cell coordinates are scaled to the coordinates of the boxes of the balls. -/
theorem exists_cellScale :
    ∃ κ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox κ ∧ ∀ r i, κ r i = (r i + 1 / 2) / 2 := by
  obtain ⟨κ, κ₁, κ₂, hκ⟩ := exists_axisMap (g := fun (_ : Fin 3) x => (x + 1 / 2) / 2)
    (fun _ => by simpa [div_eq_inv_mul] using
      (IsPiecewiseAffine.id.add (IsPiecewiseAffine.const (1 / 2 : ℝ))).const_mul (1 / 2))
    (fun _ x y h => by simp only; linarith) fun _ y => ⟨2 * y - 1 / 2, by ring⟩
  exact ⟨κ, ⟨κ₁, κ₂, fun _ x => (x + 1 / 2) / 2, fun _ x y h => by simp only; linarith, hκ⟩, hκ⟩

/-- In cell coordinates the ball of horizontal composition shows two cells side by side. -/
theorem hcompMark_cellScale (X X' : StepSequence G f g) (Y Y' : StepSequence G g h)
    {κ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hκ : ∀ r i, κ r i = (r i + 1 / 2) / 2) (r : Fin 3 → ℝ) :
    hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y') (κ r) =
      besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X') r := by
  have h1 : 1 ≤ κ r 1 ↔ 3 / 2 ≤ r 1 := by
    rw [hκ]; constructor <;> intro <;> linarith
  by_cases h : 3 / 2 ≤ r 1
  · simp only [hcompMark_cellPicture, besideMark, if_pos (h1.2 h), Nat.cast_zero, mul_zero,
      zero_add, h, if_true, cellMark, sphereCell]
    congr 1
    funext i
    simp only [innerClamp, cubeClamp, Pi.sub_apply]
    congr 2
    fin_cases i <;> simp [innerCoord, hκ] <;> ring
  · simp only [hcompMark_cellPicture, besideMark, if_neg (mt h1.1 h), Nat.cast_zero, mul_zero,
      zero_add, h, if_false, cellMark, sphereCell]
    congr 1
    funext i
    simp only [innerClamp, cubeClamp, innerCoord, hκ]
    ring_nf

/-- Two cells of spheres side by side only see the nearest point of their box. -/
theorem besideMark_hcomp_boxClamp (X X' : StepSequence G f g) (Y Y' : StepSequence G g h)
    (r : Fin 3 → ℝ) :
    besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X') (boxClamp 0 ![1, 3, 1] r) =
      besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X') r := by
  have h0 : (0 : Fin 3 → ℝ) ∈ cubeBoundary := ⟨fun i => by simp, 0, .inl rfl⟩
  exact ((isCellData_sphereCell glyph X X' (π := fun _ : (DefectObj.empty D).complex.Space => 0)
    fun _ => h0).beside (isCellData_sphereCell glyph Y Y'
      (π := fun _ : (DefectObj.empty D).complex.Space => 0) fun _ => h0)
    (i := 1) (n := 0) (m := 0) (hi := ![1, 3, 1]) (by simp) (by simp) (by norm_num)
    (fun j hj => by fin_cases j <;> simp at hj ⊢)
    fun j hj => by fin_cases j <;> simp at hj ⊢).cell r

/-- The ball of horizontal composition only sees the nearest point of its core. -/
theorem hcompMark_boxClamp (X X' : StepSequence G f g) (Y Y' : StepSequence G g h)
    (r : Fin 3 → ℝ) :
    hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y')
        (boxClamp (fun _ => 1 / 4) ![3 / 4, 7 / 4, 3 / 4] r) =
      hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y') r := by
  obtain ⟨κ, -, hκ⟩ := exists_cellScale
  obtain ⟨s, rfl⟩ := κ.surjective r
  have : boxClamp (fun _ => 1 / 4) ![3 / 4, 7 / 4, 3 / 4] (κ s) =
      κ (boxClamp 0 ![1, 3, 1] s) := by
    funext i
    fin_cases i <;> simp [boxClamp, hκ] <;> grind
  rw [this, hcompMark_cellScale glyph X X' Y Y' hκ, hcompMark_cellScale glyph X X' Y Y' hκ,
    besideMark_hcomp_boxClamp]

section HComp

variable {X X' : StepSequence G f g} {Y Y' : StepSequence G g h} {η : ℝ}

/-- Along a grid of cells and a time of two columns that reads the composites at the bottom and
at the top, two cells side by side show a flat picture of the sphere of the composites. -/
theorem exists_flat_hcompCells
    (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hX : X.HasMargin glyph η) (hX' : X'.HasMargin glyph η)
    (hY : Y.HasMargin glyph η) (hY' : Y'.HasMargin glyph η) {τ : ℝ × ℝ → ℝ}
    (hτ : IsColumnTime 1 τ)
    (bottom : ∀ x y z, z ≤ 1 / 4 →
      (X.comp Y).drawing glyph x y = X.columns glyph Y x (τ (y, z)))
    (top : ∀ x y z, 3 / 4 ≤ z →
      (X'.comp Y').drawing glyph x y = X'.columns glyph Y' x (τ (y, z)))
    (hτz : ∀ y z z', (z ≤ 1 / 4 ∧ z' ≤ 1 / 4) ∨ (3 / 4 ≤ z ∧ 3 / 4 ≤ z') → τ (y, z) = τ (y, z'))
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hτy : ∀ z, τ (y₀, z) ≤ 0 ∧ 3 ≤ τ (1 - y₀, z))
    {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hFq : ∀ q, F q = gridPoint (cellCoord η) τ (cellCoord η) q) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧
      IsFlat δ (fun q => besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X') (F q)) ∧
      EqOn (fun q => besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X') (F q))
        (sphereMark glyph (X.comp Y) (X'.comp Y')) cubeBoundary := by
  have ha := isLineCoord_cellCoord hη₀ hη
  have e3 : (![1, 2 * ((1 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = ![1, 3, 1] := by norm_num
  set Γ := besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X') with hΓ
  -- the picture in the cells
  have hΓ₁ : ∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 1 →
      Γ r = sphereMark glyph X X' (cubeClamp (r - Pi.single 1 2)) := fun r hr => by
    simp [hΓ, besideMark, sphereCell, hr]
  have hΓ₀ : ∀ r : Fin 3 → ℝ, r 1 < 3 / 2 →
      Γ r = sphereMark glyph Y Y' (cubeClamp r) := fun r hr => by
    simp [hΓ, besideMark, sphereCell, not_le.2 hr]
  have hFc : ∀ q, F q 0 = cellCoord η (q 0) ∧ F q 1 = τ (q 1, q 2) ∧ F q 2 = cellCoord η (q 2) :=
    fun q => by simp [hFq, gridPoint]
  have hbd : EqOn (fun q => Γ (F q)) (sphereMark glyph (X.comp Y) (X'.comp Y')) cubeBoundary := by
    refine eqOn_sphereMark_of_faces glyph _ _ (fun q e => ?_) (fun q e => ?_) (fun q e => ?_)
      (fun q e => ?_) (fun q e => ?_) (fun q e => ?_)
    all_goals obtain ⟨e₀, e₁, e₂⟩ := hFc q
    · have hr : F q 0 ≤ 0 := by rw [e₀, e]; exact ha.zero_lt.le
      rcases le_or_gt (3 / 2) (F q 1) with h | h
      · exact (hΓ₁ _ h).trans (sphereMark_behind glyph X X' (by simpa using hr))
      · exact (hΓ₀ _ h).trans (sphereMark_behind glyph Y Y' hr)
    · have hr : 1 ≤ F q 0 := by rw [e₀, e]; exact ha.lt_one.le
      rcases le_or_gt (3 / 2) (F q 1) with h | h
      · exact (hΓ₁ _ h).trans (sphereMark_front glyph X X' (by simpa using hr))
      · exact (hΓ₀ _ h).trans (sphereMark_front glyph Y Y' hr)
    · have hr : F q 1 < 0 := by rw [e₁, e]; exact hτ.zero_lt _
      refine (hΓ₀ _ (by linarith)).trans ?_
      rw [sphereMark_low glyph Y Y' hr.le, e₀, hY.last_cellCoord hη₀.le hη]
    · have hr : 2 * ((1 : ℕ) : ℝ) + 1 < F q 1 := by rw [e₁, e]; exact hτ.lt_one _
      norm_num at hr
      refine (hΓ₁ _ (by linarith)).trans ?_
      rw [sphereMark_high glyph X X' (by simp; linarith), Pi.sub_apply,
        Pi.single_eq_of_ne (by decide), sub_zero, e₀, hX.first_cellCoord hη₀.le hη]
    · have hr : F q 2 ≤ 0 := by rw [e₂, e]; exact ha.zero_lt.le
      rw [bottom (q 0) (q 1) (q 2) (by rw [e]; norm_num), ← e₁, StepSequence.columns]
      rcases le_or_gt (3 / 2) (F q 1) with h | h
      · rw [if_pos h]
        refine (hΓ₁ _ h).trans ?_
        rw [sphereMark_below glyph X X' (by simpa using hr)]
        simp [e₀, hX.drawing_cellCoord hη₀.le hη]
      · rw [if_neg (not_le.2 h)]
        refine (hΓ₀ _ h).trans ?_
        rw [sphereMark_below glyph Y Y' hr, e₀, hY.drawing_cellCoord hη₀.le hη]
    · have hr : 1 ≤ F q 2 := by rw [e₂, e]; exact ha.lt_one.le
      rw [top (q 0) (q 1) (q 2) (by rw [e]; norm_num), ← e₁, StepSequence.columns]
      rcases le_or_gt (3 / 2) (F q 1) with h | h
      · rw [if_pos h]
        refine (hΓ₁ _ h).trans ?_
        rw [sphereMark_above glyph X X' (by simpa using hr)]
        simp [e₀, hX'.drawing_cellCoord hη₀.le hη]
      · rw [if_neg (not_le.2 h)]
        refine (hΓ₀ _ h).trans ?_
        rw [sphereMark_above glyph Y Y' hr, e₀, hY'.drawing_cellCoord hη₀.le hη]
  set δ := min (η / 6) (min (y₀ / 2) (1 / 8)) with hδ
  have hδ₀ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have d₁ : δ ≤ η / 6 := min_le_left _ _
  have d₂ : δ ≤ y₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have d₃ : δ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hflat : IsFlat δ fun q => Γ (F q) := by
    simp only [hFq]
    refine isFlat_gridPoint (A := 1) (C := 1) (n := 1)
      (by rw [e3]; exact besideMark_hcomp_boxClamp glyph X X' Y Y') (by linarith)
      ha.mono (cellCoord_nonpos hη (by linarith)) (one_le_cellCoord hη (by linarith))
      ha.mono (cellCoord_nonpos hη (by linarith)) (one_le_cellCoord hη (by linarith))
      hτ.mono (fun z => ((hτ.mono z).monotone (by linarith : 2 * δ ≤ y₀)).trans (hτy z).1)
      (fun z => le_trans (by norm_num; exact (hτy z).2)
        ((hτ.mono z).monotone (by linarith : 1 - y₀ ≤ 1 - 2 * δ)))
      fun y z z' hz => hτz y z z' ?_
    rcases hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩
  exact ⟨δ, hδ₀, d₃, hflat, hbd⟩

/-- Along a grid of cells and a time of two columns that reads the composites at the bottom and
at the top, the ball of horizontal composition is in normal form in two cells side by side. -/
theorem isFrameNormal_hcomp_of_time (hglyph : glyph.IsLineOrTurn) (P : Presentation glyph)
    (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hX : X.HasMargin glyph η) (hX' : X'.HasMargin glyph η)
    (hY : Y.HasMargin glyph η) (hY' : Y'.HasMargin glyph η) {τ : ℝ × ℝ → ℝ}
    (hτ : IsColumnTime 1 τ)
    (bottom : ∀ x y z, z ≤ 1 / 4 →
      (X.comp Y).drawing glyph x y = X.columns glyph Y x (τ (y, z)))
    (top : ∀ x y z, 3 / 4 ≤ z →
      (X'.comp Y').drawing glyph x y = X'.columns glyph Y' x (τ (y, z)))
    (hτz : ∀ y z z', (z ≤ 1 / 4 ∧ z' ≤ 1 / 4) ∨ (3 / 4 ≤ z ∧ 3 / 4 ≤ z') → τ (y, z) = τ (y, z'))
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hτy : ∀ z, τ (y₀, z) ≤ 0 ∧ 3 ≤ τ (1 - y₀, z))
    {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hFq : ∀ q, F q = gridPoint (cellCoord η) τ (cellCoord η) q) :
    IsFrameNormal (P.hcomp X X' Y Y').toHom
      (fun x => ((P.sphereChart (X.comp Y) (X'.comp Y')).toHomeomorph x).1)
      (sphereMark glyph (X.comp Y) (X'.comp Y')) F 0 ![1, 3, 1]
      (besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X'))
      (besidePart 1 0 offCube offCube)
      (tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + Pi.single 1 2)
        fun x => ((P.sphereChart Y Y').toHomeomorph x).1) := by
  have ha := isLineCoord_cellCoord hη₀ hη
  obtain ⟨F₀, hF₀, hF₀q⟩ := exists_gridFrame one_pos one_pos ha hτ ha
  have hF := (Homeomorph.ext fun q => (hF₀q q).trans (hFq q).symm : F₀ = F) ▸ hF₀
  have e3 : (![1, 2 * ((1 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = ![1, 3, 1] := by norm_num
  rw [e3] at hF
  set Γ := besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X') with hΓ
  have hdata : IsCellData ![1, 3, 1] Γ (besidePart 1 0 offCube offCube)
      (tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + Pi.single 1 2)
        fun x => ((P.sphereChart Y Y').toHomeomorph x).1) := by
    have := IsCellData.beside
      (isCellData_sphereCell glyph X X' fun x => ((P.sphereChart X X').toHomeomorph x).2)
      (isCellData_sphereCell glyph Y Y' fun x => ((P.sphereChart Y Y').toHomeomorph x).2)
      (i := 1) (n := 0) (m := 0) (hi := ![1, 3, 1]) (by simp) (by simp) (by norm_num)
      (fun j hj => by fin_cases j <;> simp at hj ⊢) (fun j hj => by fin_cases j <;> simp at hj ⊢)
    simpa using this
  obtain ⟨δ, hδ₀, d₃, hflat, hbd⟩ :=
    exists_flat_hcompCells glyph hη₀ hη hX hX' hY hY' hτ bottom top hτz hy₀ hτy hFq
  -- the box of the ball
  obtain ⟨κ, hκA, hκ⟩ := exists_cellScale
  have hκi : ∀ r i, innerCoord (κ r i) = r i := fun r i => by
    simp only [hκ, innerCoord]; ring
  have elo : κ 0 = fun _ => 1 / 4 := funext fun i => by simp [hκ]; norm_num
  have ehi : κ ![1, 3, 1] = ![3 / 4, 7 / 4, 3 / 4] := funext fun i => by
    fin_cases i <;> simp [hκ] <;> norm_num
  have hmark : ∀ r, hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y') (κ r) = Γ r :=
    hcompMark_cellScale glyph X X' Y Y' hκ
  have hball := (P.hcomp_isBall X X' Y Y').isFrameNormal
    (isRegularPicture_hcompMark glyph hglyph X X' Y Y' _) (hF.trans_axisBox hκA elo ehi)
    (fun i => by norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun p hp i => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> fin_cases i <;> simp <;> norm_num)
    (hcompMark_boxClamp glyph X X' Y Y') hδ₀ (by linarith) (isSphereDiagram_of_eqOn glyph hglyph
      (by simpa only [Homeomorph.trans_apply, hmark] using hflat)
      (by simpa only [Homeomorph.trans_apply, hmark] using hbd))
    (by simpa only [Homeomorph.trans_apply, hmark] using hbd)
  obtain ⟨ι, ι₁, ι₂, hι⟩ := exists_axisMap (g := fun _ => innerCoord)
    (fun _ => (IsPiecewiseAffine.id.const_mul (2 : ℝ)).sub (IsPiecewiseAffine.const (1 / 2 : ℝ)))
    (fun _ x y h => by simp only [innerCoord]; linarith)
    fun _ y => ⟨(y + 1 / 2) / 2, by simp only [innerCoord]; ring⟩
  have hικ : ∀ r, ι (κ r) = r := fun r => funext fun i => by rw [hι, hκi]
  have hιq : ∀ q, κ (ι q) = q := fun q => funext fun i => by
    simp only [hκ, hι, innerCoord]; ring
  have hplace : ∀ (o q : Fin 3 → ℝ), ι (holePlace o q) = fun i => 2 * o i + q i := fun o q =>
    funext fun i => by simp only [hι, holePlace, innerCoord]; ring
  have := hball.axis (G' := Γ) (R' := besidePart 1 0 offCube offCube)
    (lo' := 0) (hi' := ![1, 3, 1])
    (π' := tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + Pi.single 1 2)
      fun x => ((P.sphereChart Y Y').toHomeomorph x).1)
    ⟨ι₁, ι₂, fun _ => innerCoord, fun _ x y h => by simp only [innerCoord]; linarith, hι⟩
    (by rw [← elo, hικ]) (by rw [← ehi, hικ]) (fun r => by rw [← hmark, hιq]) (fun r => ?_)
    fun x => ?_
  · rwa [show (F.trans κ).trans ι = F from Homeomorph.ext fun q => hικ (F q)] at this
  · simp only [holesComplement, besidePart, mem_ofPred_eq, List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, offCube, Pi.zero_apply,
      sub_zero,
      Pi.sub_apply, Nat.cast_zero, mul_zero, zero_add, hι, innerCoord]
    constructor
    · rintro (⟨h, i, hi⟩ | ⟨h, i, hi⟩)
      · refine ⟨⟨i, ?_⟩, ⟨1, .inr (by linarith)⟩⟩
        fin_cases i <;> simp at hi ⊢ <;> grind
      · refine ⟨⟨1, .inl (by simp; linarith)⟩, ⟨i, ?_⟩⟩
        rcases hi with hi | hi
        exacts [.inl (by linarith), .inr (by linarith)]
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      by_cases h : 3 / 2 ≤ 2 * r 1 - 1 / 2
      · refine .inl ⟨h, i, ?_⟩
        fin_cases i <;> simp at hi ⊢ <;> grind
      · refine .inr ⟨not_le.1 h, j, ?_⟩
        rcases hj with hj | hj
        exacts [.inl (by linarith), .inr (by linarith)]
  · rcases exists_tensor_point _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [tensorPlace_left y x hy, tensorPlace_left y x hy, hplace]
      funext i
      fin_cases i <;> simp; ring
    · rw [tensorPlace_right y x hy, tensorPlace_right y x hy, hplace]
      funext i
      simp

/-- After a small change of margins, the ball of horizontal composition is in normal form along
a grid of cells in two cells side by side. -/
theorem exists_isFrameNormal_hcomp (hglyph : glyph.IsLineOrTurn) (P : Presentation glyph)
    (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hX : X.HasMargin glyph η) (hX' : X'.HasMargin glyph η)
    (hY : Y.HasMargin glyph η) (hY' : Y'.HasMargin glyph η) :
    ∃ (τ : ℝ × ℝ → ℝ) (F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)), IsColumnTime 1 τ ∧
      (∀ q, F q = gridPoint (cellCoord η) τ (cellCoord η) q) ∧
      (∀ x y z, z ≤ 1 / 4 → (X.comp Y).drawing glyph x y = X.columns glyph Y x (τ (y, z))) ∧
      (∀ x y z, 3 / 4 ≤ z → (X'.comp Y').drawing glyph x y = X'.columns glyph Y' x (τ (y, z))) ∧
      IsFrameNormal (P.hcomp X X' Y Y').toHom
        (fun x => ((P.sphereChart (X.comp Y) (X'.comp Y')).toHomeomorph x).1)
        (sphereMark glyph (X.comp Y) (X'.comp Y')) F 0 ![1, 3, 1]
        (besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X'))
        (besidePart 1 0 offCube offCube)
        (tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + Pi.single 1 2)
          fun x => ((P.sphereChart Y Y').toHomeomorph x).1) := by
  obtain ⟨τ, hτ, bottom, top, hτz, -, y₀, hy₀, hτy⟩ :=
    StepSequence.exists_hcompTime glyph X X' Y Y'
  have ha := isLineCoord_cellCoord hη₀ hη
  obtain ⟨F, -, hFq⟩ := exists_gridFrame one_pos one_pos ha hτ ha
  exact ⟨τ, F, hτ, hFq, bottom, top, isFrameNormal_hcomp_of_time glyph hglyph P hη₀ hη hX hX'
    hY hY' hτ bottom top hτz hy₀ hτy hFq⟩

end HComp

end DefectTQFT

end
