/-
Movies of two lanes with a hole in each.
-/
import Canon.Lemmas.DefectTQFT.Gray.Crossing.LaneMovie
import Canon.Lemmas.DefectTQFT.Gray.Frame.Columns
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Cells

/-!
# Movies of two lanes with holes

In a movie with holes each lane shows the cell of a sphere, read at the height in the lane, at the
clock of the lane and at the common level. Below the level `0` only the shares of the lower
sequences are seen and above `1` those of the upper ones. Two such movies with the same shares at
the two ends differ by a homeomorphism of the cube that keeps faces, lines and marks and is exact
on the holes.

## Main definitions and results

* `DefectTQFT.holedMovie`, `DefectTQFT.holedPart`, `DefectTQFT.IsHoledFrame`.
* `DefectTQFT.IsHoledFrame.exists_map`.
-/

noncomputable section

open Set Function

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  (X X' : StepSequence G f f') (Y Y' : StepSequence G g g')

/-- The share of `m` steps done at the middle coordinate `v` of a cell. -/
def cellShare (m : ℕ) (v : ℝ) : ℝ := stepShare m ((1 - v) * m)

/-- The cells of the two lanes: the back one is lane `0`. -/
def holedCells (l : ℕ) : (Fin 3 → ℝ) → Mark D.Label :=
  if l = 0 then sphereCell glyph Y Y' else sphereCell glyph X X'

/-- Two lanes of cells of spheres with height `h`, clocks `E` and level `k`. -/
def holedMovie (h : ℝ × ℝ × ℝ → ℝ) (E : ℕ → ℝ × ℝ → ℝ) (k : ℝ → ℝ) (q : Fin 3 → ℝ) :
    Mark D.Label :=
  laneMark 1 (holedCells glyph X X' Y Y') (h (q 0, q 1, q 2)) (fun l => E l (q 1, q 2)) (k (q 2))

variable {X X' Y Y'}

/-- The point of space seen by a movie with holes. -/
def holedPoint (h : ℝ × ℝ × ℝ → ℝ) (E : ℕ → ℝ × ℝ → ℝ) (k : ℝ → ℝ) (q : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ![h (q 0, q 1, q 2),
    if 3 / 2 ≤ h (q 0, q 1, q 2) then E 1 (q 1, q 2) + 2 else E 0 (q 1, q 2), k (q 2)]

/-- The cube without the holes of a movie. -/
def holedPart (h : ℝ × ℝ × ℝ → ℝ) (E : ℕ → ℝ × ℝ → ℝ) (k : ℝ → ℝ) : Set (Fin 3 → ℝ) :=
  {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ holedPoint h E k q ∈ lanePart offCube offCube}

/-- A height, clocks and a level, increasing and translations outside the unit interval. -/
structure IsHoledFrame (h : ℝ × ℝ × ℝ → ℝ) (E : ℕ → ℝ × ℝ → ℝ) (k : ℝ → ℝ) : Prop
    extends IsMovieHeight 1 h where
  clock : ∀ l ≤ 1, IsPiecewiseAffine (E l)
  clock_mono : ∀ l ≤ 1, ∀ z, StrictMono fun y => E l (y, z)
  clock_le : ∀ l ≤ 1, ∀ z, ∀ y ≤ 0, E l (y, z) = y - 1 / 2
  clock_ge : ∀ l ≤ 1, ∀ z y, 1 ≤ y → E l (y, z) = y + 1 / 2
  level : IsPiecewiseAffine k
  level_mono : StrictMono k
  level_le : ∀ z ≤ 0, k z = z - 1 / 2
  level_ge : ∀ z, 1 ≤ z → k z = z + 1 / 2

variable {h h' : ℝ × ℝ × ℝ → ℝ} {E E' : ℕ → ℝ × ℝ → ℝ} {k k' : ℝ → ℝ}

/-- A movie with holes is two lanes of cells at the point that it sees. -/
theorem holedMovie_eq_laneCells (q : Fin 3 → ℝ) : holedMovie glyph X X' Y Y' h E k q =
    laneCells (sphereCell glyph Y Y') (sphereCell glyph X X') (holedPoint h E k q) := by
  simp only [holedMovie, laneCells, holedPoint, laneMark_succ, laneMark_zero, holedCells,
    Nat.cast_zero, mul_zero, zero_add, one_ne_zero, if_true, if_false, Matrix.cons_val_zero]
  split_ifs
  · congr 1
    funext i
    fin_cases i <;> simp [laneCorner]
  · rfl

/-- The part of a point is a lane of the part off the cube. -/
theorem laneMark_offCube_iff (q : Fin 3 → ℝ) :
    laneMark 1 (fun _ r => r ∈ offCube) (h (q 0, q 1, q 2)) (fun l => E l (q 1, q 2)) (k (q 2)) ↔
      holedPoint h E k q ∈ lanePart offCube offCube := by
  simp only [laneMark_succ, laneMark_zero, lanePart, mem_ofPred_eq, holedPoint,
    Nat.cast_zero, mul_zero, zero_add, Matrix.cons_val_zero]
  split_ifs with hh
  · have e : (![h (q 0, q 1, q 2), E 1 (q 1, q 2) + 2, k (q 2)] : Fin 3 → ℝ) - laneCorner =
        ![h (q 0, q 1, q 2) - 2, E 1 (q 1, q 2), k (q 2)] :=
      funext fun i => by fin_cases i <;> simp [laneCorner]
    simp only [hh, true_and, not_lt.2 hh, false_and, or_false, e]
  · simp only [hh, false_and, false_or, not_le.1 hh, true_and]

variable (X X' Y Y')

/-- Cells of spheres show bulks beside the unit interval, whatever the middle coordinate. -/
theorem holedCells_outside (l : ℕ) {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) (v v' w : ℝ) :
    holedCells glyph X X' Y Y' l ![x, v, w] = holedCells glyph X X' Y Y' l ![x, v', w] ∧
      (holedCells glyph X X' Y Y' l ![x, v, w]).stratum.1 = 3 := by
  have key : ∀ {p r : D.Label 3} {j j' : SurfaceWord A.data p r} (Z Z' : StepSequence G j j'),
      sphereCell glyph Z Z' ![x, v, w] = sphereCell glyph Z Z' ![x, v', w] ∧
        (sphereCell glyph Z Z' ![x, v, w]).stratum.1 = 3 := fun {_ _ _ _} Z Z' => by
    refine ⟨sphereCell_ends glyph Z Z' x v v' w hx, ?_⟩
    unfold sphereCell
    rcases hx with hx | hx
    · rw [sphereMark_behind glyph Z Z' (q := ![x, v, w]) hx]; rfl
    · rw [sphereMark_front glyph Z Z' (q := ![x, v, w]) hx]; rfl
  unfold holedCells
  split_ifs <;> exact key _ _

/-- Below the level `0` a movie with holes is a movie of the lower sequences. -/
theorem holedMovie_of_le (q : Fin 3 → ℝ) (hq : k (q 2) ≤ 0) :
    holedMovie glyph X X' Y Y' h E k q =
      laneMovie glyph X Y h (fun l w => (1 - E l w) * laneLength X Y l) q := by
  simp only [holedMovie_eq_laneCells, laneCells, holedPoint, Matrix.cons_val_zero, laneMovie_apply]
  split_ifs <;> unfold sphereCell
  · refine (sphereMark_below glyph X X' ?_).trans ?_
    · simpa [laneCorner] using hq
    · simp [StepSequence.drawing, laneCorner, laneLength]
  · refine (sphereMark_below glyph Y Y' ?_).trans ?_
    · simpa using hq
    · simp [StepSequence.drawing, laneLength]

/-- Above the level `1` a movie with holes is a movie of the upper sequences. -/
theorem holedMovie_of_ge (q : Fin 3 → ℝ) (hq : 1 ≤ k (q 2)) :
    holedMovie glyph X X' Y Y' h E k q =
      laneMovie glyph X' Y' h (fun l w => (1 - E l w) * laneLength X' Y' l) q := by
  simp only [holedMovie_eq_laneCells, laneCells, holedPoint, Matrix.cons_val_zero, laneMovie_apply]
  split_ifs <;> unfold sphereCell
  · refine (sphereMark_above glyph X X' ?_).trans ?_
    · simpa [laneCorner] using hq
    · simp [StepSequence.drawing, laneCorner, laneLength]
  · refine (sphereMark_above glyph Y Y' ?_).trans ?_
    · simpa using hq
    · simp [StepSequence.drawing, laneLength]

variable {X X' Y Y'}

/-- Outside the open levels all is in the part. -/
theorem holedPoint_mem_of_level {q : Fin 3 → ℝ} (hq : k (q 2) ≤ 0 ∨ 1 ≤ k (q 2)) :
    holedPoint h E k q ∈ lanePart offCube offCube := by
  rcases le_or_gt (3 / 2) (holedPoint h E k q 0) with hh | hh
  · exact .inl ⟨hh, 2, by simpa [holedPoint, laneCorner] using hq⟩
  · exact .inr ⟨hh, 2, by simpa [holedPoint] using hq⟩

namespace IsHoledFrame

variable (F : IsHoledFrame h E k) (F' : IsHoledFrame h' E' k')
include F

/-- A point is known by what it sees. -/
theorem holedPoint_injective : Injective (holedPoint h E k) := fun q q' e => by
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  simp only [holedPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
  have hz := F.level_mono.injective e2
  rw [← e0] at e1
  have hy : q 1 = q' 1 := by
    split_ifs at e1
    · exact (F.clock_mono 1 le_rfl (q' 2)).injective (by
        rw [hz] at e1; simpa using add_right_cancel e1)
    · exact (F.clock_mono 0 zero_le_one (q' 2)).injective (by rw [hz] at e1; exact e1)
  funext i
  fin_cases i
  · exact (F.height_mono (q' 1) (q' 2)).injective (by
      show h (q 0, q' 1, q' 2) = h (q' 0, q' 1, q' 2)
      rw [← hy, ← hz]
      simpa [hy, hz] using e0)
  exacts [hy, hz]

/-- What a point outside the part sees is inside the cube. -/
theorem mem_Ioo_of_notMem {q : Fin 3 → ℝ} (hq : holedPoint h E k q ∉ lanePart offCube offCube)
    (i : Fin 3) : q i ∈ Ioo (0 : ℝ) 1 := by
  have hz : q 2 ∈ Ioo (0 : ℝ) 1 := by
    by_contra hn
    refine hq (holedPoint_mem_of_level ?_)
    simp only [mem_Ioo, not_and, not_lt] at hn
    rcases le_or_gt (q 2) 0 with h | h
    · exact .inl (by rw [F.level_le _ h]; linarith)
    · exact .inr (by rw [F.level_ge _ (hn h)]; linarith [hn h])
  simp only [lanePart, mem_ofPred_eq, holedPoint, not_or, not_and, Matrix.cons_val_zero] at hq
  have key : q 0 ∈ Ioo (0 : ℝ) 1 ∧ q 1 ∈ Ioo (0 : ℝ) 1 := by
    by_cases hh : 3 / 2 ≤ h (q 0, q 1, q 2)
    · have hc := notMem_offCube.1 (hq.1 hh)
      have h0 := hc 0
      have h1 := hc 1
      simp [laneCorner, hh] at h0 h1
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> by_contra hn <;> simp only [not_lt] at hn
      · rw [F.height_le _ _ _ hn] at h0; linarith
      · rw [F.height_ge _ _ _ hn] at h0; norm_num at h0; linarith
      · rw [F.clock_le 1 le_rfl _ _ hn] at h1; linarith
      · rw [F.clock_ge 1 le_rfl _ _ hn] at h1; linarith
    · have hc := notMem_offCube.1 (hq.2 (not_le.1 hh))
      have h0 := hc 0
      have h1 := hc 1
      simp [hh] at h0 h1
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> by_contra hn <;> simp only [not_lt] at hn
      · rw [F.height_le _ _ _ hn] at h0; linarith
      · rw [F.height_ge _ _ _ hn] at h0; norm_num at h0; linarith
      · rw [F.clock_le 0 zero_le_one _ _ hn] at h1; linarith
      · rw [F.clock_ge 0 zero_le_one _ _ hn] at h1; linarith
  fin_cases i
  exacts [key.1, key.2, hz]

include F'

/-- Two movies with holes with the same shares at both ends differ by a homeomorphism of the cube
that keeps marks, faces and lines and is exact on the holes. -/
theorem exists_map {ε : ℝ} (hε : 0 < ε) (hk : k ε ≤ 0 ∧ 1 ≤ k (1 - ε))
    (lo : ∀ l ≤ 1, ∀ y z z', z ≤ ε → z' ≤ ε →
      cellShare (laneLength X Y l) (E' l (y, z')) = cellShare (laneLength X Y l) (E l (y, z)))
    (hi : ∀ l ≤ 1, ∀ y z z', 1 - ε ≤ z → 1 - ε ≤ z' →
      cellShare (laneLength X' Y' l) (E' l (y, z')) = cellShare (laneLength X' Y' l) (E l (y, z))) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
      KeepsMarks T (holedPart h E k) (holedMovie glyph X X' Y Y' h E k)
        (holedMovie glyph X X' Y Y' h' E' k') ∧
      T '' holedPart h E k = holedPart h' E' k' ∧ IsCubeMap T ∧ IsCubeMap T.symm ∧
      (∀ j : Fin 2 × Bool, ∀ q ∈ cubeFacet (j.1.succ, j.2), ∀ q' ∈ cubeFacet (j.1.succ, j.2),
        (∀ i, i ≠ 0 → q' i = q i) → ∀ i, i ≠ 0 → T q' i = T q i) ∧
      ∀ q, k (q 2) ∈ Icc (0 : ℝ) 1 →
        (h (q 0, q 1, q 2) ∈ Icc (0 : ℝ) 1 ∨ h (q 0, q 1, q 2) ∈ Icc (2 : ℝ) 3) →
        holedPoint h' E' k' (T q) = holedPoint h E k q := by
  set f₂ : ℝ × ℝ → ℝ := fun p => k' p.1 with hf₂
  have m₂ : ∀ e : ℝ, StrictMono fun s => f₂ (s, e) := fun _ => F'.level_mono
  have s₂ : ∀ e : ℝ, Surjective fun s => f₂ (s, e) := fun e w =>
    mem_range_of_exists_le_of_exists_ge (F'.level.continuous)
      ⟨min 0 w, by
        show k' _ ≤ w
        rw [F'.level_le _ (min_le_left _ _)]; linarith [min_le_right 0 w]⟩
      ⟨max 1 w, by
        show w ≤ k' _
        rw [F'.level_ge _ (le_max_left _ _)]; linarith [le_max_right 1 w]⟩
  set γ : ℝ → ℝ := fun z => fibreInverse f₂ (k z, 0) with hγ
  have eγ : ∀ z, k' (γ z) = k z := fun z => apply_fibreInverse (f := f₂) s₂ _ _
  have pγ : IsPiecewiseAffine γ := (isPiecewiseAffine_fibreInverse
    (F'.level.comp IsPiecewiseAffine.fst) m₂ s₂).comp (F.level.prodMk (IsPiecewiseAffine.const 0))
  have mγ : StrictMono γ := fun z z' e => F'.level_mono.lt_iff_lt.1 (by
    rw [eγ, eγ]; exact F.level_mono e)
  have γout : ∀ z, z ≤ 0 ∨ 1 ≤ z → γ z = z := fun z hz => F'.level_mono.injective (by
    rw [eγ]
    rcases hz with hz | hz
    · rw [F.level_le z hz, F'.level_le z hz]
    · rw [F.level_ge z hz, F'.level_ge z hz])
  have sγ : Surjective γ := fun w => mem_range_of_exists_le_of_exists_ge pγ.continuous
    ⟨min 0 w, by rw [γout _ (.inl (min_le_left _ _))]; exact min_le_right _ _⟩
    ⟨max 1 w, by rw [γout _ (.inr (le_max_left _ _))]; exact le_max_right _ _⟩
  obtain ⟨za, hza⟩ := sγ ε
  obtain ⟨zb, hzb⟩ := sγ (1 - ε)
  have hza0 : 0 < za := mγ.lt_iff_lt.1 (by rw [hza, γout 0 (.inl le_rfl)]; exact hε)
  have hzb1 : zb < 1 := mγ.lt_iff_lt.1 (by rw [hzb, γout 1 (.inr le_rfl)]; linarith)
  set ε₀ : ℝ := min ε (min za (1 - zb))
  have hε₀ : 0 < ε₀ := lt_min hε (lt_min hza0 (by linarith))
  have loγ : ∀ z ≤ ε₀, z ≤ ε ∧ γ z ≤ ε ∧ k z ≤ 0 := fun z hz =>
    ⟨hz.trans (min_le_left _ _),
      hza ▸ mγ.monotone (hz.trans ((min_le_right _ _).trans (min_le_left _ _))),
      (F.level_mono.monotone (hz.trans (min_le_left _ _))).trans hk.1⟩
  have hiγ : ∀ z, 1 - ε₀ ≤ z → 1 - ε ≤ z ∧ 1 - ε ≤ γ z ∧ 1 ≤ k z := fun z hz =>
    ⟨le_trans (by linarith [min_le_left ε (min za (1 - zb))]) hz,
      hzb ▸ mγ.monotone (le_trans
        (by linarith [min_le_right ε (min za (1 - zb)), min_le_right za (1 - zb)]) hz),
      hk.2.trans (F.level_mono.monotone
        (le_trans (by linarith [min_le_left ε (min za (1 - zb))]) hz))⟩
  have sE : ∀ l ≤ 1, ∀ z, Surjective fun y => E' l (y, z) := fun l hl z w =>
    mem_range_of_exists_le_of_exists_ge ((F'.clock l hl).continuous.comp (by fun_prop))
      ⟨min 0 w, by rw [F'.clock_le l hl z _ (min_le_left _ _)]; linarith [min_le_right 0 w]⟩
      ⟨max 1 w, by rw [F'.clock_ge l hl z _ (le_max_left _ _)]; linarith [le_max_right 1 w]⟩
  set t : ℝ → ℝ := fun z => max (1 - z * ε₀⁻¹) (1 - (1 - z) * ε₀⁻¹) with ht
  set raw : ℕ → ℝ × ℝ → ℝ := fun l w => fibreInverse (E' l) (E l w, γ w.2)
  set β : ℕ → ℝ × ℝ → ℝ := fun l w => blend 1 (t w.2) (raw l w) w.1 with hβ
  have eraw : ∀ l ≤ 1, ∀ y z, E' l (raw l (y, z), γ z) = E l (y, z) := fun l hl y z =>
    apply_fibreInverse (f := E' l) (sE l hl) _ _
  have mraw : ∀ l ≤ 1, ∀ z, StrictMono fun y => raw l (y, z) := fun l hl z y y' e => by
    refine (F'.clock_mono l hl (γ z)).lt_iff_lt.1 ?_
    show E' l (raw l (y, z), γ z) < E' l (raw l (y', z), γ z)
    rw [eraw l hl, eraw l hl]
    exact F.clock_mono l hl z e
  have raw0 : ∀ l ≤ 1, ∀ z, ∀ y ≤ 0, raw l (y, z) = y := fun l hl z y hy =>
    (F'.clock_mono l hl (γ z)).injective (by
      show E' l (raw l (y, z), γ z) = E' l (y, γ z)
      rw [eraw l hl, F.clock_le l hl z y hy, F'.clock_le l hl _ y hy])
  have raw1 : ∀ l ≤ 1, ∀ z y, 1 ≤ y → raw l (y, z) = y := fun l hl z y hy =>
    (F'.clock_mono l hl (γ z)).injective (by
      show E' l (raw l (y, z), γ z) = E' l (y, γ z)
      rw [eraw l hl, F.clock_ge l hl z y hy, F'.clock_ge l hl _ y hy])
  have βmid : ∀ l ≤ 1, ∀ y z, ε₀ ≤ z → z ≤ 1 - ε₀ → β l (y, z) = raw l (y, z) :=
    fun l hl y z hz hz' => by
      have hgap : |raw l (y, z) - y| ≤ 1 := by
        have := abs_sub_le_of_eq_outside (f := fun y => raw l (y, z)) (g := id) zero_le_one
          (mraw l hl z).monotone monotone_id (raw0 l hl z) (raw1 l hl z) y
        simpa [raw0 l hl z 0 le_rfl, raw1 l hl z 1 le_rfl] using this
      have h₁ : 1 ≤ z * ε₀⁻¹ := by rw [le_mul_inv_iff₀ hε₀]; linarith
      have h₂ : 1 ≤ (1 - z) * ε₀⁻¹ := by rw [le_mul_inv_iff₀ hε₀]; linarith
      have : t z ≤ 0 := max_le (by linarith) (by linarith)
      exact blend_eq_left (hgap.trans (by linarith))
  obtain ⟨T, hbox, hc, hc', hl, hTq, hG, hlane, hK⟩ := exists_cubeFrameMap.{u} F.toIsMovieHeight
    F'.toIsMovieHeight pγ mγ sγ (γout 0 (.inl le_rfl)) (γout 1 (.inr le_rfl)) (b := β)
    (fun l hl => IsPiecewiseAffine.blend 1
      ((((IsPiecewiseAffine.const 1).sub (IsPiecewiseAffine.snd.mul_const _)).max
        ((IsPiecewiseAffine.const 1).sub
          (((IsPiecewiseAffine.const 1).sub IsPiecewiseAffine.snd).mul_const _))))
      ((isPiecewiseAffine_fibreInverse (F'.clock l hl) (F'.clock_mono l hl) (sE l hl)).comp
        ((F.clock l hl).prodMk (pγ.comp IsPiecewiseAffine.snd))) IsPiecewiseAffine.fst)
    (fun l hl z => blend_strictMono (f := fun y => raw l (y, z)) (g := id) 1 (t z) (mraw l hl z)
      strictMono_id)
    (fun l hl z y hy => by simp [hβ, raw0 l hl z y hy, blend_self])
    (fun l hl z y hy => by simp [hβ, raw1 l hl z y hy, blend_self])
    (fun z hz l hl y => by
      have : (1 : ℝ) ≤ t z := by rcases hz with rfl | rfl <;> simp [ht]
      show blend 1 (t z) (raw l (y, z)) y = y
      rw [blend, max_eq_right (show 1 * (1 - t z) ≤ 0 by linarith)]
      simp)
  have sh : ∀ (L : ℕ → ℕ) (z : ℝ),
      (∀ l ≤ 1, ∀ y, cellShare (L l) (E' l (y, γ z)) = cellShare (L l) (E l (y, z))) →
      ∀ l ≤ 1, ∀ y, cellShare (L l) (E' l (β l (y, z), γ z)) = cellShare (L l) (E l (y, z)) :=
    fun L z e l hl y => by
      have e' : cellShare (L l) (E' l (raw l (y, z), γ z)) = cellShare (L l) (E' l (y, γ z)) := by
        rw [eraw l hl, e l hl]
      refine ((stepShare_eq_of_mem e' ?_).trans ?_)
      · have anti : Antitone fun x => (1 - E' l (x, γ z)) * (L l : ℝ) := fun x x' hx =>
          mul_le_mul_of_nonneg_right (by linarith [(F'.clock_mono l hl (γ z)).monotone hx])
            (Nat.cast_nonneg _)
        exact anti.image_uIcc_subset ⟨_, blend_mem_uIcc 1 (t z) (raw l (y, z)) y, rfl⟩
      · show cellShare (L l) (E' l (raw l (y, z), γ z)) = _
        rw [eraw l hl]
  -- the marks and the part are carried
  have marks : ∀ q, holedMovie glyph X X' Y Y' h' E' k' (T q) =
      holedMovie glyph X X' Y Y' h E k q := fun q => by
    have hslice : holedMovie glyph X X' Y Y' h' E' k' (T q) = laneMark 1
        (holedCells glyph X X' Y Y') (h (q 0, q 1, q 2))
        (fun l => E' l (β l (q 1, q 2), γ (q 2))) (k (q 2)) := by
      refine (hG (laneMark 1 (holedCells glyph X X' Y Y'))
        (isSlice_laneMark fun l _ x v v' w hx => (holedCells_outside glyph _ _ _ _ l hx v v' w).1)
        (fun l w => E' l (β l w, γ w.2)) E' k k' eγ (fun l _ y z => rfl) q)
    rcases le_or_gt ε₀ (q 2) with h₁ | h₁
    · rcases le_or_gt (q 2) (1 - ε₀) with h₂ | h₂
      · rw [hslice]
        refine isSlice_laneMark
          (fun l _ x v v' w hx => (holedCells_outside glyph _ _ _ _ l hx v v' w).1) _ _ _ _
          fun l hl _ => ?_
        show E' l (β l (q 1, q 2), γ (q 2)) = E l (q 1, q 2)
        rw [βmid l hl _ _ h₁ h₂, eraw l hl]
      · obtain ⟨a₁, a₂, a₃⟩ := hiγ _ h₂.le
        rw [hslice]
        refine (holedMovie_of_ge glyph X X' Y Y' (h := h)
          (E := fun l w => E' l (β l w, γ w.2)) q a₃).trans
          ((laneMovie_congr (glyph := glyph) rfl fun l hl => ?_).trans
            (holedMovie_of_ge glyph X X' Y Y' q a₃).symm)
        exact sh _ (q 2) (fun l hl y => hi l hl y _ _ a₁ a₂) l hl (q 1)
    · obtain ⟨a₁, a₂, a₃⟩ := loγ _ h₁.le
      rw [hslice]
      refine (holedMovie_of_le glyph X X' Y Y' (h := h)
        (E := fun l w => E' l (β l w, γ w.2)) q a₃).trans
        ((laneMovie_congr (glyph := glyph) rfl fun l hl => ?_).trans
          (holedMovie_of_le glyph X X' Y Y' q a₃).symm)
      exact sh _ (q 2) (fun l hl y => lo l hl y _ _ a₁ a₂) l hl (q 1)
  have part : ∀ q, holedPoint h' E' k' (T q) ∈ lanePart offCube offCube ↔
      holedPoint h E k q ∈ lanePart offCube offCube := fun q => by
    have hP : ∀ l ≤ 1, ∀ x v v' w : ℝ, x ≤ 0 ∨ 1 ≤ x →
        ((![x, v, w] : Fin 3 → ℝ) ∈ offCube) = ((![x, v', w] : Fin 3 → ℝ) ∈ offCube) :=
      fun l _ x v v' w hx => propext (iff_of_true ⟨0, by simpa using hx⟩ ⟨0, by simpa using hx⟩)
    have hslice : laneMark 1 (fun (_ : ℕ) r => r ∈ offCube) (h' (T q 0, T q 1, T q 2))
        (fun l => E' l (T q 1, T q 2)) (k' (T q 2)) =
      laneMark 1 (fun (_ : ℕ) r => r ∈ offCube) (h (q 0, q 1, q 2))
        (fun l => E' l (β l (q 1, q 2), γ (q 2))) (k (q 2)) :=
      congrArg ULift.down (hG (fun u v w => ULift.up.{u} (laneMark 1
          (fun (_ : ℕ) r => r ∈ offCube) u v w))
        (fun u w v v' e => congrArg ULift.up (isSlice_laneMark hP u w v v' e))
        (fun l w => E' l (β l w, γ w.2)) E' k k' eγ (fun l _ y z => rfl) q)
    rw [← laneMark_offCube_iff, ← laneMark_offCube_iff]
    rw [hslice]
    rcases le_or_gt ε₀ (q 2) with h₁ | h₁
    · rcases le_or_gt (q 2) (1 - ε₀) with h₂ | h₂
      · refine iff_of_eq (isSlice_laneMark hP _ _ _ _ fun l hl _ => ?_)
        show E' l (β l (q 1, q 2), γ (q 2)) = E l (q 1, q 2)
        rw [βmid l hl _ _ h₁ h₂, eraw l hl]
      · exact iff_of_true ((laneMark_offCube_iff (h := h)
          (E := fun l w => E' l (β l w, γ w.2)) q).2
            (holedPoint_mem_of_level (.inr (hiγ _ h₂.le).2.2)))
          ((laneMark_offCube_iff q).2 (holedPoint_mem_of_level (.inr (hiγ _ h₂.le).2.2)))
    · exact iff_of_true ((laneMark_offCube_iff (h := h)
        (E := fun l w => E' l (β l w, γ w.2)) q).2
          (holedPoint_mem_of_level (.inl (loγ _ h₁.le).2.2)))
        ((laneMark_offCube_iff q).2 (holedPoint_mem_of_level (.inl (loγ _ h₁.le).2.2)))
  refine ⟨T, hK (fun q _ => marks q) (fun q _ hq => ?_), ?_, hc, hc', hl, fun q hk₀ hh => ?_⟩
  · by_contra hn
    simp only [not_exists, not_and] at hn
    rw [show (holedMovie glyph X X' Y Y' h E k q).stratum.1 = 3 from
      stratum_laneMark_of_gap (fun l _ x v w hx => (holedCells_outside glyph _ _ _ _ l hx v v w).2)
        hn _ _] at hq
    exact absurd hq (by decide)
  · have mem : ∀ q, T q ∈ Icc (0 : Fin 3 → ℝ) 1 ↔ q ∈ Icc (0 : Fin 3 → ℝ) 1 := fun q => by
      conv_lhs => rw [← hbox]
      exact T.injective.mem_set_image
    ext p
    obtain ⟨q, rfl⟩ := T.surjective p
    rw [T.injective.mem_set_image]
    refine and_congr ?_ (part q).symm
    have := (mem q).symm
    simpa only [mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, forall_and] using this
  · have hz₁ : ε₀ ≤ q 2 := by
      by_contra hn
      have := (F.level_mono (lt_of_lt_of_le (not_le.1 hn) (min_le_left _ _))).trans_le hk.1
      linarith [hk₀.1]
    have hz₂ : q 2 ≤ 1 - ε₀ := by
      by_contra hn
      have := hk.2.trans_lt (F.level_mono (show 1 - ε < q 2 by
        linarith [not_le.1 hn, min_le_left ε (min za (1 - zb))]))
      linarith [hk₀.2]
    have key : ∀ l : ℕ, l ≤ 1 → h (q 0, q 1, q 2) ∈ Icc (2 * (l : ℝ)) (2 * l + 1) →
        E' l (T q 1, T q 2) = E l (q 1, q 2) := fun l hl hu => by
      rw [hlane l hl q hu, (hTq q).2, βmid l hl _ _ hz₁ hz₂, eraw l hl]
    have e2 : k' (T q 2) = k (q 2) := by rw [(hTq q).2, eγ]
    simp only [holedPoint, (hTq q).1, e2]
    split_ifs with h₃
    · rw [key 1 le_rfl (by
        rcases hh with hh | hh
        · linarith [hh.2]
        · norm_num; exact hh)]
    · rw [key 0 zero_le_one (by
        rcases hh with hh | hh
        · norm_num; exact hh
        · linarith [hh.1])]

end IsHoledFrame

end DefectTQFT

end
