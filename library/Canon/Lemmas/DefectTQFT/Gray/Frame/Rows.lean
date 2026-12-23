/-
Normal forms in two rows of levels.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.VCompForm
import Canon.Lemmas.DefectTQFT.Gray.Frame.Map
import Mathlib.Order.Monotone.Union

/-!
# Normal forms in two rows

Normal forms along grids of the same columns, the upper one a single row of levels, whose times
meet, are put into the two cells of the ball of vertical composition. The result is a normal form
in the rows of both, one above the other, along a grid again, so rows can be added one by one.

## Main results

* `DefectTQFT.exists_rowLevels`.
* `DefectTQFT.IsFrameNormal.fill_rows`.
-/

noncomputable section

open Function Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {η B : ℝ} {b : ℝ → ℝ}

/-- The levels of some rows up to `B`, given by `b`, followed by a row of cell coordinates. -/
def rowLevels (η B : ℝ) (b : ℝ → ℝ) (w : ℝ) : ℝ :=
  b (min w 1) + (B + 1 / 2 - b 1) * max 0 (min 1 (2 * (w - 1))) +
    (1 / 2 - η / 2) * max 0 (min 1 (2 * (w - 3 / 2))) +
      (cellCoord η (max 0 (w - 2)) + η / 2 - max 0 (w - 3) / 4)

/-- The levels of rows with one more row on top, and their first properties. -/
theorem exists_rowLevels (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hb : IsLineCoord B b)
    (hb₁ : b 1 < B + 1 / 2) :
    ∃ c : ℝ → ℝ, IsPiecewiseAffine c ∧ StrictMono c ∧ Surjective c ∧ c (3 / 2) = B + 1 / 2 ∧
      c (-1 / 2) < 0 ∧ B + 2 < c (7 / 2) ∧ c (7 / 2) < B + 5 / 2 ∧ (∀ w ≤ 1, c w = b w) ∧
      (∀ w ∈ Icc (2 : ℝ) 3, c w = B + 1 + cellCoord η (w - 2)) ∧
      ∀ w, 3 ≤ w → c w = B + 1 + cellCoord η (w - 2) - (w - 3) / 4 := by
  have c₀ : cellCoord η 0 = -(η / 2) := by simp only [cellCoord]; grind
  have low : ∀ w ≤ 1, rowLevels η B b w = b w := fun w hw => by
    rw [rowLevels, min_eq_left hw, max_eq_left ((min_le_right _ _).trans (by linarith)),
      max_eq_left ((min_le_right _ _).trans (by linarith)), max_eq_left (by linarith : w - 2 ≤ 0),
      max_eq_left (by linarith : w - 3 ≤ 0), c₀]
    ring
  have mid₁ : ∀ w ∈ Icc (1 : ℝ) (3 / 2),
      rowLevels η B b w = b 1 + (B + 1 / 2 - b 1) * (2 * (w - 1)) := fun w hw => by
    rw [rowLevels, min_eq_right hw.1, min_eq_right (by linarith [hw.2] : 2 * (w - 1) ≤ 1),
      max_eq_right (by linarith [hw.1] : 0 ≤ 2 * (w - 1)),
      max_eq_left ((min_le_right _ _).trans (by linarith [hw.2])),
      max_eq_left (by linarith [hw.2] : w - 2 ≤ 0), max_eq_left (by linarith [hw.2] : w - 3 ≤ 0),
      c₀]
    ring
  have mid₂ : ∀ w ∈ Icc (3 / 2 : ℝ) 2,
      rowLevels η B b w = B + 1 / 2 + (1 / 2 - η / 2) * (2 * (w - 3 / 2)) := fun w hw => by
    rw [rowLevels, min_eq_right (by linarith [hw.1] : (1 : ℝ) ≤ w),
      min_eq_left (by linarith [hw.1] : (1 : ℝ) ≤ 2 * (w - 1)), max_eq_right zero_le_one,
      min_eq_right (by linarith [hw.2] : 2 * (w - 3 / 2) ≤ 1),
      max_eq_right (by linarith [hw.1] : 0 ≤ 2 * (w - 3 / 2)),
      max_eq_left (by linarith [hw.2] : w - 2 ≤ 0), max_eq_left (by linarith [hw.2] : w - 3 ≤ 0),
      c₀]
    ring
  have high : ∀ w, 2 ≤ w →
      rowLevels η B b w = B + 1 + (cellCoord η (w - 2) - max 0 (w - 3) / 4) := fun w hw => by
    rw [rowLevels, min_eq_right (by linarith : (1 : ℝ) ≤ w),
      min_eq_left (by linarith : (1 : ℝ) ≤ 2 * (w - 1)), max_eq_right zero_le_one,
      min_eq_left (by linarith : (1 : ℝ) ≤ 2 * (w - 3 / 2)), max_eq_right zero_le_one,
      max_eq_right (by linarith : 0 ≤ w - 2)]
    ring
  have hm : StrictMono (rowLevels η B b) := by
    have m₀ : StrictMonoOn (rowLevels η B b) (Iic 1) := fun w hw w' hw' h => by
      rw [low w hw, low w' hw']
      exact hb.mono h
    have m₁ : StrictMonoOn (rowLevels η B b) (Icc 1 (3 / 2)) := fun w hw w' hw' h => by
      rw [mid₁ w hw, mid₁ w' hw']
      nlinarith
    have m₂ : StrictMonoOn (rowLevels η B b) (Icc (3 / 2) 2) := fun w hw w' hw' h => by
      rw [mid₂ w hw, mid₂ w' hw']
      nlinarith
    have m₃ : StrictMonoOn (rowLevels η B b) (Ici 2) := fun w hw w' hw' h => by
      rw [high w hw, high w' hw']
      simp only [cellCoord]
      grind
    have k₁ := StrictMonoOn.union m₀ m₁
      (show IsGreatest (Iic (1 : ℝ)) 1 from ⟨self_mem_Iic, fun x hx => hx⟩)
      (isLeast_Icc (by norm_num))
    rw [Iic_union_Icc_eq_Iic (by norm_num : (1 : ℝ) ≤ 3 / 2)] at k₁
    have k₂ := StrictMonoOn.union k₁ m₂ (show IsGreatest (Iic (3 / 2 : ℝ)) (3 / 2) from
      ⟨self_mem_Iic, fun x hx => hx⟩) (isLeast_Icc (by norm_num))
    rw [Iic_union_Icc_eq_Iic (by norm_num : (3 / 2 : ℝ) ≤ 2)] at k₂
    exact StrictMonoOn.Iic_union_Ici k₂ m₃
  have hpa : IsPiecewiseAffine (rowLevels η B b) := by
    have c := fun r : ℝ => IsPiecewiseAffine.const (E := ℝ) r
    have t := IsPiecewiseAffine.id (E := ℝ)
    exact (((hb.pa.comp (t.min (c 1))).add
      (((c 0).max ((c 1).min ((t.sub (c 1)).const_mul 2))).const_mul _)).add
      (((c 0).max ((c 1).min ((t.sub (c (3 / 2))).const_mul 2))).const_mul _)).add
      ((((isLineCoord_cellCoord hη₀ hη).pa.comp ((c 0).max (t.sub (c 2)))).add (c (η / 2))).sub
        (by simpa [div_eq_mul_inv] using ((c 0).max (t.sub (c 3))).mul_const (4 : ℝ)⁻¹))
  refine ⟨rowLevels η B b, hpa, hm, fun u => ?_, ?_, ?_, ?_, ?_, low, fun w hw => ?_,
    fun w hw => ?_⟩
  · obtain ⟨w₀, hw₀⟩ := hb.surj (min u (b 1))
    obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = max 4 (2 * (u - B)) := ⟨_, rfl⟩
    refine mem_range_of_exists_le_of_exists_ge hpa.continuous ⟨w₀, ?_⟩ ⟨w₁, ?_⟩
    · rw [low w₀ (hb.mono.le_iff_le.1 (hw₀.trans_le (min_le_right _ _))), hw₀]
      exact min_le_left _ _
    · rw [high w₁ (by rw [hw₁]; linarith [le_max_left 4 (2 * (u - B))]), hw₁]
      simp only [cellCoord]
      grind
  · rw [mid₁ _ ⟨by norm_num, le_rfl⟩]
    ring
  · rw [low _ (by norm_num)]
    exact (hb.mono (by norm_num)).trans hb.zero_lt
  · rw [high _ (by norm_num)]
    simp only [cellCoord]
    grind
  · rw [high _ (by norm_num)]
    simp only [cellCoord]
    grind
  · rw [high w hw.1, max_eq_left (by linarith [hw.2] : w - 3 ≤ 0)]
    ring
  · rw [high w (by linarith), max_eq_right (by linarith : 0 ≤ w - 3)]
    ring

variable {D : DefectData.{u} 3} {M M' N S S' : DefectObj D} {f₁ : M ⟶ S} {f₂ : M' ⟶ S'}
  {g : S ⊗ S' ⟶ N} {ν ν₁ ν₂ : (Fin 3 → ℝ) → Mark D.Label}
  {σ : N.complex.Space → Fin 3 → ℝ} {F F₁ F₂ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
  {G G₁ G₂ : (Fin 3 → ℝ) → Mark D.Label} {R₁ R₂ : Set (Fin 3 → ℝ)}
  {π₁ : M.complex.Space → Fin 3 → ℝ} {π₂ : M'.complex.Space → Fin 3 → ℝ}
  {A : ℝ} {a b₁ : ℝ → ℝ} {τ₁ τ₂ : ℝ × ℝ → ℝ} {n m : ℕ}

/-- Normal forms along grids of the same columns whose times meet, put into the two cells one
above the other, are in normal form along a grid in their rows one above the other. -/
theorem IsFrameNormal.fill_rows
    {ψ₁ : S.complex.PictureIso cubeBoundary ν₁ fun q => [cubeOutward q]}
    {ψ₂ : S'.complex.PictureIso cubeBoundary ν₂ fun q => [cubeOutward q]}
    (hν₁ : IsTame cubeBoundary ν₁ (fun q => [cubeOutward q]) 1)
    (hs₁ : IsSteady cubeBoundary ν₁)
    (hν₂ : IsTame cubeBoundary ν₂ (fun q => [cubeOutward q]) 1)
    (hs₂ : IsSteady cubeBoundary ν₂)
    (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hA : 0 < A) (ha : IsLineCoord A a)
    (hb : IsLineCoord (2 * m + 1) b₁) (hb₁ : b₁ 1 < 2 * m + 3 / 2)
    (hτ₁ : IsColumnTime n τ₁) (hτ₂ : IsColumnTime n τ₂) (meet : ∀ y, τ₁ (y, 1) = τ₂ (y, 0))
    (hF₁ : ∀ q, F₁ q = gridPoint a τ₁ b₁ q) (hF₂ : ∀ q, F₂ q = gridPoint a τ₂ (cellCoord η) q)
    (hF : ∀ q, F q =
      gridPoint (cellCoord η) (fun p => cellCoord η p.1) (fun z => 4 * z - 1 / 2) q)
    (hg : IsFrameNormal g σ ν F 0 ![1, 1, 3] G (besidePart 2 0 offCube offCube)
      (tensorPlace (fun x => (ψ₁.toHomeomorph x).1)
        fun x => (ψ₂.toHomeomorph x).1 + Pi.single 2 2))
    (hG : ∀ r ∈ besidePart 2 0 offCube offCube,
      G r = besideMark 2 0 (fun p => ν₁ (cubeClamp p)) (fun p => ν₂ (cubeClamp p)) r)
    (h₁ : IsFrameNormal f₁ (fun x => (ψ₁.toHomeomorph x).1) ν₁ F₁ 0 ![A, 2 * n + 1, 2 * m + 1]
      G₁ R₁ π₁)
    (d₁ : IsCellData ![A, 2 * n + 1, 2 * m + 1] G₁ R₁ π₁)
    (h₂ : IsFrameNormal f₂ (fun x => (ψ₂.toHomeomorph x).1) ν₂ F₂ 0 ![A, 2 * n + 1, 1] G₂ R₂ π₂)
    (d₂ : IsCellData ![A, 2 * n + 1, 1] G₂ R₂ π₂) :
    ∃ (τ : ℝ × ℝ → ℝ) (b : ℝ → ℝ) (F' : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)),
      IsColumnTime n τ ∧ IsLineCoord (2 * (m + 1) + 1) b ∧ b 1 < 2 * (m + 1) + 3 / 2 ∧
      (∀ y, τ (y, 0) = τ₁ (cellCoord η y, 0)) ∧ (∀ y, τ (y, 1) = τ₂ (cellCoord η y, 1)) ∧
      (∀ q, F' q = gridPoint (fun x => a (cellCoord η x)) τ b q) ∧
      IsFrameNormal ((f₁ ⊗ₘ f₂) ≫ g) σ ν F' 0 ![A, 2 * n + 1, 2 * (m + 1) + 1]
        (besideMark 2 m G₁ G₂) (besidePart 2 m R₁ R₂)
        (tensorPlace π₁ fun x => π₂ x + Pi.single 2 (2 * (m : ℝ) + 2)) := by
  have hc := isLineCoord_cellCoord hη₀ hη
  obtain ⟨ι, ι₁, ι₂, hι⟩ := exists_axisMap (g := fun i x => x + (Pi.single 2 2 : Fin 3 → ℝ) i)
    (fun i => IsPiecewiseAffine.id.add (IsPiecewiseAffine.const _))
    (fun i x y h => add_lt_add_left h _) fun i y =>
      ⟨y - (Pi.single 2 2 : Fin 3 → ℝ) i, sub_add_cancel y _⟩
  set e : Fin 3 → ℝ := Pi.single 2 2 with he
  have hιp : ∀ p, ι p = p + e := fun p => funext (hι p)
  have hιt : IsTriangular ι :=
    .of_axisBox ⟨ι₁, ι₂, fun i x => x + e i, fun i x y h => add_lt_add_left h _, hι⟩
  have he0 : (Pi.single 2 (2 * ((0 : ℕ) : ℝ) + 2) : Fin 3 → ℝ) = e := by simp [he]
  have h32 : 2 * ((0 : ℕ) : ℝ) + 3 / 2 = 3 / 2 := by simp
  have open₁ : ∀ p, F₁ p ∉ R₁ → ∀ i, p i ∈ Ioo (0 : ℝ) 1 :=
    fun p hp => h₁.frame.mem_Ioo (d₁.part _ hp)
  have open₂ : ∀ p, F₂ p ∉ R₂ → ∀ i, p i ∈ Ioo (0 : ℝ) 1 :=
    fun p hp => h₂.frame.mem_Ioo (d₂.part _ hp)
  have bdry : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → p ∈ offCube → p ∈ cubeBoundary :=
    fun p hp ⟨i, hi⟩ =>
      ⟨hp, i, hi.imp (fun h => le_antisymm h (hp i).1) fun h => le_antisymm (hp i).2 h⟩
  have hfill := IsFrameNormal.fill (F := F) (G := G)
    (G' := besideMark 2 0 (fun p => G₁ (F₁ p)) fun p => G₂ (F₂ p)) (ι₁ := Homeomorph.refl _)
    (ι₂ := ι) hν₁ hs₁ hν₂ hs₂ (by simpa only [hιp, Homeomorph.refl_apply, id_eq] using hg) h₁ h₂
    (.of_axisBox ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ => id, fun _ => strictMono_id,
      fun _ _ => rfl⟩) hιt
    (fun p hp => by
      refine ⟨⟨fun i => (hp i).1, fun i => ?_⟩, ?_⟩
      · have := hp i; fin_cases i <;> simp at this ⊢ <;> linarith
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · have := (hp 2).2; simp at h; linarith
        · exact bdry p hp h)
    (fun p hp => by
      rw [hιp]
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · have := hp i; fin_cases i <;> simp [he] at this ⊢ <;> linarith
      · have := hp i; fin_cases i <;> simp [he] at this ⊢ <;> linarith
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact bdry p hp (by rwa [he0, add_sub_cancel_right] at h)
        · have := (hp 2).1; simp [he] at h; linarith)
    (fun p q hp hq hpq => by
      have := congrFun hpq 2
      simp [hιp, he] at this
      linarith [(hp 2).2, (hq 2).1])
    (fun r hr => by
      rw [hG r hr]
      rcases hr with ⟨h, hr⟩ | ⟨h, hr⟩
      · simp only [besideMark, if_pos h]
        exact h₂.eq_off_cube hτ₂ ha hc hF₂ d₂ hr
      · simp only [besideMark, if_neg (not_le.2 h)]
        exact h₁.eq_off_cube hτ₁ ha hb hF₁ d₁ hr)
    (fun p hp _ => by
      simp only [Homeomorph.refl_apply, id_eq, besideMark]
      rw [if_neg (by simp; linarith [(hp 2).2])])
    fun p hp _ => by
      simp only [besideMark, he0, hιp, add_sub_cancel_right]
      rw [if_pos (by simp [he]; linarith [(hp 2).1])]
  -- both rows in one grid
  obtain ⟨β, β1, β2, β3, βm, β0, β7, β7', βlow, βhigh, βtop⟩ :=
    exists_rowLevels hη₀ hη hb (by linarith)
  set s : ℝ × ℝ → ℝ := fun p => τ₁ p + τ₂ (p.1, p.2 - 2) - τ₁ (p.1, 1) with hs
  have slow : ∀ v w, w ≤ 2 → s (v, w) = τ₁ (v, w) := fun v w hw => by
    simp only [hs]
    rw [← hτ₂.saturated v (w - 2), max_eq_left ((min_le_right _ _).trans (by linarith)), ← meet]
    ring
  have shigh : ∀ v w, 1 ≤ w → s (v, w) = τ₂ (v, w - 2) := fun v w hw => by
    simp only [hs]
    rw [← hτ₁.saturated v w, min_eq_left hw, max_eq_right zero_le_one]
    ring
  have hsm : ∀ w, StrictMono fun v => s (v, w) := fun w v v' hv => by
    show s (v, w) < s (v', w)
    rcases le_total w 2 with h | h
    · rw [slow v w h, slow v' w h]; exact hτ₁.mono w hv
    · rw [shigh v w (by linarith), shigh v' w (by linarith)]; exact hτ₂.mono _ hv
  have hss : ∀ w, Surjective fun v => s (v, w) := fun w u => by
    rcases le_total w 2 with h | h
    · obtain ⟨v, hv⟩ := hτ₁.surjective w u
      exact ⟨v, (slow v w h).trans hv⟩
    · obtain ⟨v, hv⟩ := hτ₂.surjective (w - 2) u
      exact ⟨v, (shigh v w (by linarith)).trans hv⟩
  have hsp : IsPiecewiseAffine s :=
    (hτ₁.pa.add (hτ₂.pa.comp (IsPiecewiseAffine.fst.prodMk
      (IsPiecewiseAffine.snd.sub (IsPiecewiseAffine.const 2))))).sub
      (hτ₁.pa.comp (IsPiecewiseAffine.fst.prodMk (IsPiecewiseAffine.const 1)))
  obtain ⟨Ψ, hΨ, hΨq⟩ := exists_triangular (a := fun p => a p.1) (b := s) (c := β)
    (ha.pa.comp IsPiecewiseAffine.fst) (fun _ _ => ha.mono) (fun _ _ => ha.surj) hsp hsm hss
    β1 β2 β3
  set τ : ℝ × ℝ → ℝ := fun p => s (cellCoord η p.1, 4 * p.2 - 1 / 2) with hτ
  set b : ℝ → ℝ := fun z => β (4 * z - 1 / 2) with hbdef
  have hτc : IsColumnTime n τ := by
    have out : ∀ y, y ≤ -1 / 4 ∨ 5 / 4 ≤ y → cellCoord η y = y := fun y hy =>
      cellCoord_of_outside hη₀.le (hy.imp (fun h => by linarith) fun h => by linarith)
    refine ⟨hsp.comp ((hc.pa.comp IsPiecewiseAffine.fst).prodMk
      (isLineCoord_rows.pa.comp IsPiecewiseAffine.snd)), fun z _ _ h =>
        hsm (4 * z - 1 / 2) (hc.mono h),
      fun y z hy => ?_, fun y z hy => ?_, fun y z z' hy => ?_, fun z => ?_, fun z => ?_,
      fun y z => ?_⟩
    · show s _ = y
      rw [out y (.inl hy)]
      rcases le_total (4 * z - 1 / 2) 2 with h | h
      · rw [slow _ _ h, hτ₁.low y _ hy]
      · rw [shigh _ _ (by linarith), hτ₂.low y _ hy]
    · show s _ = y + 2 * n
      rw [out y (.inr hy)]
      rcases le_total (4 * z - 1 / 2) 2 with h | h
      · rw [slow _ _ h, hτ₁.high y _ hy]
      · rw [shigh _ _ (by linarith), hτ₂.high y _ hy]
    · have hy' : cellCoord η y ≤ 0 ∨ 1 ≤ cellCoord η y :=
        hy.imp (fun h => (hc.mono.monotone h).trans hc.zero_lt.le)
          fun h => hc.lt_one.le.trans (hc.mono.monotone h)
      have key : ∀ w, s (cellCoord η y, w) = τ₁ (cellCoord η y, 0) := fun w => by
        rcases le_total w 2 with h | h
        · rw [slow _ _ h, hτ₁.ends _ w 0 hy']
        · rw [shigh _ _ (by linarith), hτ₂.ends _ (w - 2) 0 hy', ← meet,
            hτ₁.ends _ 1 0 hy']
      exact (key _).trans (key _).symm
    · rcases le_total (4 * z - 1 / 2) 2 with h | h
      · show s _ < 0
        rw [slow _ _ h]
        exact (hτ₁.mono _ hc.zero_lt).trans (hτ₁.zero_lt _)
      · show s _ < 0
        rw [shigh _ _ (by linarith)]
        exact (hτ₂.mono _ hc.zero_lt).trans (hτ₂.zero_lt _)
    · rcases le_total (4 * z - 1 / 2) 2 with h | h
      · show _ < s _
        rw [slow _ _ h]
        exact (hτ₁.lt_one _).trans (hτ₁.mono _ hc.lt_one)
      · show _ < s _
        rw [shigh _ _ (by linarith)]
        exact (hτ₂.lt_one _).trans (hτ₂.mono _ hc.lt_one)
    · rcases le_total z 0 with h | h
      · show s _ = s _
        rw [max_eq_left ((min_le_right _ _).trans h), slow _ _ (by norm_num),
          slow _ _ (by linarith), ← hτ₁.saturated _ (4 * z - 1 / 2),
          max_eq_left ((min_le_right _ _).trans (by linarith : 4 * z - 1 / 2 ≤ 0)),
          ← hτ₁.saturated _ (4 * (0 : ℝ) - 1 / 2), max_eq_left ((min_le_right _ _).trans
            (by norm_num : 4 * (0 : ℝ) - 1 / 2 ≤ 0))]
      rcases le_total 1 z with h' | h'
      · show s _ = s _
        rw [min_eq_left h', max_eq_right zero_le_one, shigh _ _ (by norm_num),
          shigh _ _ (by linarith), ← hτ₂.saturated _ (4 * z - 1 / 2 - 2),
          min_eq_left (by linarith : (1 : ℝ) ≤ 4 * z - 1 / 2 - 2),
          ← hτ₂.saturated _ (4 * (1 : ℝ) - 1 / 2 - 2),
          min_eq_left (by norm_num : (1 : ℝ) ≤ 4 * (1 : ℝ) - 1 / 2 - 2)]
      · rw [min_eq_right h', max_eq_right h]
  have hbc : IsLineCoord (2 * (m + 1) + 1) b := by
    refine ⟨β1.comp isLineCoord_rows.pa, β2.comp isLineCoord_rows.mono,
      β3.comp isLineCoord_rows.surj, ?_, ?_⟩
    · show β (4 * 0 - 1 / 2) < 0
      norm_num at β0 ⊢
      exact β0
    · show (2 * ((m : ℝ) + 1) + 1) < β (4 * 1 - 1 / 2)
      norm_num at β7 ⊢
      linarith
  have hca : IsLineCoord A fun x => a (cellCoord η x) :=
    ⟨ha.pa.comp hc.pa, ha.mono.comp hc.mono, ha.surj.comp hc.surj,
      (ha.mono hc.zero_lt).trans ha.zero_lt, ha.lt_one.trans (ha.mono hc.lt_one)⟩
  obtain ⟨F', hF', hF'q⟩ := exists_gridFrame hA (C := 2 * ((m : ℝ) + 1) + 1)
    (by positivity) hca hτc hbc
  refine ⟨τ, b, F', hτc, hbc, ?_, fun y => ?_, fun y => ?_, hF'q, ?_⟩
  · show β (4 * 1 - 1 / 2) < _
    norm_num at β7' ⊢
    linarith
  · show s (cellCoord η y, 4 * 0 - 1 / 2) = _
    rw [slow _ _ (by norm_num), ← hτ₁.saturated]
    norm_num
  · show s (cellCoord η y, 4 * 1 - 1 / 2) = _
    rw [shigh _ _ (by norm_num), ← hτ₂.saturated]
    norm_num
  have hFΨ : F.trans Ψ = F' := Homeomorph.ext fun q => by
    rw [Homeomorph.trans_apply, hΨq, hF'q, hF]
    rfl
  have hG' : ∀ r, besideMark 2 m G₁ G₂ (Ψ r) =
      besideMark 2 0 (fun p => G₁ (F₁ p)) (fun p => G₂ (F₂ p)) r := fun r => by
    have hz : Ψ r 2 = β (r 2) := by simp [hΨq]
    by_cases h : 3 / 2 ≤ r 2
    · simp only [besideMark, h32, he0]
      rw [if_pos h, if_pos (by rw [hz]; linarith [β2.monotone h]), ← d₂.cell,
        ← d₂.cell (F₂ (r - e))]
      refine congrArg G₂ (funext fun i => ?_)
      have hy := shigh (r 1) (r 2) (by linarith)
      fin_cases i
      · simp [boxClamp, hΨq, hF₂, gridPoint, he]
      · simp [boxClamp, hΨq, hF₂, gridPoint, he, hy]
      simp only [boxClamp, Pi.sub_apply, hF₂, gridPoint, he]
      simp only [Fin.reduceFinMk, Pi.single_eq_same, Pi.zero_apply, Matrix.cons_val]
      rw [hz]
      rcases le_total (r 2) 2 with h2 | h2
      · have := β2.monotone h2
        have e2 := βhigh 2 ⟨le_rfl, by norm_num⟩
        have := hc.mono.monotone (show r 2 - 2 ≤ 0 by linarith)
        have := hc.zero_lt
        rw [sub_self] at e2
        rw [max_eq_left ((min_le_right _ _).trans (by linarith)),
          max_eq_left ((min_le_right _ _).trans (by linarith))]
      rcases le_total (r 2) 3 with h3 | h3
      · rw [βhigh _ ⟨h2, h3⟩]
        congr 2
        ring
      · rw [βtop _ h3, min_eq_left, min_eq_left]
        · exact hc.lt_one.le.trans (hc.mono.monotone (by linarith))
        · have : r 2 - 2 ≤ cellCoord η (r 2 - 2) := by
            rw [cellCoord, max_eq_left (a := (0 : ℝ)) (b := η - |r 2 - 2|)
              (by linarith [le_abs_self (r 2 - 2)])]
            linarith [le_max_left 0 (η - |r 2 - 2 - 1|)]
          linarith
    · simp only [besideMark, h32]
      rw [if_neg h, if_neg (by rw [hz]; linarith [β2 (not_le.1 h)]), ← d₁.cell, ← d₁.cell (F₁ r)]
      refine congrArg G₁ (funext fun i => ?_)
      have hy := slow (r 1) (r 2) (by linarith)
      fin_cases i
      · simp [boxClamp, hΨq, hF₁, gridPoint]
      · simp [boxClamp, hΨq, hF₁, gridPoint, hy]
      simp only [boxClamp, hF₁, gridPoint]
      simp only [Fin.reduceFinMk, Pi.zero_apply, Matrix.cons_val]
      rw [hz]
      rcases le_total (r 2) 1 with h1 | h1
      · rw [βlow _ h1]
      · have := β2.monotone h1
        rw [βlow 1 le_rfl] at this
        rw [min_eq_left, min_eq_left]
        · exact hb.lt_one.le.trans (hb.mono.monotone h1)
        · exact hb.lt_one.le.trans this
  have hR' : ∀ r, Ψ r ∈ besidePart 2 m R₁ R₂ ↔
      r ∈ besidePart 2 0 (F₁ ⁻¹' R₁) (F₂ ⁻¹' R₂) := fun r => by
    have hz : Ψ r 2 = β (r 2) := by simp [hΨq]
    simp only [besidePart, mem_ofPred_eq, mem_preimage, h32, he0]
    by_cases h : 3 / 2 ≤ r 2
    · have hb2 : 2 * (m : ℝ) + 3 / 2 ≤ Ψ r 2 := by rw [hz]; linarith [β2.monotone h]
      simp only [h, hb2, not_lt.2 h, not_lt.2 hb2, true_and, false_and, or_false]
      by_cases h23 : r 2 ∈ Icc (2 : ℝ) 3
      · have : Ψ r - Pi.single 2 (2 * (m : ℝ) + 2) = F₂ (r - e) := by
          funext i
          have hy := shigh (r 1) (r 2) (by linarith)
          fin_cases i <;> simp [hΨq, hF₂, gridPoint, he, hy, βhigh _ h23]
          ring
        rw [this]
      · refine iff_of_true ?_ ?_ <;> by_contra hn
        · have hu := d₂.part _ hn
          have u0 := hu.1 2
          have u1 := hu.2 2
          simp [hz] at u0 u1
          rcases not_and_or.1 h23 with h2 | h2
          · have := β2 (not_le.1 h2)
            rw [βhigh 2 ⟨le_rfl, by norm_num⟩, sub_self] at this
            linarith [hc.zero_lt]
          · have := β2 (not_le.1 h2)
            rw [βhigh 3 ⟨by norm_num, le_rfl⟩] at this
            norm_num at this
            linarith [hc.lt_one]
        · have := open₂ _ hn 2
          simp [he] at this
          exact h23 ⟨by linarith [this.1], by linarith [this.2]⟩
    · have hb2 : Ψ r 2 < 2 * (m : ℝ) + 3 / 2 := by rw [hz]; linarith [β2 (not_le.1 h)]
      simp only [h, not_le.2 hb2, hb2, not_le.1 h, true_and, false_and, false_or]
      by_cases h1 : r 2 ≤ 1
      · have : Ψ r = F₁ r := by
          funext i
          have hy := slow (r 1) (r 2) (by linarith)
          fin_cases i <;> simp [hΨq, hF₁, gridPoint, hy, βlow _ h1]
        rw [this]
      · refine iff_of_true ?_ ?_ <;> by_contra hn
        · have u1 := (d₁.part _ hn).2 2
          simp [hz] at u1
          have := β2 (not_le.1 h1)
          rw [βlow 1 le_rfl] at this
          linarith [hb.lt_one]
        · exact h1 (open₁ _ hn 2).2.le
  have hpart : besidePart 2 0 offCube offCube ∪
      Homeomorph.refl _ '' {p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ F₁ p ∈ R₁} ∪
        ι '' {p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ F₂ p ∈ R₂} =
      besidePart 2 0 (F₁ ⁻¹' R₁) (F₂ ⁻¹' R₂) := by
    ext r
    simp only [besidePart, mem_union, mem_ofPred_eq, mem_preimage, mem_image, h32, he0,
      Homeomorph.refl_apply, id_eq]
    by_cases h : 3 / 2 ≤ r 2
    · simp only [h, not_lt.2 h, true_and, false_and, or_false]
      constructor
      · rintro ((hO | ⟨p, ⟨hp, -⟩, rfl⟩) | ⟨p, ⟨-, hR⟩, rfl⟩)
        · by_contra hR
          exact notMem_offCube.2 (open₂ _ hR) hO
        · linarith [(hp 2).2]
        · rwa [hιp, add_sub_cancel_right]
      · intro hR
        by_cases hO : r - e ∈ offCube
        · exact .inl (.inl hO)
        · exact .inr ⟨r - e, ⟨fun i => Ioo_subset_Icc_self (notMem_offCube.1 hO i), hR⟩,
            by rw [hιp, sub_add_cancel]⟩
    · simp only [h, not_le.1 h, true_and, false_and, false_or]
      constructor
      · rintro ((hO | ⟨p, ⟨-, hR⟩, rfl⟩) | ⟨p, ⟨hp, -⟩, rfl⟩)
        · by_contra hR
          exact notMem_offCube.2 (open₁ _ hR) hO
        · exact hR
        · simp [hιp, he] at h
          linarith [(hp 2).1]
      · intro hR
        by_cases hO : r ∈ offCube
        · exact .inl (.inl hO)
        · exact .inl (.inr ⟨r, ⟨fun i => Ioo_subset_Icc_self (notMem_offCube.1 hO i), hR⟩, rfl⟩)
  rw [hpart] at hfill
  have key := hfill.map (hFΨ ▸ hF') hG' hR'
  rw [hFΨ] at key
  convert key using 1
  funext z
  rcases exists_tensor_point M M' z with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [tensorPlace_left x z hx, tensorPlace_left x z hx, Homeomorph.refl_apply, id_eq]
    obtain ⟨p, hp⟩ : ∃ p, p = F₁.symm (π₁ x) := ⟨_, rfl⟩
    have hFp : F₁ p = π₁ x := hp ▸ F₁.apply_symm_apply _
    have hI := h₁.frame.mem_Ioo (hFp ▸ d₁.place x) 2
    rw [← hp, ← hFp]
    funext i
    have hy := slow (p 1) (p 2) (by linarith [hI.2])
    fin_cases i <;> simp [hΨq, hF₁, gridPoint, hy, βlow _ hI.2.le]
  · rw [tensorPlace_right x z hx, tensorPlace_right x z hx, hιp]
    obtain ⟨p, hp⟩ : ∃ p, p = F₂.symm (π₂ x) := ⟨_, rfl⟩
    have hFp : F₂ p = π₂ x := hp ▸ F₂.apply_symm_apply _
    have hI := h₂.frame.mem_Ioo (hFp ▸ d₂.place x) 2
    rw [← hp, ← hFp]
    funext i
    have hy := shigh (p 1) (p 2 + 2) (by linarith [hI.1])
    rw [add_sub_cancel_right] at hy
    have hz := βhigh (p 2 + 2) ⟨by linarith [hI.1], by linarith [hI.2]⟩
    fin_cases i <;> simp [hΨq, hF₂, gridPoint, he, hy, hz]
    ring

end DefectTQFT

end
