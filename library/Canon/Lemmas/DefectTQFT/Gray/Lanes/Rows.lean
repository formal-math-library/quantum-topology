/-
Lanes of two rows of cells.
-/
import Canon.Lemmas.DefectTQFT.Gray.Lanes.LaneStretch
import Canon.Lemmas.DefectTQFT.Gray.Frame.Glue
import Canon.Lemmas.DefectTQFT.Gray.Frame.Renaming
import Canon.Lemmas.DefectTQFT.Gray.Frame.VCompForm
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Split

/-!
# The Gray product respects vertical composition

Either side, filled, is in normal form in two lanes of two cells one above the other, so both
are equal.

## Main results

* `DefectTQFT.IsFrameNormal.braiding`.
* `DefectTQFT.laneCells_lower`, `DefectTQFT.laneCells_upper`.
* `DefectTQFT.exists_laneRows`, `DefectTQFT.exists_rowsGlue`.
* `DefectTQFT.Presentation.box_vcomp`.
-/

noncomputable section

open Function Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

/-- Two points nearest to the same point of the cube lie both outside the open cube or both
inside. -/
theorem mem_offCube_congr {p q : Fin 3 → ℝ} (h : cubeClamp p = cubeClamp q) :
    p ∈ offCube ↔ q ∈ offCube := by
  refine exists_congr fun i => ?_
  have := congrFun h i
  simp only [cubeClamp] at this
  grind

/-- The braiding before a normal form exchanges the places. -/
theorem IsFrameNormal.braiding {D : DefectData.{u} 3} {M P N : DefectObj D} {g : P ⊗ M ⟶ N}
    {ψ : N.complex.Space → Fin 3 → ℝ} {ν G : (Fin 3 → ℝ) → Mark D.Label}
    {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {lo hi : Fin 3 → ℝ} {R : Set (Fin 3 → ℝ)}
    {a : M.complex.Space → Fin 3 → ℝ} {b : P.complex.Space → Fin 3 → ℝ}
    (h : IsFrameNormal g ψ ν F lo hi G R (tensorPlace b a)) :
    IsFrameNormal ((β_ M P).hom ≫ g) ψ ν F lo hi G R (tensorPlace a b) := by
  obtain ⟨hF, ⟨δ, hn⟩, hbd⟩ := h
  exact ⟨hF, ⟨δ, (congrArg (IsNormal _ δ ψ _ _) (comp_tensorPlace F.symm a b)).mpr
    ((congrArg (IsNormal g δ ψ _ _) (comp_tensorPlace F.symm b a)).mp hn).braiding⟩, hbd⟩

section Cells

variable {α : Type*} {L₁ L₂ U₁ U₂ : (Fin 3 → ℝ) → α}

/-- Below the middle level, lanes of two cells one above the other are the lanes of the lower
cells, for cells that only see the nearest point of the cube. -/
theorem laneCells_lower (h₁ : ∀ p, L₁ (cubeClamp p) = L₁ p) (h₂ : ∀ p, L₂ (cubeClamp p) = L₂ p)
    {v w : Fin 3 → ℝ} (e₀ : v 0 = w 0) (e₁ : v 1 = w 1) (hv : v 2 < 3 / 2)
    (e₂ : max 0 (min 1 (v 2)) = max 0 (min 1 (w 2))) :
    laneCells (besideMark 2 0 L₁ U₁) (besideMark 2 0 L₂ U₂) v = laneCells L₁ L₂ w ∧
      (v ∈ lanePart (besidePart 2 0 offCube offCube) (besidePart 2 0 offCube offCube) ↔
        w ∈ lanePart offCube offCube) := by
  have k : cubeClamp v = cubeClamp w := funext fun i => by
    fin_cases i <;> simp [cubeClamp, e₀, e₁, e₂]
  have k' : cubeClamp (v - laneCorner) = cubeClamp (w - laneCorner) := funext fun i => by
    fin_cases i <;> simp [cubeClamp, laneCorner, e₀, e₁, e₂]
  have hv' : (v - laneCorner) 2 < 3 / 2 := by simpa [laneCorner] using hv
  constructor
  · simp only [laneCells, besideMark, Nat.cast_zero, mul_zero, zero_add, if_neg (not_le.2 hv),
      if_neg (not_le.2 hv'), e₀]
    rw [← h₁ v, ← h₁ w, ← h₂ (v - _), ← h₂ (w - _), k, k']
  · simp only [lanePart, besidePart, mem_ofPred_eq, Nat.cast_zero, mul_zero, zero_add,
      not_le.2 hv, not_le.2 hv', hv, hv', false_and, true_and, false_or, e₀,
      mem_offCube_congr k, mem_offCube_congr k']

/-- From the middle level on, lanes of two cells one above the other are the lanes of the upper
cells, for cells that only see the nearest point of the cube. -/
theorem laneCells_upper (h₁ : ∀ p, U₁ (cubeClamp p) = U₁ p) (h₂ : ∀ p, U₂ (cubeClamp p) = U₂ p)
    {v w : Fin 3 → ℝ} (e₀ : v 0 = w 0) (e₁ : v 1 = w 1) (hv : 3 / 2 ≤ v 2)
    (e₂ : max 0 (min 1 (v 2 - 2)) = max 0 (min 1 (w 2))) :
    laneCells (besideMark 2 0 L₁ U₁) (besideMark 2 0 L₂ U₂) v = laneCells U₁ U₂ w ∧
      (v ∈ lanePart (besidePart 2 0 offCube offCube) (besidePart 2 0 offCube offCube) ↔
        w ∈ lanePart offCube offCube) := by
  have k : cubeClamp (v - Pi.single 2 2) = cubeClamp w := funext fun i => by
    fin_cases i <;> simp [cubeClamp, e₀, e₁, e₂]
  have k' : cubeClamp (v - laneCorner - Pi.single 2 2) = cubeClamp (w - laneCorner) :=
    funext fun i => by
      fin_cases i <;> simp [cubeClamp, laneCorner, Matrix.vecHead, Matrix.vecTail, e₀, e₁, e₂]
  have hv' : 3 / 2 ≤ (v - laneCorner) 2 := by simpa [laneCorner] using hv
  constructor
  · simp only [laneCells, besideMark, Nat.cast_zero, mul_zero, zero_add, if_pos hv,
      if_pos hv', e₀]
    rw [← h₁ (v - _), ← h₁ w, ← h₂ (v - _ - _), ← h₂ (w - _), k, k']
  · simp only [lanePart, besidePart, mem_ofPred_eq, Nat.cast_zero, mul_zero, zero_add,
      not_lt.2 hv, not_lt.2 hv', hv, hv', false_and, true_and, or_false, e₀,
      mem_offCube_congr k, mem_offCube_congr k']

end Cells

/-- A map of the axes that puts both lanes into cell coordinates and three rows of levels in
place of one. -/
theorem exists_laneRows {η : ℝ} (hη₀ : 0 < η) (hη : η ≤ 1 / 4) :
    ∃ A : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular A ∧ (∀ r, A r 2 = 4 * r 2 - 1 / 2) ∧
      (∀ r i, A r i = A (fun _ => r i) i) ∧
      (∀ r i, r i < 0 → A r i < 0) ∧ (∀ r i, ![3, 3, 1] i < r i → 3 < A r i) ∧
      ∀ r, ∀ i : Fin 3, i ≠ 2 → (3 / 2 ≤ A r i ↔ 3 / 2 ≤ r i) ∧
        (r i ≤ 3 / 2 → A r i = cellCoord η (r i)) ∧
        (3 / 2 ≤ r i → A r i = cellCoord η (r i - 2) + 2) := by
  have hc := isLineCoord_cellCoord hη₀ hη
  have out : ∀ x : ℝ, x ≤ -1 / 2 ∨ 3 / 2 ≤ x → cellCoord η x = x := fun x hx =>
    cellCoord_of_outside hη₀.le (hx.imp (fun h => by linarith) fun h => by linarith)
  set cc : ℝ → ℝ := fun x => cellCoord η x + cellCoord η (x - 2) - (x - 2) with hcc
  have low : ∀ x ≤ 3 / 2, cc x = cellCoord η x := fun x hx => by
    simp only [hcc, out (x - 2) (.inl (by linarith))]; ring
  have high : ∀ x, 3 / 2 ≤ x → cc x = cellCoord η (x - 2) + 2 := fun x hx => by
    simp only [hcc, out x (.inr hx)]; ring
  have m : StrictMono cc := fun x y h => by
    rcases le_total y (3 / 2) with hy | hy
    · rw [low x (h.le.trans hy), low y hy]; exact hc.mono h
    rcases le_total (3 / 2) x with hx | hx
    · rw [high x hx, high y hy]; linarith [hc.mono (sub_lt_sub_right h 2)]
    · rw [low x hx, high y hy]
      rcases hx.eq_or_lt with rfl | hx'
      · have := hc.mono (show (-1 / 2 : ℝ) < y - 2 by linarith)
        rw [out _ (.inr le_rfl)]
        rw [out _ (.inl le_rfl)] at this
        linarith
      · have := hc.mono hx'
        rw [out _ (.inr le_rfl)] at this
        have := hc.mono.monotone (show (-1 / 2 : ℝ) ≤ y - 2 by linarith)
        rw [out _ (.inl le_rfl)] at this
        linarith
  have mid : cc (3 / 2) = 3 / 2 := (low _ le_rfl).trans (out _ (.inr le_rfl))
  have pa : IsPiecewiseAffine cc :=
    (hc.pa.add (hc.pa.comp (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const 2)))).sub
      (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const 2))
  have su : Surjective cc := fun y => mem_range_of_exists_le_of_exists_ge pa.continuous
    ⟨min (-1 / 2) y, by
      rw [low _ ((min_le_left _ _).trans (by norm_num)), out _ (.inl (min_le_left _ _))]
      exact min_le_right _ _⟩
    ⟨max (7 / 2) y, by
      rw [high _ (le_trans (by norm_num) (le_max_left _ _)),
        out _ (.inr (by linarith [le_max_left (7 / 2) y])), sub_add_cancel]
      exact le_max_right _ _⟩
  obtain ⟨A, A₁, A₂, hA⟩ := exists_axisMap (g := ![cc, cc, fun z => 4 * z - 1 / 2])
    (fun i => by
      fin_cases i
      exacts [pa, pa, isLineCoord_rows.pa])
    (fun i => by
      fin_cases i
      exacts [m, m, isLineCoord_rows.mono])
    (fun i => by
      fin_cases i
      exacts [su, su, isLineCoord_rows.surj])
  have hcc' : ∀ i : Fin 3, i ≠ 2 →
      (![cc, cc, fun z => 4 * z - 1 / 2] : Fin 3 → ℝ → ℝ) i = cc := fun i hi => by
    fin_cases i <;> simp at hi ⊢
  have c0 : cc 0 < 0 := by rw [low 0 (by norm_num)]; exact hc.zero_lt
  have c3 : 3 < cc 3 := by rw [high 3 (by norm_num)]; norm_num; linarith [hc.lt_one]
  refine ⟨A, .of_axisBox ⟨A₁, A₂, _, fun i => ?_, hA⟩, fun r => by simp [hA],
    fun r i => by rw [hA, hA], fun r i hr => ?_, fun r i hr => ?_, fun r i hi => ?_⟩
  · fin_cases i
    exacts [m, m, isLineCoord_rows.mono]
  · fin_cases i <;> simp [hA] at hr ⊢
    exacts [(m hr).trans c0, (m hr).trans c0, by linarith]
  · fin_cases i <;> simp [hA] at hr ⊢
    exacts [c3.trans (m hr), c3.trans (m hr), by linarith]
  · rw [hA, hcc' i hi]
    refine ⟨?_, low _, high _⟩
    conv_lhs => rw [← mid]
    exact m.le_iff_le

/-- From time one on the second value is reached. -/
theorem blend_of_one_le {K t a b : ℝ} (hK : 0 ≤ K) (ht : 1 ≤ t) : blend K t a b = b := by
  rw [blend, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hK (by linarith : 1 - t ≤ 0))]
  simp

section Boxes

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {B : Bands} {X X' X'' : StepSequence G f f'} {Y Y' Y'' : StepSequence G g g'}
  {V V' V'' : ℝ → ℝ} {S S' S'' : ℝ × ℝ → ℝ}

/-- Until time zero the coordinates of the first of two charts are kept. -/
theorem IsBoxChart.blend_of_le (h : IsBoxChart glyph B X Y V S)
    (h' : IsBoxChart glyph B X' Y' V' S') {w : ℝ} (hw : w ≤ 0) (x y : ℝ) :
    blend 2 w (V y) (V' y) = V y ∧ blend 4 w (S (x, y)) (S' (x, y)) = S (x, y) := by
  constructor <;> refine blend_eq_left ?_
  · have := abs_sub_le_of_eq_outside zero_le_one h.mono_middle.monotone h'.mono_middle.monotone
      (fun y hy => by rw [h.middle_of_le y hy, h'.middle_of_le y hy])
      (fun y hy => by rw [h.middle_of_ge y hy, h'.middle_of_ge y hy]) y
    rw [h.middle_of_ge 1 le_rfl, h.middle_of_le 0 le_rfl] at this
    linarith
  · have := abs_sub_le_of_eq_outside zero_le_one (h.mono_height y).monotone
      (h'.mono_height y).monotone
      (fun x hx => by rw [h.height_of_le y x hx, h'.height_of_le y x hx])
      (fun x hx => by rw [h.height_of_ge y x hx, h'.height_of_ge y x hx]) x
    rw [h.height_of_ge y 1 le_rfl, h.height_of_le y 0 le_rfl] at this
    linarith

/-- The frames of two Gray products, the lower ending with the chart the upper begins with, glue
to a map that carries planes beyond two cells one above the other to planes beyond two lanes of
two rows. -/
theorem exists_rowsGlue (h : IsBoxChart glyph B X Y V S) (h' : IsBoxChart glyph B X' Y' V' S')
    (h'' : IsBoxChart glyph B X'' Y'' V'' S'') {t : ℝ} (ht0 : 0 < t) (ht8 : t ≤ 1 / 8)
    {σ F₁ F₂ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hσ : ∀ q i, σ q i = stretchCoord t (q i))
    (hF₁ : IsTriangular F₁) (hF₂ : IsTriangular F₂)
    (a2 : ∀ r, F₁ r 2 = σ r 2)
    (a1 : ∀ r, F₁ r 1 = innerCoord (blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1))))
    (a0 : ∀ r, F₁ r 0 = blend 4 (σ r 2)
      (S (σ r 0, blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1))))
      (S' (σ r 0, blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1)))))
    (b2 : ∀ r, F₂ r 2 = σ r 2)
    (b1 : ∀ r, F₂ r 1 = innerCoord (blend 2 (σ r 2) (V' (σ r 1)) (V'' (σ r 1))))
    (b0 : ∀ r, F₂ r 0 = blend 4 (σ r 2)
      (S' (σ r 0, blend 2 (σ r 2) (V' (σ r 1)) (V'' (σ r 1))))
      (S'' (σ r 0, blend 2 (σ r 2) (V' (σ r 1)) (V'' (σ r 1))))) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular T ∧ (∀ r, T r 2 = laneStretch t (r 2)) ∧
      (∀ r, r 2 ≤ 3 / 2 → T r 0 = F₁ r 0 ∧ T r 1 = F₁ r 1) ∧
      (∀ r, 3 / 2 ≤ r 2 →
        T r 0 = F₂ (r - Pi.single 2 2) 0 ∧ T r 1 = F₂ (r - Pi.single 2 2) 1) ∧
      (∀ r i, r i < (0 : Fin 3 → ℝ) i →
        T r i = T (fun _ => r i) i ∧ T r i < (0 : Fin 3 → ℝ) i) ∧
      ∀ (r : Fin 3 → ℝ) (i : Fin 3), ![1, 1, 3] i < r i →
        T r i = T (fun _ => r i) i ∧ ![3, 3, 3] i < T r i := by
  have hsh : ∀ x : ℝ, shellCoord t (stretchCoord t x) = x := fun x =>
    (strictMono_stretchCoord t).injective (stretchCoord_shellCoord (by linarith) _)
  have ps : IsPiecewiseAffine (shellCoord t) :=
    isPiecewiseAffine_shellCoord.comp (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const t))
  have hls : Surjective (laneStretch t) := fun y =>
    mem_range_of_exists_le_of_exists_ge (isPiecewiseAffine_laneStretch t).continuous
      ⟨min 0 y, ((laneStretch_of_outside ht0.le ht8).1 (min_le_left _ _)).trans (min_le_right _ _)⟩
      ⟨max 3 y,
        (le_max_right _ _).trans ((laneStretch_of_outside ht0.le ht8).2.1 (le_max_left _ _))⟩
  have lift : ∀ d : ℝ, ∃ E : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular E ∧
      ∀ r, E r 0 = r 0 ∧ E r 1 = r 1 ∧ E r 2 = laneStretch t (shellCoord t (r 2) + d) := fun d => by
    set e : ℝ → ℝ := fun w => laneStretch t (shellCoord t w + d)
    have m : StrictMono e := (strictMono_laneStretch t).comp fun x y hxy =>
      add_lt_add_left (strictMono_shellCoord t hxy) d
    have hm : ∀ i, StrictMono (![_root_.id, _root_.id, e] i) := fun i => by
      fin_cases i
      exacts [strictMono_id, strictMono_id, m]
    obtain ⟨E, E₁, E₂, hE⟩ := exists_axisMap (g := ![_root_.id, _root_.id, e])
      (fun i => by
        fin_cases i
        exacts [IsPiecewiseAffine.id, IsPiecewiseAffine.id, (isPiecewiseAffine_laneStretch t).comp
          (ps.add (IsPiecewiseAffine.const d))]) hm
      fun i => by
        fin_cases i
        exacts [surjective_id, surjective_id, hls.comp fun y =>
          ⟨(surjective_shellCoord t (y - d)).choose, by
            show shellCoord t _ + d = y
            rw [(surjective_shellCoord t (y - d)).choose_spec, sub_add_cancel]⟩]
    exact ⟨E, .of_axisBox ⟨E₁, E₂, _, hm, hE⟩, fun r => by simp [hE, e]⟩
  obtain ⟨E₁, hE₁, e₁⟩ := lift 0
  obtain ⟨E₂, hE₂, e₂⟩ := lift 2
  obtain ⟨τ₀, τ₁, τ₂, hτ₀⟩ := exists_axisMap
    (g := fun i x => x - (Pi.single 2 2 : Fin 3 → ℝ) i)
    (fun i => IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const _))
    (fun i x y hxy => sub_lt_sub_right hxy _)
    fun i y => ⟨y + (Pi.single 2 2 : Fin 3 → ℝ) i, add_sub_cancel_right y _⟩
  have hτ : IsTriangular τ₀ := .of_axisBox
    ⟨τ₁, τ₂, fun i x => x - (Pi.single 2 2 : Fin 3 → ℝ) i, fun i x y hxy => sub_lt_sub_right hxy _,
      hτ₀⟩
  have hτ' : ∀ r, τ₀ r = r - Pi.single 2 2 := fun r => funext (hτ₀ r)
  have lo2 : ∀ r, E₁ (F₁ r) 2 = laneStretch t (r 2) := fun r => by
    rw [(e₁ _).2.2, a2, hσ, hsh, add_zero]
  have hi2 : ∀ r : Fin 3 → ℝ, E₂ (F₂ (r - Pi.single 2 2)) 2 = laneStretch t (r 2) := fun r => by
    rw [(e₂ _).2.2, b2, hσ, hsh]
    simp
  have meet : ∀ r : Fin 3 → ℝ, r 2 = 3 / 2 →
      (F₁.trans E₁) r = ((τ₀.trans F₂).trans E₂) r := fun r hr => by
    have u₁ : 1 ≤ σ r 2 := by rw [hσ, hr]; exact le_stretchCoord (by linarith) (by linarith)
    have u₂ : σ (r - Pi.single 2 2) 2 ≤ 0 := by
      rw [hσ, Pi.sub_apply, Pi.single_eq_same, hr]
      exact stretchCoord_nonpos ht0.le (by norm_num)
    have s0 : σ (r - Pi.single 2 2) 0 = σ r 0 := by simp [hσ]
    have s1 : σ (r - Pi.single 2 2) 1 = σ r 1 := by simp [hσ]
    funext i
    simp only [Homeomorph.trans_apply, hτ']
    fin_cases i
    · show E₁ (F₁ r) 0 = E₂ (F₂ _) 0
      rw [(e₁ _).1, (e₂ _).1, a0, b0, blend_of_one_le (K := 2) two_pos.le u₁,
        blend_of_one_le (K := 4) (by norm_num) u₁, (h'.blend_of_le h'' u₂ 0 _).1,
        (h'.blend_of_le h'' u₂ _ _).2, s0, s1]
    · show E₁ (F₁ r) 1 = E₂ (F₂ _) 1
      rw [(e₁ _).2.1, (e₂ _).2.1, a1, b1, blend_of_one_le (K := 2) two_pos.le u₁,
        (h'.blend_of_le h'' u₂ 0 _).1, s1]
    · exact (lo2 r).trans (hi2 r).symm
  obtain ⟨T, hT, Tlo, Thi⟩ :=
    (hF₁.trans hE₁).exists_glue ((hτ.trans hF₂).trans hE₂) 2 (3 / 2) meet
  have lo : ∀ r : Fin 3 → ℝ, r 2 ≤ 3 / 2 → T r 0 = F₁ r 0 ∧ T r 1 = F₁ r 1 ∧
      T r 2 = laneStretch t (r 2) := fun r hr => by
    rw [Tlo r hr, Homeomorph.trans_apply]
    exact ⟨(e₁ _).1, (e₁ _).2.1, lo2 r⟩
  have hi : ∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 2 → T r 0 = F₂ (r - Pi.single 2 2) 0 ∧
      T r 1 = F₂ (r - Pi.single 2 2) 1 ∧ T r 2 = laneStretch t (r 2) := fun r hr => by
    rw [Thi r hr, Homeomorph.trans_apply, Homeomorph.trans_apply, hτ']
    exact ⟨(e₂ _).1, (e₂ _).2.1, hi2 r⟩
  have T2 : ∀ r, T r 2 = laneStretch t (r 2) := fun r =>
    (le_total (r 2) (3 / 2)).elim (fun h => (lo r h).2.2) fun h => (hi r h).2.2
  have beside : ∀ (r : Fin 3 → ℝ),
      (σ r 0 ≤ 0 → T r 0 = σ r 0 - 1 / 2) ∧ (1 ≤ σ r 0 → T r 0 = σ r 0 + 5 / 2) ∧
      (σ r 1 ≤ 0 → T r 1 = innerCoord (σ r 1)) ∧
        (1 ≤ σ r 1 → T r 1 = innerCoord (σ r 1 + 1)) := fun r => by
    have s0 : σ (r - Pi.single 2 2) 0 = σ r 0 := by simp [hσ]
    have s1 : σ (r - Pi.single 2 2) 1 = σ r 1 := by simp [hσ]
    rcases le_total (r 2) (3 / 2) with hr | hr
    · rw [(lo r hr).1, (lo r hr).2.1, a0, a1]
      refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
      · rw [h.height_of_le _ _ k, h'.height_of_le _ _ k, blend_self]
      · rw [h.height_of_ge _ _ k, h'.height_of_ge _ _ k, blend_self]
      · rw [h.middle_of_le _ k, h'.middle_of_le _ k, blend_self]
      · rw [h.middle_of_ge _ k, h'.middle_of_ge _ k, blend_self]
    · rw [(hi r hr).1, (hi r hr).2.1, b0, b1, s0, s1]
      refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
      · rw [h'.height_of_le _ _ k, h''.height_of_le _ _ k, blend_self]
      · rw [h'.height_of_ge _ _ k, h''.height_of_ge _ _ k, blend_self]
      · rw [h'.middle_of_le _ k, h''.middle_of_le _ k, blend_self]
      · rw [h'.middle_of_ge _ k, h''.middle_of_ge _ k, blend_self]
  refine ⟨T, hT, T2, fun r hr => ⟨(lo r hr).1, (lo r hr).2.1⟩,
    fun r hr => ⟨(hi r hr).1, (hi r hr).2.1⟩, fun r i hr => ?_, fun r i hr => ?_⟩
  · fin_cases i
    · have hr : r 0 < 0 := hr
      have k := (stretchCoord_of_outside ht0.le ht8).1 hr
      have key : ∀ r' : Fin 3 → ℝ, r' 0 = r 0 → T r' 0 = stretchCoord t (r 0) - 1 / 2 :=
        fun r' e' => by rw [(beside r').1 (by rw [hσ, e']; exact k.le), hσ, e']
      refine ⟨(key r rfl).trans (key (fun _ => r 0) rfl).symm, ?_⟩
      show T r 0 < 0
      rw [key r rfl]; linarith
    · have hr : r 1 < 0 := hr
      have k := (stretchCoord_of_outside ht0.le ht8).1 hr
      have key : ∀ r' : Fin 3 → ℝ, r' 1 = r 1 → T r' 1 = innerCoord (stretchCoord t (r 1)) :=
        fun r' e' => by rw [(beside r').2.2.1 (by rw [hσ, e']; exact k.le), hσ, e']
      refine ⟨(key r rfl).trans (key (fun _ => r 1) rfl).symm, ?_⟩
      show T r 1 < 0
      rw [key r rfl, innerCoord]; linarith
    · refine ⟨(T2 r).trans (T2 fun _ => r 2).symm, ?_⟩
      show T r 2 < 0
      rw [T2]
      exact ((laneStretch_of_outside ht0.le ht8).1 (le_of_lt hr)).trans_lt hr
  · fin_cases i
    · have hr : 1 < r 0 := hr
      have k := (stretchCoord_of_outside ht0.le ht8).2 hr
      have key : ∀ r' : Fin 3 → ℝ, r' 0 = r 0 → T r' 0 = stretchCoord t (r 0) + 5 / 2 :=
        fun r' e' => by rw [(beside r').2.1 (by rw [hσ, e']; exact k.le), hσ, e']
      refine ⟨(key r rfl).trans (key (fun _ => r 0) rfl).symm, ?_⟩
      show 3 < T r 0
      rw [key r rfl]; linarith
    · have hr : 1 < r 1 := hr
      have k := (stretchCoord_of_outside ht0.le ht8).2 hr
      have key : ∀ r' : Fin 3 → ℝ, r' 1 = r 1 → T r' 1 = innerCoord (stretchCoord t (r 1) + 1) :=
        fun r' e' => by rw [(beside r').2.2.2 (by rw [hσ, e']; exact k.le), hσ, e']
      refine ⟨(key r rfl).trans (key (fun _ => r 1) rfl).symm, ?_⟩
      show 3 < T r 1
      rw [key r rfl, innerCoord]; linarith
    · have hr : 3 < r 2 := hr
      refine ⟨(T2 r).trans (T2 fun _ => r 2).symm, ?_⟩
      show 3 < T r 2
      rw [T2]
      exact hr.trans_le ((laneStretch_of_outside ht0.le ht8).2.1 hr.le)

variable (glyph)

/-- Two cells of spheres one above the other only see the nearest point of their box, and so
does the part around them. -/
theorem vcompCells_congr (U U' U'' : StepSequence G f f') {r r' : Fin 3 → ℝ}
    (h₀ : max 0 (min 1 (r 0)) = max 0 (min 1 (r' 0)))
    (h₁ : max 0 (min 1 (r 1)) = max 0 (min 1 (r' 1))) (h₂ : r 2 = r' 2) :
    besideMark 2 0 (sphereCell glyph U U') (sphereCell glyph U' U'') r =
        besideMark 2 0 (sphereCell glyph U U') (sphereCell glyph U' U'') r' ∧
      (r ∈ besidePart 2 0 offCube offCube ↔ r' ∈ besidePart 2 0 offCube offCube) := by
  have k : cubeClamp r = cubeClamp r' := funext fun i => by
    fin_cases i <;> simp [cubeClamp, h₀, h₁, h₂]
  have k' : cubeClamp (r - Pi.single 2 2) = cubeClamp (r' - Pi.single 2 2) := funext fun i => by
    fin_cases i <;> simp [cubeClamp, h₀, h₁, h₂]
  refine ⟨?_, ?_⟩
  · simp only [besideMark, sphereCell, Nat.cast_zero, mul_zero, zero_add, h₂, k, k']
  · simp only [besidePart, mem_ofPred_eq, Nat.cast_zero, mul_zero, zero_add, h₂,
      mem_offCube_congr k, mem_offCube_congr k']

variable {glyph} (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- Vertical composites put into the two lanes of a Gray product are lanes of two rows. -/
theorem Presentation.isFramedNormal_vcomp_box (X X' X'' : StepSequence G f f')
    (Y Y' Y'' : StepSequence G g g') :
    IsFramedNormal
      (((P.vcomp X X' X'').toHom ⊗ₘ (P.vcomp Y Y' Y'').toHom) ≫ (P.box X X'' Y Y'').toHom)
      (fun x => ((P.sphereChart (X.box Y) (X''.box Y'')).toHomeomorph x).1)
      (sphereMark glyph (X.box Y) (X''.box Y'')) 0 ![3, 3, 3]
      (laneCells (besideMark 2 0 (sphereCell glyph Y Y') (sphereCell glyph Y' Y''))
        (besideMark 2 0 (sphereCell glyph X X') (sphereCell glyph X' X'')))
      (lanePart (besidePart 2 0 offCube offCube) (besidePart 2 0 offCube offCube))
      (tensorPlace
        (tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner)
          fun x => ((P.sphereChart X' X'').toHomeomorph x).1 + Pi.single 2 2 + laneCorner)
        (tensorPlace (fun x => ((P.sphereChart Y Y').toHomeomorph x).1)
          fun x => ((P.sphereChart Y' Y'').toHomeomorph x).1 + Pi.single 2 2)) := by
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, S, h⟩ := exists_isBoxChart glyph hB X Y
  obtain ⟨V'', S'', h''⟩ := exists_isBoxChart glyph hB X'' Y''
  obtain ⟨t, ht0, ht8, HB⟩ := h.exists_isFrameNormal_cells glyph hglyph hB h''
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨F, -, -, -, -, hW⟩ := HB t ht0 le_rfl σ hσA hσ
  obtain ⟨η₁, hη₁, hη₄, hm₁⟩ := exists_hasMargin (glyph := glyph) [X, X', X'']
  obtain ⟨η₂, hη₂, -, hm₂⟩ := exists_hasMargin (glyph := glyph) [Y, Y', Y'']
  set η := min η₁ η₂
  have hη₀ : 0 < η := lt_min hη₁ hη₂
  have hη : η ≤ 1 / 4 := (min_le_left _ _).trans hη₄
  have l₁ : η ≤ η₁ := min_le_left _ _
  have l₂ : η ≤ η₂ := min_le_right _ _
  obtain ⟨FX, hFX, vX⟩ := exists_isFrameNormal_vcomp glyph hglyph P hη₀ hη (hm₁ η l₁ X (by simp))
    (hm₁ η l₁ X' (by simp)) (hm₁ η l₁ X'' (by simp))
  obtain ⟨FY, hFY, vY⟩ := exists_isFrameNormal_vcomp glyph hglyph P hη₀ hη (hm₂ η l₂ Y (by simp))
    (hm₂ η l₂ Y' (by simp)) (hm₂ η l₂ Y'' (by simp))
  have hc := isLineCoord_cellCoord hη₀ hη
  have sees : ∀ {d d' : D.Label 3} {p q : SurfaceWord A.data d d'} (U U' U'' : StepSequence G p q)
      {Fv : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}, (∀ r, Fv r =
        gridPoint (cellCoord η) (fun s => cellCoord η s.1) (fun z => 4 * z - 1 / 2) r) →
      EqOn (fun r => besideMark 2 0 (sphereCell glyph U U') (sphereCell glyph U' U'') (Fv r))
        (sphereMark glyph U U'') cubeBoundary →
      ∀ r ∈ offCube, besideMark 2 0 (sphereCell glyph U U') (sphereCell glyph U' U'') (Fv r) =
        sphereCell glyph U U'' r := by
    intro d d' p q U U' U'' Fv hFv hbd r hr
    obtain ⟨i, hi⟩ := hr
    have hb : cubeClamp r ∈ cubeBoundary :=
      ⟨fun j => ⟨cubeClamp_nonneg r j, cubeClamp_le_one r j⟩, i,
        hi.imp (fun k => by simp [cubeClamp, k]) fun k => by simp [cubeClamp, k]⟩
    refine Eq.trans ?_ (hbd hb)
    show _ = besideMark 2 0 (sphereCell glyph U U') (sphereCell glyph U' U'') (Fv (cubeClamp r))
    have e1 : (![1, 1, 3] : Fin 3 → ℝ) = ![1, 2 * ((0 : ℕ) : ℝ) + 1, 3] := by norm_num
    rw [← besideMark_vcomp_boxClamp glyph U U' U'' (Fv r),
      ← besideMark_vcomp_boxClamp glyph U U' U'' (Fv (cubeClamp r)), hFv, hFv, e1]
    refine congrArg _ (boxClamp_gridPoint_congr hc (isColumnTime_cellCoord hη₀ hη)
      isLineCoord_rows fun j => ?_)
    simp only [cubeClamp]
    grind
  have inBox : ∀ r ∉ besidePart 2 0 offCube offCube, r ∈ Icc (0 : Fin 3 → ℝ) ![1, 1, 3] := by
    intro r hr
    simp only [besidePart, mem_ofPred_eq, Nat.cast_zero, mul_zero, zero_add, not_or, not_and]
      at hr
    rcases le_or_gt (3 / 2) (r 2) with k | k
    · have hp := notMem_offCube.1 (hr.1 k)
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        (obtain ⟨p₀, p₁⟩ := hp i; fin_cases i <;> simp at p₀ p₁ ⊢ <;> linarith)
    · have hp := notMem_offCube.1 (hr.2 k)
      refine ⟨fun i => (hp i).1.le, fun i => ?_⟩
      have := (hp i).2
      fin_cases i <;> simp at this ⊢ <;> linarith
  have hfill := (hW _ _ _ _ (P.box_isBall X X'' Y Y'')).fill_lanes
    (isTame_sphereMark glyph hglyph X X'') (isRegularPicture_sphereMark glyph hglyph X X'').steady
    (isTame_sphereMark glyph hglyph Y Y'') (isRegularPicture_sphereMark glyph hglyph Y Y'').steady
    vX (sees X X' X'' hFX vX.boundary) inBox vY (sees Y Y' Y'' hFY vY.boundary) inBox
  obtain ⟨Λ, hΛ, hΛ2, hΛi, below, above, mid⟩ := exists_laneRows hη₀ hη
  have hcl : ∀ (r : Fin 3 → ℝ) (i : Fin 3), i ≠ 2 →
      max 0 (min 1 (Λ r i)) = max 0 (min 1 (cellCoord η (r i))) ∧
        max 0 (min 1 (Λ r i - 2)) = max 0 (min 1 (cellCoord η (r i - 2))) := fun r i hi => by
    have out : ∀ x : ℝ, x ≤ -1 / 2 ∨ 3 / 2 ≤ x → cellCoord η x = x := fun x hx =>
      cellCoord_of_outside hη₀.le (hx.imp (fun k => by linarith) fun k => by linarith)
    rcases le_total (r i) (3 / 2) with k | k
    · have := hc.mono.monotone k
      rw [out _ (.inr le_rfl)] at this
      rw [(mid r i hi).2.1 k, out (r i - 2) (.inl (by linarith))]
      grind
    · have := hc.mono.monotone (show (-1 / 2 : ℝ) ≤ r i - 2 by linarith)
      rw [out _ (.inl le_rfl)] at this
      rw [(mid r i hi).2.2 k, out (r i) (.inr k)]
      grind
  have hcong : ∀ r, laneCells (besideMark 2 0 (sphereCell glyph Y Y') (sphereCell glyph Y' Y''))
        (besideMark 2 0 (sphereCell glyph X X') (sphereCell glyph X' X'')) (Λ r) =
      laneCells (fun p => besideMark 2 0 (sphereCell glyph Y Y') (sphereCell glyph Y' Y'') (FY p))
        (fun p => besideMark 2 0 (sphereCell glyph X X') (sphereCell glyph X' X'') (FX p)) r ∧
      (Λ r ∈ lanePart (besidePart 2 0 offCube offCube) (besidePart 2 0 offCube offCube) ↔
        r ∈ lanePart (FY ⁻¹' besidePart 2 0 offCube offCube)
          (FX ⁻¹' besidePart 2 0 offCube offCube)) := fun r => by
    obtain ⟨p, p'⟩ := vcompCells_congr glyph X X' X'' (r := Λ r - laneCorner)
      (r' := FX (r - laneCorner))
      (by simpa [hFX, gridPoint, laneCorner, Matrix.vecHead, Matrix.vecTail] using
        (hcl r 0 (by decide)).2)
      (by simpa [hFX, gridPoint, laneCorner, Matrix.vecHead, Matrix.vecTail] using
        (hcl r 1 (by decide)).2)
      (by simp [hFX, gridPoint, laneCorner, Matrix.vecHead, Matrix.vecTail, hΛ2])
    obtain ⟨q, q'⟩ := vcompCells_congr glyph Y Y' Y'' (r := Λ r) (r' := FY r)
      (by simpa [hFY, gridPoint] using (hcl r 0 (by decide)).1)
      (by simpa [hFY, gridPoint] using (hcl r 1 (by decide)).1)
      (by simp [hFY, gridPoint, hΛ2])
    refine ⟨?_, ?_⟩
    · simp only [laneCells, (mid r 0 (by decide)).1, p, q]
    · simp only [lanePart, mem_ofPred_eq, mem_preimage, ← not_le, (mid r 0 (by decide)).1, p', q']
  have hmap := hfill.map (hfill.frame.trans_planes (lo' := 0) (hi' := ![3, 3, 3]) hΛ
    (fun r i hr => ⟨hΛi r i, below r i hr⟩)
    (fun r i hr => ⟨hΛi r i, by
      have := above r i hr
      fin_cases i <;> simpa using this⟩)
    fun i => by fin_cases i <;> norm_num) (fun r => (hcong r).1) (fun r => (hcong r).2)
  refine ⟨F.trans Λ, ?_⟩
  convert hmap using 1
  have into : ∀ {Fv : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}, IsCellFrame Fv 0 ![1, 1, 3] → (∀ r, Fv r =
        gridPoint (cellCoord η) (fun s => cellCoord η s.1) (fun z => 4 * z - 1 / 2) r) →
      ∀ p ∈ Icc (0 : Fin 3 → ℝ) ![1, 1, 3],
        Λ (Fv.symm p) = p ∧ Λ (Fv.symm p + laneCorner) = p + laneCorner := by
    intro Fv hFr hFv p hp
    obtain ⟨u, rfl⟩ := Fv.surjective p
    have hu := hFr.mem_Ioo hp
    rw [Fv.symm_apply_apply]
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · fin_cases i
      · simpa [hFv, gridPoint] using (mid u 0 (by decide)).2.1 (by linarith [(hu 0).2])
      · simpa [hFv, gridPoint] using (mid u 1 (by decide)).2.1 (by linarith [(hu 1).2])
      · simp [hFv, gridPoint, hΛ2]
    · fin_cases i
      · have := (mid (u + laneCorner) 0 (by decide)).2.2
          (by simp [laneCorner]; linarith [(hu 0).1])
        simpa [hFv, gridPoint, laneCorner, Matrix.vecHead, Matrix.vecTail] using this
      · have := (mid (u + laneCorner) 1 (by decide)).2.2
          (by simp [laneCorner]; linarith [(hu 1).1])
        simpa [hFv, gridPoint, laneCorner, Matrix.vecHead, Matrix.vecTail] using this
      · simp [hFv, gridPoint, laneCorner, Matrix.vecHead, Matrix.vecTail, hΛ2]
  have cube : ∀ {d d' : D.Label 3} {p q : SurfaceWord A.data d d'} (U U' : StepSequence G p q) x,
      ((P.sphereChart U U').toHomeomorph x).1 ∈ Icc (0 : Fin 3 → ℝ) ![1, 1, 3] ∧
        ((P.sphereChart U U').toHomeomorph x).1 + Pi.single 2 2 ∈
          Icc (0 : Fin 3 → ℝ) ![1, 1, 3] := fun U U' x => by
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ⟨fun i => ?_, fun i => ?_⟩⟩ <;>
      (have := ((P.sphereChart U U').toHomeomorph x).2.1 i
       fin_cases i <;> simp at this ⊢ <;> linarith)
  funext z
  rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [tensorPlace_left x z hx, tensorPlace_left x z hx]
    rcases exists_tensor_point _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [tensorPlace_left y x hy, tensorPlace_left y x hy, (into vX.frame hFX _ (cube X X' y).1).2]
    · rw [tensorPlace_right y x hy, tensorPlace_right y x hy,
        (into vX.frame hFX _ (cube X' X'' y).2).2]
  · rw [tensorPlace_right x z hx, tensorPlace_right x z hx]
    rcases exists_tensor_point _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [tensorPlace_left y x hy, (into vY.frame hFY _ (cube Y Y' y).1).1]
    · rw [tensorPlace_right y x hy,
        (into vY.frame hFY _ (cube Y' Y'' y).2).1]

include hglyph in
/-- Gray products put into the two cells of a vertical composite are lanes of two rows. -/
theorem Presentation.isFramedNormal_box_vcomp (X X' X'' : StepSequence G f f')
    (Y Y' Y'' : StepSequence G g g') :
    IsFramedNormal
      (((P.box X X' Y Y').toHom ⊗ₘ (P.box X' X'' Y' Y'').toHom) ≫
        (P.vcomp (X.box Y) (X'.box Y') (X''.box Y'')).toHom)
      (fun x => ((P.sphereChart (X.box Y) (X''.box Y'')).toHomeomorph x).1)
      (sphereMark glyph (X.box Y) (X''.box Y'')) 0 ![3, 3, 3]
      (laneCells (besideMark 2 0 (sphereCell glyph Y Y') (sphereCell glyph Y' Y''))
        (besideMark 2 0 (sphereCell glyph X X') (sphereCell glyph X' X'')))
      (lanePart (besidePart 2 0 offCube offCube) (besidePart 2 0 offCube offCube))
      (tensorPlace
        (tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner)
          fun x => ((P.sphereChart Y Y').toHomeomorph x).1)
        (tensorPlace
          (fun x => ((P.sphereChart X' X'').toHomeomorph x).1 + Pi.single 2 2 + laneCorner)
          fun x => ((P.sphereChart Y' Y'').toHomeomorph x).1 + Pi.single 2 2)) := by
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, S, h⟩ := exists_isBoxChart glyph hB X Y
  obtain ⟨V', S', h'⟩ := exists_isBoxChart glyph hB X' Y'
  obtain ⟨V'', S'', h''⟩ := exists_isBoxChart glyph hB X'' Y''
  obtain ⟨k₁, hk₁, hk₁', H₁⟩ := h.exists_isFrameNormal_cells glyph hglyph hB h'
  obtain ⟨k₂, hk₂, -, H₂⟩ := h'.exists_isFrameNormal_cells glyph hglyph hB h''
  set t := min k₁ k₂
  have ht0 : 0 < t := lt_min hk₁ hk₂
  have ht8 : t ≤ 1 / 8 := (min_le_left _ _).trans hk₁'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨F₁, a2, a1, a0, ext₁, hW₁⟩ := H₁ t ht0 (min_le_left _ _) σ hσA hσ
  obtain ⟨F₂, b2, b1, b0, ext₂, hW₂⟩ := H₂ t ht0 (min_le_right _ _) σ hσA hσ
  have n₁ := hW₁ _ _ _ _ (P.box_isBall X X' Y Y')
  have n₂ := hW₂ _ _ _ _ (P.box_isBall X' X'' Y' Y'')
  obtain ⟨η, hη₀, hη, hm⟩ :=
    exists_hasMargin (glyph := glyph) [X.box Y, X'.box Y', X''.box Y'']
  obtain ⟨Fv, -, v⟩ := exists_isFrameNormal_vcomp glyph hglyph P hη₀ hη
    (hm η le_rfl (X.box Y) (by simp)) (hm η le_rfl (X'.box Y') (by simp))
    (hm η le_rfl (X''.box Y'') (by simp))
  have off : ∀ p ∉ offCube, p ∈ Icc (0 : Fin 3 → ℝ) 1 := fun p hp =>
    ⟨fun i => (notMem_offCube.1 hp i).1.le, fun i => (notMem_offCube.1 hp i).2.le⟩
  have hsum : besideMark 2 0 (sphereCell glyph (X.box Y) (X'.box Y'))
      (sphereCell glyph (X'.box Y') (X''.box Y'')) = fun r => if 3 / 2 ≤ r 2 then
        sphereCell glyph (X'.box Y') (X''.box Y'') (r - Pi.single 2 2)
        else sphereCell glyph (X.box Y) (X'.box Y') r := by
    funext r; simp [besideMark]
  have hpart : besidePart 2 0 offCube offCube = {r : Fin 3 → ℝ |
      (3 / 2 ≤ r 2 ∧ r - Pi.single 2 2 ∈ offCube) ∨ (r 2 < 3 / 2 ∧ r ∈ offCube)} := by
    simp [besidePart]
  rw [hsum, hpart] at v
  have hR : ∀ r ∉ lanePart offCube offCube, r ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] :=
    fun r hr => mem_Icc_of_notMem_lanePart off off hr
  have hfill := (v.braiding.fill_halves (isTame_sphereMark glyph hglyph _ _)
    (isRegularPicture_sphereMark glyph hglyph _ _).steady (isTame_sphereMark glyph hglyph _ _)
    (isRegularPicture_sphereMark glyph hglyph _ _).steady (k := 2) (o := Pi.single 2 2) (by simp)
    (fun i => by fin_cases i <;> simp)
      (fun i => by fin_cases i <;> norm_num [Fin.ext_iff, Pi.single_apply])
    n₂ ext₂ hR n₁ ext₁ hR).braiding
  obtain ⟨T, hT, T2, Tlo, Thi, below, above⟩ := exists_rowsGlue h h' h'' ht0 ht8 hσ
    n₁.frame.toIsTriangular n₂.frame.toIsTriangular a2 a1 a0 b2 b1 b0
  have clamp : ∀ {d d' : D.Label 3} {p q : SurfaceWord A.data d d'} (U U' : StepSequence G p q) r,
      sphereCell glyph U U' (cubeClamp r) = sphereCell glyph U U' r := fun U U' r =>
    sphereCell_clamp glyph U U' r
  have low : ∀ r : Fin 3 → ℝ, r 2 < 3 / 2 → T r 2 < 3 / 2 ∧
      max 0 (min 1 (T r 2)) = max 0 (min 1 (F₁ r 2)) := fun r hr => by
    rw [T2, a2, hσ]
    exact ⟨not_le.1 (mt (laneStretch_of_outside ht0.le ht8).2.2.1 (not_le.2 hr)),
      (laneStretch_eq ht0.le ht8 _).2.2.1⟩
  have high : ∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 2 → 3 / 2 ≤ T r 2 ∧
      max 0 (min 1 (T r 2 - 2)) = max 0 (min 1 (F₂ (r - Pi.single 2 2) 2)) := fun r hr => by
    rw [T2, b2, hσ, Pi.sub_apply, Pi.single_eq_same]
    exact ⟨(laneStretch_of_outside ht0.le ht8).2.2.2 hr, (laneStretch_eq ht0.le ht8 _).2.2.2⟩
  have hmap := hfill.map (hfill.frame.trans_planes (lo' := 0) (hi' := ![3, 3, 3]) hT below above
      fun i => by fin_cases i <;> norm_num)
    (G' := laneCells (besideMark 2 0 (sphereCell glyph Y Y') (sphereCell glyph Y' Y''))
      (besideMark 2 0 (sphereCell glyph X X') (sphereCell glyph X' X'')))
    (R' := lanePart (besidePart 2 0 offCube offCube) (besidePart 2 0 offCube offCube))
    ?marks ?part
  case marks =>
    intro r
    by_cases hr : 3 / 2 ≤ r 2
    · rw [if_pos hr]
      exact (laneCells_upper (clamp Y' Y'') (clamp X' X'') (Thi r hr).1 (Thi r hr).2
        (high r hr).1 (high r hr).2).1
    · rw [if_neg hr]
      exact (laneCells_lower (clamp Y Y') (clamp X X') (Tlo r (not_le.1 hr).le).1
        (Tlo r (not_le.1 hr).le).2 (low r (not_le.1 hr)).1 (low r (not_le.1 hr)).2).1
  case part =>
    intro r
    by_cases hr : 3 / 2 ≤ r 2
    · rw [(laneCells_upper (L₁ := sphereCell glyph Y Y') (L₂ := sphereCell glyph X X')
        (clamp Y' Y'')
        (clamp X' X'') (Thi r hr).1 (Thi r hr).2
        (high r hr).1 (high r hr).2).2]
      simp [hr, not_lt.2 hr]
    · rw [(laneCells_lower (U₁ := sphereCell glyph Y' Y'')
        (U₂ := sphereCell glyph X' X'') (clamp Y Y')
        (clamp X X') (Tlo r (not_le.1 hr).le).1
        (Tlo r (not_le.1 hr).le).2 (low r (not_le.1 hr)).1 (low r (not_le.1 hr)).2).2]
      simp [hr, not_le.1 hr]
  have into₁ : ∀ p ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1], T (F₁.symm p) = p := fun p hp => by
    obtain ⟨u, rfl⟩ := F₁.surjective p
    rw [F₁.symm_apply_apply]
    have hu := n₁.frame.mem_Ioo hp 2
    funext i
    fin_cases i
    · exact (Tlo u (by linarith [hu.2])).1
    · exact (Tlo u (by linarith [hu.2])).2
    · show T u 2 = F₁ u 2
      rw [T2, a2, hσ]
      refine (laneStretch_eq ht0.le ht8 _).1 (.inl ?_)
      have k₀ := hp.1 2
      have k₁ := hp.2 2
      simp [a2, hσ] at k₀ k₁
      exact ⟨k₀, k₁⟩
  have into₂ : ∀ p ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1],
      T (F₂.symm p + Pi.single 2 2) = p + Pi.single 2 2 := fun p hp => by
    obtain ⟨u, rfl⟩ := F₂.surjective p
    rw [F₂.symm_apply_apply]
    have hu := n₂.frame.mem_Ioo hp 2
    have hs : 3 / 2 ≤ (u + Pi.single 2 2 : Fin 3 → ℝ) 2 := by simp; linarith [hu.1]
    have e := Thi _ hs
    rw [add_sub_cancel_right] at e
    funext i
    fin_cases i
    · simpa using e.1
    · simpa using e.2
    · show T (u + Pi.single 2 2) 2 = (F₂ u + Pi.single 2 2 : Fin 3 → ℝ) 2
      rw [T2]
      simp only [Pi.add_apply, Pi.single_eq_same, b2, hσ]
      have k₀ := hp.1 2
      have k₁ := hp.2 2
      simp [b2, hσ] at k₀ k₁
      have k : stretchCoord t (u 2 + 2 - 2) ∈ Icc (0 : ℝ) 1 := by
        rw [add_sub_cancel_right]; exact ⟨k₀, k₁⟩
      have := (laneStretch_eq ht0.le ht8 (u 2 + 2)).2.1 (.inl k)
      rw [add_sub_cancel_right] at this
      linarith
  have cube : ∀ {d d' : D.Label 3} {p q : SurfaceWord A.data d d'} (U U' : StepSequence G p q) x,
      ((P.sphereChart U U').toHomeomorph x).1 ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] ∧
        ((P.sphereChart U U').toHomeomorph x).1 + laneCorner ∈
          Icc (0 : Fin 3 → ℝ) ![3, 3, 1] := fun U U' x => by
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ⟨fun i => ?_, fun i => ?_⟩⟩ <;>
      (have := ((P.sphereChart U U').toHomeomorph x).2.1 i
       fin_cases i <;> simp [laneCorner] at this ⊢ <;> linarith)
  refine ⟨Fv.trans T, ?_⟩
  convert hmap using 1
  · rw [← Category.assoc, ← BraidedCategory.braiding_naturality, Category.assoc,
      SymmetricCategory.symmetry_assoc]
  · funext z
    rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx, tensorPlace_left x z hx]
      rcases exists_tensor_point _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
      · rw [tensorPlace_left y x hy, into₁ _ (cube X X' y).2]
      · rw [tensorPlace_right y x hy, into₁ _ (cube Y Y' y).1]
    · rw [tensorPlace_right x z hx, tensorPlace_right x z hx]
      rcases exists_tensor_point _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
      · rw [tensorPlace_left y x hy, tensorPlace_left y x hy, into₂ _ (cube X' X'' y).2]
        exact add_right_comm _ _ _
      · rw [tensorPlace_right y x hy, tensorPlace_right y x hy, into₂ _ (cube Y' Y'' y).1]

include hglyph in
/-- The Gray product respects vertical composition. -/
theorem Presentation.box_vcomp (X X' X'' : StepSequence G f f') (Y Y' Y'' : StepSequence G g g') :
    ((P.vcomp X X' X'').toHom ⊗ₘ (P.vcomp Y Y' Y'').toHom) ≫ (P.box X X'' Y Y'').toHom =
      tensorμ _ _ _ _ ≫ ((P.box X X' Y Y').toHom ⊗ₘ (P.box X' X'' Y' Y'').toHom) ≫
        (P.vcomp (X.box Y) (X'.box Y') (X''.box Y'')).toHom := by
  refine (P.isFramedNormal_vcomp_box hglyph X X' X'' Y Y' Y'').unique
    (P.isFramedNormal_box_vcomp hglyph X X' X'' Y Y' Y'').tensorμ (fun r => ?_) (fun r hr => ?_)
    fun z => ?_
  · have k : ∀ {d d' : D.Label 3} {u u' : SurfaceWord A.data d d'}
        (W W' W'' : StepSequence G u u') (p q : Fin 3 → ℝ),
        (∀ j, max (0 : ℝ) (min ((![1, 1, 3] : Fin 3 → ℝ) j) (p j)) =
          max 0 (min ((![1, 1, 3] : Fin 3 → ℝ) j) (q j))) →
        besideMark 2 0 (sphereCell glyph W W') (sphereCell glyph W' W'') p =
          besideMark 2 0 (sphereCell glyph W W') (sphereCell glyph W' W'') q :=
      fun W W' W'' p q e => by
        rw [← besideMark_vcomp_boxClamp glyph W W' W'' p,
          ← besideMark_vcomp_boxClamp glyph W W' W'' q]
        exact congrArg _ (funext e)
    have hiff : 3 / 2 ≤ boxClamp 0 ![3, 3, 3] r 0 ↔ 3 / 2 ≤ r 0 := by
      simp only [boxClamp, Pi.zero_apply, Matrix.cons_val_zero]
      grind
    simp only [laneCells, hiff]
    split_ifs
    · refine k X X' X'' _ _ fun j => ?_
      fin_cases j <;> simp [boxClamp, laneCorner] <;> grind
    · refine k Y Y' Y'' _ _ fun j => ?_
      fin_cases j <;> simp [boxClamp] <;> grind
  · simp only [lanePart, besidePart, mem_ofPred_eq, Nat.cast_zero, mul_zero, zero_add, not_or,
      not_and] at hr
    rcases le_or_gt (3 / 2) (r 0) with k | k <;> rcases le_or_gt (3 / 2) (r 2) with l | l
    · have hp := notMem_offCube.1 ((hr.1 k).1 (by simpa [laneCorner] using l))
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        (obtain ⟨p₀, p₁⟩ := hp i; fin_cases i <;>
          simp [laneCorner, Matrix.vecHead, Matrix.vecTail] at p₀ p₁ ⊢ <;> linarith)
    · have hp := notMem_offCube.1 ((hr.1 k).2 (by simpa [laneCorner] using l))
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        (obtain ⟨p₀, p₁⟩ := hp i; fin_cases i <;>
          simp [laneCorner] at p₀ p₁ ⊢ <;> linarith)
    · have hp := notMem_offCube.1 ((hr.2 k).1 l)
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        (obtain ⟨p₀, p₁⟩ := hp i; fin_cases i <;> simp at p₀ p₁ ⊢ <;> linarith)
    · have hp := notMem_offCube.1 ((hr.2 k).2 l)
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        (obtain ⟨p₀, p₁⟩ := hp i; fin_cases i <;> simp at p₀ p₁ ⊢ <;> linarith)
  · rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx]
      rcases exists_tensor_point _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
      · rw [tensorPlace_left y x hy]
        refine ⟨fun i => ?_, fun i => ?_⟩ <;>
          (have := ((P.sphereChart X X').toHomeomorph y).2.1 i
           fin_cases i <;> simp [laneCorner] at this ⊢ <;> linarith)
      · rw [tensorPlace_right y x hy]
        refine ⟨fun i => ?_, fun i => ?_⟩ <;>
          (have := ((P.sphereChart X' X'').toHomeomorph y).2.1 i
           fin_cases i <;> simp [laneCorner] at this ⊢ <;> linarith)
    · rw [tensorPlace_right x z hx]
      rcases exists_tensor_point _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
      · rw [tensorPlace_left y x hy]
        refine ⟨fun i => ?_, fun i => ?_⟩ <;>
          (have := ((P.sphereChart Y Y').toHomeomorph y).2.1 i
           fin_cases i <;> simp at this ⊢ <;> linarith)
      · rw [tensorPlace_right y x hy]
        refine ⟨fun i => ?_, fun i => ?_⟩ <;>
          (have := ((P.sphereChart Y' Y'').toHomeomorph y).2.1 i
           fin_cases i <;> simp at this ⊢ <;> linarith)

end Boxes

end DefectTQFT

end
