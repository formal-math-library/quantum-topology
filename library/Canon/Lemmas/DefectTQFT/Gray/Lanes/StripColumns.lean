/-
Two columns in one of two lanes.
-/
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Three
import Canon.Lemmas.DefectTQFT.Gray.Frame.HCompForm

/-!
# Two columns in one of two lanes

A lane of straight surfaces beside a lane of two columns of cells, and maps that carry two lanes,
one of them seen along the frame of a horizontal composite, to that picture.

## Main results

* `DefectTQFT.besideMark_columns_boxClamp`, `DefectTQFT.laneCells_columns_boxClamp`,
  `DefectTQFT.laneCells_columns_boxClamp'`.
* `DefectTQFT.exists_pushFront`, `DefectTQFT.exists_pushBack`.
* `DefectTQFT.hcompCells_eq_off`.
-/

noncomputable section

open Function Set

namespace DefectTQFT

universe u

section Pictures

variable {α : Type*} {P₀ P₁ S : (Fin 3 → ℝ) → α}

/-- Two columns of cells that only see the nearest point of the cube only see the nearest point
of their box. -/
theorem besideMark_columns_boxClamp (h₀ : ∀ p, P₀ (cubeClamp p) = P₀ p)
    (h₁ : ∀ p, P₁ (cubeClamp p) = P₁ p) (r : Fin 3 → ℝ) :
    besideMark 1 0 P₀ P₁ (boxClamp 0 ![1, 3, 1] r) = besideMark 1 0 P₀ P₁ r := by
  have hiff : 3 / 2 ≤ boxClamp 0 ![1, 3, 1] r 1 ↔ 3 / 2 ≤ r 1 := by
    simp [boxClamp]
  have k : cubeClamp (boxClamp 0 ![1, 3, 1] r) = cubeClamp r := funext fun i => by
    fin_cases i <;> simp [boxClamp, cubeClamp]
    grind
  have k' : cubeClamp (boxClamp 0 ![1, 3, 1] r - Pi.single 1 2) =
      cubeClamp (r - Pi.single 1 2) := funext fun i => by
    fin_cases i <;> simp [boxClamp, cubeClamp]
    grind
  simp only [besideMark, Nat.cast_zero, mul_zero, zero_add, hiff]
  rw [← h₁ (boxClamp 0 ![1, 3, 1] r - _), k', h₁, ← h₀ (boxClamp 0 ![1, 3, 1] r), k, h₀]

/-- A part of two columns, as a picture of truth values. -/
theorem besideMark_mem (Q₀ Q₁ : Set (Fin 3 → ℝ)) :
    besideMark 1 0 (fun p => p ∈ Q₀) (fun p => p ∈ Q₁) = fun r => r ∈ besidePart 1 0 Q₀ Q₁ :=
  funext fun r => propext (by
    by_cases h : 3 / 2 ≤ r 1 <;> simp [besideMark, besidePart, h, not_le.1, not_lt.2])

/-- Straight surfaces at the back and two columns in front only see the nearest point of their
box. -/
theorem laneCells_columns_boxClamp (hS : ∀ p, S (cubeClamp p) = S p)
    (h₀ : ∀ p, P₀ (cubeClamp p) = P₀ p) (h₁ : ∀ p, P₁ (cubeClamp p) = P₁ p) (r : Fin 3 → ℝ) :
    laneCells S (besideMark 1 0 P₀ P₁) (boxClamp 0 ![3, 5, 1] r) =
      laneCells S (besideMark 1 0 P₀ P₁) r := by
  have hiff : 3 / 2 ≤ boxClamp 0 ![3, 5, 1] r 0 ↔ 3 / 2 ≤ r 0 := by
    simp [boxClamp]
  have inner : boxClamp 0 ![1, 3, 1] (boxClamp 0 ![3, 5, 1] r - laneCorner) =
      boxClamp 0 ![1, 3, 1] (r - laneCorner) := funext fun i => by
    fin_cases i <;> simp [boxClamp, laneCorner] <;> grind
  have back : cubeClamp (boxClamp 0 ![3, 5, 1] r) = cubeClamp r := funext fun i => by
    fin_cases i <;> simp [boxClamp, cubeClamp] <;> grind
  show (if _ then _ else _) = (if _ then _ else _)
  simp only [hiff]
  rw [← besideMark_columns_boxClamp h₀ h₁, inner, besideMark_columns_boxClamp h₀ h₁,
    ← hS (boxClamp 0 ![3, 5, 1] r), back, hS]

/-- Two columns at the back and straight surfaces in front only see the nearest point of their
box. -/
theorem laneCells_columns_boxClamp' (hS : ∀ p, S (cubeClamp p) = S p)
    (h₀ : ∀ p, P₀ (cubeClamp p) = P₀ p) (h₁ : ∀ p, P₁ (cubeClamp p) = P₁ p) (r : Fin 3 → ℝ) :
    laneCells (besideMark 1 0 P₀ P₁) S (boxClamp 0 ![3, 5, 1] r) =
      laneCells (besideMark 1 0 P₀ P₁) S r := by
  have hiff : 3 / 2 ≤ boxClamp 0 ![3, 5, 1] r 0 ↔ 3 / 2 ≤ r 0 := by
    simp [boxClamp]
  have inner : boxClamp 0 ![1, 3, 1] (boxClamp 0 ![3, 5, 1] r) =
      boxClamp 0 ![1, 3, 1] r := funext fun i => by
    fin_cases i <;> simp [boxClamp] <;> grind
  have front : cubeClamp (boxClamp 0 ![3, 5, 1] r - laneCorner) = cubeClamp (r - laneCorner) :=
    funext fun i => by fin_cases i <;> simp [boxClamp, cubeClamp, laneCorner] <;> grind
  show (if _ then _ else _) = (if _ then _ else _)
  simp only [hiff]
  rw [← besideMark_columns_boxClamp h₀ h₁, inner, besideMark_columns_boxClamp h₀ h₁,
    ← hS (boxClamp 0 ![3, 5, 1] r - _), front, hS]

/-- A part of two columns that misses only points of the cubes misses only points of their box. -/
theorem mem_Icc_of_notMem_columns {r : Fin 3 → ℝ} (hr : r ∉ besidePart 1 0 offCube offCube) :
    r ∈ Icc (0 : Fin 3 → ℝ) ![1, 3, 1] := by
  simp only [besidePart, mem_ofPred_eq, Nat.cast_zero, mul_zero, zero_add, not_or, not_and] at hr
  rcases le_or_gt (3 / 2) (r 1) with k | k
  · have hp := notMem_offCube.1 (hr.1 k)
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
      (obtain ⟨p₀, p₁⟩ := hp i; fin_cases i <;> simp at p₀ p₁ ⊢ <;> linarith)
  · have hp := notMem_offCube.1 (hr.2 k)
    refine ⟨fun i => (hp i).1.le, fun i => ?_⟩
    have := (hp i).2
    fin_cases i <;> simp at this ⊢ <;> linarith

end Pictures

variable {η : ℝ} {τ : ℝ × ℝ → ℝ} {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}

/-- Two columns seen from the first lane are pushed into it, straight behind it. -/
theorem exists_pushFront (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hτ : IsColumnTime 1 τ)
    (hFt : IsTriangular F) (hF : ∀ q, F q = gridPoint (cellCoord η) τ (cellCoord η) q) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular T ∧ (∀ r, 3 / 2 ≤ T r 0 ↔ 3 / 2 ≤ r 0) ∧
      (∀ r : Fin 3 → ℝ, r 0 ≤ 3 / 2 → T r 0 = cellCoord η (r 0)) ∧
      (∀ r, boxClamp 0 ![1, 3, 1] (T r - laneCorner) =
        boxClamp 0 ![1, 3, 1] (F (r - laneCorner))) ∧
      (∀ r : Fin 3 → ℝ, (∀ i, 0 ≤ r i) → T (r + laneCorner) = F r + laneCorner) ∧
      (∀ r i, r i < (0 : Fin 3 → ℝ) i →
        T r i = T (fun _ => r i) i ∧ T r i < (0 : Fin 3 → ℝ) i) ∧
      ∀ (r : Fin 3 → ℝ) (i : Fin 3), ![3, 3, 1] i < r i →
        T r i = T (fun _ => r i) i ∧ ![3, 5, 1] i < T r i := by
  have hc := isLineCoord_cellCoord hη₀ hη
  have out : ∀ x : ℝ, x ≤ -1 / 2 ∨ 3 / 2 ≤ x → cellCoord η x = x := fun x hx =>
    cellCoord_of_outside hη₀.le (hx.imp (fun k => by linarith) fun k => by linarith)
  have hgm : ∀ i, StrictMono (![cellCoord η, _root_.id, cellCoord η] i) := fun i => by
    fin_cases i
    exacts [hc.mono, strictMono_id, hc.mono]
  obtain ⟨A, A₁, A₂, hA⟩ := exists_axisMap (g := ![cellCoord η, _root_.id, cellCoord η])
    (fun i => by
      fin_cases i
      exacts [hc.pa, IsPiecewiseAffine.id, hc.pa]) hgm
    fun i => by
      fin_cases i
      exacts [hc.surj, surjective_id, hc.surj]
  obtain ⟨τ₀, τ₁, τ₂, hτ₀⟩ := exists_axisMap (g := fun i x => x - laneCorner i)
    (fun i => IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const _))
    (fun i x y hxy => sub_lt_sub_right hxy _) fun i y =>
      ⟨y + laneCorner i, add_sub_cancel_right y _⟩
  obtain ⟨ι₀, ι₁, ι₂, hι₀⟩ := exists_axisMap (g := fun i x => x + laneCorner i)
    (fun i => IsPiecewiseAffine.id.add (IsPiecewiseAffine.const _))
    (fun i x y hxy => add_lt_add_left hxy _) fun i y => ⟨y - laneCorner i, sub_add_cancel y _⟩
  set U := (τ₀.trans F).trans ι₀ with hU
  have U0 : ∀ r, U r 0 = cellCoord η (r 0 - 2) + 2 := fun r => by
    simp [hU, hι₀, hτ₀, hF, gridPoint, laneCorner]
  have U1 : ∀ r, U r 1 = τ (r 1 - 2, r 2) + 2 := fun r => by
    simp [hU, hι₀, hτ₀, hF, gridPoint, laneCorner]
  have U2 : ∀ r, U r 2 = cellCoord η (r 2) := fun r => by
    simp [hU, hι₀, hτ₀, hF, gridPoint, laneCorner]
  have low : ∀ r : Fin 3 → ℝ, r 1 ≤ 3 / 2 → U r 1 = r 1 := fun r hr => by
    rw [U1, hτ.low _ _ (by linarith)]; ring
  have meet : ∀ r i, r i = 3 / 2 → A r i = U r i := fun r i hr => by
    fin_cases i
    · have hr : r 0 = 3 / 2 := hr
      show A r 0 = U r 0
      rw [U0, hr, out (3 / 2 - 2) (.inl (by norm_num))]
      simp [hA, hr, out _ (.inr le_rfl)]
    · have hr : r 1 = 3 / 2 := hr
      show A r 1 = U r 1
      rw [low r hr.le]
      simp [hA]
    · show A r 2 = U r 2
      simp [U2, hA]
  have hUt : IsTriangular U := ((IsTriangular.of_axisBox (⟨τ₁, τ₂, fun i x => x - laneCorner i,
    fun i x y hxy => sub_lt_sub_right hxy _, hτ₀⟩ : IsAxisBox τ₀)).trans hFt).trans
    (IsTriangular.of_axisBox ⟨ι₁, ι₂, fun i x => x + laneCorner i,
      fun i x y hxy => add_lt_add_left hxy _, hι₀⟩)
  obtain ⟨T, hT, Tlo, Thi⟩ :=
    (IsTriangular.of_axisBox ⟨A₁, A₂, _, hgm, hA⟩).exists_glueCoords hUt (3 / 2) meet
  have T0 : ∀ r : Fin 3 → ℝ, r 0 ≤ 3 / 2 → T r 0 = cellCoord η (r 0) := fun r hr => by
    rw [Tlo r 0 hr, hA]; rfl
  have T1 : ∀ r, T r 1 = τ (r 1 - 2, r 2) + 2 := fun r => by
    rcases le_total (r 1) (3 / 2) with k | k
    · rw [Tlo r 1 k, ← U1, low r k]; simp [hA]
    · rw [Thi r 1 k, U1]
  have T2 : ∀ r, T r 2 = cellCoord η (r 2) := fun r => by
    rcases le_total (r 2) (3 / 2) with k | k
    · rw [Tlo r 2 k, hA]; rfl
    · rw [Thi r 2 k, U2]
  have mid : cellCoord η (3 / 2) = 3 / 2 := out _ (.inr le_rfl)
  refine ⟨T, hT, fun r => ?_, T0, fun r => funext fun i => ?_, fun r hr => funext fun i => ?_,
    fun r i hr => ?_, fun r i hr => ?_⟩
  · have k := hT.le_iff 0 (update r 0 (3 / 2)) r fun j hj => by simp [hj.ne']
    rwa [T0 _ (update_self 0 (3 / 2 : ℝ) r).le, update_self, mid] at k
  · fin_cases i
    · show max 0 (min 1 (T r 0 - 2)) = max 0 (min 1 (F (r - laneCorner) 0))
      rw [show F (r - laneCorner) 0 = cellCoord η (r 0 - 2) by
        simp [hF, gridPoint, laneCorner, Matrix.vecHead]]
      rcases le_total (r 0) (3 / 2) with k | k
      · have := (hc.mono.monotone k).trans_eq mid
        rw [T0 r k, out (r 0 - 2) (.inl (by linarith))]
        grind
      · rw [Thi r 0 k, U0, add_sub_cancel_right]
    · simp [boxClamp, laneCorner, T1, hF, gridPoint, Matrix.vecHead, Matrix.vecTail]
    · simp [boxClamp, laneCorner, T2, hF, gridPoint, Matrix.vecHead, Matrix.vecTail]
  · fin_cases i
    · show T (r + laneCorner) 0 = F r 0 + 2
      rw [Thi _ 0 (by simp [laneCorner]; linarith [hr 0]), U0]
      simp [hF, gridPoint, laneCorner]
    · simp [laneCorner, T1, hF, gridPoint, Matrix.vecHead, Matrix.vecTail]
    · simp [laneCorner, T2, hF, gridPoint, Matrix.vecHead, Matrix.vecTail]
  · fin_cases i
    · have hr : r 0 < 0 := hr
      show T r 0 = T (fun _ => r 0) 0 ∧ T r 0 < 0
      rw [T0 r (by linarith), T0 (fun _ => r 0) (by show r 0 ≤ 3 / 2; linarith)]
      exact ⟨rfl, (hc.mono hr).trans hc.zero_lt⟩
    · have hr : r 1 < 0 := hr
      show T r 1 = T (fun _ => r 1) 1 ∧ T r 1 < 0
      rw [T1, T1, hτ.low _ _ (by linarith), hτ.low _ _ (by linarith)]
      exact ⟨rfl, by linarith⟩
    · have hr : r 2 < 0 := hr
      show T r 2 = T (fun _ => r 2) 2 ∧ T r 2 < 0
      rw [T2, T2]
      exact ⟨rfl, (hc.mono hr).trans hc.zero_lt⟩
  · fin_cases i
    · have hr : 3 < r 0 := hr
      show T r 0 = T (fun _ => r 0) 0 ∧ 3 < T r 0
      rw [Thi r 0 (by linarith), Thi (fun _ => r 0) 0 (by show 3 / 2 ≤ r 0; linarith), U0, U0]
      exact ⟨rfl, by linarith [hc.lt_one.trans (hc.mono (by linarith : (1 : ℝ) < r 0 - 2))]⟩
    · have hr : 3 < r 1 := hr
      have key : ∀ r' : Fin 3 → ℝ, r' 1 = r 1 → T r' 1 = τ (r 1 - 2, 0) + 2 := fun r' e' => by
        rw [T1, e', hτ.ends _ _ 0 (.inr (by linarith))]
      refine ⟨(key r rfl).trans (key (fun _ => r 1) rfl).symm, ?_⟩
      show 5 < T r 1
      rw [key r rfl]
      have := hτ.mono 0 (by linarith : (1 : ℝ) < r 1 - 2)
      have := hτ.lt_one 0
      norm_num at this ⊢
      linarith
    · have hr : 1 < r 2 := hr
      show T r 2 = T (fun _ => r 2) 2 ∧ 1 < T r 2
      rw [T2, T2]
      exact ⟨rfl, hc.lt_one.trans (hc.mono hr)⟩

/-- Two columns seen from the second lane are pushed into it, straight in front of it. -/
theorem exists_pushBack (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hτ : IsColumnTime 1 τ)
    (hFt : IsTriangular F) (hF : ∀ q, F q = gridPoint (cellCoord η) τ (cellCoord η) q) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular T ∧ (∀ r, 3 / 2 ≤ T r 0 ↔ 3 / 2 ≤ r 0) ∧
      (∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 0 → T r 0 - 2 = cellCoord η (r 0 - 2)) ∧
      (∀ r, boxClamp 0 ![1, 3, 1] (T r) = boxClamp 0 ![1, 3, 1] (F r)) ∧
      (∀ r : Fin 3 → ℝ, (∀ i, r i ≤ 1) → T r = F r) ∧
      (∀ r i, r i < (0 : Fin 3 → ℝ) i →
        T r i = T (fun _ => r i) i ∧ T r i < (0 : Fin 3 → ℝ) i) ∧
      ∀ (r : Fin 3 → ℝ) (i : Fin 3), ![3, 3, 1] i < r i →
        T r i = T (fun _ => r i) i ∧ ![3, 5, 1] i < T r i := by
  have hc := isLineCoord_cellCoord hη₀ hη
  have out : ∀ x : ℝ, x ≤ -1 / 2 ∨ 3 / 2 ≤ x → cellCoord η x = x := fun x hx =>
    cellCoord_of_outside hη₀.le (hx.imp (fun k => by linarith) fun k => by linarith)
  have hgm : ∀ i, StrictMono
      (![fun x => cellCoord η (x - 2) + 2, fun y => y + 2, cellCoord η] i) := fun i => by
    fin_cases i
    exacts [fun x y h => add_lt_add_left (hc.mono (sub_lt_sub_right h 2)) 2,
      fun x y h => add_lt_add_left h 2, hc.mono]
  obtain ⟨A, A₁, A₂, hA⟩ := exists_axisMap
    (g := ![fun x => cellCoord η (x - 2) + 2, fun y => y + 2, cellCoord η])
    (fun i => by
      fin_cases i
      exacts [(hc.pa.comp (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const 2))).add
        (IsPiecewiseAffine.const 2), IsPiecewiseAffine.id.add (IsPiecewiseAffine.const 2), hc.pa])
    hgm fun i => by
      fin_cases i
      exacts [fun y => ⟨(hc.surj (y - 2)).choose + 2, by
          show cellCoord η (_ + 2 - 2) + 2 = y
          rw [add_sub_cancel_right, (hc.surj (y - 2)).choose_spec, sub_add_cancel]⟩,
        fun y => ⟨y - 2, sub_add_cancel y 2⟩, hc.surj]
  have meet : ∀ r i, r i = 3 / 2 → F r i = A r i := fun r i hr => by
    fin_cases i
    · have hr : r 0 = 3 / 2 := hr
      show F r 0 = A r 0
      simp [hF, hA, gridPoint, hr, out _ (.inr le_rfl)]
      rw [out (3 / 2 - 2) (.inl (by norm_num))]
      norm_num
    · have hr : r 1 = 3 / 2 := hr
      show F r 1 = A r 1
      simp [hF, hA, gridPoint, hr, hτ.high (3 / 2) _ (by norm_num)]
    · show F r 2 = A r 2
      simp [hF, hA, gridPoint]
  obtain ⟨T, hT, Tlo, Thi⟩ :=
    hFt.exists_glueCoords (.of_axisBox ⟨A₁, A₂, _, hgm, hA⟩) (3 / 2) meet
  have T0 : ∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 0 → T r 0 = cellCoord η (r 0 - 2) + 2 := fun r hr => by
    rw [Thi r 0 hr, hA]; rfl
  have T1 : ∀ r, T r 1 = τ (r 1, r 2) := fun r => by
    rcases le_total (r 1) (3 / 2) with k | k
    · simp [Tlo r 1 k, hF, gridPoint]
    · rw [Thi r 1 k, hA, hτ.high _ _ (by linarith)]
      simp
  have T2 : ∀ r, T r 2 = cellCoord η (r 2) := fun r => by
    rcases le_total (r 2) (3 / 2) with k | k
    · simp [Tlo r 2 k, hF, gridPoint]
    · rw [Thi r 2 k, hA]; rfl
  have mid : cellCoord η (3 / 2 - 2) + 2 = 3 / 2 := by
    rw [out _ (.inl (by norm_num))]; norm_num
  refine ⟨T, hT, fun r => ?_, fun r hr => by rw [T0 r hr, add_sub_cancel_right],
    fun r => funext fun i => ?_, fun r hr => funext fun i => ?_,
    fun r i hr => ?_, fun r i hr => ?_⟩
  · have k := hT.le_iff 0 (update r 0 (3 / 2)) r fun j hj => by simp [hj.ne']
    rwa [T0 _ (update_self 0 (3 / 2 : ℝ) r).ge, update_self, mid] at k
  · fin_cases i
    · show max 0 (min 1 (T r 0)) = max 0 (min 1 (F r 0))
      rcases le_total (r 0) (3 / 2) with k | k
      · rw [Tlo r 0 k]
      · have := hc.mono.monotone (show (-1 / 2 : ℝ) ≤ r 0 - 2 by linarith)
        rw [out _ (.inl le_rfl)] at this
        rw [T0 r k, show F r 0 = cellCoord η (r 0) by simp [hF, gridPoint], out _ (.inr k)]
        grind
    · simp [boxClamp, T1, hF, gridPoint]
    · simp [boxClamp, T2, hF, gridPoint]
  · fin_cases i
    · exact Tlo r 0 (by linarith [hr 0])
    · exact Tlo r 1 (by linarith [hr 1])
    · exact Tlo r 2 (by linarith [hr 2])
  · fin_cases i
    · have hr : r 0 < 0 := hr
      show T r 0 = T (fun _ => r 0) 0 ∧ T r 0 < 0
      rw [Tlo r 0 (by linarith), Tlo (fun _ => r 0) 0 (by show r 0 ≤ 3 / 2; linarith)]
      simp only [hF, gridPoint, Matrix.cons_val_zero, true_and]
      exact (hc.mono hr).trans hc.zero_lt
    · have hr : r 1 < 0 := hr
      have key : ∀ r' : Fin 3 → ℝ, r' 1 = r 1 → T r' 1 = τ (r 1, 0) := fun r' e' => by
        rw [T1, e', hτ.ends _ _ 0 (.inl hr.le)]
      refine ⟨(key r rfl).trans (key (fun _ => r 1) rfl).symm, ?_⟩
      show T r 1 < 0
      rw [key r rfl]
      exact (hτ.mono 0 hr).trans (hτ.zero_lt 0)
    · have hr : r 2 < 0 := hr
      show T r 2 = T (fun _ => r 2) 2 ∧ T r 2 < 0
      rw [T2, T2]
      exact ⟨rfl, (hc.mono hr).trans hc.zero_lt⟩
  · fin_cases i
    · have hr : 3 < r 0 := hr
      show T r 0 = T (fun _ => r 0) 0 ∧ 3 < T r 0
      rw [T0 r (by linarith), T0 (fun _ => r 0) (by show 3 / 2 ≤ r 0; linarith)]
      exact ⟨rfl, by linarith [hc.lt_one.trans (hc.mono (by linarith : (1 : ℝ) < r 0 - 2))]⟩
    · have hr : 3 < r 1 := hr
      show T r 1 = T (fun _ => r 1) 1 ∧ 5 < T r 1
      rw [T1, T1, hτ.high _ _ (by linarith), hτ.high _ _ (by linarith)]
      exact ⟨rfl, by norm_num; linarith⟩
    · have hr : 1 < r 2 := hr
      show T r 2 = T (fun _ => r 2) 2 ∧ 1 < T r 2
      rw [T2, T2]
      exact ⟨rfl, hc.lt_one.trans (hc.mono hr)⟩

section Sphere

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g h : SurfaceWord A.data a b}

/-- Along a frame of a grid two cells side by side show outside the open cube the cell of the
sphere that they show on its boundary. -/
theorem hcompCells_eq_off (X X' : StepSequence G f g) (Y Y' : StepSequence G g h) (hη₀ : 0 < η)
    (hη : η ≤ 1 / 4) (hτ : IsColumnTime 1 τ)
    (hF : ∀ q, F q = gridPoint (cellCoord η) τ (cellCoord η) q)
    (hbd : EqOn (fun q => besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X') (F q))
      (sphereMark glyph (X.comp Y) (X'.comp Y')) cubeBoundary) {r : Fin 3 → ℝ} (hr : r ∈ offCube) :
    besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X') (F r) =
      sphereCell glyph (X.comp Y) (X'.comp Y') r := by
  obtain ⟨i, hi⟩ := hr
  have hb : cubeClamp r ∈ cubeBoundary :=
    ⟨fun j => ⟨cubeClamp_nonneg r j, cubeClamp_le_one r j⟩, i,
      hi.imp (fun k => by simp [cubeClamp, k]) fun k => by simp [cubeClamp, k]⟩
  refine Eq.trans ?_ (hbd hb)
  show _ = besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X') (F (cubeClamp r))
  have e1 : (![1, 3, 1] : Fin 3 → ℝ) = ![1, 2 * ((1 : ℕ) : ℝ) + 1, 1] := by norm_num
  rw [← besideMark_hcomp_boxClamp glyph X X' Y Y' (F r),
    ← besideMark_hcomp_boxClamp glyph X X' Y Y' (F (cubeClamp r)), hF, hF, e1]
  refine congrArg _ (boxClamp_gridPoint_congr (isLineCoord_cellCoord hη₀ hη) hτ
    (isLineCoord_cellCoord hη₀ hη) fun j => ?_)
  simp only [cubeClamp]
  grind

end Sphere

end DefectTQFT

end
