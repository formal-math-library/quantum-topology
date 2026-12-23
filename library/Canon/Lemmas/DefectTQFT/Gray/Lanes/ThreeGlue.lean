/-
Maps to three lanes.
-/
import Canon.Lemmas.DefectTQFT.Gray.Lanes.LaneStretch
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Split
import Canon.Lemmas.DefectTQFT.Gray.Frame.GlueCoords

/-!
# Maps to three lanes

Two lanes nested in one lane of two, on either side, are carried to three lanes: a map follows the
frame of the nested lanes on its side and the stretch of a cell on the other.

## Main results

* `DefectTQFT.exists_lineSqueeze`.
* `DefectTQFT.IsBoxChart.exists_threeLeft`, `DefectTQFT.IsBoxChart.exists_threeRight`.
-/

noncomputable section

open Function Set

namespace DefectTQFT

universe u

/-- An increasing map of the line that keeps all from `2` on and carries a given value up to
`3/2`. -/
theorem exists_lineSqueeze {m : ℝ} (hm : m ≤ 3 / 2) :
    ∃ e : ℝ → ℝ, IsPiecewiseAffine e ∧ StrictMono e ∧ Surjective e ∧ (∀ v, 2 ≤ v → e v = v) ∧
      e m = 3 / 2 := by
  set k := 1 / 2 / (2 - m) with hk
  have k0 : 0 < k := div_pos (by norm_num) (by linarith)
  have k1 : k ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have key : k * (2 - m) = 1 / 2 := div_mul_cancel₀ _ (by linarith)
  have pa : IsPiecewiseAffine fun v : ℝ => max v (2 + k * (v - 2)) :=
    IsPiecewiseAffine.id.max ((IsPiecewiseAffine.const 2).add
      ((IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const 2)).const_mul k))
  refine ⟨_, pa, fun v w h => max_lt_max h (by nlinarith), fun y =>
    mem_range_of_exists_le_of_exists_ge pa.continuous ⟨min 1 (min y (2 + (y - 2) / k)), ?_⟩
      ⟨max 2 y, (le_max_right _ _).trans (le_max_left _ _)⟩,
    fun v h => max_eq_left (by nlinarith), (max_eq_right (by nlinarith)).trans (by nlinarith)⟩
  refine max_le ((min_le_right _ _).trans (min_le_left _ _)) ?_
  have h : min 1 (min y (2 + (y - 2) / k)) - 2 ≤ (y - 2) / k := by
    linarith [(min_le_right 1 (min y (2 + (y - 2) / k))).trans (min_le_right _ _)]
  rw [le_div_iff₀ k0] at h
  linarith

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {B : Bands} {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'} {V V' : ℝ → ℝ}
  {S S' : ℝ × ℝ → ℝ} {σ F L : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {t : ℝ}

/-- Two lanes nested in the first of two are carried to the last two of three. -/
theorem IsBoxChart.exists_threeLeft (h : IsBoxChart glyph B X Y V S)
    (h' : IsBoxChart glyph B X' Y' V' S') (ht0 : 0 < t) (ht8 : t ≤ 1 / 8)
    (hσ : ∀ q i, σ q i = stretchCoord t (q i)) (hLA : IsAxisBox L)
    (hL : ∀ r, L r = ![laneStretch t (r 0), laneStretch t (r 1), stretchCoord t (r 2)])
    (hF : IsTriangular F) (f2 : ∀ r, F r 2 = σ r 2)
    (f1 : ∀ r, F r 1 = innerCoord (blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1))))
    (f0 : ∀ r, F r 0 = blend 4 (σ r 2)
      (S (σ r 0, blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1))))
      (S' (σ r 0, blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1))))) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular T ∧
      (∀ r, 3 / 2 ≤ T r 0 ↔ 3 / 2 ≤ r 0) ∧ (∀ r, cubeClamp (T r) = cubeClamp (σ r)) ∧
      (∀ r, boxClamp 0 ![3, 3, 1] (T r - laneCorner) =
        boxClamp 0 ![3, 3, 1] (F (r - laneCorner))) ∧
      (∀ r : Fin 3 → ℝ, (∀ i, r i ≤ 3 / 2 ∧ σ r i ∈ Icc (0 : ℝ) 1) → T r = σ r) ∧
      (∀ r : Fin 3 → ℝ, (∀ i, 0 ≤ r i ∧ 0 ≤ F r i) → T (r + laneCorner) = F r + laneCorner) ∧
      (∀ r i, r i < (0 : Fin 3 → ℝ) i →
        T r i = T (fun _ => r i) i ∧ T r i < (0 : Fin 3 → ℝ) i) ∧
      ∀ (r : Fin 3 → ℝ) (i : Fin 3), ![3, 3, 1] i < r i →
        T r i = T (fun _ => r i) i ∧ ![5, 5, 1] i < T r i := by
  set s₁ := stretchCoord t (-1 / 2) with hs₁
  have hs₁0 : s₁ ≤ 0 := stretchCoord_nonpos ht0.le (by norm_num)
  obtain ⟨e₀, pe₀, me₀, se₀, fix₀, top₀⟩ :=
    exists_lineSqueeze (m := s₁ - 1 / 2 + 2) (by linarith)
  obtain ⟨e₁, pe₁, me₁, se₁, fix₁, top₁⟩ :=
    exists_lineSqueeze (m := innerCoord s₁ + 2) (by simp only [innerCoord]; linarith)
  set g : Fin 3 → ℝ → ℝ := ![fun w => e₀ (w + 2), fun w => e₁ (w + 2), _root_.id] with hg
  have hgm : ∀ i, StrictMono (g i) := fun i => by
    fin_cases i
    exacts [fun x y hxy => me₀ (by linarith), fun x y hxy => me₁ (by linarith), strictMono_id]
  obtain ⟨E, E₁, E₂, hE⟩ := exists_axisMap (g := g)
    (fun i => by
      fin_cases i
      exacts [pe₀.comp (IsPiecewiseAffine.id.add (IsPiecewiseAffine.const 2)),
        pe₁.comp (IsPiecewiseAffine.id.add (IsPiecewiseAffine.const 2)), IsPiecewiseAffine.id])
    hgm fun i => by
      fin_cases i
      exacts [se₀.comp fun y => ⟨y - 2, sub_add_cancel y 2⟩,
        se₁.comp fun y => ⟨y - 2, sub_add_cancel y 2⟩, surjective_id]
  obtain ⟨τ₀, τ₁, τ₂, hτ₀⟩ := exists_axisMap (g := fun i x => x - laneCorner i)
    (fun i => IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const _))
    (fun i x y hxy => sub_lt_sub_right hxy _) fun i y =>
      ⟨y + laneCorner i, add_sub_cancel_right y _⟩
  have hτ : IsTriangular τ₀ := .of_axisBox
    ⟨τ₁, τ₂, fun i x => x - laneCorner i, fun i x y hxy => sub_lt_sub_right hxy _, hτ₀⟩
  have hτ' : ∀ r, τ₀ r = r - laneCorner := fun r => funext (hτ₀ r)
  set U := (τ₀.trans F).trans E with hU
  have U0 : ∀ r, U r 0 = e₀ (F (r - laneCorner) 0 + 2) := fun r => by simp [hU, hE, hg, hτ']
  have U1 : ∀ r, U r 1 = e₁ (F (r - laneCorner) 1 + 2) := fun r => by simp [hU, hE, hg, hτ']
  have U2 : ∀ r, U r 2 = σ r 2 := fun r => by
    simp [hU, hE, hg, hτ', f2, hσ, laneCorner, Matrix.vecHead, Matrix.vecTail]
  have L2 : ∀ r, L r 2 = σ r 2 := fun r => by simp [hL, hσ]
  have s0 : ∀ r : Fin 3 → ℝ, σ (r - laneCorner) 0 = stretchCoord t (r 0 - 2) := fun r => by
    simp [hσ, laneCorner, Matrix.vecHead, Matrix.vecTail]
  have s1 : ∀ r : Fin 3 → ℝ, σ (r - laneCorner) 1 = stretchCoord t (r 1 - 2) := fun r => by
    simp [hσ, laneCorner, Matrix.vecHead, Matrix.vecTail]
  have mid : laneStretch t (3 / 2) = 3 / 2 := by simp only [laneStretch, stretchCoord]; grind
  have low₀ : ∀ r, r 0 ≤ 3 / 2 → F (r - laneCorner) 0 = stretchCoord t (r 0 - 2) - 1 / 2 :=
    fun r hr => by
      have k : σ (r - laneCorner) 0 ≤ 0 := by
        rw [s0]; exact stretchCoord_nonpos ht0.le (by linarith)
      rw [f0, h.height_of_le _ _ k, h'.height_of_le _ _ k, blend_self, s0]
  have low₁ : ∀ r, r 1 ≤ 3 / 2 → F (r - laneCorner) 1 = innerCoord (stretchCoord t (r 1 - 2)) :=
    fun r hr => by
      have k : σ (r - laneCorner) 1 ≤ 0 := by
        rw [s1]; exact stretchCoord_nonpos ht0.le (by linarith)
      rw [f1, h.middle_of_le _ k, h'.middle_of_le _ k, blend_self, s1]
  have meet : ∀ r i, r i = 3 / 2 → L r i = U r i := fun r i hr => by
    fin_cases i
    · have hr : r 0 = 3 / 2 := hr
      show L r 0 = U r 0
      rw [U0, low₀ r hr.le, hr, show (3 / 2 : ℝ) - 2 = -1 / 2 by norm_num, ← hs₁, top₀]
      simp [hL, hr, mid]
    · have hr : r 1 = 3 / 2 := hr
      show L r 1 = U r 1
      rw [U1, low₁ r hr.le, hr, show (3 / 2 : ℝ) - 2 = -1 / 2 by norm_num, ← hs₁, top₁]
      simp [hL, hr, mid]
    · exact (L2 r).trans (U2 r).symm
  have hUt : IsTriangular U := (hτ.trans hF).trans (.of_axisBox ⟨E₁, E₂, g, hgm, hE⟩)
  obtain ⟨T, hT, Tlo, Thi⟩ := (IsTriangular.of_axisBox hLA).exists_glueCoords hUt (3 / 2) meet
  have T2 : ∀ r, T r 2 = σ r 2 := fun r => (le_total (r 2) (3 / 2)).elim
    (fun k => (Tlo r 2 k).trans (L2 r)) fun k => (Thi r 2 k).trans (U2 r)
  have Tl : ∀ (r : Fin 3 → ℝ) (i : Fin 3), i ≠ 2 → r i ≤ 3 / 2 → T r i = laneStretch t (r i) :=
    fun r i hi k => by
      rw [Tlo r i k, hL]
      fin_cases i <;> simp at hi ⊢
  have Tside : ∀ (r : Fin 3 → ℝ) (i : Fin 3), i ≠ 2 → (3 / 2 ≤ T r i ↔ 3 / 2 ≤ r i) :=
    fun r i hi => by
      have k := hT.le_iff i (update r i (3 / 2)) r fun j hj => by simp [hj.ne']
      rwa [Tl _ i hi (update_self i (3 / 2 : ℝ) r).le, update_self, mid] at k
  have out := fun x : ℝ => laneStretch_of_outside (x := x) ht0.le ht8
  refine ⟨T, hT, fun r => Tside r 0 (by decide), fun r => funext fun i => ?_,
    fun r => funext fun i => ?_, fun r hr => funext fun i => ?_, fun r hr => funext fun i => ?_,
    fun r i hr => ?_, fun r i hr => ?_⟩
  · show max 0 (min 1 (T r i)) = max 0 (min 1 (σ r i))
    by_cases hi : i = 2
    · rw [hi, T2]
    rcases le_total (r i) (3 / 2) with k | k
    · rw [Tl r i hi k, hσ]; exact (laneStretch_eq ht0.le ht8 _).2.2.1
    · have := (Tside r i hi).2 k
      have := le_stretchCoord (c := t) (y := r i) (by linarith) (by linarith)
      rw [hσ]; grind
  · fin_cases i
    · show max 0 (min 3 (T r 0 - 2)) = max 0 (min 3 (F (r - laneCorner) 0))
      rcases le_total (r 0) (3 / 2) with k | k
      · have := mt (Tside r 0 (by decide)).1
        have := strictMono_laneStretch t
        rw [Tl r 0 (by decide) k, low₀ r k]
        have := (laneStretch_of_outside (x := r 0) ht0.le ht8).2.2
        have h₁ : laneStretch t (r 0) ≤ 3 / 2 := by
          rw [← mid]; exact (strictMono_laneStretch t).monotone k
        have := stretchCoord_nonpos (c := t) ht0.le (y := r 0 - 2) (by linarith)
        grind
      · rw [Thi r 0 k, U0]
        rcases le_total 2 (F (r - laneCorner) 0 + 2) with l | l
        · rw [fix₀ _ l, add_sub_cancel_right]
        · have := (me₀.monotone l).trans_eq (fix₀ 2 le_rfl)
          grind
    · show max 0 (min 3 (T r 1 - 2)) = max 0 (min 3 (F (r - laneCorner) 1))
      rcases le_total (r 1) (3 / 2) with k | k
      · rw [Tl r 1 (by decide) k, low₁ r k]
        have h₁ : laneStretch t (r 1) ≤ 3 / 2 := by
          rw [← mid]; exact (strictMono_laneStretch t).monotone k
        have := stretchCoord_nonpos (c := t) ht0.le (y := r 1 - 2) (by linarith)
        simp only [innerCoord]
        grind
      · rw [Thi r 1 k, U1]
        rcases le_total 2 (F (r - laneCorner) 1 + 2) with l | l
        · rw [fix₁ _ l, add_sub_cancel_right]
        · have := (me₁.monotone l).trans_eq (fix₁ 2 le_rfl)
          grind
    · simp [boxClamp, laneCorner, f2, T2, hσ, Matrix.vecHead, Matrix.vecTail]
  · by_cases hi : i = 2
    · rw [hi, T2]
    rw [Tl r i hi (hr i).1, hσ]
    exact (laneStretch_eq ht0.le ht8 _).1 (.inl (by rw [← hσ]; exact (hr i).2))
  · fin_cases i
    · show T (r + laneCorner) 0 = F r 0 + 2
      rw [Thi _ 0 (by simp [laneCorner]; linarith [(hr 0).1]), U0, add_sub_cancel_right,
        fix₀ _ (by linarith [(hr 0).2])]
    · show T (r + laneCorner) 1 = F r 1 + 2
      rw [Thi _ 1 (by simp [laneCorner]; linarith [(hr 1).1]), U1, add_sub_cancel_right,
        fix₁ _ (by linarith [(hr 1).2])]
    · show T (r + laneCorner) 2 = F r 2 + 0
      simp [T2, f2, hσ, laneCorner, Matrix.vecHead, Matrix.vecTail]
  · have hr : r i < 0 := hr
    show T r i = T (fun _ => r i) i ∧ T r i < 0
    by_cases hi : i = 2
    · subst hi
      rw [T2, T2, hσ, hσ]
      exact ⟨rfl, (stretchCoord_of_outside ht0.le ht8).1 hr⟩
    · rw [Tl r i hi (by linarith), Tl (fun _ => r i) i hi (by show r i ≤ 3 / 2; linarith)]
      exact ⟨rfl, ((out _).1 hr.le).trans_lt hr⟩
  · fin_cases i
    · have hr : 3 < r 0 := hr
      have hk := (stretchCoord_of_outside ht0.le ht8).2 (by linarith : 1 < r 0 - 2)
      have key : ∀ r' : Fin 3 → ℝ, r' 0 = r 0 →
          T r' 0 = stretchCoord t (r 0 - 2) + 5 / 2 + 2 := fun r' e' => by
        have k : 1 ≤ σ (r' - laneCorner) 0 := by rw [s0, e']; exact hk.le
        rw [Thi _ 0 (by linarith), U0, f0, h.height_of_ge _ _ k, h'.height_of_ge _ _ k, blend_self,
          s0, e', fix₀ _ (by linarith)]
      refine ⟨(key r rfl).trans (key (fun _ => r 0) rfl).symm, ?_⟩
      show 5 < T r 0
      rw [key r rfl]; linarith
    · have hr : 3 < r 1 := hr
      have hk := (stretchCoord_of_outside ht0.le ht8).2 (by linarith : 1 < r 1 - 2)
      have key : ∀ r' : Fin 3 → ℝ, r' 1 = r 1 →
          T r' 1 = innerCoord (stretchCoord t (r 1 - 2) + 1) + 2 := fun r' e' => by
        have k : 1 ≤ σ (r' - laneCorner) 1 := by rw [s1, e']; exact hk.le
        rw [Thi _ 1 (by linarith), U1, f1, h.middle_of_ge _ k, h'.middle_of_ge _ k, blend_self,
          s1, e', fix₁ _ (by simp only [innerCoord]; linarith)]
      refine ⟨(key r rfl).trans (key (fun _ => r 1) rfl).symm, ?_⟩
      show 5 < T r 1
      rw [key r rfl, innerCoord]; linarith
    · have hr : 1 < r 2 := hr
      show T r 2 = T (fun _ => r 2) 2 ∧ 1 < T r 2
      rw [T2, T2, hσ, hσ]
      exact ⟨rfl, (stretchCoord_of_outside ht0.le ht8).2 hr⟩

/-- Two lanes nested in the second of two are carried to the first two of three. -/
theorem IsBoxChart.exists_threeRight (h : IsBoxChart glyph B X Y V S)
    (h' : IsBoxChart glyph B X' Y' V' S') (ht0 : 0 < t) (ht8 : t ≤ 1 / 8)
    (hσ : ∀ q i, σ q i = stretchCoord t (q i)) (hLA : IsAxisBox L)
    (hL : ∀ r, L r = ![laneStretch t (r 0), laneStretch t (r 1), stretchCoord t (r 2)])
    (hF : IsTriangular F) (f2 : ∀ r, F r 2 = σ r 2)
    (f1 : ∀ r, F r 1 = innerCoord (blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1))))
    (f0 : ∀ r, F r 0 = blend 4 (σ r 2)
      (S (σ r 0, blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1))))
      (S' (σ r 0, blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1))))) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular T ∧
      (∀ r, 7 / 2 ≤ T r 0 ↔ 3 / 2 ≤ r 0) ∧
      (∀ r, cubeClamp (T r - laneCorner - laneCorner) = cubeClamp (σ (r - laneCorner))) ∧
      (∀ r, boxClamp 0 ![3, 3, 1] (T r) = boxClamp 0 ![3, 3, 1] (F r)) ∧
      (∀ r : Fin 3 → ℝ, (∀ i, r i ≤ 1 ∧ F r i ≤ 3) → T r = F r) ∧
      (∀ r : Fin 3 → ℝ, (∀ i, 0 ≤ r i ∧ σ r i ∈ Icc (0 : ℝ) 1) →
        T (r + laneCorner) = σ r + laneCorner + laneCorner) ∧
      (∀ r i, r i < (0 : Fin 3 → ℝ) i →
        T r i = T (fun _ => r i) i ∧ T r i < (0 : Fin 3 → ℝ) i) ∧
      ∀ (r : Fin 3 → ℝ) (i : Fin 3), ![3, 3, 1] i < r i →
        T r i = T (fun _ => r i) i ∧ ![5, 5, 1] i < T r i := by
  set s₂ := stretchCoord t (3 / 2) with hs₂
  have hs₂1 : 1 ≤ s₂ := le_stretchCoord (by linarith) (by linarith)
  obtain ⟨e₀, pe₀, me₀, se₀, fix₀, top₀⟩ :=
    exists_lineSqueeze (m := 5 - (s₂ + 5 / 2)) (by linarith)
  obtain ⟨e₁, pe₁, me₁, se₁, fix₁, top₁⟩ :=
    exists_lineSqueeze (m := 5 - innerCoord (s₂ + 1)) (by simp only [innerCoord]; linarith)
  set g : Fin 3 → ℝ → ℝ := ![fun w => 5 - e₀ (5 - w), fun w => 5 - e₁ (5 - w), _root_.id] with hg
  have hgm : ∀ i, StrictMono (g i) := fun i => by
    fin_cases i
    exacts [fun x y hxy => by simp [hg]; linarith [me₀ (by linarith : 5 - y < 5 - x)],
      fun x y hxy => by simp [hg]; linarith [me₁ (by linarith : 5 - y < 5 - x)], strictMono_id]
  have sub5 : IsPiecewiseAffine fun w : ℝ => 5 - w :=
    (IsPiecewiseAffine.const 5).sub IsPiecewiseAffine.id
  have surj5 : Surjective fun w : ℝ => 5 - w := fun y => ⟨5 - y, sub_sub_cancel 5 y⟩
  obtain ⟨E, E₁, E₂, hE⟩ := exists_axisMap (g := g)
    (fun i => by
      fin_cases i
      exacts [(IsPiecewiseAffine.const 5).sub (pe₀.comp sub5),
        (IsPiecewiseAffine.const 5).sub (pe₁.comp sub5), IsPiecewiseAffine.id])
    hgm fun i => by
      fin_cases i
      exacts [surj5.comp (se₀.comp surj5), surj5.comp (se₁.comp surj5), surjective_id]
  obtain ⟨ι₀, ι₁, ι₂, hι₀⟩ := exists_axisMap (g := fun i x => x + laneCorner i)
    (fun i => IsPiecewiseAffine.id.add (IsPiecewiseAffine.const _))
    (fun i x y hxy => add_lt_add_left hxy _) fun i y => ⟨y - laneCorner i, sub_add_cancel y _⟩
  have hι : IsTriangular ι₀ := .of_axisBox
    ⟨ι₁, ι₂, fun i x => x + laneCorner i, fun i x y hxy => add_lt_add_left hxy _, hι₀⟩
  set U := F.trans E with hU
  set W := L.trans ι₀ with hW
  have U0 : ∀ r, U r 0 = 5 - e₀ (5 - F r 0) := fun r => by simp [hU, hE, hg]
  have U1 : ∀ r, U r 1 = 5 - e₁ (5 - F r 1) := fun r => by simp [hU, hE, hg]
  have U2 : ∀ r, U r 2 = σ r 2 := fun r => by simp [hU, hE, hg, f2]
  have W2 : ∀ r, W r 2 = σ r 2 := fun r => by simp [hW, hι₀, hL, hσ, laneCorner]
  have mid : laneStretch t (3 / 2) = 3 / 2 := by simp only [laneStretch, stretchCoord]; grind
  have Wl : ∀ (r : Fin 3 → ℝ) (i : Fin 3), i ≠ 2 → W r i = laneStretch t (r i) + 2 :=
    fun r i hi => by
      fin_cases i <;> simp [hW, hι₀, hL, laneCorner] at hi ⊢
  have high₀ : ∀ r, 3 / 2 ≤ r 0 → F r 0 = stretchCoord t (r 0) + 5 / 2 := fun r hr => by
    have k : 1 ≤ σ r 0 := by rw [hσ]; exact le_stretchCoord (by linarith) (by linarith)
    rw [f0, h.height_of_ge _ _ k, h'.height_of_ge _ _ k, blend_self, hσ]
  have high₁ : ∀ r, 3 / 2 ≤ r 1 → F r 1 = innerCoord (stretchCoord t (r 1) + 1) := fun r hr => by
    have k : 1 ≤ σ r 1 := by rw [hσ]; exact le_stretchCoord (by linarith) (by linarith)
    rw [f1, h.middle_of_ge _ k, h'.middle_of_ge _ k, blend_self, hσ]
  have meet : ∀ r i, r i = 3 / 2 → U r i = W r i := fun r i hr => by
    fin_cases i
    · have hr : r 0 = 3 / 2 := hr
      show U r 0 = W r 0
      rw [U0, high₀ r hr.ge, hr, ← hs₂, top₀, Wl r 0 (by decide), hr, mid]
      norm_num
    · have hr : r 1 = 3 / 2 := hr
      show U r 1 = W r 1
      rw [U1, high₁ r hr.ge, hr, ← hs₂, top₁, Wl r 1 (by decide), hr, mid]
      norm_num
    · exact (U2 r).trans (W2 r).symm
  have hUt : IsTriangular U := hF.trans (.of_axisBox ⟨E₁, E₂, g, hgm, hE⟩)
  obtain ⟨T, hT, Tlo, Thi⟩ :=
    hUt.exists_glueCoords ((IsTriangular.of_axisBox hLA).trans hι) (3 / 2) meet
  have T2 : ∀ r, T r 2 = σ r 2 := fun r => (le_total (r 2) (3 / 2)).elim
    (fun k => (Tlo r 2 k).trans (U2 r)) fun k => (Thi r 2 k).trans (W2 r)
  have Th : ∀ (r : Fin 3 → ℝ) (i : Fin 3), i ≠ 2 → 3 / 2 ≤ r i →
      T r i = laneStretch t (r i) + 2 := fun r i hi k => (Thi r i k).trans (Wl r i hi)
  have Tside : ∀ (r : Fin 3 → ℝ) (i : Fin 3), i ≠ 2 → (7 / 2 ≤ T r i ↔ 3 / 2 ≤ r i) :=
    fun r i hi => by
      have k := hT.le_iff i (update r i (3 / 2)) r fun j hj => by simp [hj.ne']
      rw [Th _ i hi (update_self i (3 / 2 : ℝ) r).ge, update_self, mid] at k
      norm_num at k
      exact k
  have out := fun x : ℝ => laneStretch_of_outside (x := x) ht0.le ht8
  refine ⟨T, hT, fun r => Tside r 0 (by decide), fun r => funext fun i => ?_,
    fun r => funext fun i => ?_, fun r hr => funext fun i => ?_, fun r hr => funext fun i => ?_,
    fun r i hr => ?_, fun r i hr => ?_⟩
  · show max 0 (min 1 (T r i - laneCorner i - laneCorner i)) =
      max 0 (min 1 (σ (r - laneCorner) i))
    rw [hσ, Pi.sub_apply]
    by_cases hi : i = 2
    · subst hi; simp [laneCorner, T2, hσ]
    have ho : laneCorner i = 2 := by fin_cases i <;> simp [laneCorner] at hi ⊢
    rw [ho]
    rcases le_total (r i) (3 / 2) with k | k
    · have := (hT.le_iff i r (update r i (3 / 2)) fun j hj => by simp [hj.ne']).2 (by simpa using k)
      rw [Th _ i hi (update_self i (3 / 2 : ℝ) r).ge, update_self, mid] at this
      have := stretchCoord_nonpos (c := t) ht0.le (y := r i - 2) (by linarith)
      grind
    · rw [Th r i hi k, show laneStretch t (r i) + 2 - 2 - 2 = laneStretch t (r i) - 2 by ring]
      exact (laneStretch_eq ht0.le ht8 _).2.2.2
  · fin_cases i
    · show max 0 (min 3 (T r 0)) = max 0 (min 3 (F r 0))
      rcases le_total (r 0) (3 / 2) with k | k
      · rw [Tlo r 0 k, U0]
        rcases le_total 2 (5 - F r 0) with l | l
        · rw [fix₀ _ l, sub_sub_cancel]
        · have := (me₀.monotone l).trans_eq (fix₀ 2 le_rfl)
          grind
      · rw [Th r 0 (by decide) k, high₀ r k]
        have := le_stretchCoord (c := t) (y := r 0) (by linarith) (by linarith)
        have := (out (r 0)).2.2.2 k
        grind
    · show max 0 (min 3 (T r 1)) = max 0 (min 3 (F r 1))
      rcases le_total (r 1) (3 / 2) with k | k
      · rw [Tlo r 1 k, U1]
        rcases le_total 2 (5 - F r 1) with l | l
        · rw [fix₁ _ l, sub_sub_cancel]
        · have := (me₁.monotone l).trans_eq (fix₁ 2 le_rfl)
          grind
      · rw [Th r 1 (by decide) k, high₁ r k]
        have := le_stretchCoord (c := t) (y := r 1) (by linarith) (by linarith)
        have := (out (r 1)).2.2.2 k
        simp only [innerCoord]
        grind
    · simp [boxClamp, T2, f2]
  · fin_cases i
    · show T r 0 = F r 0
      rw [Tlo r 0 (by linarith [(hr 0).1]), U0, fix₀ _ (by linarith [(hr 0).2]), sub_sub_cancel]
    · show T r 1 = F r 1
      rw [Tlo r 1 (by linarith [(hr 1).1]), U1, fix₁ _ (by linarith [(hr 1).2]), sub_sub_cancel]
    · show T r 2 = F r 2
      rw [T2, f2]
  · obtain ⟨hr0, hrσ⟩ := hr i
    by_cases hi : i = 2
    · subst hi; simp [T2, hσ, laneCorner, Matrix.vecHead, Matrix.vecTail]
    have ho : laneCorner i = 2 := by fin_cases i <;> simp [laneCorner] at hi ⊢
    rw [Th _ i hi (by simp [ho]; linarith)]
    simp only [Pi.add_apply, ho, hσ]
    rw [hσ] at hrσ
    have k : stretchCoord t (r i + 2 - 2) ∈ Icc (0 : ℝ) 1 := by rwa [add_sub_cancel_right]
    have := (laneStretch_eq ht0.le ht8 _).2.1 (.inl k)
    rw [add_sub_cancel_right] at this
    linarith
  · fin_cases i
    · have hr : r 0 < 0 := hr
      have hk := (stretchCoord_of_outside ht0.le ht8).1 hr
      have key : ∀ r' : Fin 3 → ℝ, r' 0 = r 0 → T r' 0 = stretchCoord t (r 0) - 1 / 2 :=
        fun r' e' => by
          have k : σ r' 0 ≤ 0 := by rw [hσ, e']; exact hk.le
          rw [Tlo _ 0 (by linarith), U0, f0, h.height_of_le _ _ k, h'.height_of_le _ _ k,
            blend_self, hσ, e', fix₀ _ (by linarith), sub_sub_cancel]
      refine ⟨(key r rfl).trans (key (fun _ => r 0) rfl).symm, ?_⟩
      show T r 0 < 0
      rw [key r rfl]; linarith
    · have hr : r 1 < 0 := hr
      have hk := (stretchCoord_of_outside ht0.le ht8).1 hr
      have key : ∀ r' : Fin 3 → ℝ, r' 1 = r 1 → T r' 1 = innerCoord (stretchCoord t (r 1)) :=
        fun r' e' => by
          have k : σ r' 1 ≤ 0 := by rw [hσ, e']; exact hk.le
          rw [Tlo _ 1 (by linarith), U1, f1, h.middle_of_le _ k, h'.middle_of_le _ k, blend_self,
            hσ, e', fix₁ _ (by simp only [innerCoord]; linarith), sub_sub_cancel]
      refine ⟨(key r rfl).trans (key (fun _ => r 1) rfl).symm, ?_⟩
      show T r 1 < 0
      rw [key r rfl, innerCoord]; linarith
    · have hr : r 2 < 0 := hr
      show T r 2 = T (fun _ => r 2) 2 ∧ T r 2 < 0
      rw [T2, T2, hσ, hσ]
      exact ⟨rfl, (stretchCoord_of_outside ht0.le ht8).1 hr⟩
  · by_cases hi : i = 2
    · subst hi
      have hr : 1 < r 2 := hr
      show T r 2 = T (fun _ => r 2) 2 ∧ 1 < T r 2
      rw [T2, T2, hσ, hσ]
      exact ⟨rfl, (stretchCoord_of_outside ht0.le ht8).2 hr⟩
    obtain ⟨h3, h5⟩ : (![3, 3, 1] : Fin 3 → ℝ) i = 3 ∧ (![5, 5, 1] : Fin 3 → ℝ) i = 5 := by
      fin_cases i <;> simp at hi ⊢
    rw [h3] at hr
    rw [h5, Th r i hi (by linarith), Th (fun _ => r i) i hi (by show 3 / 2 ≤ r i; linarith)]
    exact ⟨rfl, by linarith [(out (r i)).2.1 hr.le]⟩

end DefectTQFT

end
