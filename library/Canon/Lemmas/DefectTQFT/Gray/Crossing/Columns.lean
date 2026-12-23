import Canon.Lemmas.DefectTQFT.Gray.Crossing.LaneBall
import Canon.Lemmas.DefectTQFT.Gray.Engine.Structure
import Canon.Lemmas.DefectTQFT.Gray.Frame.HCompForm
import Canon.Lemmas.DefectTQFT.Gray.Vertical.Laws

/-!
# Lane balls side by side

The horizontal composite of two lane balls is a lane ball of the composed lanes: it shows the two
movies in two columns, and in the composed sequences the shares of the two columns add up.

## Main definitions and results

* `DefectTQFT.glueTime`, `DefectTQFT.IsLaneFrame.exists_columns`.
* `DefectTQFT.Presentation.IsLaneBall.hcomp`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

/-- A time of `m` steps followed by further ones, from the time `a` of the first in the column
`[2, 3]` and the time `b` of the others in the column `[0, 1]` at the column coordinate `v`. -/
def glueTime (m : ℕ) (a b v : ℝ) : ℝ :=
  min a (m + (3 / 2 - v) / 16) + max 0 (b - (3 / 2 - v) / 16)

/-- Glued times of softened times decrease, and their share is the sum of the two. -/
theorem glueTime_spec {m n : ℕ} {P Q : ℝ → ℝ} (hP : StrictAnti P) (hQ : StrictAnti Q)
    (P₀ : ∀ y ≤ 0, P y = m + 1 / 8 - y) (P₁ : ∀ y, 1 ≤ y → P y = 7 / 8 - y)
    (Q₀ : ∀ y ≤ 0, Q y = n + 1 / 8 - y) (Q₁ : ∀ y, 1 ≤ y → Q y = 7 / 8 - y) :
    StrictAnti (fun v => glueTime m (P (v - 2)) (Q v) v) ∧
      (∀ v ≤ 0, (m : ℝ) + n + 1 / 8 ≤ glueTime m (P (v - 2)) (Q v) v) ∧
      (∀ v, 3 ≤ v → glueTime m (P (v - 2)) (Q v) v ≤ -(1 / 8)) ∧
      ∀ v, stepShare (m + n) (glueTime m (P (v - 2)) (Q v) v) =
        stepShare m (P (v - 2)) + stepShare n (Q v) := by
  have up : ∀ v, 1 ≤ v →
      glueTime m (P (v - 2)) (Q v) v = min (P (v - 2)) (m + (3 / 2 - v) / 16) := fun v hv => by
    rw [glueTime, max_eq_left (by rw [Q₁ v hv]; linarith), add_zero]
  have down : ∀ v, v ≤ 2 →
      glueTime m (P (v - 2)) (Q v) v = max (m + (3 / 2 - v) / 16) (Q v + m) := fun v hv => by
    rw [glueTime]
    have h : (m : ℝ) + (3 / 2 - v) / 16 ≤ P (v - 2) := by rw [P₀ _ (by linarith)]; linarith
    rw [min_eq_right h, ← max_add_add_left]
    congr 1 <;> ring
  refine ⟨?_, fun v hv => ?_, fun v hv => ?_, fun v => ?_⟩
  · have au : ∀ {x y}, x < y → 1 ≤ x →
        glueTime m (P (y - 2)) (Q y) y < glueTime m (P (x - 2)) (Q x) x := fun {x y} h hx => by
      rw [up x hx, up y (hx.trans h.le)]
      exact min_lt_min (hP (by linarith)) (by linarith)
    have ad : ∀ {x y}, x < y → y ≤ 2 →
        glueTime m (P (y - 2)) (Q y) y < glueTime m (P (x - 2)) (Q x) x := fun {x y} h hy => by
      rw [down x (h.le.trans hy), down y hy]
      exact max_lt_max (by linarith) (by linarith [hQ h])
    intro x y h
    rcases le_or_gt y 2 with hy | hy
    · exact ad h hy
    rcases le_or_gt 1 x with hx | hx
    · exact au h hx
    · exact (au hy (by norm_num)).trans (ad (y := 2) (by linarith) le_rfl)
  · rw [down v (by linarith)]
    exact le_max_of_le_right (by rw [Q₀ v hv]; linarith)
  · rw [up v (by linarith)]
    exact (min_le_left _ _).trans (by rw [P₁ (v - 2) (by linarith)]; linarith)
  rw [stepShare_add]
  rcases le_or_gt v 2 with hv | hv
  · rw [down v hv, stepShare_of_ge (s := P (v - 2)) (by rw [P₀ _ (by linarith)]; linarith)]
    rcases le_or_gt v 0 with hv0 | hv0
    · rw [max_eq_right (by rw [Q₀ v hv0]; linarith), stepShare_of_ge (by rw [Q₀ v hv0]; linarith),
        add_sub_cancel_right]
    · have hH : |(3 / 2 - v) / 16| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
      obtain ⟨h₁, h₂⟩ := abs_le.1 hH
      rw [stepShare_of_ge (le_max_of_le_left (by linarith))]
      congr 1
      rw [← max_sub_sub_right, (monotone_stepShare n).map_max, add_sub_cancel_left,
        add_sub_cancel_right, stepShare_of_le n h₂, max_eq_right (stepShare_nonneg n _)]
  · rw [up v (by linarith), stepShare_of_le n (s := Q v) (by rw [Q₁ v (by linarith)]; linarith),
      stepShare_of_le n ((sub_le_sub_right (min_le_right _ _) _).trans (by linarith))]
    rcases le_or_gt v 3 with hv3 | hv3
    · rw [(monotone_stepShare m).map_min,
        stepShare_of_ge (s := (m : ℝ) + (3 / 2 - v) / 16) (by linarith),
        min_eq_left (stepShare_le m _)]
    · rw [min_eq_left (by rw [P₁ (v - 2) (by linarith)]; linarith)]

/-- Cell coordinates are only seen in the margin. -/
theorem marginClamp_cellCoord_clamp {η δ : ℝ} (h : η ≤ 2 * δ) (h' : δ ≤ 1 / 4) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    marginClamp (2 * δ) (max 0 (min 1 (cellCoord η x))) = marginClamp (2 * δ) x := by
  simp only [cellCoord, marginClamp, mem_Icc] at hx ⊢
  grind

/-- A narrow clamp before a wider one does not show. -/
theorem clamp_narrow_clamp {ε ε' : ℝ} (h : ε ≤ ε') (h' : ε' ≤ 1 / 2) (z : ℝ) :
    max ε' (min (1 - ε') (max ε (min (1 - ε) z))) = max ε' (min (1 - ε') z) := by
  grind

/-- A time moving downwards does not see its coordinate beyond the unit interval. -/
theorem stepShare_clamp_time {m : ℕ} {τ : ℝ → ℝ} (hτ : Antitone τ) (h₀ : (m : ℝ) + 1 / 8 ≤ τ 0)
    (h₁ : τ 1 ≤ -(1 / 8)) (v : ℝ) :
    stepShare m (τ (max 0 (min 1 v))) = stepShare m (τ v) := by
  rcases clamp_cases v with e | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
  · rw [stepShare_of_le m (by linarith), stepShare_of_le m (by linarith [hτ h])]
  · rw [stepShare_of_ge (by linarith), stepShare_of_ge (by linarith [hτ h])]

variable {D : DefectData.{u} 3}

/-- A normal form only depends on the marks of its part. -/
theorem IsNormal.congr_picture {M N : DefectObj D} {f : M ⟶ N} {δ : ℝ}
    {ψ : N.complex.Space → Fin 3 → ℝ} {X : Set (Fin 3 → ℝ)} {μ μ' : (Fin 3 → ℝ) → Mark D.Label}
    {ρ : M.complex.Space → Fin 3 → ℝ} (h : IsNormal f δ ψ X μ ρ) (e : EqOn μ' μ X) :
    IsNormal f δ ψ X μ' ρ := by
  obtain ⟨W, hW, hp⟩ := h.pictured
  have hreg : IsBentPicture μ' X := h.isRegular.congr fun q hq => e hq
  exact ⟨h.margin_pos, h.margin_le, h.mem_cube, h.mem_of_depth, hreg,
    h.isDiagram.congr h.margin_pos.le h.margin_le fun q hq hd => e (h.mem_of_depth q hq hd),
    h.mem_frontier, h.depth_le, W, hW, hp.congr e.symm hreg.isTame.isVolume⟩

variable {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' f'' : SurfaceWord A.data a b} {g g' g'' : SurfaceWord A.data b c}

/-- A composite at the share of its first piece shows this piece. -/
theorem StepSequence.drawingAt_comp_of_share_left (X : StepSequence G f f')
    (X' : StepSequence G f' f'') {s t : ℝ}
    (h : stepShare (X.gens.length + X'.gens.length) s = stepShare X.gens.length t) (x : ℝ) :
    (X.comp X').drawingAt glyph s x = X.drawingAt glyph t x := by
  have hm : stepShare X.gens.length (min t X.gens.length) = stepShare X.gens.length t := by
    rw [(monotone_stepShare _).map_min, stepShare_of_ge (s := (X.gens.length : ℝ)) (by linarith),
      min_eq_left (stepShare_le _ _)]
  rw [(X.comp X').drawingAt_congr_share glyph (t := min t X.gens.length) ?_ x, drawingAt_comp,
    if_pos (min_le_right _ _), X.drawingAt_congr_share glyph hm]
  rw [length_gens_comp, h, stepShare_add, hm,
    stepShare_of_le X'.gens.length (s := min t X.gens.length - X.gens.length)
      (by linarith [min_le_right t (X.gens.length : ℝ)]), add_zero]

/-- A composite at the share of its second piece, the first being done, shows this piece. -/
theorem StepSequence.drawingAt_comp_of_share_right (X : StepSequence G f f')
    (X' : StepSequence G f' f'') {s t : ℝ}
    (h : stepShare (X.gens.length + X'.gens.length) s =
      X.gens.length + stepShare X'.gens.length t) (x : ℝ) :
    (X.comp X').drawingAt glyph s x = X'.drawingAt glyph t x := by
  rw [(X.comp X').drawingAt_congr_share glyph (t := (X.gens.length : ℝ) + max 0 t) ?_ x,
    drawingAt_comp]
  · split_ifs with ht
    · rw [X.drawingAt_of_quarter_le glyph (by linarith [le_max_left 0 t]),
        X'.drawingAt_of_le_quarter glyph (τ := t) (by linarith [le_max_right 0 t])]
    · rw [add_sub_cancel_left,
        max_eq_right ((le_total t 0).resolve_left fun h' => ht (by rw [max_eq_left h', add_zero])),]
  · rw [length_gens_comp, h, stepShare_add,
      stepShare_of_ge (s := (X.gens.length : ℝ) + max 0 t) (by linarith [le_max_left 0 t]),
      add_sub_cancel_left, (monotone_stepShare _).map_max,
      stepShare_of_le _ (show (0 : ℝ) ≤ 1 / 4 by norm_num), max_eq_right (stepShare_nonneg _ _)]

variable {X₁ : StepSequence G f f'} {X₂ : StepSequence G f' f''}
  {Y₁ : StepSequence G g g'} {Y₂ : StepSequence G g' g''}

/-- The lanes of composed pieces have the steps of both. -/
theorem laneLength_comp (l : ℕ) : laneLength (X₁.comp X₂) (Y₁.comp Y₂) l =
    laneLength X₁ Y₁ l + laneLength X₂ Y₂ l := by
  unfold laneLength
  split_ifs <;> exact StepSequence.length_gens_comp _ _

variable {h h' : ℝ × ℝ × ℝ → ℝ} {σ σ' : ℕ → ℝ × ℝ → ℝ} {r w : Fin 3 → ℝ}

/-- A movie of composed lanes at the shares of the first pieces shows the movie of these. -/
theorem laneMovie_comp_left (eh : h' (r 0, r 1, r 2) = h (w 0, w 1, w 2))
    (eσ : ∀ l ≤ 1, stepShare (laneLength X₁ Y₁ l + laneLength X₂ Y₂ l) (σ' l (r 1, r 2)) =
      stepShare (laneLength X₁ Y₁ l) (σ l (w 1, w 2))) :
    laneMovie glyph (X₁.comp X₂) (Y₁.comp Y₂) h' σ' r = laneMovie glyph X₁ Y₁ h σ w := by
  simp only [laneMovie_apply, eh]
  split_ifs
  exacts [X₁.drawingAt_comp_of_share_left X₂ (eσ 1 le_rfl) _,
    Y₁.drawingAt_comp_of_share_left Y₂ (eσ 0 zero_le_one) _]

/-- A movie of composed lanes at the shares of the second pieces shows the movie of these. -/
theorem laneMovie_comp_right (eh : h' (r 0, r 1, r 2) = h (w 0, w 1, w 2))
    (eσ : ∀ l ≤ 1, stepShare (laneLength X₁ Y₁ l + laneLength X₂ Y₂ l) (σ' l (r 1, r 2)) =
      laneLength X₁ Y₁ l + stepShare (laneLength X₂ Y₂ l) (σ l (w 1, w 2))) :
    laneMovie glyph (X₁.comp X₂) (Y₁.comp Y₂) h' σ' r = laneMovie glyph X₂ Y₂ h σ w := by
  simp only [laneMovie_apply, eh]
  split_ifs
  exacts [X₁.drawingAt_comp_of_share_right X₂ (eσ 1 le_rfl) _,
    Y₁.drawingAt_comp_of_share_right Y₂ (eσ 0 zero_le_one) _]

/-- Frames of movies that show the same along the walls between them are put side by side. -/
theorem IsLaneFrame.exists_columns (hglyph : glyph.IsLineOrTurn) {h₁ h₂ : ℝ × ℝ × ℝ → ℝ}
    {σ₁ σ₂ : ℕ → ℝ × ℝ → ℝ} (H₁ : IsLaneFrame X₁ Y₁ h₁ σ₁) (H₂ : IsLaneFrame X₂ Y₂ h₂ σ₂)
    {τ : ℝ × ℝ → ℝ} (hτ : IsColumnTime 1 τ)
    (hτz : ∀ y z z', (z ≤ 1 / 4 ∧ z' ≤ 1 / 4) ∨ (3 / 4 ≤ z ∧ 3 / 4 ≤ z') → τ (y, z) = τ (y, z'))
    (e : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x,
      laneMovie glyph X₁ Y₁ h₁ σ₁ ![x, 0, z] = laneMovie glyph X₂ Y₂ h₂ σ₂ ![x, 1, z]) :
    ∃ (h : ℝ × ℝ × ℝ → ℝ) (σ : ℕ → ℝ × ℝ → ℝ),
      IsLaneFrame (X₁.comp X₂) (Y₁.comp Y₂) h σ ∧
      (∀ q : Fin 3 → ℝ, q 2 ∈ Icc (0 : ℝ) 1 →
        laneMovie glyph (X₁.comp X₂) (Y₁.comp Y₂) h σ q = if 3 / 2 ≤ τ (q 1, q 2)
          then laneMovie glyph X₁ Y₁ h₁ σ₁ ![q 0, max 0 (min 1 (τ (q 1, q 2) - 2)), q 2]
          else laneMovie glyph X₂ Y₂ h₂ σ₂ ![q 0, max 0 (min 1 (τ (q 1, q 2))), q 2]) ∧
      ∀ l ≤ 1, ∀ y z, stepShare (laneLength (X₁.comp X₂) (Y₁.comp Y₂) l) (σ l (y, z)) =
        stepShare (laneLength X₁ Y₁ l) (σ₁ l (τ (y, z) - 2, z)) +
          stepShare (laneLength X₂ Y₂ l) (σ₂ l (τ (y, z), z)) := by
  obtain ⟨σ₁', S₁, soft₁, sh₁⟩ := H₁.exists_soft
  obtain ⟨σ₂', S₂, soft₂, sh₂⟩ := H₂.exists_soft
  set m : ℕ → ℕ := laneLength X₁ Y₁
  set n : ℕ → ℕ := laneLength X₂ Y₂
  set h : ℝ × ℝ × ℝ → ℝ := fun p => blend 4 (ramp (5 / 4) (7 / 4) (τ p.2))
    (h₂ (p.1, max 0 (min 1 (τ p.2)), p.2.2)) (h₁ (p.1, max 0 (min 1 (τ p.2 - 2)), p.2.2)) with hdef
  set σ : ℕ → ℝ × ℝ → ℝ := fun l w =>
    glueTime (m l) (σ₁' l (τ w - 2, w.2)) (σ₂' l (τ w, w.2)) (τ w) with σdef
  have spec := fun l (hl : l ≤ 1) z => glueTime_spec (m := m l) (n := n l)
    (S₁.time_anti l hl z) (S₂.time_anti l hl z) (soft₁ l hl z).1 (soft₁ l hl z).2
    (soft₂ l hl z).1 (soft₂ l hl z).2
  have hsum : ∀ l ≤ 1, ∀ y z, stepShare (m l + n l) (σ l (y, z)) =
      stepShare (m l) (σ₁ l (τ (y, z) - 2, z)) + stepShare (n l) (σ₂ l (τ (y, z), z)) :=
    fun l hl y z => by
      rw [show σ l (y, z) = glueTime (m l) (σ₁' l (τ (y, z) - 2, z)) (σ₂' l (τ (y, z), z))
        (τ (y, z)) from rfl, (spec l hl z).2.2.2, sh₁ l hl, sh₂ l hl]
  have hgap : ∀ x y w y' w', |h₂ (x, y, w) - h₁ (x, y', w')| ≤ 4 := fun x y w y' w' => by
    have := abs_sub_le_of_bounds (lo := -1 / 2) (hi := 7 / 2) (by norm_num)
      (H₂.height_mono y w).monotone (H₁.height_mono y' w').monotone
      (fun x hx => by rw [H₂.height_le y w x hx]; ring)
      (fun x hx => by rw [H₁.height_le y' w' x hx]; ring)
      (fun x hx => by rw [H₂.height_ge y w x hx]; norm_num; ring)
      (fun x hx => by rw [H₁.height_ge y' w' x hx]; norm_num; ring) x
    norm_num at this ⊢
    exact this
  refine ⟨h, σ,
    { height := ?_
      height_mono := fun y z => blend_strictMono 4 (ramp (5 / 4) (7 / 4) (τ (y, z)))
        (H₂.height_mono (max 0 (min 1 (τ (y, z)))) z)
        (H₁.height_mono (max 0 (min 1 (τ (y, z) - 2))) z)
      height_le := fun y z x hx => by
        simp only [hdef, H₁.height_le _ _ x hx, H₂.height_le _ _ x hx, blend_self]
      height_ge := fun y z x hx => by
        simp only [hdef, H₁.height_ge _ _ x hx, H₂.height_ge _ _ x hx, blend_self]
      time := fun l hl => ?_
      time_anti := fun l hl z y y' hy => (spec l hl z).1 (hτ.mono z hy)
      time_zero := fun l hl z => ?_
      time_one := fun l hl z => (spec l hl z).2.2.1 _
        (by have := hτ.lt_one z; norm_num at this; linarith)
      steady := ?_ },
    fun q hq => ?_, fun l hl y z => by rw [laneLength_comp]; exact hsum l hl y z⟩
  · have hy : IsPiecewiseAffine fun p : ℝ × ℝ × ℝ => τ p.2 := hτ.pa.comp IsPiecewiseAffine.snd
    have hc : ∀ {u : ℝ × ℝ × ℝ → ℝ}, IsPiecewiseAffine u →
        IsPiecewiseAffine fun p => max 0 (min 1 (u p)) := fun hu =>
      (IsPiecewiseAffine.const (0 : ℝ)).max ((IsPiecewiseAffine.const (1 : ℝ)).min hu)
    exact IsPiecewiseAffine.blend 4 ((isPiecewiseAffine_ramp _ _).comp hy)
      (H₂.height.comp (IsPiecewiseAffine.fst.prodMk ((hc hy).prodMk
        (IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd))))
      (H₁.height.comp
        (IsPiecewiseAffine.fst.prodMk ((hc (hy.sub (IsPiecewiseAffine.const _))).prodMk
        (IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd))))
  · have c : ∀ r : ℝ, IsPiecewiseAffine fun _ : ℝ × ℝ => r := fun r => IsPiecewiseAffine.const r
    have hK : IsPiecewiseAffine fun w => (3 / 2 - τ w) / 16 := by
      simpa only [div_eq_mul_inv] using ((c (3 / 2)).sub hτ.pa).mul_const (16 : ℝ)⁻¹
    exact (((S₁.time l hl).comp ((hτ.pa.sub (c 2)).prodMk IsPiecewiseAffine.snd)).min
      ((c _).add hK)).add ((c 0).max
      (((S₂.time l hl).comp (hτ.pa.prodMk IsPiecewiseAffine.snd)).sub hK))
  · rw [laneLength_comp]
    push_cast
    exact (spec l hl z).2.1 _ (hτ.zero_lt z).le
  · obtain ⟨ε₁, e₁, e₁', hs₁⟩ := S₁.steady
    obtain ⟨ε₂, e₂, e₂', hs₂⟩ := S₂.steady
    refine ⟨min (1 / 4) (min ε₁ ε₂), lt_min (by norm_num) (lt_min e₁ e₂),
      (min_le_left _ _).trans (by norm_num), fun y z => ?_⟩
    set ε := min (1 / 4) (min ε₁ ε₂) with hε
    set z' := max ε (min (1 - ε) z) with hz'
    have hεq : ε ≤ 1 / 4 := min_le_left _ _
    have et : τ (y, z') = τ (y, z) := by
      rcases le_total z ε with hz | hz
      · exact hτz _ _ _ (.inl ⟨by rw [hz', max_eq_left ((min_le_right _ _).trans hz)]; exact hεq,
          hz.trans hεq⟩)
      rcases le_total z (1 - ε) with hz₁ | hz₁
      · rw [hz', min_eq_right hz₁, max_eq_right hz]
      · exact hτz _ _ _ (.inr ⟨by rw [hz', min_eq_left hz₁, max_eq_right (by linarith)]; linarith,
          by linarith⟩)
    have k₁ : max ε₁ (min (1 - ε₁) z') = max ε₁ (min (1 - ε₁) z) :=
      clamp_narrow_clamp ((min_le_right _ _).trans (min_le_left _ _)) e₁' z
    have k₂ : max ε₂ (min (1 - ε₂) z') = max ε₂ (min (1 - ε₂) z) :=
      clamp_narrow_clamp ((min_le_right _ _).trans (min_le_right _ _)) e₂' z
    refine ⟨fun x => ?_, fun l hl => ?_⟩
    · simp only [hdef, et]
      rw [(hs₁ _ z').1 x, (hs₁ _ z).1 x, k₁, (hs₂ _ z').1 x, (hs₂ _ z).1 x, k₂]
    · simp only [σdef, et]
      rw [(hs₁ _ z').2 l hl, (hs₁ _ z).2 l hl, k₁, (hs₂ _ z').2 l hl, (hs₂ _ z).2 l hl, k₂]
  -- the marks
  set v := τ (q 1, q 2) with hv
  have cl₁ : ∀ l ≤ 1, stepShare (m l) (σ₁ l (max 0 (min 1 (v - 2)), q 2)) =
      stepShare (m l) (σ₁ l (v - 2, q 2)) := fun l hl =>
    stepShare_clamp_time (H₁.time_anti l hl _).antitone (H₁.time_zero l hl _) (H₁.time_one l hl _) _
  have cl₂ : ∀ l ≤ 1, stepShare (n l) (σ₂ l (max 0 (min 1 v), q 2)) =
      stepShare (n l) (σ₂ l (v, q 2)) := fun l hl =>
    stepShare_clamp_time (H₂.time_anti l hl _).antitone (H₂.time_zero l hl _) (H₂.time_one l hl _) _
  have full₁ : ∀ l ≤ 1, ∀ w ≤ (0 : ℝ), stepShare (m l) (σ₁ l (w, q 2)) = m l := fun l hl w hw =>
    stepShare_of_ge (by linarith [H₁.time_zero l hl (q 2), (H₁.time_anti l hl (q 2)).antitone hw])
  have none₂ : ∀ l ≤ 1, ∀ w, (1 : ℝ) ≤ w → stepShare (n l) (σ₂ l (w, q 2)) = 0 := fun l hl w hw =>
    stepShare_of_le _ (by linarith [H₂.time_one l hl (q 2), (H₂.time_anti l hl (q 2)).antitone hw])
  have first := fun (k : ℝ × ℝ × ℝ → ℝ) (κ : ℕ → ℝ × ℝ → ℝ) (r : Fin 3 → ℝ) (w : ℝ)
      (hk : k (r 0, r 1, r 2) = h₁ (r 0, w, q 2))
      (hs : ∀ l ≤ 1, stepShare (m l + n l) (κ l (r 1, r 2)) = stepShare (m l) (σ₁ l (w, q 2))) =>
    laneMovie_comp_left (glyph := glyph) (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂)
      (r := r) (w := ![r 0, w, q 2]) (by simpa using hk) (fun l hl => by simpa using hs l hl)
  have second := fun (k : ℝ × ℝ × ℝ → ℝ) (κ : ℕ → ℝ × ℝ → ℝ) (r : Fin 3 → ℝ) (w : ℝ)
      (hk : k (r 0, r 1, r 2) = h₂ (r 0, w, q 2))
      (hs : ∀ l ≤ 1, stepShare (m l + n l) (κ l (r 1, r 2)) =
        m l + stepShare (n l) (σ₂ l (w, q 2))) =>
    laneMovie_comp_right (glyph := glyph) (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂)
      (r := r) (w := ![r 0, w, q 2]) (by simpa using hk) (fun l hl => by simpa using hs l hl)
  by_cases hv₁ : 7 / 4 ≤ v
  · rw [if_pos (by linarith)]
    refine first h σ q _ ?_ fun l hl => ?_
    · simp [hdef, ← hv, ramp_of_ge (by norm_num : (5 : ℝ) / 4 < 7 / 4) hv₁, blend_one]
    · rw [hsum l hl, ← hv, none₂ l hl v (by linarith), cl₁ l hl, add_zero]
  by_cases hv₂ : v ≤ 5 / 4
  · rw [if_neg (by linarith)]
    refine second h σ q _ ?_ fun l hl => ?_
    · simp [hdef, ← hv, ramp_of_le (by norm_num : (5 : ℝ) / 4 < 7 / 4) hv₂,
        blend_zero (hgap _ _ _ _ _)]
    · rw [hsum l hl, ← hv, full₁ l hl (v - 2) (by linarith), cl₂ l hl]
  -- between the columns
  set μm := fun (k : ℝ × ℝ × ℝ → ℝ) => laneMovie glyph (X₁.comp X₂) (Y₁.comp Y₂) k
    fun l _ => (m l : ℝ)
  have hmid : ∀ l, stepShare (m l + n l) (m l : ℝ) = m l := fun l => by
    rw [stepShare_add, stepShare_of_ge (by linarith), sub_self,
      stepShare_of_le _ (by norm_num), add_zero]
  have c₁ : max 0 (min 1 (v - 2)) = 0 := by grind
  have c₂ : max 0 (min 1 v) = 1 := by grind
  have e₁ : ∀ x, μm h₁ ![x, 0, q 2] = laneMovie glyph X₁ Y₁ h₁ σ₁ ![x, 0, q 2] := fun x => by
    refine first h₁ _ ![x, 0, q 2] 0 (by simp) fun l hl => ?_
    rw [hmid, full₁ l hl 0 le_rfl]
  have e₂ : ∀ x, μm h₂ ![x, 1, q 2] = laneMovie glyph X₂ Y₂ h₂ σ₂ ![x, 1, q 2] := fun x => by
    refine second h₂ _ ![x, 1, q 2] 1 (by simp) fun l hl => ?_
    rw [hmid, none₂ l hl 1 le_rfl, add_zero]
  have hb := laneMovie_eq_of_between hglyph (X := X₁.comp X₂) (Y := Y₁.comp Y₂) (h := h₁) (h' := h₂)
    (σ := fun l _ => (m l : ℝ)) (σ' := fun l _ => (m l : ℝ)) (y := 0) (z := q 2) (y' := 1)
    (z' := q 2) (H₁.height_mono _ _) (H₁.height_surjective _ _) (H₂.height_mono _ _)
    (fun _ _ => rfl) (fun x => (e₁ x).trans ((e _ hq x).trans (e₂ x).symm)) (h'' := h) (σ'' := σ)
    (q := q) (by simp only [hdef, ← hv, c₁, c₂]; rw [uIcc_comm]; exact blend_mem_uIcc _ _ _ _)
    fun l hl => by
      rw [laneLength_comp, hsum l hl, ← hv, full₁ l hl (v - 2) (by linarith),
        none₂ l hl v (by linarith), add_zero]
      exact (hmid l).symm
  rw [hb, show laneMovie glyph _ _ h₁ _ ![q 0, 0, q 2] = _ from e₁ (q 0), c₁, c₂]
  split_ifs
  exacts [rfl, e _ hq _]

namespace Presentation

variable {P : Presentation glyph} {d e : D.Label 3} {F F' F'' : SurfaceWord A.data d e}
  {U₁ W₁ : StepSequence G F F'} {U₂ W₂ : StepSequence G F' F''} {p₁ q₁ p₂ q₂ : ℕ → ℝ → ℝ}

/-- The horizontal composite of lane balls is a lane ball of the composed lanes. -/
theorem IsLaneBall.hcomp (hglyph : glyph.IsLineOrTurn)
    {s₁ : 𝟙_ (DefectObj D) ⟶ P.sphere U₁ W₁} {s₂ : 𝟙_ (DefectObj D) ⟶ P.sphere U₂ W₂}
    (H₁ : P.IsLaneBall X₁ Y₁ s₁ p₁ q₁) (H₂ : P.IsLaneBall X₂ Y₂ s₂ p₂ q₂) :
    P.IsLaneBall (X₁.comp X₂) (Y₁.comp Y₂)
      ((λ_ _).inv ≫ (s₁ ⊗ₘ s₂) ≫ (P.hcomp U₁ W₁ U₂ W₂).toHom)
      (fun l t => p₁ l t + p₂ l (t - U₁.gens.length))
      (fun l t => q₁ l t + q₂ l (t - W₁.gens.length)) := by
  obtain ⟨δ₁, h₁, σ₁, F₁, hn₁, hb₁, sh₁⟩ := H₁.exists_movie
  obtain ⟨δ₂, h₂, σ₂, F₂, hn₂, hb₂, sh₂⟩ := H₂.exists_movie
  let o : (DefectObj.empty D).complex.Space → Fin 3 → ℝ := fun _ => 0
  have hempty : ∀ x : (DefectObj.empty D).complex.Space, False := fun x => by
    have := x.2.2.2.1
    simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at this
  set μ₁ := laneMovie glyph X₁ Y₁ h₁ σ₁
  set μ₂ := laneMovie glyph X₂ Y₂ h₂ σ₂
  obtain ⟨η₁, hη₁, hη₄, hm₁⟩ := exists_hasMargin (glyph := glyph) [U₁, W₁]
  obtain ⟨η₂, hη₂, -, hm₂⟩ := exists_hasMargin (glyph := glyph) [U₂, W₂]
  have d₁ := (hn₁ o).margin_pos
  have d₂ := (hn₂ o).margin_pos
  have d₁' := (hn₁ o).margin_le
  have d₂' := (hn₂ o).margin_le
  set η := min (min η₁ η₂) (min (2 * δ₁) (2 * δ₂))
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min (by linarith) (by linarith))
  have hη4 : η ≤ 1 / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans hη₄
  have he₁ : η ≤ 2 * δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have he₂ : η ≤ 2 * δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have m₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have m₂ : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨τ, hτ, bottom, top, hτz, hτs, y₀, hy₀, hτy⟩ :=
    StepSequence.exists_hcompTime glyph U₁ W₁ U₂ W₂
  have ha := isLineCoord_cellCoord hη hη4
  obtain ⟨Φ, -, hΦ⟩ := exists_gridFrame one_pos one_pos ha hτ ha
  have hg := isFrameNormal_hcomp_of_time glyph hglyph P hη hη4 (hm₁ η m₁ U₁ (by simp))
    (hm₁ η m₁ W₁ (by simp)) (hm₂ η m₂ U₂ (by simp)) (hm₂ η m₂ W₂ (by simp)) hτ bottom top hτz hy₀
    hτy hΦ
  -- the walls between the columns
  have join : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x, μ₁ ![x, 0, z] = μ₂ ![x, 1, z] := fun z hz x => by
    have outer : ∀ {f₀ f₁ : SurfaceWord A.data a b} {g₀ g₁ : SurfaceWord A.data b c}
        {X : StepSequence G f₀ f₁} {Y : StepSequence G g₀ g₁} {h : ℝ × ℝ × ℝ → ℝ}
        {σ : ℕ → ℝ × ℝ → ℝ}, IsLaneFrame X Y h σ → ∀ y,
        (x ≤ 0 → laneMovie glyph X Y h σ ![x, y, z] = .bulk c) ∧
          (1 ≤ x → laneMovie glyph X Y h σ ![x, y, z] = .bulk a) := fun {_ _ _ _ X Y h σ} hF y => by
      constructor <;> intro hx <;> simp only [laneMovie_apply, Matrix.cons_val]
      · simp only [hF.height_le _ _ x hx]
        rw [if_neg (by linarith)]
        exact (Y.drawingAt_outside glyph _ _).2 (by linarith)
      · simp only [hF.height_ge _ _ x hx]
        rw [if_pos (by norm_num; linarith)]
        exact (X.drawingAt_outside glyph _ _).1 (by norm_num; linarith)
    rcases le_or_gt x 0 with hx | hx
    · exact ((outer F₁ 0).1 hx).trans ((outer F₂ 1).1 hx).symm
    rcases le_or_gt 1 x with hx' | hx'
    · exact ((outer F₁ 0).2 hx').trans ((outer F₂ 1).2 hx').symm
    have m : ∀ y : ℝ, y = 0 ∨ y = 1 → (![x, y, z] : Fin 3 → ℝ) ∈ cubeBoundary := fun y hy =>
      ⟨fun i => by
        fin_cases i <;> simp
        exacts [⟨hx.le, hx'.le⟩, by rcases hy with rfl | rfl <;> norm_num, hz],
        1, by simpa using hy⟩
    have c₀ : (![x, 0, z] : Fin 3 → ℝ) ∈ Icc 0 1 :=
      ⟨fun i => ((m 0 (.inl rfl)).1 i).1, fun i => ((m 0 (.inl rfl)).1 i).2⟩
    have c₁ : (![x, 1, z] : Fin 3 → ℝ) ∈ Icc 0 1 :=
      ⟨fun i => ((m 1 (.inr rfl)).1 i).1, fun i => ((m 1 (.inr rfl)).1 i).2⟩
    rw [hb₁ (m 0 (.inl rfl)), hb₂ (m 1 (.inr rfl)), ← cubeClamp_of_mem c₀, ← cubeClamp_of_mem c₁,
      sphereMark_low glyph _ _ (by simp), sphereMark_high glyph _ _ (by simp)]
    simp
  obtain ⟨h, σ, hF, hmark, hsh⟩ := IsLaneFrame.exists_columns hglyph F₁ F₂ hτ hτz join
  set μ := laneMovie glyph (X₁.comp X₂) (Y₁.comp Y₂) h σ
  -- the two balls in their holes
  set G' : (Fin 3 → ℝ) → Mark D.Label := fun r =>
    if 3 / 2 ≤ r 1 then μ₁ (cubeClamp (r - Pi.single 1 2)) else μ₂ (cubeClamp r) with hG'
  have boundary : ∀ {r : Fin 3 → ℝ}, r ∈ offCube → cubeClamp r ∈ cubeBoundary := fun {r} hr => by
    obtain ⟨i, hi⟩ := hr
    exact ⟨fun j => ⟨cubeClamp_nonneg r j, cubeClamp_le_one r j⟩, i,
      hi.imp (fun h => by simp [cubeClamp, h]) fun h => by simp [cubeClamp, h]⟩
  have hfree : IsCellFrame (Homeomorph.refl (Fin 3 → ℝ)) (fun _ => 1 / 4) (fun _ => 3 / 4) :=
    { toIsTriangular := .of_axisBox ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ => id,
        fun _ => strictMono_id, fun _ _ => rfl⟩
      apply_zero := fun q i hq => by simp [hq]
      apply_one := fun q i hq => by simp [hq]
      zero_lt := fun i => by norm_num
      lt_one := fun i => by norm_num
      lo_lt := fun i => by norm_num }
  have hIcc : ∀ q : Fin 3 → ℝ, q ∈ Icc (0 : Fin 3 → ℝ) 1 ↔ ∀ i, q i ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have hset : {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧
      (Homeomorph.refl (Fin 3 → ℝ)) q ∈ (univ : Set (Fin 3 → ℝ))} = Icc 0 1 :=
    Set.ext fun q => ⟨fun h => (hIcc q).2 h.1, fun h => ⟨(hIcc q).1 h, mem_univ _⟩⟩
  have k₁ : IsFrameNormal s₁ (fun x => ((P.sphereChart U₁ W₁).toHomeomorph x).1)
      (sphereMark glyph U₁ W₁) (Homeomorph.refl _) (fun _ => 1 / 4) (fun _ => 3 / 4) μ₁ univ o :=
    ⟨hfree, ⟨δ₁, by rw [hset]; exact hn₁ o⟩, hb₁⟩
  have k₂ : IsFrameNormal s₂ (fun x => ((P.sphereChart U₂ W₂).toHomeomorph x).1)
      (sphereMark glyph U₂ W₂) (Homeomorph.refl _) (fun _ => 1 / 4) (fun _ => 3 / 4) μ₂ univ o :=
    ⟨hfree, ⟨δ₂, by rw [hset]; exact hn₂ o⟩, hb₂⟩
  set v₂ : Fin 3 → ℝ := Pi.single 1 2 with hv₂
  obtain ⟨ι, ι₁, ι₂, hι⟩ := exists_axisMap (g := fun i x => x + v₂ i)
    (fun i => IsPiecewiseAffine.id.add (IsPiecewiseAffine.const _))
    (fun i x y h => add_lt_add_left h _) fun i y => ⟨y - v₂ i, sub_add_cancel y _⟩
  have hιp : ∀ p, ι p = p + v₂ := fun p => funext (hι p)
  have hG₀ : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → G' p = μ₂ p := fun p hp => by
    simp only [hG']
    rw [if_neg (by linarith [(hp 1).2]), cubeClamp_of_mem ((hIcc p).2 hp)]
  have hG₁ : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → G' (p + v₂) = μ₁ p := fun p hp => by
    simp only [hG']
    rw [if_pos (by simp [hv₂]; linarith [(hp 1).1]), add_sub_cancel_right,
      cubeClamp_of_mem ((hIcc p).2 hp)]
  have eπ : (tensorPlace (fun x => ((P.sphereChart U₁ W₁).toHomeomorph x).1 + v₂)
      fun x => ((P.sphereChart U₂ W₂).toHomeomorph x).1) =
      tensorPlace (fun x => ι ((P.sphereChart U₁ W₁).toHomeomorph x).1)
        fun x => (Homeomorph.refl _) ((P.sphereChart U₂ W₂).toHomeomorph x).1 := by
    simp only [hιp, Homeomorph.refl_apply, id_eq]
  have hfill := IsFrameNormal.fill (F := Φ) (G' := G') (ι₁ := ι) (ι₂ := Homeomorph.refl _)
    (isTame_sphereMark glyph hglyph U₁ W₁) (isRegularPicture_sphereMark glyph hglyph U₁ W₁).steady
    (isTame_sphereMark glyph hglyph U₂ W₂) (isRegularPicture_sphereMark glyph hglyph U₂ W₂).steady
    ((congrArg (IsFrameNormal _ _ _ _ _ _ _ _) eπ).mp hg) k₁ k₂
    (.of_axisBox ⟨ι₁, ι₂, fun i x => x + v₂ i, fun i x y h => add_lt_add_left h _, hι⟩)
    hfree.toIsTriangular
    (fun p hp => ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩)
      (fun p hp => ⟨⟨fun i => (hp i).1, fun i => ?_⟩, ?_⟩)
    (fun p q hp hq hpq => ?_) (fun r hr => ?_) (fun p hp _ => (hιp p).symm ▸ hG₁ p hp)
    fun p hp _ => hG₀ p hp
  rotate_left
  · have := hp i; fin_cases i <;> simp [hιp, hv₂] at this ⊢ <;> linarith
  · have := hp i; fin_cases i <;> simp [hιp, hv₂] at this ⊢ <;> linarith
  · rintro (⟨-, i, hi⟩ | ⟨hn, -⟩)
    · simp [hιp, hv₂] at hi
      exact ⟨hp, i, hi.imp (fun h => le_antisymm h (hp i).1) fun h => le_antisymm (hp i).2 h⟩
    · have := (hp 1).1; simp [hιp, hv₂] at hn; linarith
  · have := hp i; fin_cases i <;> simp at this ⊢ <;> linarith
  · rintro (⟨hn, -⟩ | ⟨-, i, hi⟩)
    · have := (hp 1).2; simp at hn; linarith
    · exact ⟨hp, i, hi.imp (fun h => le_antisymm h (hp i).1) fun h => le_antisymm (hp i).2 h⟩
  · have := congrFun hpq 1
    simp [hιp, hv₂] at this
    linarith [(hp 1).1, (hq 1).2]
  · simp only [hG', besideMark, sphereCell, Nat.cast_zero, mul_zero, zero_add]
    rcases hr with ⟨hn, hr⟩ | ⟨hn, hr⟩
    · simp only [Nat.cast_zero, mul_zero, zero_add] at hn hr
      rw [if_pos hn, if_pos hn, hb₁ (boundary hr)]
    · simp only [Nat.cast_zero, mul_zero, zero_add] at hn
      rw [if_neg (not_le.2 hn), if_neg (not_le.2 hn), hb₂ (boundary hr)]
  obtain ⟨-, ⟨δ, hn⟩, hbd⟩ := hfill
  set R := besidePart 1 0 offCube offCube ∪
    ι '' {p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ (Homeomorph.refl _) p ∈ (univ : Set (Fin 3 → ℝ))} ∪
    (Homeomorph.refl _) '' {p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧
      (Homeomorph.refl _) p ∈ (univ : Set (Fin 3 → ℝ))} with hR
  have hall : {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ Φ q ∈ R} = Icc 0 1 :=
    Set.ext fun q => ⟨fun h => (hIcc q).2 h.1, fun h => ⟨(hIcc q).1 h, by
      by_cases hr : Φ q ∈ besidePart 1 0 offCube offCube
      · exact .inl (.inl hr)
      simp only [besidePart, mem_ofPred_eq, Nat.cast_zero, mul_zero, zero_add, not_or, not_and,
        notMem_offCube] at hr
      by_cases hs : 3 / 2 ≤ Φ q 1
      · refine .inl (.inr ⟨Φ q - v₂, ⟨fun i => ?_, mem_univ _⟩, by rw [hιp, sub_add_cancel]⟩)
        exact Ioo_subset_Icc_self (hr.1 hs i)
      · exact .inr ⟨Φ q, ⟨fun i => Ioo_subset_Icc_self (hr.2 (not_le.1 hs) i), mem_univ _⟩, rfl⟩⟩⟩
  rw [hall] at hn
  -- the picture is the movie
  have hpic : EqOn (fun q => G' (Φ q)) μ (Icc 0 1) := fun q hq => by
    have hq' := (hIcc q).1 hq
    show G' (Φ q) = μ q
    rw [show μ q = _ from hmark q (hq' 2)]
    have e₁ : Φ q 1 = τ (q 1, q 2) := by simp [hΦ, gridPoint]
    simp only [hG', e₁]
    split_ifs
    · refine (hn₁ o).isDiagram.flat.eq_of_flatPoint_eq (fun i => ⟨cubeClamp_nonneg _ i,
        cubeClamp_le_one _ i⟩) (fun i => ?_) (funext fun i => ?_)
      · fin_cases i <;> simp [hq' 0, hq' 2]
      · rw [flatPoint_apply, flatPoint_apply]
        fin_cases i <;>
          simp [cubeClamp, hΦ, gridPoint, hv₂, marginClamp_cellCoord_clamp he₁ d₁' (hq' 0),
          marginClamp_cellCoord_clamp he₁ d₁' (hq' 2)]
    · refine (hn₂ o).isDiagram.flat.eq_of_flatPoint_eq (fun i => ⟨cubeClamp_nonneg _ i,
        cubeClamp_le_one _ i⟩) (fun i => ?_) (funext fun i => ?_)
      · fin_cases i <;> simp [hq' 0, hq' 2]
      · rw [flatPoint_apply, flatPoint_apply]
        fin_cases i <;> simp [cubeClamp, hΦ, gridPoint, marginClamp_cellCoord_clamp he₂ d₂' (hq' 0),
          marginClamp_cellCoord_clamp he₂ d₂' (hq' 2)]
  refine ⟨⟨δ, h, σ, hF, fun ρ => ?_, fun q hq => ?_, fun l hl y => ⟨?_, ?_⟩⟩,
    fun l hl t t' h => ?_, fun l hl t t' h => ?_⟩
  · have hn' : IsNormal ((s₁ ⊗ₘ s₂) ≫ (P.hcomp U₁ W₁ U₂ W₂).toHom) δ
        (fun x => ((P.sphereChart (U₁.comp U₂) (W₁.comp W₂)).toHomeomorph x).1) (Icc 0 1) μ
        (tensorPlace o ρ) := by
      refine (congrArg (IsNormal _ _ _ _ _) (funext fun x => ?_)).mp (hn.congr_picture hpic.symm)
      rcases exists_tensor_point _ _ x with ⟨z, -⟩ | ⟨z, -⟩ <;> exact (hempty z).elim
    exact hn'.leftUnitor_inv
  · exact (hpic ((hIcc q).2 hq.1)).symm.trans (hbd hq)
  · rw [hsh l hl, (sh₁ l hl _).1, (sh₂ l hl _).1, StepSequence.length_gens_comp]
    push_cast
    exact congrArg₂ (· + ·) (H₁.share_below l hl _ _ (hτs y).1)
      (H₂.share_below l hl _ _ (hτs y).2.1)
  · rw [hsh l hl, (sh₁ l hl _).2, (sh₂ l hl _).2, StepSequence.length_gens_comp]
    push_cast
    exact congrArg₂ (· + ·) (H₁.share_above l hl _ _ (hτs y).2.2.1)
      (H₂.share_above l hl _ _ (hτs y).2.2.2)
  · rw [StepSequence.length_gens_comp] at h
    obtain ⟨a₁, a₂⟩ := stepShare_eq_of_add h
    exact congrArg₂ (· + ·) (H₁.share_below l hl _ _ a₁) (H₂.share_below l hl _ _ a₂)
  · rw [StepSequence.length_gens_comp] at h
    obtain ⟨a₁, a₂⟩ := stepShare_eq_of_add h
    exact congrArg₂ (· + ·) (H₁.share_above l hl _ _ a₁) (H₂.share_above l hl _ _ a₂)

end Presentation

end DefectTQFT

end
