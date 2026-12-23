import Canon.Lemmas.DefectTQFT.Gray.Crossing.LaneBall
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Normal
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Refine
import Canon.Lemmas.DefectTQFT.Gray.Vertical.Laws

/-!
# The lane balls of a presentation

The product balls of whiskered sequences and the crossing are lane balls.

## Main results

* `DefectTQFT.Presentation.isLaneBall_idBall_whiskerRight`,
  `DefectTQFT.Presentation.isLaneBall_idBall_whiskerLeft`,
  `DefectTQFT.Presentation.isLaneBall_crossing`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

/-- A time of `m` steps among at most `M`, moving downwards from before the first to after the
last, with the same share as the time that runs evenly through the `M` steps. -/
theorem exists_endTime {m M : ℕ} (hm : m ≤ M ∨ m = 0) :
    ∃ φ : ℝ → ℝ, IsPiecewiseAffine φ ∧ StrictAnti φ ∧ (m : ℝ) + 1 / 8 ≤ φ 0 ∧ φ 1 ≤ -(1 / 8) ∧
      ∀ y, stepShare m (φ y) = stepShare m ((1 - y) * M) := by
  set K : ℝ := (M : ℝ) + 1 with hK
  have hK1 : 1 ≤ K := by simp [hK]
  set y₀ : ℝ := 1 / (4 * K)
  have hy : 0 < y₀ := by positivity
  have hy4 : y₀ ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hKy : y₀ * K = 1 / 4 := by simp only [y₀]; field_simp
  set L : ℝ := if M = 0 then 1 else M with hL
  have hL0 : 0 < L := by
    simp only [hL]; split_ifs with h
    exacts [one_pos, Nat.cast_pos.2 (Nat.pos_of_ne_zero h)]
  have hLM : M ≠ 0 → L = M := fun h => if_neg h
  refine ⟨fun y => (1 - y) * L + K * max 0 (y₀ - y) - K * max 0 (y - (1 - y₀)), ?_, ?_, ?_, ?_,
    fun y => ?_⟩
  · have c : ∀ r : ℝ, IsPiecewiseAffine fun _ : ℝ => r := fun r => IsPiecewiseAffine.const r
    exact ((((c 1).sub IsPiecewiseAffine.id).mul_const L).add
      (((c 0).max ((c y₀).sub IsPiecewiseAffine.id)).const_mul K)).sub
      (((c 0).max (IsPiecewiseAffine.id.sub (c _))).const_mul K)
  · intro y y' h
    have h₁ : max 0 (y₀ - y') ≤ max 0 (y₀ - y) := max_le_max le_rfl (by linarith)
    have h₂ : max 0 (y - (1 - y₀)) ≤ max 0 (y' - (1 - y₀)) := max_le_max le_rfl (by linarith)
    nlinarith
  · simp only [sub_zero, max_eq_right hy.le, max_eq_left (show (0 : ℝ) - (1 - y₀) ≤ 0 by linarith)]
    rcases eq_or_ne M 0 with h | h
    · rcases hm with hm | hm
      · have hm0 : (m : ℝ) = 0 := by simp [show m = 0 by lia]
        nlinarith
      · subst hm; simp; nlinarith
    · have : (m : ℝ) ≤ M := by rcases hm with hm | hm <;> [exact_mod_cast hm; simp [hm]]
      rw [hLM h]
      nlinarith
  · simp only [sub_self, zero_mul, max_eq_left (show y₀ - 1 ≤ 0 by linarith), mul_zero, zero_add,
      sub_sub_cancel, max_eq_right hy.le]
    linarith
  · rcases eq_or_ne M 0 with h | h
    · obtain rfl : m = 0 := by lia
      rw [stepShare_zero, stepShare_zero]
    simp only [hLM h]
    have hMK : (M : ℝ) ≤ K := by simp [hK]
    rcases le_total y y₀ with hy' | hy'
    · rw [max_eq_left (show y - (1 - y₀) ≤ 0 by linarith), max_eq_right (sub_nonneg.2 hy'),
        stepShare_of_ge, stepShare_of_ge]
      all_goals
        have : (m : ℝ) ≤ M := by rcases hm with hm | hm <;> [exact_mod_cast hm; simp [hm]]
        nlinarith [mul_le_mul_of_nonneg_right hy' (M.cast_nonneg (α := ℝ))]
    rcases le_total (1 - y₀) y with hy'' | hy''
    · rw [max_eq_left (sub_nonpos.2 hy'), max_eq_right (sub_nonneg.2 hy''),
        stepShare_of_le, stepShare_of_le]
      all_goals
        nlinarith [mul_le_mul_of_nonneg_right (show 1 - y ≤ y₀ by linarith)
          (M.cast_nonneg (α := ℝ))]
    · simp [max_eq_left (sub_nonpos.2 hy'), max_eq_left (sub_nonpos.2 hy'')]

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {X : StepSequence G f f'} {Y : StepSequence G g g'}

namespace Presentation

variable (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- A product ball whose diagram is two lanes in two bands is a lane ball. -/
theorem isLaneBall_idBall {F F' : SurfaceWord A.data a c} (U : StepSequence G F F')
    {S : ℝ × ℝ → ℝ} (hS : IsPiecewiseAffine S) (hm : ∀ t, StrictMono fun x => S (x, t))
    (hlo : ∀ t, ∀ x ≤ 0, S (x, t) = x - 1 / 2) (hhi : ∀ t x, 1 ≤ x → S (x, t) = x + 5 / 2)
    (hlen : ∀ l ≤ 1, laneLength X Y l = U.gens.length ∨ laneLength X Y l = 0)
    (hdraw : ∀ t x, U.drawingAt glyph t x = if 3 / 2 ≤ S (x, t)
      then X.drawingAt glyph t (S (x, t) - 2) else Y.drawingAt glyph t (S (x, t))) :
    P.IsLaneBall X Y (P.idBall U).toHom (fun l t => stepShare (laneLength X Y l) t)
      (fun l t => stepShare (laneLength X Y l) t) := by
  set M := U.gens.length
  have key : ∀ l, ∃ φ : ℝ → ℝ, l ≤ 1 → IsPiecewiseAffine φ ∧ StrictAnti φ ∧
      (laneLength X Y l : ℝ) + 1 / 8 ≤ φ 0 ∧ φ 1 ≤ -(1 / 8) ∧
      ∀ y, stepShare (laneLength X Y l) (φ y) = stepShare (laneLength X Y l) ((1 - y) * M) :=
    fun l => by
      by_cases hl : l ≤ 1
      · obtain ⟨φ, hφ⟩ := exists_endTime ((hlen l hl).imp (·.le) id)
        exact ⟨φ, fun _ => hφ⟩
      · exact ⟨0, fun h => absurd h hl⟩
  choose φ hφ using key
  set h : ℝ × ℝ × ℝ → ℝ := fun p => S (p.1, (1 - p.2.1) * M) with hdef
  set σ : ℕ → ℝ × ℝ → ℝ := fun l w => φ l w.1 with σdef
  have hF : IsLaneFrame X Y h σ :=
    { height := hS.comp (IsPiecewiseAffine.fst.prodMk
        (((IsPiecewiseAffine.const 1).sub
          (IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd)).mul_const
          _))
      height_mono := fun y _ => hm ((1 - y) * M)
      height_le := fun y _ x hx => hlo _ x hx
      height_ge := fun y _ x hx => by simp only [hdef]; rw [hhi _ x hx]; norm_num
      time := fun l hl => (hφ l hl).1.comp IsPiecewiseAffine.fst
      time_anti := fun l hl _ => (hφ l hl).2.1
      time_zero := fun l hl _ => (hφ l hl).2.2.1
      time_one := fun l hl _ => (hφ l hl).2.2.2.1
      steady := ⟨1 / 2, by norm_num, le_rfl, fun y z => ⟨fun x => rfl, fun l _ => rfl⟩⟩ }
  have emark : laneMovie glyph X Y h σ = productMark glyph U := funext fun q => by
    show laneMovie glyph X Y h σ q = U.drawingAt glyph ((1 - q 1) * M) (q 0)
    rw [laneMovie_apply, hdraw]
    simp only [hdef, σdef]
    split_ifs
    exacts [X.drawingAt_congr_share glyph ((hφ 1 le_rfl).2.2.2.2 _) _,
      Y.drawingAt_congr_share glyph ((hφ 0 zero_le_one).2.2.2.2 _) _]
  obtain ⟨η, hη₀, hη, hU⟩ := U.exists_margin glyph
  have hcube : piercedCube (∅ : Set (Fin 3 → ℝ)) = Icc 0 1 := by
    rw [piercedCube_empty]
    exact Set.ext fun q => ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
      fun h i => ⟨h.1 i, h.2 i⟩⟩
  have hfac : ∀ l ≤ 1, ∀ t t', stepShare M t = stepShare M t' →
      stepShare (laneLength X Y l) t = stepShare (laneLength X Y l) t' := fun l hl t t' e => by
    rcases hlen l hl with h | h <;> simp only [h, stepShare_zero]
    exact e
  have hm' : U.HasMargin glyph η := fun x y => hU η le_rfl x y
  refine ⟨⟨η / 2, h, σ, hF, fun ρ => ?_, fun q hq => ?_, fun l hl y =>
    ⟨(hφ l hl).2.2.2.2 y, (hφ l hl).2.2.2.2 y⟩⟩, hfac, hfac⟩
  · rw [emark, ← hcube]
    exact isNormal_of_idBall hglyph (P.idBall_isBall U) hm' hη (by linarith) (by linarith) ρ
  · rw [emark]
    have := eqOn_heightSwitch hm' hm' hη₀.le (by linarith) (le_refl (0 : ℝ)) one_pos hq
    rwa [heightSwitch_self] at this

include hglyph in
/-- The product ball of a sequence with surfaces after it is a lane ball. -/
theorem isLaneBall_idBall_whiskerRight (X : StepSequence G f f') (g : SurfaceWord A.data b c) :
    P.IsLaneBall X (.nil (f := g)) (P.idBall (X.box (.nil (f := g)))).toHom
      (fun l t => stepShare (laneLength X (.nil (G := G) (f := g)) l) t)
      (fun l t => stepShare (laneLength X (.nil (G := G) (f := g)) l) t) := by
  obtain ⟨B, hlo, hhi, hc₁, hw₁, hc₂, hw₂, hmid⟩ := exists_blockBands
  obtain ⟨S, h1, h2, h3, h4, -, -, hn, hd⟩ := StepSequence.exists_whiskerRight_straightening glyph
    B.lo_le B.le_mid B.mid_le B.le_hi B.pos₁ B.pos₂ g (fun n => B.isSplit n _) X
  refine P.isLaneBall_idBall hglyph _ h1 h2 (fun t x hx => by rw [h3 t x hx, hlo]; ring)
    (fun t x hx => by rw [h4 t x hx, hhi]; ring) (fun l hl => ?_) fun t x => ?_
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl
    exacts [.inr rfl, .inl hn.symm]
  · refine (hd t x).trans ?_
    rw [hmid, hc₁, hw₁, hc₂, hw₂, sub_zero, div_one, div_one]
    rfl

include hglyph in
/-- The product ball of a sequence with surfaces before it is a lane ball. -/
theorem isLaneBall_idBall_whiskerLeft (f : SurfaceWord A.data a b) (Y : StepSequence G g g') :
    P.IsLaneBall (.nil (f := f)) Y (P.idBall (StepSequence.box (.nil (f := f)) Y)).toHom
      (fun l t => stepShare (laneLength (.nil (G := G) (f := f)) Y l) t)
      (fun l t => stepShare (laneLength (.nil (G := G) (f := f)) Y l) t) := by
  obtain ⟨B, hlo, hhi, hc₁, hw₁, hc₂, hw₂, hmid⟩ := exists_blockBands
  obtain ⟨S, h1, h2, h3, h4, -, -, hn, hd⟩ := StepSequence.exists_whiskerLeft_straightening glyph
    B.lo_le B.le_mid B.mid_le B.le_hi B.pos₁ B.pos₂ f (fun n => B.isSplit _ n) Y
  have e : StepSequence.box (.nil (f := f)) Y = Y.whiskerLeft f := StepSequence.nil_comp _
  refine P.isLaneBall_idBall hglyph _ h1 h2 (fun t x hx => by rw [h3 t x hx, hlo]; ring)
    (fun t x hx => by rw [h4 t x hx, hhi]; ring) (fun l hl => ?_) fun t x => ?_
  · rw [e]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl
    exacts [.inl hn.symm, .inr rfl]
  · rw [e, hd, hmid, hc₁, hw₁, hc₂, hw₂, sub_zero, div_one, div_one]
    rfl

/-- The share of the lanes at the time `t` of a composite of the front lane and then the back one,
or the other way round. -/
def crossingShare (X : StepSequence G f f') (Y : StepSequence G g g') (e : Bool) (l : ℕ) (t : ℝ) :
    ℝ :=
  if l = 0 then stepShare Y.gens.length (t - if e then 0 else (X.gens.length : ℝ))
  else stepShare X.gens.length (t - if e then (Y.gens.length : ℝ) else 0)

include hglyph in
/-- The crossing is a lane ball. -/
theorem isLaneBall_crossing (X : StepSequence G f f') (Y : StepSequence G g g') :
    P.IsLaneBall X Y (P.crossing X Y).toHom (crossingShare X Y false) (crossingShare X Y true) := by
  obtain ⟨δ₀, h0, -, hδ⟩ := exists_isNormal_crossing hglyph X Y
  obtain ⟨h, E, hM, hn, hb, ⟨ε, hε, hε2, hst⟩, hsh, -⟩ := hδ δ₀ h0 le_rfl
  obtain ⟨B, -⟩ := exists_blockBands
  obtain ⟨-, -, -, -, -, -, -, lX, -⟩ := StepSequence.exists_whiskerRight_straightening glyph
    B.lo_le B.le_mid B.mid_le B.le_hi B.pos₁ B.pos₂ g (fun n => B.isSplit n _) X
  obtain ⟨-, -, -, -, -, -, -, lY, -⟩ := StepSequence.exists_whiskerLeft_straightening glyph
    B.lo_le B.le_mid B.mid_le B.le_hi B.pos₁ B.pos₂ f' (fun n => B.isSplit _ n) Y
  obtain ⟨-, -, -, -, -, -, -, lX', -⟩ := StepSequence.exists_whiskerRight_straightening glyph
    B.lo_le B.le_mid B.mid_le B.le_hi B.pos₁ B.pos₂ g' (fun n => B.isSplit n _) X
  obtain ⟨-, -, -, -, -, -, -, lY', -⟩ := StepSequence.exists_whiskerLeft_straightening glyph
    B.lo_le B.le_mid B.mid_le B.le_hi B.pos₁ B.pos₂ f (fun n => B.isSplit _ n) Y
  have hr : ∀ k : SurfaceWord A.data b c, X.box (.nil (f := k)) = X.whiskerRight k := fun _ => rfl
  have hl' : ∀ k : SurfaceWord A.data a b,
      StepSequence.box (.nil (f := k)) Y = Y.whiskerLeft k := fun _ => StepSequence.nil_comp _
  set m := X.gens.length with hm'
  set n := Y.gens.length with hn'
  have lenU : ((X.box (.nil (f := g))).comp
      (StepSequence.box (.nil (f := f')) Y)).gens.length = m + n := by
    rw [StepSequence.length_gens_comp, hr, hl', lX, lY]
  have lenW : ((StepSequence.box (.nil (f := f)) Y).comp
      (X.box (.nil (f := g')))).gens.length = n + m := by
    rw [StepSequence.length_gens_comp, hr, hl', lX', lY']
  have key : ∀ l, ∃ φ : ℝ → ℝ, IsPiecewiseAffine φ ∧ StrictAnti φ ∧
      (laneLength X Y l : ℝ) + 1 / 8 ≤ φ 0 ∧ φ 1 ≤ -(1 / 8) ∧
      ∀ y, stepShare (laneLength X Y l) (φ y) =
        stepShare (laneLength X Y l) ((1 - y) * (laneLength X Y l : ℕ)) :=
    fun l => exists_endTime (.inl le_rfl)
  choose φ hφ using key
  set σ : ℕ → ℝ × ℝ → ℝ := fun l w => φ l (2 * E l w - 3 / 2) with σdef
  have hclamp : ∀ l v, stepShare (laneLength X Y l) ((1 - crossTime l v) * (laneLength X Y l : ℕ)) =
      stepShare (laneLength X Y l) (φ l (2 * v - 3 / 2)) := fun l v => by
    rw [show crossTime l v = max 0 (min 1 (2 * v - 3 / 2)) by simp only [crossTime, ramp]; ring_nf,
      stepShare_clamp, (hφ l).2.2.2.2]
  have hF : IsLaneFrame X Y h σ :=
    { toIsMovieHeight := hM.toIsMovieHeight
      time := fun l hl =>
        (hφ l).1.comp (((hM.clock l hl).const_mul 2).sub (IsPiecewiseAffine.const _))
      time_anti := fun l hl z y y' hy => (hφ l).2.1 (by
        have : E l (y, z) < E l (y', z) := hM.clock_mono l hl z hy
        linarith)
      time_zero := fun l hl z => (hφ l).2.2.1.trans ((hφ l).2.1.antitone
        (by rw [hM.clock_le l hl z 0 le_rfl]; norm_num))
      time_one := fun l hl z => ((hφ l).2.1.antitone
        (by rw [hM.clock_ge l hl z 1 le_rfl]; norm_num)).trans (hφ l).2.2.2.1
      steady := ⟨ε, hε, hε2, fun y z =>
        ⟨(hst y z).1, fun l _ => by simp only [σdef, ← (hst y z).2 l]⟩⟩ }
  have emark : movieMark 1 (crossCells glyph X Y) crossTime h E = laneMovie glyph X Y h σ :=
    funext fun q => by
      rw [laneMovie_apply]
      simp only [movieMark, laneMark_succ, laneMark_zero, crossCells, Nat.cast_zero, mul_zero,
        zero_add, one_ne_zero, if_true, if_false, diagramCell, Matrix.cons_val_zero,
        Matrix.cons_val_one, σdef, StepSequence.drawing]
      split_ifs
      exacts [X.drawingAt_congr_share glyph (hclamp 1 (E 1 (q 1, q 2))) _,
        Y.drawingAt_congr_share glyph (hclamp 0 (E 0 (q 1, q 2))) _]
  refine ⟨⟨δ₀, h, σ, hF, fun ρ => emark ▸ hn P ρ, emark ▸ hb, fun l hl y => ?_⟩,
    fun l _ t t' e => ?_, fun l _ t t' e => ?_⟩
  · have hy₀ := hsh false y
    have hy₁ := hsh true y
    simp only [Bool.false_eq_true, if_false, if_true, sub_zero] at hy₀ hy₁
    rw [lenU, lenW]
    push_cast
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl <;>
      simp only [σdef, ← hclamp] <;>
      simp only [crossingShare, laneLength, one_ne_zero, if_true, if_false, Bool.false_eq_true,
        sub_zero, ← hm', ← hn', add_comm (n : ℝ)]
    exacts [⟨hy₀.2, hy₁.2⟩, ⟨hy₀.1, hy₁.1⟩]
  · rw [lenU] at e
    obtain ⟨e₁, e₂⟩ := stepShare_eq_of_add e
    simp only [crossingShare, Bool.false_eq_true, if_false, sub_zero, ← hm', ← hn']
    split_ifs
    exacts [e₂, e₁]
  · rw [lenW] at e
    obtain ⟨e₁, e₂⟩ := stepShare_eq_of_add e
    simp only [crossingShare, if_true, sub_zero, ← hm', ← hn']
    split_ifs
    exacts [e₁, e₂]

end Presentation

end DefectTQFT

end
