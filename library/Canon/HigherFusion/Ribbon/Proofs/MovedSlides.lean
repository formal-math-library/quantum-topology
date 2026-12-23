import Canon.HigherFusion.Ribbon.Proofs.EndsMotion
import Canon.HigherFusion.Ribbon.Proofs.FrameSlide
import Canon.HigherFusion.Ribbon.Proofs.RescaledEnds

/-!
# Slides along which a straightening is carried

Two frames at a place that differ in the first direction differ by an affine change of the first
coordinate.  If a straightening in one frame becomes one in the other by that change, the slide
between the two frames has the identity as class: along the slide each line follows the change.

## Main definitions

* `HigherFusion.Ribbon.slideSpread`, `HigherFusion.Ribbon.slidePoint`: the partial changes.
* `HigherFusion.Ribbon.EndMoves.slid`: moving points carried along a partial change.
* `HigherFusion.Ribbon.Straightening.IsMovedBy`: one straightening is the other one changed.
* `HigherFusion.Ribbon.Straightening.moved`: the changed straightening.

## Main results

* `HigherFusion.Ribbon.Straightening.IsMovedBy.exists_slidesFrame`.
-/

open Set Filter Topology Function
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord TangleB

variable {m n : ℕ}

/-- The factor by which the rectangle is wider, relatively, after the share `w` of the change by
the factor `r`. -/
def slideSpread (r w : ℝ) : ℝ :=
  (1 - w) * r + w

/-- A point after the share `w` of the change `x ↦ a + r x` of the first coordinate. -/
def slidePoint (a r w : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((w * a + r * p.1) / slideSpread r w, p.2)

/-- Relative widths are positive. -/
theorem slideSpread_pos {r w : ℝ} (hr : 0 < r) (hw : w ∈ Icc (0 : ℝ) 1) : 0 < slideSpread r w :=
  convex_Ioi (0 : ℝ) (Set.mem_Ioi.2 hr) (Set.mem_Ioi.2 one_pos) (sub_nonneg.2 hw.2) hw.1
    (sub_add_cancel 1 w) |> fun h => by simpa [slideSpread] using h

/-- No share of the change moves nothing. -/
theorem slidePoint_zero {a r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) : slidePoint a r 0 p = p := by
  simp [slidePoint, slideSpread, hr.ne']

/-- The whole change. -/
theorem slidePoint_one (a r : ℝ) (p : ℝ × ℝ) : slidePoint a r 1 p = (a + r * p.1, p.2) := by
  simp [slidePoint, slideSpread]

/-- Moving points carried along the shares `w` of a change that keeps them in the square. -/
def EndMoves.slid (Γ : EndMoves m) {a r : ℝ} (hr : 0 < r)
    (hΓ : ∀ i q, a + r * (Γ.point i q).1 ∈ Ioo (0 : ℝ) 1) {w : ℝ × ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw' : ∀ q, w q ∈ Icc (0 : ℝ) 1) : EndMoves m where
  point i q := slidePoint a r (w q) (Γ.point i q)
  frame i q := (r / slideSpread r (w q) * (Γ.frame i q).1, (Γ.frame i q).2)
  speed := Γ.speed
  point_contDiff i :=
    (((hw.mul contDiff_const).add (contDiff_const.mul (Γ.point_contDiff i).fst)).div
      (((contDiff_const.sub hw).mul contDiff_const).add hw)
      fun q => (slideSpread_pos hr (hw' q)).ne').prodMk (Γ.point_contDiff i).snd
  frame_continuous i :=
    ((continuous_const.div (((continuous_const.sub hw.continuous).mul continuous_const).add
      hw.continuous) fun q => (slideSpread_pos hr (hw' q)).ne').mul
        (continuous_fst.comp (Γ.frame_continuous i))).prodMk
      (continuous_snd.comp (Γ.frame_continuous i))
  speed_continuous := Γ.speed_continuous
  frame_ne i q h := by
    refine Γ.frame_ne i q (Prod.ext ?_ (congrArg Prod.snd h :))
    exact (mul_eq_zero.1 (congrArg Prod.fst h :)).resolve_left
      (div_ne_zero hr.ne' (slideSpread_pos hr (hw' q)).ne')
  speed_ne := Γ.speed_ne
  point_injective q i j h := by
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
    have h1' := (div_left_inj' (slideSpread_pos hr (hw' q)).ne').1 h1
    exact Γ.point_injective q (Prod.ext (mul_left_cancel₀ hr.ne' (by linarith)) h2)
  point_mem i q := by
    refine ⟨?_, (Γ.point_mem i q).2⟩
    have hd := slideSpread_pos hr (hw' q)
    obtain ⟨h0, h1⟩ := (Γ.point_mem i q).1
    obtain ⟨g0, g1⟩ := hΓ i q
    obtain ⟨w0, w1⟩ := hw' q
    simp only [slidePoint, mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd, zero_mul, one_mul]
    have u1 := mul_nonneg w0 g0.le
    have u2 := mul_nonneg w0 (sub_nonneg.2 g1.le)
    have v1 := mul_pos hr h0
    have v2 := mul_pos hr (sub_pos.2 h1)
    simp only [slideSpread]
    rcases w1.lt_or_eq with hlt | heq
    · have z1 := mul_pos (sub_pos.2 hlt) v1
      have z2 := mul_pos (sub_pos.2 hlt) v2
      constructor <;> nlinarith
    · rw [heq]
      constructor <;> linarith

/-- The moving points that stand at a configuration. -/
def PointConfig.still (P : PointConfig m) : EndMoves m where
  point i _ := P.point i
  frame i _ := P.frame i
  speed i _ := P.speed i
  point_contDiff _ := contDiff_const
  frame_continuous _ := continuous_const
  speed_continuous _ := continuous_const
  frame_ne i _ := P.frame_ne i
  speed_ne i _ := P.speed_ne i
  point_injective _ := P.point_injective
  point_mem i _ := P.point_mem i

namespace Straightening

variable {P : PointConfig m} {Q : PointConfig n}

/-- Straightenings with the same moves are equal. -/
theorem eq_of_moves {S S' : Straightening P}
    (h : ∀ i s, S.moves.point i (s, 0) = S'.moves.point i (s, 0) ∧
      S.moves.frame i (s, 0) = S'.moves.frame i (s, 0)) : S = S' := by
  have hb : S.base = S'.base := funext fun i => by
    have e := (h i 0).1
    rw [(S.standard i 0 0 le_rfl).1, (S'.standard i 0 0 le_rfl).1] at e
    exact congrArg Prod.fst e
  have hp : S.moves.point = S'.moves.point := funext fun i => funext fun ⟨s, u⟩ =>
    ((S.still i s u 0).1.trans (h i s).1).trans (S'.still i s u 0).1.symm
  have hq : S.moves.frame = S'.moves.frame := funext fun i => funext fun ⟨s, u⟩ =>
    ((S.still i s u 0).2.trans (h i s).2).trans (S'.still i s u 0).2.symm
  have hv : S.moves.speed = S'.moves.speed := funext fun i => funext fun u =>
    (S.speed_eq i u).trans (S'.speed_eq i u).symm
  obtain ⟨⟨p, q, v, _, _, _, _, _, _, _⟩, b, _, _, _, _⟩ := S
  obtain ⟨⟨p', q', v', _, _, _, _, _, _, _⟩, b', _, _, _, _⟩ := S'
  simp only at hb hp hq hv
  subst hb hp hq hv
  rfl

/-- `T` is `S` after the change `x ↦ a + r x` of the first coordinate, with the speeds multiplied
by `r`. -/
structure IsMovedBy (S : Straightening P) (T : Straightening Q) (a r : ℝ) : Prop where
  pos : 0 < r
  card_eq : m = n
  moves : ∀ i s, T.moves.point (Fin.cast card_eq i) (s, 0) =
      (a + r * (S.moves.point i (s, 0)).1, (S.moves.point i (s, 0)).2) ∧
    T.moves.frame (Fin.cast card_eq i) (s, 0) =
      (r * (S.moves.frame i (s, 0)).1, (S.moves.frame i (s, 0)).2)
  speed : ∀ i, Q.speed (Fin.cast card_eq i) = r * P.speed i

/-- A change keeps the word. -/
theorem IsMovedBy.word_eq {S : Straightening P} {T : Straightening Q} {a r : ℝ}
    (h : S.IsMovedBy T a r) : T.word = S.word := by
  obtain rfl := h.card_eq
  have hb : T.base = (fun x => a + r * x) ∘ S.base := funext fun i => by
    have e := (h.moves i 0).1
    simp only [Fin.cast_eq_self] at e
    rw [(T.standard i 0 0 le_rfl).1, (S.standard i 0 0 le_rfl).1] at e
    exact congrArg Prod.fst e
  have hs : ∀ i, decide (Q.speed i < 0) = decide (P.speed i < 0) := fun i => by
    have e := h.speed i
    simp only [Fin.cast_eq_self] at e
    simp only [e, mul_neg_iff, h.pos, h.pos.le.not_gt, true_and, false_and, or_false]
  have hl : ∀ {j : ℕ} {R : PointConfig j} (U : Straightening R),
      U.word = lineWord U.base R.speed := fun U => by
    simp [word, lineWord, linePairs, List.map_map, comp_def]
  rw [hl, hl, hb, lineWord_comp fun x y hxy => by
    simpa using mul_lt_mul_of_pos_left hxy h.pos]
  simp only [lineWord, linePairs, hs]

variable (S : Straightening P) {a r : ℝ} (hr : 0 < r)
  (hS : ∀ i q, a + r * (S.moves.point i q).1 ∈ Ioo (0 : ℝ) 1)

/-- The moving points of the changed straightening, with the speeds of the changed
configuration. -/
def movedMoves : EndMoves m :=
  { S.moves.slid hr hS (w := fun _ => 1) contDiff_const fun _ => ⟨zero_le_one, le_rfl⟩ with
    speed := fun i _ => r * P.speed i
    speed_continuous := fun _ => continuous_const
    speed_ne := fun i _ => mul_ne_zero hr.ne' (P.speed_ne i) }

/-- The changed configuration. -/
def movedConfig : PointConfig m where
  point i := (S.movedMoves hr hS).point i (1, 0)
  frame i := (S.movedMoves hr hS).frame i (1, 0)
  speed i := r * P.speed i
  point_injective := (S.movedMoves hr hS).point_injective (1, 0)
  point_mem i := (S.movedMoves hr hS).point_mem i (1, 0)
  frame_ne i := (S.movedMoves hr hS).frame_ne i (1, 0)
  speed_ne i := mul_ne_zero hr.ne' (P.speed_ne i)

/-- The changed straightening. -/
def moved : Straightening (S.movedConfig hr hS) where
  moves := S.movedMoves hr hS
  base i := a + r * S.base i
  speed_eq _ _ := rfl
  still i s u u' := by
    simp only [movedMoves, EndMoves.slid, (S.still i s u u').1, (S.still i s u u').2, and_self]
  fixed i s u hs := by
    simp only [movedMoves, movedConfig, EndMoves.slid, (S.fixed i s u hs).1, (S.fixed i s u hs).2,
      (S.fixed i 1 0 le_rfl).1, (S.fixed i 1 0 le_rfl).2, and_self]
  standard i s u hs := by
    simp only [movedMoves, EndMoves.slid, (S.standard i s u hs).1, (S.standard i s u hs).2,
      slidePoint_one, slideSpread, sub_self, zero_mul, zero_add, div_one, mul_zero, and_self]

/-- It is the straightening after the change. -/
theorem isMovedBy_moved : S.IsMovedBy (S.moved hr hS) a r :=
  ⟨hr, rfl, fun i s => by
    simp [moved, movedMoves, EndMoves.slid, slidePoint_one, slideSpread], fun _ => rfl⟩

end Straightening

/-- The class of straightenings is that of others with the same moves at equal configurations. -/
theorem IsEndsClass.congr_moves {P₀ P₀' : PointConfig m} {P₁ P₁' : PointConfig n}
    {S₀ : Straightening P₀} {S₁ : Straightening P₁} {S₀' : Straightening P₀'}
    {S₁' : Straightening P₁'} (e₀ : P₀ = P₀') (e₁ : P₁ = P₁')
    (h₀ : ∀ i s, S₀.moves.point i (s, 0) = S₀'.moves.point i (s, 0) ∧
      S₀.moves.frame i (s, 0) = S₀'.moves.frame i (s, 0))
    (h₁ : ∀ i s, S₁.moves.point i (s, 0) = S₁'.moves.point i (s, 0) ∧
      S₁.moves.frame i (s, 0) = S₁'.moves.frame i (s, 0))
    {M : Set (EuclideanThree × ℝ)} {v ν : EuclideanThree × ℝ → EuclideanThree} {u : ℝ}
    {f : FramedHom S₀.word S₁.word} (hf : IsEndsClass M v ν S₀ S₁ u f) :
    ∃ f' : FramedHom S₀'.word S₁'.word, HEq f' f ∧ IsEndsClass M v ν S₀' S₁' u f' := by
  subst e₀ e₁
  obtain rfl := Straightening.eq_of_moves h₀
  obtain rfl := Straightening.eq_of_moves h₁
  exact ⟨f, .rfl, hf⟩

section Slide

variable {k : Fin 3 → ℕ} {l : ℕ} {σ : OrientedTangSimplex k l} {F G : BoxFrame σ.I}
  {p : ExtSimplex l} {i : Fin (k 2 + 1)} {P : PointConfig m}

/-- **Reading at a waiting place in another rectangle.**  Where a path waits at a place in a
rectangle that differs from a frame in the first direction alone, its curves are the lines over
the changed points, a tangent vector of height one gives the tangent field times the changed
speed, and the framing is changed. -/
theorem HasFrameConfig.reading (hP : HasFrameConfig σ F p i P) {D : PathChart l}
    (hD : IsPathChart σ.I D) {x : EuclideanThree} {u : ℝ} (hx : height x ∈ Ioo (-1 : ℝ) 2)
    (hl : D.level (u, height x) = middle (σ.I 2) i p) (hp : D.point (u, height x) = p)
    (hs : D.speed (u, height x) = 0)
    (h1 : D.left 1 (u, height x) = F.left 1 p ∧ D.width 1 (u, height x) = F.width 1 p) :
    ((x, u) ∈ chartFamily D σ.M ↔ ∃ j,
      (D.left 0 (u, height x) + D.width 0 (u, height x) * (toBox x).1 - F.left 0 p) /
        F.width 0 p = (P.point j).1 ∧ (toBox x).2.1 = (P.point j).2) ∧
    ∀ j, (D.left 0 (u, height x) + D.width 0 (u, height x) * (toBox x).1 - F.left 0 p) /
        F.width 0 p = (P.point j).1 → (toBox x).2.1 = (P.point j).2 →
      (∀ e : EuclideanThree, HigherBord.IsTangent (chartFamily D σ.M) (x, u) (e, 0) →
        height e = 1 → readTangent σ D (x, u) =
          (F.width 0 p / D.width 0 (u, height x) * P.speed j) • e) ∧
      readFraming σ D (x, u) = toBox.symm
        (F.width 0 p / D.width 0 (u, height x) * (P.frame j).1, (P.frame j).2, 0) := by
  set W := D.width 0 (u, height x)
  set W' := F.width 0 p
  have hW : 0 < W := hD.width_pos 0 _
  have hW' : 0 < W' := F.width_pos 0 p
  set z : EuclideanThree × ℝ :=
    (toBox.symm ((D.left 0 (u, height x) + W * (toBox x).1 - F.left 0 p) / W', (toBox x).2.1,
      height x), u)
  have hzh : height z.1 = height x := by simp [z, ← toBox_snd_snd]
  have c : ∀ y : EuclideanThree, toBox y = (y 0, y 1, y 2) := fun _ => rfl
  have hzc : z.1 0 = (D.left 0 (u, height x) + W * (toBox x).1 - F.left 0 p) / W' ∧
      z.1 1 = (toBox x).2.1 := ⟨rfl, rfl⟩
  have hx' : paramHeight (x, u) = (u, height x) := rfl
  have htot : boxTotal D (x, u) = boxTotal (restFramed F p i) z := by
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (by simp [boxTotal, restFramed, hx', hp]))
    obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) j
    · simp only [boxTotal, boxCoord, restFramed, hx', Matrix.cons_val_zero, hzc.1]
      rw [mul_div_cancel₀ _ hW'.ne']
      simp [W, show x 0 = (toBox x).1 from rfl]
    · simp [boxTotal, boxCoord, restFramed, hx', h1.1, h1.2, hzc.2,
        show x 1 = (toBox x).2.1 from rfl]
    · simp [boxTotal, boxCoord, restFramed, hx', hl]
  have hiff : (x, u) ∈ chartFamily D σ.M ↔ z ∈ chartFamily (restFramed F p i) σ.M := by
    simp only [chartFamily, mem_ofPred_eq, htot, hzh]
  have habove : ∀ j, z.1 = P.above j (height z.1) ↔
      (D.left 0 (u, height x) + W * (toBox x).1 - F.left 0 p) / W' = (P.point j).1 ∧
        (toBox x).2.1 = (P.point j).2 := fun j => by
    simp [z, PointConfig.above, Prod.ext_iff, ← toBox_snd_snd]
  refine ⟨(hiff.trans (hP.1 z (hzh ▸ hx))).trans (exists_congr habove), fun j hj hj' => ?_⟩
  have hj'' := (habove j).2 ⟨hj, hj'⟩
  have hz : z ∈ chartFamily (restFramed F p i) σ.M := (hP.1 z (hzh ▸ hx)).2 ⟨j, hj''⟩
  have hy := hiff.2 hz
  obtain ⟨ev, eν⟩ : readTangent σ (restFramed F p i) z = P.speed j • toBox.symm (0, 0, 1) ∧
      readFraming σ (restFramed F p i) z = toBox.symm ((P.frame j).1, (P.frame j).2, 0) :=
    hP.2 z hz (hzh ▸ hx) j hj''
  have hrest : IsPathChart σ.I (restFramed F p i) := by
    have := (isReading_framedPlace (F := F) (p := p) (q := p) (le_refl i)).rest₀
    rw [framedPlace_rest.1] at this
    exact this.toIsPathChart
  have hr := isNormalRows_tangleRows σ
  have hrow : ∀ a, chartRow D (tangleRows σ) (x, u) a = fun b =>
      (![W / W', 1, 1] : Fin 3 → ℝ) b *
        chartRow (restFramed F p i) (tangleRows σ) z a b := fun a => funext fun b => by
    obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) b <;>
      simp [chartRow, htot, pathFactor, restFramed, hx', hs, h1.2]
    field_simp
    rfl
  have hz2 : ∀ a, chartRow (restFramed F p i) (tangleRows σ) z a 2 = 0 := fun a => by
    simp [chartRow, pathFactor, restFramed]
  refine ⟨fun e he he1 => ?_, ?_⟩
  · have h := ((hrest.isCurveFamily rfl).unitTangent_spec (hr.orientsFibres hrest rfl) hz).2
    change rowCovector (restFramed F p i) (tangleRows σ) z
      (readTangent σ (restFramed F p i) z) = 1 at h
    rw [ev] at h
    refine ((hD.isCurveFamily rfl).eq_unitTangent (hr.orientsFibres hD rfl) hy
      (fun c' H hH => ?_) ?_).symm
    · rw [show (((W' / W * P.speed j) • e, 0) : EuclideanThree × ℝ) =
        (W' / W * P.speed j) • (e, 0) by simp, map_smul, he c' H hH, smul_zero]
    · have e2 : e 2 = 1 := he1
      simp only [rowCovector, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_three, cross_apply, hrow, map_smul, smul_eq_mul] at h ⊢
      simp [hz2, e2, toBox] at h ⊢
      field_simp
      linear_combination h
  · refine Eq.trans ?_ (congrArg (boxScale (W' / W) 1) eν) |>.trans
      (toBox.injective (by simp [toBox_boxScale]))
    rw [← scaleCoords_one (boxScale (W' / W) 1 (readFraming σ (restFramed F p i) z))]
    refine PiLp.ext fun b => ?_
    simp only [readFraming, rowFraming, hrow]
    obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) b <;>
      simp [scaleCoords_apply, boxScale, toBox, cross_apply, dotProduct, Fin.sum_univ_three, hz2]
    all_goals field_simp
    all_goals rfl

/-- A slide whose shares pass through a smooth transition is a slide. -/
theorem slidesFrame_of_transitionSlide {a b : ℕ} {P₀ : PointConfig a} {P₁ : PointConfig b}
    {S₀ : Straightening P₀} {S₁ : Straightening P₁} {f : FramedHom S₀.word S₁.word}
    (h : ReadsAs σ (framedSweep σ.I F G
      (fun z => Real.smoothTransition (step (fun _ => 8) (fun _ => 5 / 2) z))
      (fun _ => i) (fun _ => p) fun _ _ => 0) S₀ S₁ 0 f) :
    SlidesFrame σ F G p i S₀ S₁ f := by
  set st := Real.smoothTransition
  have hst0 : st 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hst1 : st 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hst : ∀ t, st t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  set s₀ := step (fun _ => 8) fun _ => 5 / 2
  have hs₀ : ∀ z, s₀ z ∈ Icc (0 : ℝ) 1 := step_mem _ _
  have hE' : IsReading σ.I (framedSweep σ.I F G
      (fun z => (1 - st z.1) * st (s₀ z) + st z.1 * s₀ z)
      (fun _ => i) (fun _ => p) fun _ _ => 0) := by
    refine (isSweep_const p i).isReading_framed F G
      (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
        (Real.smoothTransition.contDiff.comp isWindow_move.smooth_step.1)).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).mul isWindow_move.smooth_step.1))
      (fun z => convex_Icc (0 : ℝ) 1 (hst _) (hs₀ z) (sub_nonneg.2 (hst z.1).2) (hst z.1).1
        (sub_add_cancel 1 (st z.1)))
      (fun j z h => absurd (by simp) h) (fun u t ht => ?_) fun u t ht => ?_
    · simp only [s₀, (isWindow_move.step_before ht.le).2, hst0,
        (isWindow_move.step_before (u := 0) (t := 0) (by norm_num)).2]
      simp
    · simp only [s₀, (isWindow_move.step_after ht.le).2, hst1,
        (isWindow_move.step_after (u := 0) (t := 1) (by norm_num)).2]
      simp
  have h1 := (h.congr_slice (u' := 0) hE' fun t => by
    simp [framedSweep, sweep, s₀, hst0]).of_family
  exact h1.congr_slice (u' := 0) isReading_frameSlide fun t => by
    simp [frameSlide, framedSweep, sweep, s₀, hst1, step, lineTime]

variable {Q : PointConfig n} {S : Straightening P} {T : Straightening Q}

/-- **Slides that carry a straightening.**  If `T` is `S` changed by the change of coordinates
from `F` to `G`, the slide from `F` to `G` is read between them with the class of the identity. -/
theorem Straightening.IsMovedBy.exists_slidesFrame {a r : ℝ} (h : S.IsMovedBy T a r)
    (hP : HasFrameConfig σ F p i P) (hleft : F.left 0 p = G.left 0 p + a * G.width 0 p)
    (hwidth : F.width 0 p = r * G.width 0 p)
    (hone : F.left 1 p = G.left 1 p ∧ F.width 1 p = G.width 1 p) :
    ∃ f : FramedHom S.word T.word, SlidesFrame σ F G p i S T f ∧
      HEq f (FramedHom.strands S.word) := by
  obtain rfl := h.card_eq
  have hr := h.pos
  have hTp : ∀ j s, T.moves.point j (s, 0) =
      (a + r * (S.moves.point j (s, 0)).1, (S.moves.point j (s, 0)).2) ∧
      T.moves.frame j (s, 0) =
        (r * (S.moves.frame j (s, 0)).1, (S.moves.frame j (s, 0)).2) := fun j s => by
    simpa using h.moves j s
  have hQ : ∀ j, Q.point j = (a + r * (P.point j).1, (P.point j).2) ∧
      Q.frame j = (r * (P.frame j).1, (P.frame j).2) ∧ Q.speed j = r * P.speed j := fun j => by
    obtain ⟨e1, e2⟩ := hTp j 1
    rw [(T.fixed j 1 0 le_rfl).1, (S.fixed j 1 0 le_rfl).1] at e1
    rw [(T.fixed j 1 0 le_rfl).2, (S.fixed j 1 0 le_rfl).2] at e2
    exact ⟨e1, e2, by simpa using h.speed j⟩
  have hS : ∀ j q, a + r * (S.moves.point j q).1 ∈ Ioo (0 : ℝ) 1 := fun j q => by
    have := (T.moves.point_mem j (q.1, 0)).1
    rwa [(hTp j q.1).1, ← (S.still j q.1 q.2 0).1] at this
  have hP' : ∀ j (q : ℝ × ℝ), a + r * (P.still.point j q).1 ∈ Ioo (0 : ℝ) 1 := fun j _ => by
    have := hS j (1, 0)
    rwa [(S.fixed j 1 0 le_rfl).1] at this
  set st := Real.smoothTransition
  set e : ℝ → ℝ := fun t => step (fun _ => 8) (fun _ => 5 / 2) (0, t)
  have he : ContDiff ℝ ∞ e :=
    isWindow_move.smooth_step.1.comp (contDiff_const.prodMk contDiff_id)
  have he₀ : ∀ t < 1 / 4, e t = 0 := fun t ht => (isWindow_move.step_before ht.le).2
  have he₁ : ∀ t, 3 / 4 < t → e t = 1 := fun t ht => (isWindow_move.step_after ht.le).2
  have hst0 : st 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hst1 : st 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hst : ∀ t, st t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hsnd : ContDiff ℝ ∞ fun q : ℝ × ℝ => st q.2 :=
    Real.smoothTransition.contDiff.comp contDiff_snd
  have hfst : ContDiff ℝ ∞ fun q : ℝ × ℝ => st (e q.1) :=
    (Real.smoothTransition.contDiff.comp he).comp contDiff_fst
  set Φ := P.still.slid hr hP' hsnd fun q => hst q.2
  set Θ := S.moves.slid hr hS hsnd fun q => hst q.2
  set K := P.still.slid hr hP' hfst fun q => hst (e q.1)
  -- the configuration at the end with the speeds at the start
  let P' : PointConfig m := { Q with speed := P.speed, speed_ne := P.speed_ne }
  let T' : Straightening P' :=
    { moves := { T.moves with
        speed := fun j _ => P.speed j
        speed_continuous := fun _ => continuous_const
        speed_ne := fun j _ => P.speed_ne j }
      base := T.base
      speed_eq := fun _ _ => rfl
      still := T.still
      fixed := T.fixed
      standard := T.standard }
  have hΦ : IsMotion Φ P P' :=
    ⟨fun _ _ _ _ => ⟨rfl, rfl⟩,
      fun j t => by
        simp [Φ, EndMoves.slid, PointConfig.still, hst0, slidePoint_zero hr, slideSpread,
          hr.ne'],
      fun j t => by
        simp [Φ, EndMoves.slid, PointConfig.still, P', hst1, slidePoint_one, slideSpread,
          (hQ j).1, (hQ j).2.1],
      fun _ => rfl, fun _ => rfl⟩
  -- the lines of the motion
  have hK : ∀ j t u, (t < 1 / 4 → K.point j (t, u) = P.point j ∧ K.frame j (t, u) = P.frame j) ∧
      (3 / 4 < t → K.point j (t, u) = P'.point j ∧ K.frame j (t, u) = P'.frame j) := by
    refine fun j t u => ⟨fun ht => ?_, fun ht => ?_⟩
    · simp [K, EndMoves.slid, PointConfig.still, he₀ t ht, hst0, slidePoint_zero hr, slideSpread,
        hr.ne']
    · simp [K, EndMoves.slid, PointConfig.still, P', he₁ t ht, hst1, slidePoint_one, slideSpread,
        (hQ j).1, (hQ j).2.1]
  set N := K.graphSet (Ioo (-1) 2)
  have hmemN : ∀ y : EuclideanThree × ℝ, height y.1 ∈ Ioo (-1 : ℝ) 2 →
      (y ∈ N ↔ ∃ j, y = K.lift j (height y.1, y.2)) := fun y hy => and_iff_right hy
  have along : ∀ {J : Set ℝ} (R : PointConfig m), IsOpen J → J ⊆ Ioo (-1) 2 →
      (∀ j, ∀ t ∈ J, ∀ u, K.point j (t, u) = R.point j ∧ K.frame j (t, u) = R.frame j) →
      R.speed = P.speed → R.IsAlong J N (K.field K.velocity) (K.field K.normalVector) := by
    intro J R hJ hJ' hR hs
    have hl : ∀ j t u, t ∈ J → K.lift j (t, u) = (R.above j t, u) := fun j t u ht => by
      simp only [EndMoves.lift, PointConfig.above, (hR j t ht u).1]
    refine ⟨fun y hy => (hmemN y (hJ' hy)).trans (exists_congr fun j => by
      rw [hl j _ _ hy]
      exact ⟨congrArg Prod.fst, fun e => Prod.ext e rfl⟩), fun y _ hh j hj => ?_⟩
    have hy' : y = K.lift j (height y.1, y.2) := by rw [hl j _ _ hh]; exact Prod.ext hj rfl
    constructor <;> conv_lhs => rw [hy', EndMoves.field_lift]
    · have hd := (K.hasDerivAt_point j (height y.1) y.2).congr_of_eventuallyEq
        (eventually_of_mem (hJ.mem_nhds hh) fun t ht => (hR j t ht y.2).1.symm)
      simp only [EndMoves.velocity, hd.unique (hasDerivAt_const _ (R.point j)), Prod.fst_zero,
        Prod.snd_zero, hs]
      rfl
    · simp only [EndMoves.normalVector, (hR j _ hh y.2).2]
  have hN : IsEnded N (K.field K.velocity) (K.field K.normalVector) P P' :=
    ⟨K.isRawFamily,
      along P isOpen_Ioo (Ioo_subset_Ioo le_rfl (by norm_num))
        (fun j t ht u => (hK j t u).1 ht.2) rfl,
      along P' isOpen_Ioo (Ioo_subset_Ioo (by norm_num) le_rfl)
        (fun j t ht u => (hK j t u).2 ht.1) rfl⟩
  obtain ⟨f₀, hf₀⟩ := hN.exists_isEndsClass S T' (u := 0) (by simp)
  have hgraph := EndMoves.congr_slice (Γ := K) (Γ' := Φ.along e he) (u := 0) (u' := 1)
    (fun j t => by simp [K, Φ, EndMoves.along, EndMoves.slid, PointConfig.still]) fun _ => rfl
  have h₀ : HEq f₀ (FramedHom.strands S.word) := by
    refine hf₀.eq_strands_of_motion (Θ := Θ) hΦ (fun _ _ => rfl) (fun j s w hs => ?_)
      (fun j s w hs => ?_) (fun j w => S.speed_eq j w) (fun j s => ?_) (fun j s => ?_) he he₀ he₁
      (fun x _ => (EndMoves.graph_congr hgraph x).1) fun x hx _ => ?_
    · simp [Θ, Φ, EndMoves.slid, PointConfig.still, (S.fixed j s w hs).1, (S.fixed j s w hs).2]
    · simp [Θ, EndMoves.slid, slidePoint, (S.standard j s w hs).1, (S.standard j s w hs).2]
    · simp [Θ, EndMoves.slid, hst0, slidePoint_zero hr, slideSpread, hr.ne']
    · obtain ⟨e1, e2⟩ := hTp j s
      obtain ⟨e3, e4⟩ := S.still j s 1 0
      simp [Θ, T', EndMoves.slid, hst1, slidePoint_one, slideSpread, e1, e2, e3, e4]
    · obtain ⟨e1, e2⟩ := (EndMoves.graph_congr hgraph x).2 hx
      exact ⟨⟨1, one_pos, by rw [one_smul]; exact e1.symm⟩,
        0, by rw [zero_smul, add_zero]; exact e2.symm⟩
  -- the true speeds
  set g : ℝ → ℝ := fun t => r / slideSpread r (st (e t))
  have hgd : ∀ t, 0 < slideSpread r (st (e t)) := fun t => slideSpread_pos hr (hst _)
  have hgc : Continuous g := continuous_const.div (((continuous_const.sub
    (Real.smoothTransition.continuous.comp he.continuous)).mul continuous_const).add
      (Real.smoothTransition.continuous.comp he.continuous)) fun t => (hgd t).ne'
  have hg₀ : ∀ t ≤ 1 / 4, g t = 1 := fun t ht => by
    simp [g, e, (isWindow_move.step_before ht).2, hst0, slideSpread, hr.ne']
  have hg₁ : ∀ t, 3 / 4 ≤ t → g t = r := fun t ht => by
    simp [g, e, (isWindow_move.step_after ht).2, hst1, slideSpread]
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : FramedHom (S.rescale (c := 1) one_pos).word (T'.rescale hr).word,
      HEq f₁ f₀ :=
    ⟨cast (by rw [Straightening.word_rescale, Straightening.word_rescale]) f₀, cast_heq _ _⟩
  have eP : P.rescale (c := 1) one_pos = P := by cases P; simp [PointConfig.rescale]
  have eQ : P'.rescale hr = Q := by
    have hQs : Q.speed = fun j => r * P.speed j := funext fun j => (hQ j).2.2
    cases Q
    simp only at hQs
    simp only [PointConfig.rescale, P', hQs]
  obtain ⟨f₂, hf₂, hN₂⟩ := (hf₀.rescale hgc (fun t => div_pos hr (hgd t)) one_pos hr hg₀ hg₁
    hf₁).congr_moves (S₀' := S) (S₁' := T) eP eQ
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
  -- the slide
  have hD : IsReading σ.I (framedSweep σ.I F G (fun z => st (step (fun _ => 8) (fun _ => 5 / 2) z))
      (fun _ => i) (fun _ => p) fun _ _ => 0) := by
    refine (isSweep_const p i).isReading_framed F G
      (Real.smoothTransition.contDiff.comp isWindow_move.smooth_step.1) (fun z => hst _)
      (fun j z h => absurd (by simp) h) (fun u t ht => ?_) fun u t ht => ?_
    · rw [(isWindow_move.step_before ht.le).2,
        (isWindow_move.step_before (u := 0) (t := 0) (by norm_num)).2]
    · rw [(isWindow_move.step_after ht.le).2,
        (isWindow_move.step_after (u := 0) (t := 1) (by norm_num)).2]
  set D := framedSweep σ.I F G (fun z => st (step (fun _ => 8) (fun _ => 5 / 2) z))
      (fun _ => i) (fun _ => p) fun _ _ => 0
  have he' : ∀ u t, step (fun _ => 8) (fun _ => 5 / 2) (u, t) = e t := fun _ _ => rfl
  have hgW : ∀ u t, D.width 0 (u, t) = G.width 0 p * slideSpread r (st (e t)) ∧
      D.left 0 (u, t) = F.left 0 p - st (e t) * (a * G.width 0 p) := fun u t => by
    simp only [D, framedSweep, slideSpread, he', hleft, hwidth]
    constructor <;> ring
  have hlift : ∀ (x : EuclideanThree) (u : ℝ) (j : Fin m),
      (x, u) = K.lift j (height x, u) ↔
        (D.left 0 (u, height x) + D.width 0 (u, height x) * (toBox x).1 - F.left 0 p) /
          F.width 0 p = (P.point j).1 ∧ (toBox x).2.1 = (P.point j).2 := by
    intro x u j
    obtain ⟨eW, eL⟩ := hgW u (height x)
    have hG := G.width_pos 0 p
    have hd := hgd (height x)
    set d := slideSpread r (st (e (height x)))
    rw [eW, eL, hwidth,
      show (F.left 0 p - st (e (height x)) * (a * G.width 0 p) + G.width 0 p * d * (toBox x).1 -
          F.left 0 p) / (r * G.width 0 p) = (P.point j).1 ↔
          (toBox x).1 = (st (e (height x)) * a + r * (P.point j).1) / d from by
        rw [div_eq_iff (mul_pos hr hG).ne', eq_div_iff hd.ne']
        constructor <;> intro h'
        · exact mul_left_cancel₀ hG.ne' (by linear_combination h')
        · linear_combination G.width 0 p * h']
    simp [K, d, EndMoves.lift, EndMoves.slid, PointConfig.still, slidePoint,
      ← toBox.injective.eq_iff, Prod.ext_iff, toBox_snd_snd]
  have hmem : ∀ (x : EuclideanThree) (u : ℝ), height x ∈ Ioo (-1 : ℝ) 2 →
      ((x, u) ∈ chartFamily D σ.M ↔ (x, u) ∈ N) := fun x u hx =>
    (((hP.reading hD.toIsPathChart (x := x) (u := u) hx (by simp [D, framedSweep, sweep]) rfl
        (by simp [D, framedSweep, sweep])
        (by simp only [D, framedSweep, hone.1, hone.2]; constructor <;> ring)).1).trans
      (exists_congr fun j => (hlift x u j).symm)).trans (hmemN (x, u) hx).symm
  have hM : chartFamily D σ.M = N := Set.ext fun y =>
    ⟨fun hy => (hmem y.1 y.2 hy.2).1 hy, fun hy => (hmem y.1 y.2 hy.1).2 hy⟩
  have hfields : ∀ y ∈ N, readTangent σ D y = g (height y.1) • K.field K.velocity y ∧
      readFraming σ D y = K.field K.normalVector y := by
    rintro ⟨x, u⟩ hy
    obtain ⟨j, hj⟩ := hy.2
    obtain ⟨h1, h2⟩ := (hlift x u j).1 hj
    obtain ⟨hv, hν⟩ := (hP.reading hD.toIsPathChart (x := x) (u := u) hy.1
      (by simp [D, framedSweep, sweep]) rfl (by simp [D, framedSweep, sweep])
      (by simp only [D, framedSweep, hone.1, hone.2]; constructor <;> ring)).2 j h1 h2
    have hspeed : F.width 0 p / D.width 0 (u, height x) = g (height x) := by
      rw [(hgW u (height x)).1, hwidth, mul_comm r,
        mul_div_mul_left _ _ (G.width_pos 0 p).ne']
    rw [hspeed] at hv hν
    simp only at hj ⊢
    constructor
    · have hvel : height ((P.speed j)⁻¹ • K.field K.velocity (x, u)) = 1 := by
        rw [hj, EndMoves.field_lift, map_smul, ← toBox_snd_snd]
        simp [EndMoves.velocity, K, EndMoves.slid, PointConfig.still, P.speed_ne j]
      have ht : HigherBord.IsTangent (chartFamily D σ.M) (x, u)
          ((P.speed j)⁻¹ • K.field K.velocity (x, u), 0) := by
        intro c' H hH
        have e0 : (((P.speed j)⁻¹ • K.field K.velocity (x, u), 0) : EuclideanThree × ℝ) =
            (P.speed j)⁻¹ • (K.field K.velocity (x, u), 0) := by simp
        rw [e0, map_smul, (K.isRawFamily.tangent.2 (x, u) hy).2 c' H
          (show IsLocalEquation N _ H from hM ▸ hH), smul_zero]
      rw [hv _ ht hvel, smul_smul, mul_assoc, mul_inv_cancel₀ (P.speed_ne j), mul_one]
    · rw [hν, hj, EndMoves.field_lift]
      simp [EndMoves.normalVector, K, EndMoves.slid, PointConfig.still, g]
  have transfer : ∀ {j : ℕ} {R : PointConfig j} {J : Set ℝ},
      R.IsAlong J N (fun y => g (height y.1) • K.field K.velocity y) (K.field K.normalVector) →
      R.IsAlong J (chartFamily D σ.M) (readTangent σ D) (readFraming σ D) := by
    intro j R J hR
    rw [hM]
    refine ⟨hR.1, fun y hy hh b hb => ?_⟩
    rw [(hfields y hy).1, (hfields y hy).2]
    exact hR.2 y hy hh b hb
  have hE : IsEnded (chartFamily D σ.M) (readTangent σ D) (readFraming σ D) P Q :=
    ⟨(isNormalRows_tangleRows σ).isRawFamily hD.toIsPathChart rfl, transfer hN₂.1.along₀,
      transfer hN₂.1.along₁⟩
  have hslide : ReadsAs σ D S T 0 f₂ :=
    ⟨hD, hN₂.congr_mod hE (fun x _ => by rw [hM])
      (fun x hx _ => ⟨1, one_pos, by rw [one_smul]; exact (hfields _ hx).1⟩)
      fun x hx _ => ⟨0, by rw [zero_smul, add_zero]; exact (hfields _ hx).2⟩⟩
  exact ⟨f₂, slidesFrame_of_transitionSlide hslide, hf₂.trans (hf₁.trans h₀)⟩

end Slide

end HigherFusion.Ribbon

end
