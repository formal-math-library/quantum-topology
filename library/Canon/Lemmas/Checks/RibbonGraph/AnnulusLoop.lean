/-
Ribbons that go around an annulus: the skein category of the annulus sees the double braidings.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.Soundness
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.TimedTracks
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.TurnLaws
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.PointedTwoPow

/-!
# The skein category of an annulus

A ribbon of colour `a` goes once around an annulus in the plane, from a point of the annulus to
itself.  A vertical ribbon of colour `b` through the hole of the annulus turns it into a diagram
over the plane, whose value is the double braiding of `a` and `b`.  So the skein category of the
annulus, unlike the one of the disc, is not the ribbon category of the colours: an equation between
the powers of this ribbon holds for the double braidings of `a` with all colours.  Over the pointed
category of the bicharacter `2 ^ (m n)` on the integers, the ribbon of degree `1` satisfies no
polynomial equation.

## Main statements

* `Checks.AnnulusLoop.frameTrack_turnPath_comp_fuse`: one turn of a point about another is the
  double braiding.
* `Checks.AnnulusLoop.exists_diagram`: the ribbon that goes once around the annulus.
* `Checks.AnnulusLoop.throughHole_map_homMk_comp_fuse`: with a ribbon through the hole, it is the
  double braiding.
* `Checks.AnnulusLoop.aeval_braiding_eq_zero`: a polynomial equation for the ribbon holds for the
  double braidings.
* `Checks.AnnulusLoop.exists_transcendental`: a ribbon that satisfies no polynomial equation.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace Checks.AnnulusLoop

open RibbonGraphB RibbonGraphB.SkeinCat TensorCat

/-- Two framed points in a row: both on the line of first coordinate `1 / 2`, framed to the right,
the first below the second. -/
structure IsRow (p : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ)) : Prop where
  fst_eq : ∀ i, (p i).1.1 = 1 / 2
  right : ∀ i, (p i).2.2 = 0 ∧ 0 < (p i).2.1
  lt : (p 0).1.2 < (p 1).1.2

/-- The straight motion from one row to another. -/
def rowMove (p q : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ)) (i : Fin 2) (t : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (1 - smoothStep (1 / 3) (2 / 3) t) • p i + smoothStep (1 / 3) (2 / 3) t • q i

variable {p q : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ)}

/-- The straight motion stays at its start up to the time `1 / 3`. -/
theorem rowMove_of_le (i : Fin 2) {t : ℝ} (ht : t ≤ 1 / 3) : rowMove p q i t = p i := by
  rw [rowMove, smoothStep_of_le (by norm_num) ht]
  simp

/-- The straight motion stays at its end from the time `2 / 3`. -/
theorem rowMove_of_ge (i : Fin 2) {t : ℝ} (ht : 2 / 3 ≤ t) : rowMove p q i t = q i := by
  rw [rowMove, smoothStep_of_ge (by norm_num) ht]
  simp

/-- The straight motion between two rows is a motion in a row. -/
theorem isRowPath_rowMove (hp : IsRow p) (hq : IsRow q) : IsRowPath (rowMove p q) := by
  refine IsRowPath.mk' (fun i => ((contDiff_const.sub (contDiff_smoothStep _ _)).smul
    contDiff_const).add ((contDiff_smoothStep _ _).smul contDiff_const)) (fun i => ?_) (fun i => ?_)
    (fun t _ i => ?_) (fun t _ i => ?_) fun t _ => ?_
  · filter_upwards [eventually_le_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
    rw [rowMove_of_le i ht, rowMove_of_le i (by norm_num)]
  · filter_upwards [eventually_ge_nhds (show (2 / 3 : ℝ) < 1 by norm_num)] with t ht
    rw [rowMove_of_ge i ht, rowMove_of_ge i (by norm_num)]
  · simp [rowMove, hp.fst_eq i, hq.fst_eq i]
    ring
  · refine ⟨by simp [rowMove, (hp.right i).1, (hq.right i).1], ?_⟩
    exact convex_Ioi (0 : ℝ) (hp.right i).2 (hq.right i).2
      (sub_nonneg.2 (smoothStep_le_one _ _ t)) (smoothStep_nonneg _ _ t) (sub_add_cancel _ _)
  · intro i j hij
    match i, j with
    | 0, 1 =>
      have h := convex_Ioi (0 : ℝ) (sub_pos.2 hp.lt) (sub_pos.2 hq.lt)
        (sub_nonneg.2 (smoothStep_le_one (1 / 3) (2 / 3) t)) (smoothStep_nonneg _ _ t)
        (sub_add_cancel _ _)
      simp [rowMove] at h ⊢
      linarith
    | 0, 0 | 1, 0 | 1, 1 => exact absurd hij (by decide)

/-- The framed points at the planes of a pair form a row. -/
theorem isRow_pairFrame : IsRow pairFrame where
  fst_eq i := (pairFrame_row i).1
  right i := (pairFrame_row i).2
  lt := strictMono_pairFrame (by decide)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}

/-- The identity of two points in a row is the track of a motion in a row. -/
theorem isRowTrack_id_of_isRow (hp : IsRow p) (a b : C) (hA : A.pts = framedPoints p ![a, b]) :
    IsRowTrack k θ (𝟙 (obj k θ A)) := by
  have hx : IsRowPath (rowMove p p) := isRowPath_rowMove hp hp
  have hc : ∀ i t, rowMove p p i t = p i := fun i t => by
    rw [rowMove, ← add_smul, sub_add_cancel, one_smul]
  have h0 : ∀ t, A.pts = framedPoints (rowMove p p · t) ![a, b] := fun t => by
    simpa only [hc] using hA
  exact ⟨2, _, ![a, b], hx, h0 0, h0 1, (frameTrack_eq_id k θ hx.isFramePath (h0 0) (h0 1)
    fun i t _ => Eventually.of_forall fun s => by simp only [hc]).symm⟩

/-- The straight motion from one row of two points to another, as a morphism. -/
def move (hp : IsRow p) (hq : IsRow q) (a b : C) (hA : A.pts = framedPoints p ![a, b])
    (hB : B.pts = framedPoints q ![a, b]) : obj k θ A ⟶ obj k θ B :=
  frameTrack k θ (isRowPath_rowMove hp hq).isFramePath
    (by simpa only [rowMove_of_le _ (show (0 : ℝ) ≤ 1 / 3 by norm_num)] using hA)
    (by simpa only [rowMove_of_ge _ (show (2 / 3 : ℝ) ≤ 1 by norm_num)] using hB)

/-- It is the track of a motion in a row. -/
theorem isRowTrack_move (hp : IsRow p) (hq : IsRow q) (a b : C)
    (hA : A.pts = framedPoints p ![a, b]) (hB : B.pts = framedPoints q ![a, b]) :
    IsRowTrack k θ (move k θ hp hq a b hA hB) :=
  ⟨2, _, ![a, b], isRowPath_rowMove hp hq, _, _, rfl⟩

/-- Two points in a row are isomorphic to the same two points in any other row. -/
def moveIso (hp : IsRow p) (hq : IsRow q) (a b : C) (hA : A.pts = framedPoints p ![a, b])
    (hB : B.pts = framedPoints q ![a, b]) : obj k θ A ≅ obj k θ B where
  hom := move k θ hp hq a b hA hB
  inv := move k θ hq hp a b hB hA
  hom_inv_id := ((isRowTrack_move k θ hp hq a b hA hB).comp
    (isRowTrack_move k θ hq hp a b hB hA)).unique (isRowTrack_id_of_isRow k θ hp a b hA)
  inv_hom_id := ((isRowTrack_move k θ hq hp a b hB hA).comp
    (isRowTrack_move k θ hp hq a b hA hB)).unique (isRowTrack_id_of_isRow k θ hq a b hB)

variable (hθ : TensorCat.IsRibbon θ)

/-- Two points in a row move to the points of the planes of a pair. -/
def toPair (hp : IsRow p) (a b : C) (hA : A.pts = framedPoints p ![a, b]) :
    obj k θ A ≅ (pairJuxtapose k θ).obj ![rowObj k θ (pointRow a), rowObj k θ (pointRow b)] :=
  moveIso k θ hp isRow_pairFrame a b hA (pts_pairJuxtapose_points k θ a b)

/-- Two points in a row fuse to one point of the tensor product of their colours. -/
def fuse (hp : IsRow p) (a b : C) (hA : A.pts = framedPoints p ![a, b]) :
    obj k θ A ≅ (pointCoupon k θ hθ).obj (a ⊗ b) :=
  toPair k θ hp a b hA ≪≫ fork k θ hθ a b

/-- The colours of two exchanged points. -/
theorem framedPoints_swap (q : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ)) {C : Type u} (a b : C) :
    framedPoints (fun i => q (Equiv.swap (0 : Fin 2) 1 i)) ![a, b] = framedPoints q ![b, a] :=
  (congrArg (framedPoints (q ∘ Equiv.swap (0 : Fin 2) 1)) (show ![a, b] = ![b, a] ∘
    Equiv.swap (0 : Fin 2) 1 from funext fun i => match i with | 0 => rfl | 1 => rfl)).trans
    (framedPoints_comp_equiv (Equiv.swap (0 : Fin 2) 1) q ![b, a])

/-- A detour through an isomorphic object. -/
theorem hom_comp_inv_comp {D : Type*} [Category D] {P Q R S T : D} (e : P ≅ Q) (x : P ⟶ R)
    (f : R ⟶ S) (g : S ⟶ T) : e.hom ≫ ((e.inv ≫ x) ≫ f) ≫ g = x ≫ f ≫ g := by
  simp

/-- **Two points that exchange their places**, the first in front of the second, fuse to the
braiding. -/
theorem fuse_braiding (hp : IsRow p) (hq : IsRow q) (a b : C)
    {x : Fin 2 → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : IsCrossPath x) (h0 : ∀ i, x i 0 = p i)
    (h1 : ∀ i, x i 1 = q (Equiv.swap (0 : Fin 2) 1 i)) (hA : A.pts = framedPoints (x · 0) ![a, b])
    (hB : B.pts = framedPoints (x · 1) ![a, b]) (hA' : A.pts = framedPoints p ![a, b])
    (hB' : B.pts = framedPoints q ![b, a]) :
    (fuse k θ hθ hp a b hA').hom ≫ (pointCoupon k θ hθ).map (β_ a b).hom =
      frameTrack k θ hx.isFramePath hA hB ≫ (fuse k θ hθ hq b a hB').hom := by
  have hr₁ := isRowPath_rowMove isRow_pairFrame hp
  have hr₂ := isRowPath_rowMove hq isRow_pairFrame
  have hm₂ := hr₂.isCrossPath (Equiv.swap (0 : Fin 2) 1)
  have e₁ : ∀ i, rowMove pairFrame p i 1 = x i 0 := fun i => by
    rw [h0, rowMove_of_ge _ (by norm_num)]
  have e₂ : ∀ i, framePathTrans (rowMove pairFrame p) x i 1 =
      rowMove q pairFrame (Equiv.swap (0 : Fin 2) 1 i) 0 := fun i => by
    rw [framePathTrans_one, h1, rowMove_of_le _ (by norm_num)]
  have hz₁ : IsCrossPath (framePathTrans (rowMove pairFrame p) x) :=
    (hr₁.isCrossPath (Equiv.refl _)).trans hx e₁
  have hz := hz₁.trans hm₂ e₂
  have z0 : ∀ i, framePathTrans (framePathTrans (rowMove pairFrame p) x)
      (fun i => rowMove q pairFrame (Equiv.swap (0 : Fin 2) 1 i)) i 0 = pairFrame i := fun i => by
    rw [framePathTrans_zero, framePathTrans_zero, rowMove_of_le _ (by norm_num)]
  have z1 : ∀ i, framePathTrans (framePathTrans (rowMove pairFrame p) x)
      (fun i => rowMove q pairFrame (Equiv.swap (0 : Fin 2) 1 i)) i 1 =
        pairFrame (Equiv.swap (0 : Fin 2) 1 i) := fun i => by
    rw [framePathTrans_one, rowMove_of_ge _ (by norm_num)]
  have hP := pts_pairJuxtapose_points k θ a b
  have hP' := pts_pairJuxtapose_points_swap k θ a b
  have hA₁ : A.pts = framedPoints (rowMove pairFrame p · 1) ![a, b] := by
    simpa only [e₁] using hA
  have hP₁ : (boundary k θ ((pairJuxtapose k θ).obj
      ![rowObj k θ (pointRow a), rowObj k θ (pointRow b)])).pts =
        framedPoints (rowMove pairFrame p · 0) ![a, b] := by
    simpa only [rowMove_of_le _ (show (0 : ℝ) ≤ 1 / 3 by norm_num)] using hP
  have hB₁ : B.pts = framedPoints (framePathTrans (rowMove pairFrame p) x · 1) ![a, b] := by
    simpa only [framePathTrans_one] using hB
  have hB₂ : B.pts = framedPoints
      (fun i => rowMove q pairFrame (Equiv.swap (0 : Fin 2) 1 i) 0) ![a, b] := by
    simpa only [e₂] using hB₁
  have hP₂ : (boundary k θ ((pairJuxtapose k θ).obj
      ![rowObj k θ (pointRow b), rowObj k θ (pointRow a)])).pts = framedPoints
        (fun i => rowMove q pairFrame (Equiv.swap (0 : Fin 2) 1 i) 1) ![a, b] := by
    simpa only [rowMove_of_ge _ (show (2 / 3 : ℝ) ≤ 1 by norm_num)] using hP'
  have t₁ := frameTrack_trans (k := k) (θ := θ) hr₁.isFramePath hx.isFramePath e₁ hP₁ hA₁ hA hB
    (by simpa only [framePathTrans_zero] using hP₁) hB₁
  have t₂ := frameTrack_trans (k := k) (θ := θ) hz₁.isFramePath hm₂.isFramePath e₂
    (by simpa only [framePathTrans_zero] using hP₁) hB₁ hB₂ hP₂
    (by simpa only [z0] using hP) (by simpa only [z1] using hP')
  have key := fork_braiding k θ hθ a b hz z0 z1 (by simpa only [z0] using hP)
    (by simpa only [z1] using hP')
  have m₁ : frameTrack k θ hr₁.isFramePath hP₁ hA₁ =
      (toPair k θ hp a b hA').inv := rfl
  have m₂ : frameTrack k θ hm₂.isFramePath hB₂ hP₂ =
      (toPair k θ hq b a hB').hom :=
    (frameTrack_reindex k θ (Equiv.swap (0 : Fin 2) 1) hr₂.isFramePath (a := ![b, a])
      (by simpa only [rowMove_of_le _ (show (0 : ℝ) ≤ 1 / 3 by norm_num)] using hB')
      (by simpa only [rowMove_of_ge _ (show (2 / 3 : ℝ) ≤ 1 by norm_num)] using
        pts_pairJuxtapose_points k θ b a) hm₂.isFramePath hB₂ hP₂
      fun i => ⟨rfl, match i with | 0 => rfl | 1 => rfl⟩).symm
  refine (Category.assoc (toPair k θ hp a b hA').hom _ _).trans ((congrArg _ key).trans ?_)
  rw [← t₂, ← t₁, m₁, m₂]
  exact hom_comp_inv_comp _ _ _ _

/-! ### One turn -/

/-- One turn against the clock: the first point goes once around the circle of radius `1 / 4`
about the centre of the unit square, from straight below the centre, and the second point stands
still at the centre. Both are framed by the first coordinate direction. -/
def turn (i : Fin 2) (t : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((1 / 2 + ![Real.sin (2 * Real.pi * t), 0] i / 4,
    1 / 2 - ![Real.cos (2 * Real.pi * t), 0] i / 4), (1, 0))

/-- The turn is smooth. -/
theorem contDiff_turn (i : Fin 2) : ContDiff ℝ ∞ (turn i) := by
  have hl : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * t := contDiff_const.mul contDiff_id
  have hs : ContDiff ℝ ∞ fun t : ℝ => Real.sin (2 * Real.pi * t) := Real.contDiff_sin.comp hl
  have hc : ContDiff ℝ ∞ fun t : ℝ => Real.cos (2 * Real.pi * t) := Real.contDiff_cos.comp hl
  match i with
  | 0 =>
    exact (((contDiff_const (c := (1 / 2 : ℝ))).add (hs.div_const 4)).prodMk
      ((contDiff_const (c := (1 / 2 : ℝ))).sub (hc.div_const 4))).prodMk
        (contDiff_const (c := ((1, 0) : ℝ × ℝ)))
  | 1 =>
    exact contDiff_const (c := (((1 / 2 + 0 / 4, 1 / 2 - 0 / 4), (1, 0)) : (ℝ × ℝ) × (ℝ × ℝ)))

/-- The framing does not vanish. -/
theorem turn_snd_ne_zero (t : ℝ) (i : Fin 2) : (turn i t).2 ≠ 0 := by
  simp [turn]

/-- The two points never meet. -/
theorem injective_turn (t : ℝ) : Function.Injective fun i => (turn i t).1 := by
  have key : (turn 0 t).1 ≠ (turn 1 t).1 := fun h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [turn] at h1 h2
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    rw [h1, h2] at this
    norm_num at this
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact (key hij).elim | exact (key hij.symm).elim

/-- After one turn the points are back. -/
theorem turn_one (i : Fin 2) : turn i 1 = turn i 0 := by
  simp [turn]

/-- The turn from the moment `s` to the moment `t`. -/
def turnPath (s t : ℝ) (i : Fin 2) (h : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  turn i (timeBetween s t h)

/-- The change of time from `s` to `t` starts at `s`. -/
theorem timeBetween_zero (s t : ℝ) : timeBetween s t 0 = s := by
  rw [timeBetween, smoothStep_of_le (by norm_num) (by norm_num)]
  ring

/-- The change of time from `s` to `t` ends at `t`. -/
theorem timeBetween_one (s t : ℝ) : timeBetween s t 1 = t := by
  rw [timeBetween, smoothStep_of_ge (by norm_num) (by norm_num)]
  ring

/-- A part of the turn is a motion. -/
theorem isFramePath_turnPath {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsFramePath (turnPath s t) :=
  isFramePath_comp_time contDiff_turn (fun _ _ => turn_snd_ne_zero _) (fun _ _ => injective_turn _)
    (isLevelChange_timeBetween hs ht)

/-- In the first half of the turn the moving point is never behind. -/
theorem isCrossPath_turnPath_zero_half : IsCrossPath (turnPath 0 (1 / 2)) where
  isFramePath := isFramePath_turnPath (by norm_num) (by norm_num)
  right t _ i := by simp [turnPath, turn]
  le t _ := by
    obtain ⟨h0, h1⟩ := timeBetween_mem (show (0 : ℝ) ≤ 1 / 2 by norm_num) t
    have h : 0 ≤ Real.sin (2 * Real.pi * timeBetween 0 (1 / 2) t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) h0)
        (by nlinarith [Real.pi_pos])
    simp only [turnPath, turn, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- In the second half of the turn the moving point is never in front. -/
theorem isCrossPath_turnPath_half_one :
    IsCrossPath fun i => turnPath (1 / 2) 1 (Equiv.swap (0 : Fin 2) 1 i) where
  isFramePath :=
    have h := isFramePath_turnPath (s := 1 / 2) (t := 1) (by norm_num) (by norm_num)
    { contDiff := fun i => h.contDiff _
      snd_ne_zero := fun t ht i => h.snd_ne_zero t ht _
      injective := fun t ht => (h.injective t ht).comp (Equiv.injective _)
      bottom := fun i => h.bottom _
      top := fun i => h.top _ }
  right t _ i := by simp [turnPath, turn]
  le t _ := by
    obtain ⟨h0, h1⟩ := timeBetween_mem (show (1 / 2 : ℝ) ≤ 1 by norm_num) t
    have h : Real.sin (2 * Real.pi * timeBetween (1 / 2) 1 t) ≤ 0 := by
      have e : 2 * Real.pi * timeBetween (1 / 2) 1 t =
          (2 * timeBetween (1 / 2) 1 t - 1) * Real.pi + Real.pi := by ring
      rw [e, Real.sin_add_pi]
      exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg (by linarith) Real.pi_pos.le) (by nlinarith [Real.pi_pos]))
    simp only [turnPath, turn, Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith

/-- The row at the start of the turn: the moving point below the one that stands still. -/
theorem isRow_turn_zero : IsRow (turn · 0) where
  fst_eq i := by fin_cases i <;> simp [turn]
  right i := by simp [turn]
  lt := by simp [turn]

/-- The row after half a turn: the point that stands still below the moving one. -/
theorem isRow_turn_half : IsRow fun i => turn (Equiv.swap (0 : Fin 2) 1 i) (1 / 2) := by
  have h : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  exact
    { fst_eq := fun i => by fin_cases i <;> simp [turn, -one_div, h]
      right := fun i => by simp [turn]
      lt := by simp [turn, -one_div, h]; norm_num }

/-- **One turn of a point about another is the double braiding** of their colours, once the two
points are fused. -/
theorem frameTrack_turnPath_comp_fuse (a b : C) (hA : A.pts = framedPoints (turn · 0) ![a, b])
    (h0 : A.pts = framedPoints (turnPath 0 1 · 0) ![a, b])
    (h1 : A.pts = framedPoints (turnPath 0 1 · 1) ![a, b]) :
    frameTrack k θ (isFramePath_turnPath (by norm_num) (by norm_num)) h0 h1 ≫
        (fuse k θ hθ isRow_turn_zero a b hA).hom =
      (fuse k θ hθ isRow_turn_zero a b hA).hom ≫
        (pointCoupon k θ hθ).map ((β_ a b).hom ≫ (β_ b a).hom) := by
  let B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C :=
    framedBoundary (fun i => turn_snd_ne_zero (1 / 2) i) (injective_turn (1 / 2)) ![a, b]
  have hB : B.pts = framedPoints (turn · (1 / 2)) ![a, b] := rfl
  have hA0 : A.pts = framedPoints (turnPath 0 (1 / 2) · 0) ![a, b] := by
    simpa only [turnPath, timeBetween_zero] using hA
  have hB0 : B.pts = framedPoints (turnPath 0 (1 / 2) · 1) ![a, b] := by
    simpa only [turnPath, timeBetween_one] using hB
  have hB1 : B.pts = framedPoints (turnPath (1 / 2) 1 · 0) ![a, b] := by
    simpa only [turnPath, timeBetween_zero] using hB
  have hA1 : A.pts = framedPoints (turnPath (1 / 2) 1 · 1) ![a, b] := by
    simpa only [turnPath, timeBetween_one, turn_one] using hA
  have hB' : B.pts = framedPoints (fun i => turn (Equiv.swap (0 : Fin 2) 1 i) (1 / 2)) ![b, a] :=
    hB.trans ((congrArg (framedPoints · ![a, b]) (funext fun i =>
      congrArg (turn · (1 / 2)) (Equiv.swap_apply_self (0 : Fin 2) 1 i).symm)).trans
      (framedPoints_swap (fun i => turn (Equiv.swap (0 : Fin 2) 1 i) (1 / 2)) a b))
  have first := fuse_braiding k θ hθ isRow_turn_zero isRow_turn_half a b
    isCrossPath_turnPath_zero_half (fun i => by rw [turnPath, timeBetween_zero])
    (fun i => by rw [turnPath, timeBetween_one, Equiv.swap_apply_self]) hA0 hB0 hA hB'
  have hs : ∀ x : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ),
      framedPoints (fun i => x (Equiv.swap (0 : Fin 2) 1 i)) ![b, a] = framedPoints x ![a, b] :=
    fun x => framedPoints_swap x b a
  have hBs := hB1.trans (hs (turnPath (1 / 2) 1 · 0)).symm
  have hAs := hA1.trans (hs (turnPath (1 / 2) 1 · 1)).symm
  have second := fuse_braiding k θ hθ isRow_turn_half isRow_turn_zero b a
    isCrossPath_turnPath_half_one (fun i => by rw [turnPath, timeBetween_zero])
    (fun i => by rw [turnPath, timeBetween_one, turn_one]) hBs hAs hB' hA
  rw [← frameTrack_reindex k θ (Equiv.swap (0 : Fin 2) 1)
    (isFramePath_turnPath (s := 1 / 2) (t := 1) (by norm_num) (by norm_num)) hB1 hA1
    isCrossPath_turnPath_half_one.isFramePath hBs hAs
    fun i => ⟨rfl, match i with | 0 => rfl | 1 => rfl⟩] at second
  have comp := frameTrack_time_comp k θ contDiff_turn (fun t _ => turn_snd_ne_zero t)
    (fun t _ => injective_turn t) (isLevelChange_timeBetween (a := 0) (b := 1 / 2) (by norm_num)
      (by norm_num)) (isLevelChange_timeBetween (a := 1 / 2) (b := 1) (by norm_num) (by norm_num))
    (isLevelChange_timeBetween (a := 0) (b := 1) (by norm_num) (by norm_num)) hA0 hB0 hB1 hA1 h0 h1
  rw [Functor.map_comp, ← Category.assoc]
  refine Eq.trans ?_ (congrArg (· ≫ (pointCoupon k θ hθ).map (β_ b a).hom) first).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg _ second).symm
  exact (congrArg (· ≫ (fuse k θ hθ isRow_turn_zero a b hA).hom) comp.symm).trans
    (Category.assoc _ _ _)

/-! ### The annulus -/

/-- The open disc of radius `1 / 8` about the centre of the unit square: the hole of the
annulus. -/
def hole : Opens (ℝ × ℝ) :=
  ⟨{p | (p.1 - 1 / 2) ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 64},
    isOpen_lt (f := fun p : ℝ × ℝ => (p.1 - 1 / 2) ^ 2 + (p.2 - 1 / 2) ^ 2) (by fun_prop)
      continuous_const⟩

/-- The annulus and its hole are disjoint. -/
theorem disjoint_annulusOpens_hole : Disjoint (annulusOpens : Set (ℝ × ℝ)) hole :=
  disjoint_left.2 fun _ h h' => lt_asymm h.1 h'

/-- The moving point stays in the annulus. -/
theorem turn_zero_mem (t : ℝ) : (turn 0 t).1 ∈ annulusOpens := by
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have e : ((turn 0 t).1.1 - 1 / 2) ^ 2 + ((turn 0 t).1.2 - 1 / 2) ^ 2 = 1 / 16 := by
    simp only [turn, Matrix.cons_val_zero]
    linear_combination h / 16
  exact ⟨by rw [e]; norm_num, by rw [e]; norm_num⟩

/-- The point that stands still lies in the hole. -/
theorem turn_one_mem (t : ℝ) : (turn 1 t).1 ∈ hole := by
  show ((turn 1 t).1.1 - 1 / 2) ^ 2 + ((turn 1 t).1.2 - 1 / 2) ^ 2 < 1 / 64
  simp [turn]

/-- The point of colour `a` of the annulus from which the turn starts. -/
def basePoint (a : C) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) annulusOpens C :=
  SurfaceBoundary.single annulusOpens
    (⟨(turn 0 0).1, (turn 0 0).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (turn_zero_mem 0)
    (turn_snd_ne_zero 0 0) a true

/-- The point of colour `b` at the centre of the hole. -/
def holePoint (b : C) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) hole C :=
  SurfaceBoundary.single hole
    (⟨(turn 1 0).1, (turn 1 0).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    (turn_one_mem 0) (turn_snd_ne_zero 0 1) b true

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A ribbon of colour `a` goes once around the annulus: there is a diagram of one ribbon, from
the base point to itself, that runs along the turn. -/
theorem exists_diagram (a : C) : ∃ T : SurfaceDiagram annulusOpens (basePoint a) (basePoint a),
    T.figure = frameStrand (turnPath 0 1 0) a := by
  have h := isFramePath_turnPath (s := 0) (t := 1) (by norm_num) (by norm_num)
  have hx : IsFramePath fun _ : Fin 1 => turnPath 0 1 0 :=
    { contDiff := fun _ => h.contDiff 0
      snd_ne_zero := fun t ht _ => h.snd_ne_zero t ht 0
      injective := fun _ _ => Function.injective_of_subsingleton _
      bottom := fun _ => h.bottom 0
      top := fun _ => h.top 0 }
  let A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C :=
    SurfaceBoundary.single ⊤ (⟨(turn 0 0).1, (turn 0 0).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
      trivial (turn_snd_ne_zero 0 0) a true
  have hA : ∀ t, turnPath 0 1 0 t = turn 0 0 →
      A.pts = framedPoints (fun _ : Fin 1 => turnPath 0 1 0 t) fun _ => a := fun t ht => by
    rw [framedPoints, range_unique, ht]
    rfl
  obtain ⟨S, hS⟩ := hx.exists_diagram (hA 0 (by rw [turnPath, timeBetween_zero]))
    (hA 1 (by rw [turnPath, timeBetween_one, turn_one]))
  rw [iSup_unique] at hS
  have hmem : ∀ p ∈ S.support, p.1 ∈ annulusOpens := fun p hp => by
    rw [S.support_eq_figure, hS, frameStrand_snd] at hp
    rcases hp with ⟨z, hz, rfl⟩ | hp
    · obtain ⟨t, -, e⟩ := fst_eq_of_mem_frameStrand hz
      rw [e]
      exact turn_zero_mem _
    · simp at hp
  exact ⟨S.restrict annulusOpens hmem, hS⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
/-- The base point of the annulus and the point in the hole, as two points of the plane. -/
theorem pts_juxtapose (a b : C) :
    ((basePoint a).juxtapose (le_top : annulusOpens ≤ ⊤) (le_top : hole ≤ ⊤)
      disjoint_annulusOpens_hole (holePoint b)).pts = framedPoints (turn · 0) ![a, b] := by
  show {_} ∪ {_} = _
  ext z
  simp [framedPoints, Fin.exists_fin_two, eq_comm]
  exact or_comm

/-- A vertical ribbon of colour `b` through the hole of the annulus: the functor that reads a
diagram over the annulus, with this ribbon beside it, over the plane. -/
abbrev throughHole (b : C) : SkeinCat k θ annulusOpens ⥤ SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) :=
  insertLeft k θ le_top le_top disjoint_annulusOpens_hole (holePoint b)

/-- **A ribbon that goes once around the annulus, with a ribbon through the hole**, is the double
braiding of the two colours, once the two points are fused. -/
theorem throughHole_map_homMk_comp_fuse (a b : C)
    {T : SurfaceDiagram annulusOpens (basePoint a) (basePoint a)}
    (hT : T.figure = frameStrand (turnPath 0 1 0) a) :
    (throughHole k θ b).map (homMk k θ T) ≫
        (fuse k θ hθ isRow_turn_zero a b (pts_juxtapose a b)).hom =
      (fuse k θ hθ isRow_turn_zero a b (pts_juxtapose a b)).hom ≫
        (pointCoupon k θ hθ).map ((β_ a b).hom ≫ (β_ b a).hom) := by
  have hA := pts_juxtapose a b
  have h0 : ((basePoint a).juxtapose (le_top : annulusOpens ≤ ⊤) (le_top : hole ≤ ⊤)
      disjoint_annulusOpens_hole (holePoint b)).pts = framedPoints (turnPath 0 1 · 0) ![a, b] := by
    simpa only [turnPath, timeBetween_zero] using hA
  have h1 : ((basePoint a).juxtapose (le_top : annulusOpens ≤ ⊤) (le_top : hole ≤ ⊤)
      disjoint_annulusOpens_hole (holePoint b)).pts = framedPoints (turnPath 0 1 · 1) ![a, b] := by
    simpa only [turnPath, timeBetween_one, turn_one] using hA
  refine Eq.trans ?_ (frameTrack_turnPath_comp_fuse k θ hθ a b hA h0 h1)
  refine congrArg (· ≫ (fuse k θ hθ isRow_turn_zero a b (pts_juxtapose a b)).hom) ?_
  refine (insertLeft_map_homMk k θ le_top le_top disjoint_annulusOpens_hole (holePoint b) T).trans
    (homMk_eq_frameTrack k θ _ h0 h1 ?_)
  have hb : (holePoint b).cylinder = frameStrand (turnPath 0 1 1) b := by
    refine (cylinder_eq_iSup_frameStrand (A := SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ))
      (⟨(turn 1 0).1, (turn 1 0).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) trivial
      (turn_snd_ne_zero 0 1) b true) (x := fun _ : Fin 1 => turn 1 0) (a := fun _ => b)
      (range_unique (f := fun _ : Fin 1 => _)).symm).trans ?_
    rw [iSup_unique]
    exact congrArg (frameStrand · b) (funext fun t => by simp [turnPath, turn])
  rw [SurfaceDiagram.figure_juxtapose, hT, SurfaceDiagram.isVertical_verticals, hb, iSup_fin_succ,
    iSup_unique (ι := Fin 1)]
  rfl

/-- A polynomial in a morphism and the same polynomial in a morphism to which it is carried. -/
theorem map_aeval_comp {D E D' : Type*} [Category D] [Category E] [Category D'] [Preadditive D]
    [Preadditive E] [Preadditive D'] [Linear k D] [Linear k E] [Linear k D'] (F : D ⥤ E)
    [F.Additive] [F.Linear k] (G : D' ⥤ E) [G.Additive] [G.Linear k] {P : D} {Q : D'}
    (e : F.obj P ⟶ G.obj Q) {f : End P} {g : End Q} (h : F.map f ≫ e = e ≫ G.map g)
    (p : Polynomial k) : F.map (Polynomial.aeval f p) ≫ e = e ≫ G.map (Polynomial.aeval g p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    rw [F.map_add, G.map_add, Preadditive.add_comp, Preadditive.comp_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [F.map_smul, G.map_smul, Linear.smul_comp, Linear.comp_smul]
    congr 1
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      exact (congrArg (· ≫ e) (F.map_id P)).trans ((Category.id_comp e).trans
        ((Category.comp_id e).symm.trans (congrArg (e ≫ ·) (G.map_id Q).symm)))
    | succ n ih =>
      rw [pow_succ, pow_succ]
      show F.map (f ≫ f ^ n) ≫ e = e ≫ G.map (g ≫ g ^ n)
      rw [F.map_comp, G.map_comp, Category.assoc, ih, ← Category.assoc, h, Category.assoc]

/-- **A relation between the powers of the ribbon around the annulus holds for every double
braiding with its colour.** -/
theorem aeval_braiding_eq_zero (hθ : TensorCat.IsRibbon θ) (a b : C)
    {T : SurfaceDiagram annulusOpens (basePoint a) (basePoint a)}
    (hT : T.figure = frameStrand (turnPath 0 1 0) a) {p : Polynomial k}
    (h : Polynomial.aeval (R := k) (A := End (obj k θ (basePoint a))) (homMk k θ T) p = 0) :
    Polynomial.aeval (R := k) (A := End (a ⊗ b)) ((β_ a b).hom ≫ (β_ b a).hom) p = 0 := by
  have := isEquivalence_pointCoupon_of_isRibbon k hθ
  have := additive_pointCoupon k hθ
  have := linear_pointCoupon k hθ
  have e := map_aeval_comp k (throughHole k θ b) (pointCoupon k θ hθ)
    (P := obj k θ (basePoint a)) (Q := a ⊗ b) (f := homMk k θ T)
    (g := (β_ a b).hom ≫ (β_ b a).hom)
    (fuse k θ hθ isRow_turn_zero a b (pts_juxtapose a b)).hom
    (throughHole_map_homMk_comp_fuse k θ hθ a b hT) p
  rw [h, Functor.map_zero] at e
  refine (pointCoupon k θ hθ).map_injective ?_
  refine (cancel_epi (fuse k θ hθ isRow_turn_zero a b (pts_juxtapose a b)).hom).1 ?_
  rw [Functor.map_zero, Limits.comp_zero]
  exact e.symm.trans Limits.zero_comp

/-- A polynomial in an endomorphism of an object of a pointed category. -/
theorem scalar_aeval {G R : Type*} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}
    {x : Pointed b} (f : End x) (p : Polynomial R) :
    Pointed.scalar (Polynomial.aeval f p) = p.eval (Pointed.scalar f) := by
  let φ : End x →ₐ[R] R :=
    { toFun := Pointed.scalar
      map_one' := rfl
      map_mul' := fun f g => mul_comm (Pointed.scalar g) (Pointed.scalar f)
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact mul_one r }
  refine (Polynomial.aeval_algHom_apply φ f p).symm.trans ?_
  rw [Polynomial.coe_aeval_eq_eval]
  rfl

/-- **A ribbon around the annulus that satisfies no polynomial equation**: over the pointed
category of the bicharacter `2 ^ (m n)`, the ribbons of degree `1` that go around the annulus a
different number of times are linearly independent. -/
theorem exists_transcendental :
    ∃ T : SurfaceDiagram annulusOpens (basePoint (⟨1⟩ : Pointed Bicharacter.twoPow))
        (basePoint ⟨1⟩),
      T.figure = frameStrand (turnPath 0 1 0) ⟨1⟩ ∧
        Transcendental ℚ (A := End (obj ℚ (Pointed.quadraticTwist Bicharacter.twoPow)
          (basePoint ⟨1⟩))) (homMk ℚ _ T) := by
  obtain ⟨T, hT⟩ := exists_diagram (⟨1⟩ : Pointed Bicharacter.twoPow)
  refine ⟨T, hT, transcendental_iff.2 fun p hp => Polynomial.eq_zero_of_infinite_isRoot p ?_⟩
  have h4 : Function.Injective fun m : ℕ => (4 : ℚ) ^ m :=
    pow_right_injective₀ (by norm_num) (by norm_num)
  refine (Set.infinite_range_of_injective h4).mono ?_
  rintro _ ⟨m, rfl⟩
  have h := congrArg Pointed.scalar (aeval_braiding_eq_zero ℚ _ (Pointed.isRibbon_quadraticTwist _)
    ⟨1⟩ (⟨(m : ℤ)⟩ : Pointed Bicharacter.twoPow) hT hp)
  rw [scalar_aeval] at h
  refine (congrArg (Polynomial.eval · p) ?_).trans h
  rw [Pointed.scalar_comp, Pointed.scalar_braiding_hom, Pointed.scalar_braiding_hom,
    Bicharacter.twoPow_toFun, Bicharacter.twoPow_toFun, one_mul, mul_one, zpow_natCast, ← mul_pow]
  norm_num

end Checks.AnnulusLoop
