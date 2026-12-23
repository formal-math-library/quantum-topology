/-
The tubes of a surgery presentation in the coordinates of the box.
-/
import Canon.Lemmas.FiniteTypeFoundations.Capping.BoxTubes
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedSurgery
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.PlacedTangle
import Canon.Lemmas.FiniteTypeFoundations.QTangle.PresentedLinking

/-!
# Tubes of a presentation seen in the box

The tubes of a surgery presentation are read in the coordinates of the box of the tangle. The
components closed by tents meet the tubes only along the cores.

## Main definitions

* `FiniteTypeFoundations.cubeCoords`: the coordinates in the box of a point of the cube.

## Main results

* `FiniteTypeFoundations.AreTubesOf.tent_eq_boxArcTube_zero`: where a tent meets the closed cube.
-/

open Set GaussLinking Function TangleB
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ}

/-- The coordinates in the box of a tangle of a point of the cube. -/
def cubeCoords (T : TangleB (g + f) k) (q : Space) : ℝ × ℝ × ℝ :=
  Knot.coords3 (cubeToBox T q)

/-- The coordinates in the box, written out. -/
theorem cubeCoords_apply (T : TangleB (g + f) k) (q : Space) :
    cubeCoords T q = (T.width * (q 0 + 1) / 2, q 1, T.height * (q 2 + 1) / 2) := by
  simp only [cubeCoords, Knot.coords3_apply, cubeToBox_apply, cubeToBoxLinear, PiLp.add_apply,
    coordScale_apply]
  ext <;> simp <;> ring

/-- The coordinates undo the map of the box to the cube. -/
theorem cubeCoords_boxToCube (T : TangleB (g + f) k) (q : ℝ × ℝ × ℝ) :
    cubeCoords T (boxToCube T q) = q := by
  rw [cubeCoords, cubeToBox_boxToCube, Kontsevich.ofBoxSpace_apply]
  simp [Knot.coords3_apply]

/-- The coordinates are smooth. -/
theorem contDiff_cubeCoords (T : TangleB (g + f) k) : ContDiff ℝ ∞ (cubeCoords T) :=
  Knot.coords3.contDiff.comp (contDiff_cubeToBox T)

/-- The coordinates are injective. -/
theorem cubeCoords_injective (T : TangleB (g + f) k) : Injective (cubeCoords T) := fun p q e => by
  simp only [cubeCoords_apply, Prod.mk.injEq] at e
  have := T.width_pos
  have := T.height_pos
  refine PiLp.ext fun i => ?_
  fin_cases i
  · show p 0 = q 0
    obtain ⟨e, -, -⟩ := e
    field_simp at e
    linarith
  · exact e.2.1
  · show p 2 = q 2
    obtain ⟨-, -, e⟩ := e
    field_simp at e
    linarith

/-- Velocities go by the linear part. -/
theorem deriv_cubeCoords_comp (T : TangleB (g + f) k) {γ : ℝ → Space} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun x => cubeCoords T (γ x)) t = Knot.coords3 (cubeToBoxLinear T (deriv γ t)) := by
  have h : HasFDerivAt (cubeToBox T) (cubeToBoxLinear T : Space →L[ℝ] Space) (γ t) :=
    ((cubeToBoxLinear T).hasFDerivAt.add_const _ :)
  exact (Knot.coords3.hasFDerivAt.comp_hasDerivAt t (h.comp_hasDerivAt t hγ.hasDerivAt)).deriv

/-- The linear part of the coordinates undoes that of the map of the box to the cube. -/
theorem coords3_cubeToBoxLinear_boxToCubeLinear (T : TangleB (g + f) k) (v : ℝ × ℝ × ℝ) :
    Knot.coords3 (cubeToBoxLinear T (boxToCubeLinear T v)) = v := by
  rw [cubeToBoxLinear_boxToCubeLinear, Kontsevich.ofBoxSpace_apply]
  simp [Knot.coords3_apply]

/-- A point of the closed cube has its coordinates in the closed box. -/
theorem cubeCoords_height_mem (T : TangleB (g + f) k) {q : Space} (hq : q ∈ standardCube) :
    (cubeCoords T q).2.2 ∈ Icc (0 : ℝ) T.height := by
  have h := abs_le.1 hq.2.2
  have := T.height_pos
  rw [cubeCoords_apply]
  constructor <;> nlinarith

/-- A point of the open cube has its coordinates in the open box. -/
theorem cubeCoords_mem_openBox (T : TangleB (g + f) k) {q : Space} (hq : q ∈ openCube) :
    cubeCoords T q ∈ TangleB.openBox T.width T.height := by
  obtain ⟨h0, h1, h2⟩ := hq
  rw [abs_lt] at h0 h1 h2
  have := T.width_pos
  have := T.height_pos
  rw [cubeCoords_apply]
  refine ⟨?_, ?_, h1.1, h1.2, ?_, ?_⟩ <;> nlinarith

variable (S : FramedTangleB (g + f) k) (K : ArcIndex g f → ℝ × ℂ → Space)
  (J : Fin k → ℝ × ℂ → Space)

/-- The tube around an arc in the coordinates of the box. -/
def boxArcTube (b : ArcIndex g f) (p : ℝ × ℂ) : ℝ × ℝ × ℝ :=
  cubeCoords S.toTangleB (K b p)

/-- The tube around a circle in the coordinates of the box. -/
def circleTube (j : Fin k) (p : ℝ × ℂ) : ℝ × ℝ × ℝ :=
  cubeCoords S.toTangleB (J j p)

/-- The parallel of an arc closed along the segment between its ends. -/
def parallelLoop (b : ArcIndex g f) : ℝ → ℝ × ℝ × ℝ :=
  closeTo (fun p => (1 - p) • boxArcTube S K b (0, 1) + p • boxArcTube S K b (1, 1) + (0, 0, 0))
    fun t => boxArcTube S K b (t, 1)

variable {S K J}

namespace AreTubesOf

variable (hT : AreTubesOf S K J)

include hT

/-- The tubes around the arcs are smooth. -/
theorem contDiff_boxArcTube (b : ArcIndex g f) : ContDiff ℝ ∞ (boxArcTube S K b) :=
  (contDiff_cubeCoords _).comp (hT.1 b).1

/-- The tubes around the circles are smooth. -/
theorem contDiff_circleTube (j : Fin k) : ContDiff ℝ ∞ (circleTube S J j) :=
  (contDiff_cubeCoords _).comp (hT.2.1 j).1

/-- The core of a tube is the arc. -/
theorem boxArcTube_core (b : ArcIndex g f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    boxArcTube S K b (t, 0) = S.arc (finSumFinEquiv b) t :=
  (congrArg (cubeCoords _) ((hT.1 b).2 t ht).1).trans (cubeCoords_boxToCube _ _)

/-- The core of a tube is the circle. -/
theorem circleTube_core (j : Fin k) (t : ℝ) : circleTube S J j (t, 0) = S.circle j t :=
  (congrArg (cubeCoords _) ((hT.2.1 j).2 t (mem_univ t)).1).trans (cubeCoords_boxToCube _ _)

/-- The tubes around the circles are periodic. -/
theorem circleTube_periodic (j : Fin k) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    Periodic (fun t => circleTube S J j (t, w)) 1 := fun t =>
  congrArg (cubeCoords _) (hT.2.2.2.2.1 j t w hw).2

/-- An interior point of a tube around an arc is in the open box. -/
theorem boxArcTube_mem_openBox (b : ArcIndex g f) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {w : ℂ}
    (hw : ‖w‖ ≤ 2) : boxArcTube S K b (t, w) ∈ TangleB.openBox S.width S.height :=
  cubeCoords_mem_openBox _ (hT.2.2.2.1 b t ht w hw)

/-- A tube around a circle is in the open box. -/
theorem circleTube_mem_openBox (j : Fin k) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    circleTube S J j (t, w) ∈ TangleB.openBox S.width S.height :=
  cubeCoords_mem_openBox _ (hT.2.2.2.2.1 j t w hw).1

/-- The end discs of a tube lie flat on the face of the arc, the real direction towards the
viewer. -/
theorem boxArcTube_end (b : ArcIndex g f) {e : ℝ} (he : e = 0 ∨ e = 1) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    (boxArcTube S K b (e, w)).2.1 = -(w.re / 12) ∧
      (boxArcTube S K b (e, w)).2.2 = (S.arc (finSumFinEquiv b) e).2.2 := by
  have hem : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  obtain ⟨q, hq⟩ : ∃ q : Bool, ∀ v : ℂ, ‖v‖ ≤ 2 → K b (e, v) = (endPoint b q v : Space) := by
    rcases he with rfl | rfl
    exacts [⟨false, fun v hv => (hT.2.2.1 b v hv).1⟩, ⟨true, fun v hv => (hT.2.2.1 b v hv).2⟩]
  have h0 : ‖(0 : ℂ)‖ ≤ 2 := by simp
  rw [← hT.boxArcTube_core b hem]
  simp only [boxArcTube, cubeCoords_apply, hq w hw, hq 0 h0, coe_endPoint b q hw, coe_endPoint b q h0]
  simp

/-- The end discs of a tube are affine in the disc coordinate. -/
theorem boxArcTube_end_eq (b : ArcIndex g f) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    boxArcTube S K b (1, w) = S.arc (finSumFinEquiv b) 1 +
      w.re • ((0 : ℝ), (-(1 / 12) : ℝ), (0 : ℝ)) +
      w.im • ((if b.rightEnd true then 1 else -1) * b.footWidth * S.width / 2,
        (0 : ℝ), (0 : ℝ)) := by
  have h0 : ‖(0 : ℂ)‖ ≤ 2 := by simp
  rw [← hT.boxArcTube_core b (right_mem_Icc.2 zero_le_one)]
  simp only [boxArcTube, cubeCoords_apply, (hT.2.2.1 b w hw).2, (hT.2.2.1 b 0 h0).2,
    coe_endPoint b true hw, coe_endPoint b true h0]
  cases b.rightEnd true <;> ext <;> simp <;> ring

/-- A tube stays in the slab `|y| < 1`. -/
theorem abs_boxArcTube_snd_fst_lt (b : ArcIndex g f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (hw : ‖w‖ ≤ 2) : |(boxArcTube S K b (t, w)).2.1| < 1 := by
  have hr := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  rcases eq_zero_or_eq_one_or_mem_Ioo ht with rfl | rfl | h
  · rw [(hT.boxArcTube_end b (Or.inl rfl) hw).1]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rw [(hT.boxArcTube_end b (Or.inr rfl) hw).1]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · exact abs_lt.2 ⟨(hT.boxArcTube_mem_openBox b h hw).2.2.1, (hT.boxArcTube_mem_openBox b h hw).2.2.2.1⟩

/-- A point of a tube on a face is in an end disc. -/
theorem eq_zero_or_eq_one_of_boxArcTube_face (b : ArcIndex g f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {w : ℂ} (hw : ‖w‖ ≤ 2)
    (hz : (boxArcTube S K b (t, w)).2.2 ∉ Ioo (0 : ℝ) S.height) : t = 0 ∨ t = 1 := by
  rcases eq_zero_or_eq_one_or_mem_Ioo ht with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd ⟨(hT.boxArcTube_mem_openBox b h hw).2.2.2.2.1,
      (hT.boxArcTube_mem_openBox b h hw).2.2.2.2.2⟩ hz

/-- The tubes around the arcs are injective and disjoint. -/
theorem boxArcTube_inj {b b' : ArcIndex g f} {t t' : ℝ} {w w' : ℂ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hw : ‖w‖ ≤ 2) (ht' : t' ∈ Icc (0 : ℝ) 1) (hw' : ‖w'‖ ≤ 2)
    (e : boxArcTube S K b (t, w) = boxArcTube S K b' (t', w')) : b = b' ∧ t = t' ∧ w = w' := by
  have h := hT.2.2.2.2.2.1 (x₁ := (b, t, w)) (x₂ := (b', t', w')) ⟨ht, hw⟩ ⟨ht', hw'⟩
    (cubeCoords_injective _ e)
  simp only [Prod.mk.injEq] at h
  exact h

/-- The tubes around arcs and circles are disjoint. -/
theorem boxArcTube_ne_circleTube {b : ArcIndex g f} {j : Fin k} {t t' : ℝ} {w w' : ℂ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ ≤ 2) (hw' : ‖w'‖ ≤ 2) :
    boxArcTube S K b (t, w) ≠ circleTube S J j (t', w') := fun e =>
  hT.2.2.2.2.2.2.2 b j t w t' w' ht hw hw' (cubeCoords_injective _ e)

/-- The tubes around the circles are injective and disjoint. -/
theorem circleTube_inj {i j : Fin k} {t t' : ℝ} {w w' : ℂ} (hw : ‖w‖ ≤ 2) (hw' : ‖w'‖ ≤ 2)
    (e : circleTube S J i (t, w) = circleTube S J j (t', w')) :
    i = j ∧ Int.fract t = Int.fract t' ∧ w = w' := by
  have e' := cubeCoords_injective _ e
  rw [← hT.periodic i hw t, ← hT.periodic j hw' t'] at e'
  have h := hT.2.2.2.2.2.2.1 (x₁ := (i, Int.fract t, w)) (x₂ := (j, Int.fract t', w'))
    ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hw⟩
    ⟨⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩, hw'⟩ e'
  simp only [Prod.mk.injEq] at h
  exact h

/-- The ends of the arcs are the standard ones. -/
theorem hasStandardEnds : HasStandardEnds S := by
  intro a b
  cases b
  · exact (((hT.1 a).2 0 (left_mem_Icc.2 zero_le_one)).1.symm).trans (hT.2.2.1 a 0 (by simp)).1
  · exact (((hT.1 a).2 1 (right_mem_Icc.2 zero_le_one)).1.symm).trans (hT.2.2.1 a 0 (by simp)).2

/-- The arcs return next to themselves. -/
theorem hasPairedEnds : S.toTangleB.HasPairedEnds :=
  hT.hasStandardEnds.hasPairedEnds (EndsMatch.refl _)

/-- A point of a tent is an interior point of its arc, or on the lifted segment a unit outside the
box, or on the vertical leg over an end. -/
theorem tent_legs (b : ArcIndex g f) (τ : ℝ) :
    (closeParam τ ∈ Ioo (0 : ℝ) 1 ∧
        S.toTangleB.tent (finSumFinEquiv b) τ = S.arc (finSumFinEquiv b) (closeParam τ)) ∨
      (closeOffset τ = 1 ∧ (S.toTangleB.tent (finSumFinEquiv b) τ).2.2 =
        (S.arc (finSumFinEquiv b) 0).2.2 + S.toTangleB.outward (finSumFinEquiv b)) ∨
      ∃ e : ℝ, (e = 0 ∨ e = 1) ∧ closeParam τ = e ∧ S.toTangleB.tent (finSumFinEquiv b) τ =
        S.arc (finSumFinEquiv b) e +
          ((0 : ℝ), (0 : ℝ), closeOffset τ * S.toTangleB.outward (finSumFinEquiv b)) := by
  set i := finSumFinEquiv b
  have hz := hT.hasPairedEnds.1 i
  have hlast : ∀ e : ℝ, e = 0 ∨ e = 1 → closeParam τ = e → S.toTangleB.tent i τ =
      S.arc i e + ((0 : ℝ), (0 : ℝ), closeOffset τ * S.toTangleB.outward i) := by
    intro e he hpe
    simp only [TangleB.tent, closeTo, hpe]
    rcases he with rfl | rfl <;> simp
  rcases closeOffset_or_closeParam τ with h | h | h | h
  · rcases eq_zero_or_eq_one_or_mem_Ioo (closeParam_mem_Icc τ) with h' | h' | h'
    · exact Or.inr (Or.inr ⟨0, Or.inl rfl, h', hlast 0 (Or.inl rfl) h'⟩)
    · exact Or.inr (Or.inr ⟨1, Or.inr rfl, h', hlast 1 (Or.inr rfl) h'⟩)
    · exact Or.inl ⟨h', by simp [TangleB.tent, closeTo, h]⟩
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    simp only [TangleB.tent, closeTo, h, one_smul, add_sub_cancel, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, ← hz]
    ring
  · exact Or.inr (Or.inr ⟨0, Or.inl rfl, h, hlast 0 (Or.inl rfl) h⟩)
  · exact Or.inr (Or.inr ⟨1, Or.inr rfl, h, hlast 1 (Or.inr rfl) h⟩)

/-- **A tent meets the closed cube only along the core of its tube.** -/
theorem tent_eq_boxArcTube_zero (b : ArcIndex g f) {τ : ℝ}
    (hτ : (S.toTangleB.tent (finSumFinEquiv b) τ).2.2 ∈ Icc (0 : ℝ) S.height) :
    ∃ p ∈ Icc (0 : ℝ) 1, S.toTangleB.tent (finSumFinEquiv b) τ = boxArcTube S K b (p, 0) := by
  set i := finSumFinEquiv b
  have h0 := (S.arc_zero_mem i).2.2.2
  have hout : ∀ o, 0 < o → (S.arc i 0).2.2 + o * S.toTangleB.outward i ∉ Icc (0 : ℝ) S.height := by
    intro o ho h
    rcases h0 with h0 | h0
    · rw [TangleB.outward, if_pos h0, h0] at h
      linarith [h.1]
    · rw [TangleB.outward, if_neg (by rw [h0]; exact S.height_pos.ne'), h0] at h
      linarith [h.2]
  rcases hT.tent_legs b τ with ⟨hp, e⟩ | ⟨-, e⟩ | ⟨e', he', -, e⟩
  · exact ⟨_, Ioo_subset_Icc_self hp, e.trans (hT.boxArcTube_core b (Ioo_subset_Icc_self hp)).symm⟩
  · rw [e] at hτ
    exact absurd (by simpa using hτ) (hout 1 one_pos)
  · have hm : e' ∈ Icc (0 : ℝ) 1 := by rcases he' with rfl | rfl <;> simp
    refine ⟨e', hm, ?_⟩
    rw [e] at hτ ⊢
    have hz : (S.arc i e').2.2 = (S.arc i 0).2.2 := by
      rcases he' with rfl | rfl
      exacts [rfl, (hT.hasPairedEnds.1 i).symm]
    have ho : closeOffset τ = 0 := by
      by_contra h
      refine hout _ (lt_of_le_of_ne (closeOffset_mem_Icc τ).1 (Ne.symm h)) ?_
      rw [← hz]
      simpa using hτ
    rw [hT.boxArcTube_core b hm, ho]
    simp [Prod.mk_zero_zero]

/-- The closed curve of a component meets the part of the cube outside the open tubes of the
circles and away from the cores of the arcs nowhere. -/
theorem closedCurve_ne_cubeCoords (κ : Fin (g + f) ⊕ Fin k) {q : Space}
    (hq : q ∈ cubeExterior J) (harc : ∀ b, ∀ p ∈ Icc (0 : ℝ) 1, q ≠ K b (p, 0)) (s : ℝ) :
    S.toTangleB.closedCurve κ s ≠ cubeCoords S.toTangleB q := by
  intro e
  rcases κ with i | j
  · obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨p, hp, e'⟩ := hT.tent_eq_boxArcTube_zero b (τ := s) (by
      rw [show S.toTangleB.tent _ s = _ from e]
      exact cubeCoords_height_mem _ hq.1)
    exact harc b p hp (cubeCoords_injective _ (e.symm.trans e'))
  · refine hq.2 (mem_iUnion.2 ⟨j, (s, 0), by simp, ?_⟩)
    exact cubeCoords_injective _ ((hT.circleTube_core j s).trans e)

/-- The closed-up parallel is smooth. -/
theorem contDiff_parallelLoop (b : ArcIndex g f) : ContDiff ℝ 2 (parallelLoop S K b) :=
  contDiff_closeTo (n := 2) (by fun_prop)
    ((contDiff_infty.1 (hT.contDiff_boxArcTube b) 2).comp (contDiff_id.prodMk contDiff_const))

omit hT in
/-- The closed-up parallel has period one. -/
theorem parallelLoop_periodic (b : ArcIndex g f) : Periodic (parallelLoop S K b) 1 :=
  closeTo_periodic (fun p => (1 - p) • boxArcTube S K b (0, 1) + p • boxArcTube S K b (1, 1) + (0, 0, 0))
    fun t => boxArcTube S K b (t, 1)

/-- A point of the closed-up parallel is on the parallel, in the open box, or on the face in front
of the ends. -/
theorem parallelLoop_cases (b : ArcIndex g f) (t : ℝ) :
    (∃ p ∈ Ioo (0 : ℝ) 1, parallelLoop S K b t = boxArcTube S K b (p, 1)) ∨
      (parallelLoop S K b t).2.1 = -(1 / 12) ∧
        (parallelLoop S K b t).2.2 = (S.arc (finSumFinEquiv b) 0).2.2 := by
  have h1 : ‖(1 : ℂ)‖ ≤ 2 := by norm_num
  obtain ⟨hy0, hz0⟩ := hT.boxArcTube_end b (Or.inl rfl) h1
  obtain ⟨hy1, hz1⟩ := hT.boxArcTube_end b (Or.inr rfl) h1
  rw [← hT.hasPairedEnds.1] at hz1
  simp only [Complex.one_re] at hy0 hy1
  have hend : ∀ e : ℝ, e = 0 ∨ e = 1 → closeParam t = e →
      parallelLoop S K b t = boxArcTube S K b (e, 1) := by
    intro e he hp
    simp only [parallelLoop, closeTo, hp]
    rcases he with rfl | rfl <;> simp [Prod.mk_zero_zero]
  have hface : ∀ e : ℝ, e = 0 ∨ e = 1 → closeParam t = e →
      (parallelLoop S K b t).2.1 = -(1 / 12) ∧
        (parallelLoop S K b t).2.2 = (S.arc (finSumFinEquiv b) 0).2.2 := by
    intro e he hp
    rw [hend e he hp]
    rcases he with rfl | rfl
    exacts [⟨hy0, hz0⟩, ⟨hy1, hz1⟩]
  rcases closeOffset_or_closeParam t with h | h | h | h
  · rcases eq_zero_or_eq_one_or_mem_Ioo (closeParam_mem_Icc t) with h' | h' | h'
    · exact Or.inr (hface 0 (Or.inl rfl) h')
    · exact Or.inr (hface 1 (Or.inr rfl) h')
    · exact Or.inl ⟨_, h', by simp [parallelLoop, closeTo, h]⟩
  · refine Or.inr ?_
    simp only [parallelLoop, closeTo, h, one_smul, add_sub_cancel, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hy0, hy1, hz0, hz1]
    constructor <;> ring
  · exact Or.inr (hface 0 (Or.inl rfl) h)
  · exact Or.inr (hface 1 (Or.inr rfl) h)

end AreTubesOf

end FiniteTypeFoundations

end
