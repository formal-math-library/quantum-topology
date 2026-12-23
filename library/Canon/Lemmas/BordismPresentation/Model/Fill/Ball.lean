/-
Filling closed balls from discs in their boundary spheres.
-/
import Canon.Lemmas.BordismPresentation.Model.Fill.SphereDisc
import Canon.Lemmas.Topology.BallGluing
import Canon.Lemmas.Topology.CylinderBall
import Canon.Lemmas.Topology.RadialExtension
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Filling balls

A disc embedded in the boundary sphere of a closed ball is the lower hemisphere in suitable
coordinates of the ball.  Hence a map of the bottom and the side of a solid cylinder into the
boundary sphere extends to a homeomorphism of the cylinder with the ball.

## Main definitions

* `BordismPresentation.Model.Fill.lens`: the vertical segment over a point of the disc in the
  closed ball, parametrised by `[-1, 1]`.
* `BordismPresentation.Model.Fill.BottomSides`: the bottom and the side of the solid cylinder.

## Main results

* `BordismPresentation.Model.Fill.exists_homeomorph_of_disc`: coordinates in which a disc of the
  boundary is the lower hemisphere.
* `BordismPresentation.Model.Fill.exists_homeomorph_fill`: filling a solid cylinder from its
  bottom and side.
-/

open Set Metric Function Topology Module
open scoped unitInterval

noncomputable section

namespace BordismPresentation.Model.Fill

/-- The closed ball of three-space. -/
abbrev Ball : Type := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The closed unit disc. -/
abbrev Disc : Type := closedBall (0 : ℂ) 1

instance : CompactSpace (Disc × Icc (-1 : ℝ) 1) := by
  have : CompactSpace Disc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  infer_instance

/-- The point of space over `w` at height `z`. -/
def point (w : ℂ) (z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[w.re, w.im, z]

/-- The squared norm of a point over `w` at height `z`. -/
theorem norm_point_sq (w : ℂ) (z : ℝ) : ‖point w z‖ ^ 2 = ‖w‖ ^ 2 + z ^ 2 := by
  rw [point, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The point over `w` at height `z` determines `w` and `z`. -/
theorem point_inj {w w' : ℂ} {z z' : ℝ} (h : point w z = point w' z') : w = w' ∧ z = z' :=
  ⟨Complex.ext (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h)
    (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h),
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h⟩

/-- The half height of the ball over a point of the disc. -/
def halfHeight (w : Disc) : ℝ := √(1 - ‖(w : ℂ)‖ ^ 2)

/-- The square of the half height. -/
theorem halfHeight_sq (w : Disc) : halfHeight w ^ 2 = 1 - ‖(w : ℂ)‖ ^ 2 := by
  have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  exact Real.sq_sqrt (by nlinarith [norm_nonneg (w : ℂ)])

/-- The half height vanishes exactly on the rim. -/
theorem halfHeight_eq_zero_iff (w : Disc) : halfHeight w = 0 ↔ ‖(w : ℂ)‖ = 1 := by
  rw [← pow_eq_zero_iff two_ne_zero, halfHeight_sq, sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- The segment over a point of the disc in the closed ball, parametrised by `[-1, 1]`. -/
def lens (p : Disc × Icc (-1 : ℝ) 1) : Ball :=
  ⟨point p.1 (p.2 * halfHeight p.1), mem_closedBall_zero_iff.2 <| by
    have h : ‖point (p.1 : ℂ) (p.2 * halfHeight p.1)‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_point_sq, mul_pow, halfHeight_sq]
      have hw : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2
      nlinarith [mul_nonneg (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 p.2.2)))
        (sub_nonneg.2 ((pow_le_one₀ (norm_nonneg _) hw : ‖(p.1 : ℂ)‖ ^ 2 ≤ 1)))]
    exact abs_le_of_sq_le_sq' h zero_le_one |>.2⟩

/-- The segments depend continuously on their parameters. -/
theorem continuous_lens : Continuous lens := by
  refine Continuous.subtype_mk ?_ _
  unfold point halfHeight
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- A point of the ball determines its parameters, up to the height over the rim. -/
theorem lens_eq_iff {p p' : Disc × Icc (-1 : ℝ) 1} :
    lens p = lens p' ↔ p = p' ∨ (p.1 = p'.1 ∧ ‖(p.1 : ℂ)‖ = 1) := by
  constructor
  · intro h
    obtain ⟨hw, hz⟩ := point_inj (congrArg Subtype.val h)
    have hw' : p.1 = p'.1 := Subtype.ext hw
    by_cases h1 : ‖(p.1 : ℂ)‖ = 1
    · exact .inr ⟨hw', h1⟩
    · rw [hw'] at hz h1
      exact .inl (Prod.ext hw' (Subtype.ext (mul_right_cancel₀
        (fun hh => h1 ((halfHeight_eq_zero_iff _).1 hh)) hz)))
  · rintro (rfl | ⟨hw, h1⟩)
    · rfl
    · refine Subtype.ext ?_
      show point p.1 _ = point p'.1 _
      rw [(halfHeight_eq_zero_iff _).2 h1, ← hw, (halfHeight_eq_zero_iff _).2 h1, mul_zero,
        mul_zero]

/-- Every point of the ball lies on one of the segments. -/
theorem surjective_lens : Surjective lens := by
  intro x
  let w : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩
  let z : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 2
  have hx : point w z = (x : EuclideanSpace ℝ (Fin 3)) := by
    ext i
    fin_cases i <;> rfl
  have hn : ‖w‖ ^ 2 + z ^ 2 ≤ 1 := by
    rw [← norm_point_sq, hx]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 x.2)
  have hw : ‖w‖ ≤ 1 := by nlinarith [sq_nonneg z, norm_nonneg w]
  let W : Disc := ⟨w, mem_closedBall_zero_iff.2 hw⟩
  have hh : halfHeight W ^ 2 = 1 - ‖w‖ ^ 2 := halfHeight_sq W
  have hh0 : 0 ≤ halfHeight W := Real.sqrt_nonneg _
  have hzh : |z| ≤ halfHeight W := abs_le_of_sq_le_sq (by linarith) hh0
  by_cases h : halfHeight W = 0
  · refine ⟨(W, ⟨0, by norm_num⟩), Subtype.ext ?_⟩
    rw [h, abs_nonpos_iff] at hzh
    show point w (0 * halfHeight W) = (x : EuclideanSpace ℝ (Fin 3))
    rw [zero_mul, ← hx, hzh]
  · refine ⟨(W, ⟨z / halfHeight W, abs_le.1 (by
      rw [abs_div, abs_of_nonneg hh0]
      exact (div_le_one (lt_of_le_of_ne hh0 (Ne.symm h))).2 hzh)⟩), Subtype.ext ?_⟩
    show point w (z / halfHeight W * halfHeight W) = (x : EuclideanSpace ℝ (Fin 3))
    rw [div_mul_cancel₀ _ h, hx]

/-- A point lies on the sphere when it is an end of its segment or lies over the rim. -/
theorem norm_lens_eq_one_iff (p : Disc × Icc (-1 : ℝ) 1) :
    ‖(lens p : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔
      (p.2 : ℝ) = -1 ∨ (p.2 : ℝ) = 1 ∨ ‖(p.1 : ℂ)‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  show ‖point (p.1 : ℂ) (p.2 * halfHeight p.1)‖ ^ 2 = 1 ↔ _
  rw [norm_point_sq, mul_pow, halfHeight_sq, ← halfHeight_eq_zero_iff,
    ← pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0) (a := halfHeight p.1), halfHeight_sq]
  constructor
  · intro h
    rcases mul_eq_zero.1 (show ((p.2 : ℝ) ^ 2 - 1) * (1 - ‖(p.1 : ℂ)‖ ^ 2) = 0 by linarith)
      with h2 | h2
    · exact (sq_eq_one_iff.1 (sub_eq_zero.1 h2)).elim (fun h3 => .inr (.inl h3)) .inl
    · exact .inr (.inr h2)
  · rintro (h | h | h)
    · rw [h]; ring
    · rw [h]; ring
    · rw [h, mul_zero]; linarith

/-- The bottom end `-1`. -/
def bottom : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩

/-- The top end `1`. -/
def top : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩

/-- The parameters of the lower and of the upper hemisphere. -/
private def ends : Disc ⊕ Disc → Disc × Icc (-1 : ℝ) 1 :=
  Sum.elim (fun w => (w, bottom)) fun w => (w, top)

private theorem norm_lens_ends (x : Disc ⊕ Disc) :
    ‖(lens (ends x) : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
  (norm_lens_eq_one_iff _).2 (x.rec (fun _ => .inl rfl) fun _ => .inr (.inl rfl))

/-- The lower and the upper hemisphere, as two discs on the sphere. -/
private def hemispheres (x : Disc ⊕ Disc) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨lens (ends x), mem_sphere_zero_iff_norm.2 (norm_lens_ends x)⟩

/-- The two hemispheres meet in the rim only. -/
private theorem hemispheres_eq_iff (a b : Disc ⊕ Disc) : hemispheres a = hemispheres b ↔
    a = b ∨ ∃ w : Disc, ‖(w : ℂ)‖ = 1 ∧ (a = .inl w ∨ a = .inr w) ∧ (b = .inl w ∨ b = .inr w) := by
  have hne : bottom ≠ top := fun h => absurd (congrArg Subtype.val h) (by norm_num [bottom, top])
  have hval : hemispheres a = hemispheres b ↔ lens (ends a) = lens (ends b) :=
    ⟨fun h => Subtype.ext (congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3))) h :), fun h => by simp only [hemispheres, h]⟩
  rw [hval, lens_eq_iff]
  rcases a with w | w <;> rcases b with w' | w' <;>
    simp only [ends, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, or_false, false_or] <;>
    grind

/-- The two hemispheres cover the sphere. -/
private theorem surjective_hemispheres : Surjective hemispheres := by
  intro x
  obtain ⟨⟨w, t⟩, hwt⟩ := surjective_lens ⟨x, sphere_subset_closedBall x.2⟩
  have hn : ‖(lens (w, t) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [hwt]
    exact mem_sphere_zero_iff_norm.1 x.2
  have key : ∀ t', lens (w, t') = lens (w, t) →
      ((lens (w, t') : EuclideanSpace ℝ (Fin 3))) = x := fun t' h => by rw [h, hwt]
  rcases (norm_lens_eq_one_iff _).1 hn with h | h | h
  · exact ⟨.inl w, Subtype.ext (key _ (congrArg lens (Prod.ext rfl (Subtype.ext h.symm))))⟩
  · exact ⟨.inr w, Subtype.ext (key _ (congrArg lens (Prod.ext rfl (Subtype.ext h.symm))))⟩
  · exact ⟨.inl w, Subtype.ext (key _ (lens_eq_iff.2 (.inr ⟨rfl, h⟩)))⟩

variable {Z : Type*} [TopologicalSpace Z]

/-- **A disc in the boundary of a ball is the lower hemisphere.** -/
theorem exists_homeomorph_of_disc (θ : Z ≃ₜ Ball) (d : C(Disc, Z)) (hd : Injective d)
    (hθ : ∀ w, ‖(θ (d w) : EuclideanSpace ℝ (Fin 3))‖ = 1) :
    ∃ h : Z ≃ₜ Ball, (∀ w, h (d w) = lens (w, bottom)) ∧
      ∀ z, ‖(h z : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔
        ‖(θ z : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have : CompactSpace Disc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let e : Disc → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun w =>
    ⟨θ (d w), mem_sphere_zero_iff_norm.2 (hθ w)⟩
  have hec : Continuous e :=
    (continuous_subtype_val.comp (θ.continuous.comp d.continuous)).subtype_mk _
  have hei : Injective e := fun a b h =>
    hd (θ.injective (Subtype.ext (congrArg
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (x : EuclideanSpace ℝ (Fin 3))) h :)))
  obtain ⟨e', he'c, he'i, hrim, hmeet, hcover⟩ := exists_complementary_disc e hec hei
  let q : Disc ⊕ Disc → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := Sum.elim e e'
  have hqs : Surjective q := fun x => by
    rcases hcover ▸ mem_univ x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [⟨.inl w, rfl⟩, ⟨.inr w, rfl⟩]
  have hq : ∀ a b, q a = q b ↔ hemispheres a = hemispheres b := by
    intro a b
    rw [hemispheres_eq_iff]
    constructor
    · intro h
      rcases a with w | w <;> rcases b with w' | w'
      · exact .inl (congrArg _ (hei h))
      · have h1 := hmeet w' w h.symm
        obtain rfl : w' = w := he'i (h.symm.trans (hrim w h1).symm)
        exact .inr ⟨w', h1, .inl rfl, .inr rfl⟩
      · have h1 := hmeet w w' h
        obtain rfl : w = w' := he'i (h.trans (hrim w' h1).symm)
        exact .inr ⟨w, h1, .inr rfl, .inl rfl⟩
      · exact .inl (congrArg _ (he'i h))
    · rintro (rfl | ⟨w, h1, ha | ha, hb | hb⟩) <;> subst_vars
      exacts [rfl, rfl, (hrim w h1).symm, hrim w h1, rfl]
  have hc : Continuous hemispheres :=
    (continuous_subtype_val.comp (continuous_lens.comp (continuous_sumElim.2
      ⟨continuous_id.prodMk continuous_const, continuous_id.prodMk continuous_const⟩))).subtype_mk _
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_apply_eq_iff (continuous_sumElim.2 ⟨hec, he'c⟩) hc hqs
    surjective_hemispheres hq
  refine ⟨θ.trans (Homeomorph.radialExtensionClosedBall φ), fun w => Subtype.ext ?_, fun z => ?_⟩
  · show Homeomorph.radialExtension φ (θ (d w) : EuclideanSpace ℝ (Fin 3)) = _
    rw [Homeomorph.radialExtension_of_mem_sphere φ (e w)]
    exact congrArg Subtype.val (hφ (.inl w))
  · show ‖Homeomorph.radialExtension φ (θ z : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ _
    rw [Homeomorph.norm_radialExtension]

/-- The bottom and the side of the solid cylinder. -/
abbrev BottomSides : Type := {p : Disc × I // p.2 = 0 ∨ ‖(p.1 : ℂ)‖ = 1}

/-- The bottom and side of the cylinder as a disc: the inner half of the disc is the bottom. -/
private def sidesDisc (w : Disc) : BottomSides :=
  ⟨(⟨(2 / max 1 (2 * ‖(w : ℂ)‖)) • (w : ℂ), mem_closedBall_zero_iff.2 <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_le_one (by positivity)]
      exact le_max_right _ _⟩,
    ⟨max 0 (2 * ‖(w : ℂ)‖ - 1), le_max_left _ _, max_le zero_le_one (by
      have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
      linarith)⟩), by
    rcases le_total (2 * ‖(w : ℂ)‖) 1 with h | h
    · exact .inl (Subtype.ext (max_eq_left (by linarith)))
    · refine .inr ?_
      show ‖(2 / max 1 (2 * ‖(w : ℂ)‖)) • (w : ℂ)‖ = 1
      have h2 : 0 < 2 * ‖(w : ℂ)‖ := by linarith
      rw [max_eq_right h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_mul_eq_mul_div, div_self h2.ne']⟩

private theorem continuous_sidesDisc : Continuous sidesDisc := by
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
    (Continuous.subtype_mk ?_ _)) _
  · exact ((continuous_const.div (continuous_const.max (continuous_const.mul
      continuous_subtype_val.norm)) fun w =>
        ne_of_gt (lt_max_of_lt_left zero_lt_one)).smul continuous_subtype_val)
  · exact continuous_const.max
      ((continuous_const.mul continuous_subtype_val.norm).sub continuous_const)

private theorem injective_sidesDisc : Injective sidesDisc := by
  intro w w' h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
  have h1' : (2 / max 1 (2 * ‖(w : ℂ)‖)) • (w : ℂ) = (2 / max 1 (2 * ‖(w' : ℂ)‖)) • (w' : ℂ) :=
    congrArg Subtype.val h1
  have h2' : max 0 (2 * ‖(w : ℂ)‖ - 1) = max 0 (2 * ‖(w' : ℂ)‖ - 1) := congrArg Subtype.val h2
  have h3 : max 1 (2 * ‖(w : ℂ)‖) = max 1 (2 * ‖(w' : ℂ)‖) := by
    have key : ∀ a : ℝ, max 1 a = max 0 (a - 1) + 1 := fun a => by
      rw [← max_add_add_right]; simp
    rw [key, key, h2']
  rw [h3] at h1'
  exact Subtype.ext (smul_right_injective ℂ
    (div_ne_zero two_ne_zero (ne_of_gt (lt_max_of_lt_left zero_lt_one))) h1')

private theorem surjective_sidesDisc : Surjective sidesDisc := by
  rintro ⟨⟨v, t⟩, h⟩
  have hv : ‖(v : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
  have hn : ‖((1 + (t : ℝ)) / 2) • (v : ℂ)‖ = (1 + (t : ℝ)) / 2 * ‖(v : ℂ)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.1])]
  refine ⟨⟨((1 + (t : ℝ)) / 2) • (v : ℂ), mem_closedBall_zero_iff.2 (by
    rw [hn]; nlinarith [t.2.1, t.2.2, norm_nonneg (v : ℂ)])⟩, Subtype.ext ?_⟩
  have hmax : max 1 (2 * ((1 + (t : ℝ)) / 2 * ‖(v : ℂ)‖)) = 1 + (t : ℝ) ∧
      max 0 (2 * ((1 + (t : ℝ)) / 2 * ‖(v : ℂ)‖) - 1) = t := by
    rcases h with h | h
    · change t = 0 at h
      subst h
      exact ⟨by rw [max_eq_left (by push_cast; nlinarith)]; simp,
        by rw [max_eq_left (by push_cast; nlinarith)]; simp⟩
    · change ‖(v : ℂ)‖ = 1 at h
      exact ⟨by rw [h, max_eq_right (by linarith [t.2.1])]; ring,
        by rw [h, max_eq_right (by linarith [t.2.1])]; ring⟩
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show (2 / max 1 (2 * ‖((1 + (t : ℝ)) / 2) • (v : ℂ)‖)) • ((1 + (t : ℝ)) / 2) • (v : ℂ) = v
    have : (1 + (t : ℝ)) ≠ 0 := by linarith [t.2.1]
    rw [hn, hmax.1, smul_smul, show 2 / (1 + (t : ℝ)) * ((1 + (t : ℝ)) / 2) = 1 by field_simp,
      one_smul]
  · show max 0 (2 * ‖((1 + (t : ℝ)) / 2) • (v : ℂ)‖ - 1) = (t : ℝ)
    rw [hn, hmax.2]

/-- The solid cylinder is a ball, with the bottom, the side and the top as its sphere. -/
theorem exists_homeomorph_cylinder_ball : ∃ θ : Disc × I ≃ₜ Ball, ∀ p,
    ‖(θ p : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ p.2 = 0 ∨ p.2 = 1 ∨ ‖(p.1 : ℂ)‖ = 1 := by
  have hint : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F],
      (interior (closedBall (0 : F) 1)).Nonempty := fun F _ _ =>
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
  obtain ⟨c, hc⟩ := Convex.exists_homeomorph_of_finrank_eq
    (E := ℂ × ℝ) (F := EuclideanSpace ℝ (Fin 3))
    (by rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self,
      finrank_euclideanSpace_fin])
    (convex_closedBall (0 : ℂ × ℝ) 1) (isCompact_closedBall _ _) (hint _)
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (isCompact_closedBall _ _) (hint _)
  let k : Disc × I → closedBall (0 : ℂ × ℝ) 1 := fun p =>
    ⟨((p.1 : ℂ), 2 * (p.2 : ℝ) - 1), mem_closedBall_zero_iff.2 (max_le
      (mem_closedBall_zero_iff.1 p.1.2)
      (abs_le.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩))⟩
  have : CompactSpace Disc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hkc : Continuous k := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hkb : Bijective k := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
      have h2' : 2 * (a.2 : ℝ) - 1 = 2 * (b.2 : ℝ) - 1 := h2
      exact Prod.ext (Subtype.ext h1) (Subtype.ext (by linarith))
    · have hy := max_le_iff.1 (mem_closedBall_zero_iff.1 y.2 : max _ _ ≤ (1 : ℝ))
      have hy2 := abs_le.1 hy.2
      exact ⟨(⟨y.1.1, mem_closedBall_zero_iff.2 hy.1⟩, ⟨(y.1.2 + 1) / 2, by
        constructor <;> linarith⟩), Subtype.ext (Prod.ext rfl
          (show 2 * ((y.1.2 + 1) / 2) - 1 = y.1.2 by ring))⟩
  refine ⟨(hkc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k hkb)).trans c, fun p => ?_⟩
  show ‖(c (k p) : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ _
  rw [← mem_sphere_zero_iff_norm, ← frontier_closedBall _ one_ne_zero, ← hc,
    frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]
  show max ‖(p.1 : ℂ)‖ |2 * (p.2 : ℝ) - 1| = 1 ↔ _
  constructor
  · intro h
    rcases max_choice ‖(p.1 : ℂ)‖ |2 * (p.2 : ℝ) - 1| with h' | h' <;> rw [h'] at h
    · exact .inr (.inr h)
    · rcases (abs_eq zero_le_one).1 h with h | h
      · exact .inr (.inl (Subtype.ext (by rw [Set.Icc.coe_one]; linarith)))
      · exact .inl (Subtype.ext (by rw [Set.Icc.coe_zero]; linarith))
  · have hw : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2
    rintro (h | h | h)
    · rw [h]; simpa using hw
    · rw [h]; norm_num; exact hw
    · rw [h]
      exact max_eq_left (abs_le.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)

/-- **Filling a ball.**  An injective map of the bottom and the side of the solid cylinder into
the boundary sphere of a closed ball extends to a homeomorphism of the cylinder with the ball,
which carries top, bottom and side onto the sphere. -/
theorem exists_homeomorph_fill (θ : Z ≃ₜ Ball) (e : C(BottomSides, Z)) (he : Injective e)
    (hθ : ∀ p, ‖(θ (e p) : EuclideanSpace ℝ (Fin 3))‖ = 1) :
    ∃ g : Disc × I ≃ₜ Z, (∀ p : BottomSides, g p = e p) ∧
      ∀ p, ‖(θ (g p) : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔
        p.2 = 0 ∨ p.2 = 1 ∨ ‖(p.1 : ℂ)‖ = 1 := by
  obtain ⟨c, hc⟩ := exists_homeomorph_cylinder_ball
  let s : C(Disc, BottomSides) := ⟨sidesDisc, continuous_sidesDisc⟩
  obtain ⟨h₁, h₁d, h₁n⟩ := exists_homeomorph_of_disc c
    ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp s)
    (Subtype.val_injective.comp injective_sidesDisc)
    fun w => (hc _).2 ((sidesDisc w).2.imp_right .inr)
  obtain ⟨h₂, h₂d, h₂n⟩ := exists_homeomorph_of_disc θ (e.comp s)
    (he.comp injective_sidesDisc) fun w => hθ _
  refine ⟨h₁.trans h₂.symm, fun p => ?_, fun p => ?_⟩
  · obtain ⟨w, rfl⟩ := surjective_sidesDisc p
    show h₂.symm (h₁ _) = _
    rw [show h₁ (sidesDisc w : Disc × I) = _ from h₁d w, ← h₂d w, h₂.symm_apply_apply]
    rfl
  · show ‖(θ (h₂.symm (h₁ p)) : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ _
    rw [← h₂n, h₂.apply_symm_apply, h₁n, hc]

end BordismPresentation.Model.Fill
