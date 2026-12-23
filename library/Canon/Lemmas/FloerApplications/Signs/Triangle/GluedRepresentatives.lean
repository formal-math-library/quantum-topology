/-
The classes of representatives of triangles with a strip spliced at one of the three corners.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerApplications.ContactIndependence.CornerPoint
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedClass
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue

/-!
# Classes of glued representatives of triangles

A representative that is static beyond `R` stands at its corners there.  So the map of
`glueIncoming`, `glueCorner` or `glueOutgoing` at a length `T ≥ R + 1` is a triangle of the class of
the triangle spliced with that of the disc at the first, the middle or the last vertex.

## Main results

* `FarFloer.Signs.map_eq_of_isTriangleStatic`: where static representatives stand.
* `FarFloer.Signs.exists_map_glueIncoming`, `FarFloer.Signs.exists_map_glueCorner`,
  `FarFloer.Signs.exists_map_glueOutgoing`: the maps are triangles.
* `FarFloer.Signs.eq_spliceFirst_of_glueIncoming`, `FarFloer.Signs.eq_spliceSecond_of_glueCorner`,
  `FarFloer.Signs.eq_spliceThird_of_glueOutgoing`: the classes of representatives.
-/

open scoped Manifold ContDiff Real
open Set Metric Filter Topology Complex HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
  FarFloer.ContactIndependence FarFloer.ContactIndependence.TriangleOrientation

noncomputable section

namespace FarFloer.Signs

/-- The turn by `-i` of the closed disc. -/
def cornerTurn : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨(circleNegI : ℂ) * z, mem_closedBall_zero_iff.2 (by
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 z.2)⟩, by fun_prop⟩

/-- The points of the middle end are those of the first end, turned. -/
theorem endPoint_negI (s : Icc (0 : ℝ) 1) (t : ℝ) :
    endPoint circleNegI (-1) (s, t) = cornerTurn (GLUB.stripPointIn s (-t)) :=
  Subtype.ext (by
    simp [endPoint, cornerTurn, GLUB.stripPointIn, StripPath.stripPoint, StripPath.stripPair])

/-- The strip point is the one of the map of the strip. -/
theorem coe_stripPointIn (s : Icc (0 : ℝ) 1) (t : ℝ) :
    (GLUB.stripPointIn s t : ℂ) = HeegaardFloer.stripPoint ((s : ℝ), t) := by
  change stripMap (StripPath.stripPair (t, s)) = _
  rw [HeegaardFloer.stripPoint, stripMap, StripPath.stripPair]
  ring_nf

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A map of the disc that stands still below a time of the strip stands at its value at `-i`. -/
theorem eq_bottom_of_static (u : C(closedBall (0 : ℂ) 1, X)) {s : Icc (0 : ℝ) 1} {R : ℝ}
    (h : ∀ t ≤ -R, u (GLUB.stripPointIn s t) = u (GLUB.stripPointIn s (-R))) {t : ℝ}
    (ht : t ≤ -R) : u (GLUB.stripPointIn s t) = u StripPath.bottomPoint := by
  rw [h t ht]
  refine tendsto_nhds_unique ?_
    (((ContinuousEvalConst.continuous_eval_const s).tendsto _).comp
      (StripPath.tendsto_stripArc_atBot u))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-R)] with t' ht'
  exact (h t' ht').symm

/-- A map of the disc that stands still above a time of the strip stands at its value at `i`. -/
theorem eq_top_of_static (u : C(closedBall (0 : ℂ) 1, X)) {s : Icc (0 : ℝ) 1} {R : ℝ}
    (h : ∀ t, R ≤ t → u (GLUB.stripPointIn s t) = u (GLUB.stripPointIn s R)) {t : ℝ}
    (ht : R ≤ t) : u (GLUB.stripPointIn s t) = u StripPath.topPoint := by
  rw [h t ht]
  refine tendsto_nhds_unique ?_
    (((ContinuousEvalConst.continuous_eval_const s).tendsto _).comp
      (StripPath.tendsto_stripArc_atTop u))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop R] with t' ht'
  exact (h t' ht').symm

/-- Half plane points related by the change at the middle vertex give points turned by `-i`. -/
theorem stripPoint_eq_of_halfPlanePoint {p q : ℝ × ℝ}
    (hw : ContactIndependence.halfPlanePoint q + 1 ≠ 0)
    (h : ContactIndependence.halfPlanePoint p =
      (ContactIndependence.halfPlanePoint q - 1) / (ContactIndependence.halfPlanePoint q + 1)) :
    HeegaardFloer.stripPoint p = -I * HeegaardFloer.stripPoint q := by
  have hE : ∀ r : ℝ × ℝ,
      Complex.exp (I * π * (r.1 + I * r.2)) = ContactIndependence.halfPlanePoint r := fun _ => rfl
  simp only [HeegaardFloer.stripPoint, hE, h]
  generalize ContactIndependence.halfPlanePoint q = w at hw ⊢
  have h1 : (1 : ℂ) + I ≠ 0 := fun e => by simpa using congrArg Complex.re e
  have hnum : (w - 1) / (w + 1) - I = (1 - I) * (w - I) / (w + 1) := by
    rw [div_sub' hw]
    congr 1
    linear_combination -I_mul_I
  have hden : (w - 1) / (w + 1) + I = (1 + I) * (w + I) / (w + 1) := by
    rw [div_add' _ _ _ hw]
    congr 1
    linear_combination -I_mul_I
  have hr : (1 - I) / (1 + I) = -I := by
    rw [div_eq_iff h1]
    linear_combination I_mul_I
  rw [hnum, hden, mul_div_assoc, div_div_div_cancel_right₀ hw, mul_div_mul_comm, hr, mul_div_assoc]

/-- The middle end lies in the triangle. -/
theorem cornerPoint_mem_triangleStrip {q : ℝ × ℝ} (hq : q.2 < 0) (hs : q.1 ∈ Icc (0 : ℝ) 1) :
    cornerPoint q ∈ triangleStrip := by
  have hm1 := sub_one_ne_zero hq
  have hp1 := add_one_ne_zero hq
  have him : 0 ≤ (ContactIndependence.halfPlanePoint q).im := by
    rw [halfPlanePoint_re_im, im_ofReal_mul, exp_ofReal_mul_I_im]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs.1)
        (mul_le_of_le_one_right Real.pi_pos.le hs.2))
  have hzim : 0 ≤ ((ContactIndependence.halfPlanePoint q - 1) /
      (ContactIndependence.halfPlanePoint q + 1)).im := by
    rw [div_im, ← sub_div]
    refine div_nonneg ?_ (normSq_nonneg _)
    simp only [sub_im, one_im, sub_zero, add_re, one_re, sub_re, add_im, add_zero]
    nlinarith
  have h1 : (cornerPoint q).1 = ((ContactIndependence.halfPlanePoint q - 1) /
      (ContactIndependence.halfPlanePoint q + 1)).arg / π := by
    rw [cornerPoint, equivRealProd_apply, ← div_div, div_ofReal_re]
    simp [div_I, log_im]
  refine ⟨⟨?_, mem_univ _⟩, fun h => ?_⟩
  · rw [h1]
    exact ⟨div_nonneg (arg_nonneg_iff.2 hzim) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (arg_le_pi _)⟩
  · have h0 := halfPlanePoint_cornerPoint hq
    rw [mem_singleton_iff.1 h, eq_div_iff hp1] at h0
    simp [ContactIndependence.halfPlanePoint] at h0
    norm_num [sub_eq_add_neg] at h0

/-- A point of the triangle deep in the middle end is the turned point of its coordinates. -/
theorem stripPoint_eq_of_cornerCoordinate {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1)
    (hc : (cornerCoordinate p).2 < 0) :
    (cornerCoordinate p).1 ∈ Icc (0 : ℝ) 1 ∧
      HeegaardFloer.stripPoint p = -I * HeegaardFloer.stripPoint (cornerCoordinate p) := by
  set E := ContactIndependence.halfPlanePoint p with hE
  have hzero : (1 + E) / (1 - E) ≠ 0 := fun h => by
    simp [cornerCoordinate, ← hE, h] at hc
  have h1 : 1 - E ≠ 0 := fun h => hzero (by rw [h, div_zero])
  have him : 0 ≤ E.im := by
    rw [hE, halfPlanePoint_re_im, im_ofReal_mul, exp_ofReal_mul_I_im]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hp.1)
        (mul_le_of_le_one_right Real.pi_pos.le hp.2))
  have hw : ContactIndependence.halfPlanePoint (cornerCoordinate p) = (1 + E) / (1 - E) := by
    rw [cornerCoordinate, halfPlanePoint_equivRealProd, ← hE,
      mul_div_cancel₀ _ (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)),
      exp_log hzero]
  refine ⟨?_, stripPoint_eq_of_halfPlanePoint (add_one_ne_zero hc) ?_⟩
  · have hzim : 0 ≤ ((1 + E) / (1 - E)).im := by
      rw [div_im, ← sub_div]
      refine div_nonneg ?_ (normSq_nonneg _)
      simp only [sub_im, one_im, zero_add, add_re, one_re, sub_re, add_im, zero_sub]
      nlinarith
    have h2 : (cornerCoordinate p).1 = ((1 + E) / (1 - E)).arg / π := by
      rw [cornerCoordinate, equivRealProd_apply, ← div_div, div_ofReal_re, ← hE]
      simp [div_I, log_im]
    rw [h2]
    exact ⟨div_nonneg (arg_nonneg_iff.2 hzim) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (arg_le_pi _)⟩
  · rw [hw, ← hE]
    field_simp
    ring

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Ta Tb Tc : Set X} {x x' y y' v v' : X} {r r' : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {R T : ℝ}

omit [T2Space X] in
/-- A point of the strip other than the origin is in the triangle. -/
theorem mem_triangleStrip {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : (s, t) ≠ (0 : ℝ × ℝ)) :
    (s, t) ∈ triangleStrip :=
  ⟨⟨hs, mem_univ _⟩, h⟩

omit [T2Space X] in
/-- The class of a representative is that of every triangle that its map is. -/
theorem eq_mk_of_map_eq {u : C(closedBall (0 : ℂ) 1, X)} {ψ : TriangleClass Ta Tb Tc x y v}
    (hr : IsOverTriangle r K ψ) (hu : IsWhitneyTriangle Ta Tb Tc x y v u)
    (h : ∀ p ∈ triangleStrip, r.map p = diskExtension u (HeegaardFloer.stripPoint p)) :
    ψ = Quot.mk _ ⟨u, hu⟩ := by
  obtain ⟨⟨w, hw, rfl, hmap⟩, -⟩ := hr
  simp only [diskExtension_stripPoint_eq] at h hmap
  obtain rfl := eq_of_stripForm_eq hw hu fun s hs t h0 =>
    (hmap _ (mem_triangleStrip hs h0)).symm.trans (h _ (mem_triangleStrip hs h0))
  rfl

/-- A static representative of a triangle stands at its corners near them. -/
theorem map_eq_of_isTriangleStatic {ψ : TriangleClass Ta Tb Tc x y v} (hr : IsOverTriangle r K ψ)
    (hst : IsTriangleStatic r K Jab Jbc Jac R) (s : Icc (0 : ℝ) 1) {t : ℝ} (ht : t ≤ -R) :
    r.map ((s : ℝ), t) = x ∧ r.map ((s : ℝ), -t) = v ∧ r.map (cornerPoint ((s : ℝ), t)) = y := by
  obtain ⟨⟨u, hu, -, h⟩, -⟩ := hr
  have hR1 := hst.1
  have hne : ∀ {t' : ℝ}, t' ≠ 0 → ((s : ℝ), t') ∈ triangleStrip := fun h' =>
    mem_triangleStrip s.2 fun e => h' (congrArg Prod.snd e)
  have hu' : ∀ {t' : ℝ}, t' ≠ 0 → u (GLUB.stripPointIn s t') = r.map ((s : ℝ), t') := fun h' => by
    rw [GLUB.apply_stripPointIn, h _ (hne h'), diskExtension_stripPoint_eq]
  have hc : ∀ {t' : ℝ}, t' ≤ -R → u (cornerTurn (GLUB.stripPointIn s t')) =
      r.map (cornerPoint ((s : ℝ), t')) := fun {t'} h' => by
    have hq : (((s : ℝ), t') : ℝ × ℝ).2 < 0 := show t' < 0 by linarith
    rw [h _ (cornerPoint_mem_triangleStrip hq s.2),
      stripPoint_eq_of_halfPlanePoint (add_one_ne_zero hq) (halfPlanePoint_cornerPoint hq),
      ← coe_stripPointIn]
    exact (Pinch.diskExtension_coe u _).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← hu' (by linarith)]
    refine (eq_bottom_of_static u (R := R) (fun t' ht' => ?_) ht).trans (hu.1 _ rfl)
    rw [hu' (by linarith), hu' (by linarith)]
    exact (hst.2 s s.2 t' ht').1.1
  · rw [← hu' (by linarith)]
    refine (eq_top_of_static u (R := R) (fun t' ht' => ?_) (le_neg.1 ht)).trans (hu.2.2.1 _ rfl)
    rw [hu' (by linarith), hu' (by linarith)]
    simpa using (hst.2 s s.2 (-t') (by linarith)).2.1.1
  · rw [← hc ht]
    refine (eq_bottom_of_static (u.comp cornerTurn) (R := R) (fun t' ht' => ?_) ht).trans
      (hu.2.1 _ (by simp [cornerTurn, circleNegI, StripPath.bottomPoint]))
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hc ht', hc le_rfl]
    exact (hst.2 s s.2 t' ht').2.2.1

omit [T2Space X] in
/-- A point of an outer end whose time is given lies in no deeper part of the end. -/
theorem notMem_endPoint_one {σ : ℝ} (hσ : σ * σ = 1) {s : Icc (0 : ℝ) 1} {t : ℝ}
    (h : ¬T < σ * t) : GLUB.stripPointIn s t ∉ endPoint 1 σ '' (univ ×ˢ Ioi T) := by
  rintro ⟨⟨s', t'⟩, ⟨-, ht'⟩, e⟩
  rw [endPoint_one] at e
  have e' : σ * t' = t := congrArg Prod.fst (StripPath.stripPoint_injective e)
  rw [← e', ← mul_assoc, hσ, one_mul] at h
  exact h ht'

/-- **A disc spliced at the first corner** is a triangle of the spliced class. -/
theorem exists_map_glueIncoming {φ : WhitneyClass Ta Tb x x'} {ψ : TriangleClass Ta Tb Tc x' y v}
    (hr' : r'.IsOver φ) (hr : IsOverTriangle r K ψ) (hst' : r'.IsStaticBeyond R)
    (hst : IsTriangleStatic r K Jab Jbc Jac R) (hT : R + 1 ≤ T) :
    ∃ (u : C(closedBall (0 : ℂ) 1, X)) (h : IsWhitneyTriangle Ta Tb Tc x y v u),
      Quot.mk _ ⟨u, h⟩ = spliceFirst φ ψ ∧ ∀ p ∈ triangleStrip,
        (glueIncoming r' r T).map p = diskExtension u (HeegaardFloer.stripPoint p) := by
  obtain ⟨⟨u₁, hu₁, rfl, h₁⟩, -⟩ := hr'
  obtain ⟨⟨u₂, hu₂, rfl, h₂⟩, -⟩ := id hr
  simp only [diskExtension_stripPoint_eq] at h₁ h₂ ⊢
  have hR1 := hst.1
  have hR : |R| = R := abs_of_nonneg (zero_le_one.trans hR1)
  have hs₁ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), t ≤ -R → u₁ (endPoint 1 (-1) (s, t)) = x' :=
    fun s t ht => by
      rw [endPoint_one, GLUB.apply_stripPointIn]
      exact stripForm_eq_of_le hu₁ h₁ hst' s.2 (by rw [hR]; linarith)
  have hs₂ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), R ≤ t → u₂ (endPoint 1 (-1) (s, t)) = x' :=
    fun s t ht => by
      have h0 : ((s : ℝ), -t) ≠ (0 : ℝ × ℝ) := fun e => by
        have : -t = 0 := congrArg Prod.snd e
        linarith
      rw [endPoint_one, neg_one_mul, GLUB.apply_stripPointIn, ← h₂ _ (mem_triangleStrip s.2 h0)]
      exact (map_eq_of_isTriangleStatic hr hst s (neg_le_neg ht)).1
  obtain ⟨u, hu, e, hin, hoff⟩ := exists_eq_spliceFirst hu₁ hu₂ (by linarith) hT hs₁ hs₂
  refine ⟨u, hu, e, fun ⟨s, t⟩ hp => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s' : Icc (0 : ℝ) 1, (s' : ℝ) = s := ⟨⟨s, hp.1.1⟩, rfl⟩
  rw [← GLUB.apply_stripPointIn]
  show (if t ≤ -T then r'.map ((s : ℝ), t + 2 * T) else r.map ((s : ℝ), t)) = _
  by_cases ht : T - 1 < -1 * t
  · have hz := hin s (-t) (by linarith)
    rw [endPoint_one, endPoint_one, neg_one_mul, neg_neg,
      show -1 * (-t - 2 * T) = t + 2 * T by ring, GLUB.apply_stripPointIn u₁,
      GLUB.apply_stripPointIn u₂] at hz
    rw [hz, h₁ _ ⟨s.2, mem_univ _⟩, h₂ _ hp]
    rcases lt_trichotomy T (-t) with hlt | heq | hgt
    · rw [if_pos (by linarith), if_pos hlt]
    · have e₁ := hs₁ s (-t - 2 * T) (by linarith)
      have e₂ := hs₂ s (-t) (by linarith)
      rw [endPoint_one, GLUB.apply_stripPointIn, show -1 * (-t - 2 * T) = t + 2 * T by ring] at e₁
      rw [endPoint_one, GLUB.apply_stripPointIn, neg_one_mul, neg_neg] at e₂
      rw [if_pos (by linarith), if_neg (by linarith), e₁, e₂]
    · rw [if_neg (by linarith), if_neg (by linarith)]
  · rw [hoff (GLUB.stripPointIn s t)
      (fun e => StripPath.stripPoint_ne_bottomPoint _ (Subtype.ext e))
      (notMem_endPoint_one (by norm_num) ht), GLUB.apply_stripPointIn, ← h₂ _ hp,
      if_neg (by linarith)]

/-- **A disc spliced at the first corner** gives the spliced class. -/
theorem eq_spliceFirst_of_glueIncoming {φ : WhitneyClass Ta Tb x x'}
    {ψ : TriangleClass Ta Tb Tc x' y v} {χ : TriangleClass Ta Tb Tc x y v} (hr' : r'.IsOver φ)
    (hr : IsOverTriangle r K ψ) (hst' : r'.IsStaticBeyond R)
    (hst : IsTriangleStatic r K Jab Jbc Jac R) (hT : R + 1 ≤ T)
    (hχ : IsOverTriangle (glueIncoming r' r T) K χ) : χ = spliceFirst φ ψ := by
  obtain ⟨u, hu, e, h⟩ := exists_map_glueIncoming hr' hr hst' hst hT
  exact (eq_mk_of_map_eq hχ hu h).trans e

/-- **A disc spliced at the last corner** is a triangle of the spliced class. -/
theorem exists_map_glueOutgoing {ψ : TriangleClass Ta Tb Tc x y v'} {φ : WhitneyClass Ta Tc v' v}
    (hr : IsOverTriangle r K ψ) (hr' : r'.IsOver φ) (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hst' : r'.IsStaticBeyond R) (hT : R + 1 ≤ T) :
    ∃ (u : C(closedBall (0 : ℂ) 1, X)) (h : IsWhitneyTriangle Ta Tb Tc x y v u),
      Quot.mk _ ⟨u, h⟩ = spliceThird ψ φ ∧ ∀ p ∈ triangleStrip,
        (glueOutgoing r r' T).map p = diskExtension u (HeegaardFloer.stripPoint p) := by
  obtain ⟨⟨u₂, hu₂, rfl, h₂⟩, -⟩ := hr'
  obtain ⟨⟨u₁, hu₁, rfl, h₁⟩, -⟩ := id hr
  simp only [diskExtension_stripPoint_eq] at h₁ h₂ ⊢
  have hR1 := hst.1
  have hR : |R| = R := abs_of_nonneg (zero_le_one.trans hR1)
  have hs₂ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), t ≤ -R → u₂ (endPoint 1 1 (s, t)) = v' :=
    fun s t ht => by
      rw [endPoint_one, GLUB.apply_stripPointIn]
      exact stripForm_eq_of_le_neg hu₂ h₂ hst' s.2 (by rw [hR]; linarith)
  have hs₁ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), R ≤ t → u₁ (endPoint 1 1 (s, t)) = v' :=
    fun s t ht => by
      have h0 : ((s : ℝ), t) ≠ (0 : ℝ × ℝ) := fun e => by
        have : t = 0 := congrArg Prod.snd e
        linarith
      rw [endPoint_one, one_mul, GLUB.apply_stripPointIn, ← h₁ _ (mem_triangleStrip s.2 h0),
        ← neg_neg t]
      exact (map_eq_of_isTriangleStatic hr hst s (neg_le_neg ht)).2.1
  obtain ⟨u, hu, e, hin, hoff⟩ := exists_eq_spliceThird hu₁ hu₂ (by linarith) hT hs₁ hs₂
  refine ⟨u, hu, e, fun ⟨s, t⟩ hp => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s' : Icc (0 : ℝ) 1, (s' : ℝ) = s := ⟨⟨s, hp.1.1⟩, rfl⟩
  rw [← GLUB.apply_stripPointIn]
  show (if T ≤ t then r'.map ((s : ℝ), t - 2 * T) else r.map ((s : ℝ), t)) = _
  by_cases ht : T - 1 < 1 * t
  · have hz := hin s t (by linarith)
    rw [endPoint_one, endPoint_one, one_mul, one_mul, GLUB.apply_stripPointIn u₁,
      GLUB.apply_stripPointIn u₂] at hz
    rw [hz, h₁ _ hp, h₂ _ ⟨s.2, mem_univ _⟩]
    rcases lt_trichotomy T t with hlt | heq | hgt
    · rw [if_pos hlt.le, if_pos hlt]
    · have e₁ := hs₁ s t (by linarith)
      have e₂ := hs₂ s (t - 2 * T) (by linarith)
      rw [endPoint_one, GLUB.apply_stripPointIn, one_mul] at e₁ e₂
      rw [if_pos heq.le, if_neg heq.not_lt, e₁, e₂]
    · rw [if_neg (by linarith), if_neg (by linarith)]
  · rw [hoff (GLUB.stripPointIn s t) (fun e => StripPath.stripPoint_ne_topPoint _ (Subtype.ext e))
      (notMem_endPoint_one (by norm_num) ht), GLUB.apply_stripPointIn, ← h₁ _ hp,
      if_neg (by linarith)]

/-- **A disc spliced at the last corner** gives the spliced class. -/
theorem eq_spliceThird_of_glueOutgoing {ψ : TriangleClass Ta Tb Tc x y v'}
    {φ : WhitneyClass Ta Tc v' v} {χ : TriangleClass Ta Tb Tc x y v} (hr : IsOverTriangle r K ψ)
    (hr' : r'.IsOver φ) (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hT : R + 1 ≤ T) (hχ : IsOverTriangle (glueOutgoing r r' T) K χ) :
    χ = spliceThird ψ φ := by
  obtain ⟨u, hu, e, h⟩ := exists_map_glueOutgoing hr hr' hst hst' hT
  exact (eq_mk_of_map_eq hχ hu h).trans e

/-- **A disc spliced at the middle corner** is a triangle of the spliced class. -/
theorem exists_map_glueCorner {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {φ : WhitneyClass Tb Tc y y'} {ψ : TriangleClass Ta Tb Tc x y' v} (hr : IsOverTriangle r K ψ)
    (hr' : r'.IsOver φ) (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hT : R + 1 ≤ T) :
    ∃ (u : C(closedBall (0 : ℂ) 1, X)) (h : IsWhitneyTriangle Ta Tb Tc x y v u),
      Quot.mk _ ⟨u, h⟩ = spliceSecond φ ψ ∧ ∀ p ∈ triangleStrip,
        (glueCorner r r' J T).map p = diskExtension u (HeegaardFloer.stripPoint p) := by
  obtain ⟨⟨u₁, hu₁, rfl, h₁⟩, -⟩ := hr'
  obtain ⟨⟨u₂, hu₂, rfl, h₂⟩, -⟩ := id hr
  simp only [diskExtension_stripPoint_eq] at h₁
  have hR1 := hst.1
  have hR : |R| = R := abs_of_nonneg (zero_le_one.trans hR1)
  -- the values deep in the middle end
  have hpoint : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), 0 < t → (endPoint circleNegI (-1) (s, t) : ℂ) =
      HeegaardFloer.stripPoint (cornerPoint ((s : ℝ), -t)) := fun s t ht => by
    have hq : (((s : ℝ), -t) : ℝ × ℝ).2 < 0 := neg_lt_zero.2 ht
    rw [stripPoint_eq_of_halfPlanePoint (add_one_ne_zero hq) (halfPlanePoint_cornerPoint hq),
      ← coe_stripPointIn, endPoint_negI]
    rfl
  have hs₁ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), t ≤ -R → u₁ (endPoint 1 (-1) (s, t)) = y' :=
    fun s t ht => by
      rw [endPoint_one, GLUB.apply_stripPointIn]
      exact stripForm_eq_of_le hu₁ h₁ hst' s.2 (by rw [hR]; linarith)
  have hs₂ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), R ≤ t →
      u₂ (endPoint circleNegI (-1) (s, t)) = y' := fun s t ht => by
    rw [← Pinch.diskExtension_coe u₂, hpoint s t (by linarith),
      ← h₂ _ (cornerPoint_mem_triangleStrip (show -t < 0 by linarith) s.2)]
    exact (map_eq_of_isTriangleStatic hr hst s (neg_le_neg ht)).2.2
  obtain ⟨u, hu, e, hin, hoff⟩ := exists_eq_spliceSecond hu₁ hu₂ (by linarith) hT hs₁ hs₂
  refine ⟨u, hu, e, fun p hp => ?_⟩
  show (if (cornerCoordinate p).2 ≤ -T then r'.map (stripPointAtCorner T p) else r.map p) = _
  by_cases ht : (cornerCoordinate p).2 < -(T - 1)
  · obtain ⟨hs, hsp⟩ := stripPoint_eq_of_cornerCoordinate hp.1.1 (show _ < (0 : ℝ) by linarith)
    have hq : (endPoint circleNegI (-1) (⟨_, hs⟩, -(cornerCoordinate p).2) : ℂ) =
        HeegaardFloer.stripPoint p := by
      rw [endPoint_negI, neg_neg, hsp, ← coe_stripPointIn ⟨_, hs⟩]
      rfl
    rw [← hq, Pinch.diskExtension_coe, hin ⟨_, hs⟩ _ (by linarith)]
    have hr₁ : r'.map (stripPointAtCorner T p) =
        u₁ (endPoint 1 (-1) (⟨_, hs⟩, -(cornerCoordinate p).2 - 2 * T)) := by
      rw [h₁ (stripPointAtCorner T p) ⟨hs, mem_univ _⟩, endPoint_one, GLUB.apply_stripPointIn,
        stripPointAtCorner]
      ring_nf
    have hr₂ : r.map p = u₂ (endPoint circleNegI (-1) (⟨_, hs⟩, -(cornerCoordinate p).2)) := by
      rw [h₂ _ hp, ← hq, Pinch.diskExtension_coe]
    rcases lt_trichotomy T (-(cornerCoordinate p).2) with hlt | heq | hgt
    · rw [if_pos (by linarith), if_pos hlt, hr₁]
    · rw [if_pos (by linarith), if_neg heq.not_lt, hr₁, hs₁ _ _ (by linarith),
        hs₂ _ _ (by linarith)]
    · rw [if_neg (by linarith), if_neg hgt.not_gt, hr₂]
  · obtain ⟨z, hz⟩ : ∃ z : closedBall (0 : ℂ) 1, z = GLUB.stripPointIn ⟨p.1, hp.1.1⟩ p.2 := ⟨_, rfl⟩
    have hzp : (z : ℂ) = HeegaardFloer.stripPoint p := hz ▸ coe_stripPointIn _ _
    have hinj : ∀ q ∈ HeegaardFloer.strip, HeegaardFloer.stripPoint q = z → q = p :=
      fun q hq e => by
        have := StripPath.stripPoint_injective (a₁ := (q.2, ⟨q.1, hq.1⟩))
          (a₂ := (p.2, ⟨p.1, hp.1.1⟩))
          (Subtype.ext ((coe_stripPointIn ⟨q.1, hq.1⟩ q.2).trans (e.trans (congrArg _ hz))))
        simpa [Prod.ext_iff, and_comm] using this
    have hz1 : (z : ℂ) ≠ -1 := fun e => hp.2 (by
      refine (hinj 0 ⟨by simp, mem_univ _⟩ ?_).symm
      rw [e, ← coe_stripPointIn_zero (s := 0) rfl]
      exact (coe_stripPointIn 0 0).symm)
    have hz2 : z ∉ endPoint circleNegI (-1) '' (univ ×ˢ Ioi (T - 1)) := by
      rintro ⟨⟨s, t⟩, ⟨-, ht'⟩, e⟩
      rw [mem_Ioi] at ht'
      have hq : (((s : ℝ), -t) : ℝ × ℝ).2 < 0 := neg_lt_zero.2 (by linarith)
      have := hinj _ (cornerPoint_mem_triangleStrip hq s.2).1
        ((hpoint s t (by linarith)).symm.trans (congrArg _ e))
      rw [← this, cornerCoordinate_cornerPoint hq s.2] at ht
      exact ht (neg_lt_neg ht')
    rw [← hzp, Pinch.diskExtension_coe, hoff z hz1 hz2, if_neg (by linarith), h₂ _ hp, ← hzp,
      Pinch.diskExtension_coe]

/-- **A disc spliced at the middle corner** gives the spliced class. -/
theorem eq_spliceSecond_of_glueCorner {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {φ : WhitneyClass Tb Tc y y'} {ψ : TriangleClass Ta Tb Tc x y' v}
    {χ : TriangleClass Ta Tb Tc x y v} (hr : IsOverTriangle r K ψ) (hr' : r'.IsOver φ)
    (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R) (hT : R + 1 ≤ T)
    (hχ : IsOverTriangle (glueCorner r r' J T) K χ) : χ = spliceSecond φ ψ := by
  obtain ⟨u, hu, e, h⟩ := exists_map_glueCorner hr hr' hst hst' hT
  exact (eq_mk_of_map_eq hχ hu h).trans e

end FarFloer.Signs
