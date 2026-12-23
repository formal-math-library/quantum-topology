/-
The arcs of the standard marking of the torus with one hole.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.QuarterTurn
import Canon.Lemmas.AdditionalLemmas.Lego.HalfTwistPaths
import Canon.Lemmas.AdditionalLemmas.Lego.TorusAction

/-!
# The arcs of the standard marking of the torus with one hole

The two seams which lead to the boundary and the loop along the curve give the free generators of
the fundamental group.  So a homeomorphism which keeps the standard marking acts trivially.

## Main definitions

* `AdditionalLemmas.Lego.leftArc`, `AdditionalLemmas.Lego.rightArc`, `AdditionalLemmas.Lego.coreClass`: the classes
  of the two seams and the curve.

## Main results

* `AdditionalLemmas.Lego.seamClass_eq`, `AdditionalLemmas.Lego.curveClass_eq`: the free generators.
* `AdditionalLemmas.Lego.loopAction_eq_one_of_isImage`: homeomorphisms which keep the standard marking.
-/

open scoped Manifold ContDiff unitInterval Real
open Set Function Surface Surface.Planar
open BordismPresentation BordismPresentation.OneHoledTorus
open StableMappingClass (mapClass mapClass_trans mapClass_symm)
open Path.Homotopic.Quotient (trans_assoc symm_trans_eq symm_symm_eq)

noncomputable section

namespace AdditionalLemmas.Lego

open PantsPaths hiding arc

/-- A path below the hole whose first coordinate stays in a half circle. -/
theorem mk_eq_wide {p q : Body} (γ : Path p q) (hw : ∀ t, ((toTorus (γ t)).2 : ℂ).re ≤ 13 / 19)
    {r : ℝ} (hu : ∀ t, ((Circle.exp r * (toTorus (γ t)).1 : Circle) : ℂ).re ≤ 0) {a b : ℝ × ℝ}
    (ha : a.1 + r ∈ Icc (π / 2) (3 * π / 2)) (hb : b.1 + r ∈ Icc (π / 2) (3 * π / 2))
    (ha' : a.2 ∈ Icc height (2 * π - height)) (hb' : b.2 ∈ Icc height (2 * π - height))
    (hp : wide a = p) (hq : wide b = q) : .mk γ = imageClass wide hp hq := by
  have hπ := Real.pi_pos
  have hh := height_mem
  have hc := isEmbedding_toTorus.continuous.comp γ.continuous
  obtain ⟨τ, hτ⟩ := exists_angles (y := height) ⟨hh.1, by linarith [hh.2]⟩
    ⟨fun t => (toTorus (γ t)).2, hc.snd⟩ fun t => (hw t).trans_eq cos_height.symm
  obtain ⟨θ, hθ⟩ := exists_angles (y := π / 2) ⟨by linarith, by linarith⟩
    ⟨fun t => Circle.exp r * (toTorus (γ t)).1, continuous_const.mul hc.fst⟩
    fun t => (hu t).trans_eq Real.cos_pi_div_two.symm
  have h0 : toTorus (γ 0) = (Circle.exp a.1, Circle.exp a.2) := by
    rw [γ.source, ← hp]
    exact toTorus_wide ha'
  have h1 : toTorus (γ 1) = (Circle.exp b.1, Circle.exp b.2) := by
    rw [γ.target, ← hq]
    exact toTorus_wide hb'
  rw [three_pi] at ha hb
  have e0 : θ 0 = a.1 + r := eq_of_exp_eq (by linarith) (hθ 0).1 ha (by
    rw [(hθ 0).2, Circle.exp_add, mul_comm]
    exact congrArg (Circle.exp r * ·) (congrArg Prod.fst h0))
  have e1 : θ 1 = b.1 + r := eq_of_exp_eq (by linarith) (hθ 1).1 hb (by
    rw [(hθ 1).2, Circle.exp_add, mul_comm]
    exact congrArg (Circle.exp r * ·) (congrArg Prod.fst h1))
  have e2 : τ 0 = a.2 := eq_of_exp_eq hh.1 (hτ 0).1 ha' ((hτ 0).2.trans (congrArg Prod.snd h0))
  have e3 : τ 1 = b.2 := eq_of_exp_eq hh.1 (hτ 1).1 hb' ((hτ 1).2.trans (congrArg Prod.snd h1))
  refine mk_eq_imageClass _ _ γ ⟨⟨fun t => (θ t - r, τ t), by fun_prop⟩,
    Prod.ext (by simp [e0]) e2, Prod.ext (by simp [e1]) e3⟩ fun t => injective_toTorus ?_
  refine Eq.trans ?_ (toTorus_wide (hτ t).1).symm
  refine Prod.ext ?_ (hτ t).2.symm
  rw [Circle.exp_sub, (hθ t).2]
  exact (mul_div_cancel_left _ _).symm

/-- The straightening keeps the points below the height of the marked point. -/
theorem re_straighten_le {p : Circle × Circle} (h : (p.2 : ℂ).re ≤ 13 / 19) :
    ((straighten p).2 : ℂ).re ≤ 13 / 19 := by
  by_cases ho : (p.2 : ℂ).im ≤ 0 ∨ bandRadius ≤ |(p.2 : ℂ).re|
  · rwa [(straighten_of_outside ho).1]
  · push Not at ho
    show ((moveTorus 1 (by norm_num) p).2 : ℂ).re ≤ _
    rw [coe_moveTorus, moveW, if_neg (not_le.2 ho.1)]
    refine (le_abs_self _).trans ((abs_moveRe_lt (moveTorus.mul_shift_lt (by norm_num) p.1)
      ho.2).le.trans ?_)
    norm_num [bandRadius]

/-- The coordinates of the closed pair of pants as a map. -/
def chartMap : C(closedPants, Body) :=
  ⟨fun z => chart z, continuousOn_iff_continuous_domRestrict.1 continuousOn_chart⟩

/-- Points of the seams which end on the outer circle lie below the height of the marked point. -/
theorem re_rawW_le {z : ℂ} (hz : z ∈ closedPants) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1)
    (hre : z.re ^ 2 = e ^ 2) (him : z.im = -2 + 3 / 2 * e) : (rawW z).re ≤ 13 / 19 := by
  have hs := spread_pos hz
  have hW : weight z = e ^ 2 + (-2 + 3 / 2 * e) ^ 2 + 3 / 4 := by rw [weight, hre, him]
  show (weight z - 3 / 2) / spread z ≤ 13 / 19
  rw [div_le_div_iff₀ hs (by norm_num)]
  have h2 := spread_sq hz
  rw [hre] at h2
  have h3 : 0 ≤ weight z - 3 / 2 := by rw [hW]; nlinarith [sq_nonneg (13 * e - 12)]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, mul_pow, h2, hW]
  obtain ⟨h0, h1⟩ := he
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)) (sub_nonneg.2 h1)]

theorem chartMap_left : chartMap left = basePoint :=
  chart_ends.1

theorem chartMap_right : chartMap right = basePoint :=
  chart_ends.2

theorem chartMap_outer : chartMap outer = chart outerPoint :=
  rfl

/-- The sign of the second part of the first coordinate. -/
theorem im_rawU {z : ℂ} (hz : z ∈ closedPants) : ∃ c : ℝ, 0 ≤ c ∧ (rawU z).im = c * z.re := by
  refine ⟨2 * √3 * √(4 - radial z) / (spread z * √(radial z + 2)), ?_, ?_⟩
  · have := spread_pos hz
    positivity
  · show 2 * √3 * z.re * √(4 - radial z) / (spread z * √(radial z + 2)) = _
    ring

theorem basePoint_eq {s : ℝ} (hs : Circle.exp s = negOne) : wide (s, π / 2) = basePoint := by
  have hh := height_mem
  refine injective_toTorus ((toTorus_wide ⟨hh.2.le, by linarith [hh.2, Real.pi_pos]⟩).trans ?_)
  rw [hs]
  exact Prod.ext rfl (Circle.ext coe_exp_pi_div_two)

theorem exp_pi : Circle.exp π = negOne :=
  negOne_eq_exp.symm

/-- The coordinates along a seam which ends on the outer circle. -/
theorem arc_bounds {z : ℂ} (hz : z ∈ closedPants) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1)
    (hre : z.re ^ 2 = e ^ 2) (him : z.im = -2 + 3 / 2 * e) (r : ℝ) (hr : Real.cos r = 0)
    (h : 0 ≤ Real.sin r * z.re) : ((toTorus (chart z)).2 : ℂ).re ≤ 13 / 19 ∧
      ((Circle.exp r * (toTorus (chart z)).1 : Circle) : ℂ).re ≤ 0 := by
  have hraw := coords_raw hz
  rw [toTorus_chart hz]
  constructor
  · refine re_straighten_le ?_
    rw [show ((raw z).2 : ℂ) = rawW z from congrArg Prod.snd hraw]
    exact re_rawW_le hz he hre him
  · obtain ⟨c, hc, hcz⟩ := im_rawU hz
    rw [straighten_fst, Circle.coe_mul, Complex.mul_re, Circle.re_exp, Circle.im_exp, hr,
      show ((raw z).1 : ℂ) = rawU z from congrArg Prod.fst hraw, hcz]
    nlinarith [mul_nonneg hc h]

/-- The arc of the marking on the left. -/
def leftArc : Path.Homotopic.Quotient basePoint (chart outerPoint) :=
  mapClass chartMap chartMap_left chartMap_outer (.mk leftOuter)

/-- The arc of the marking on the right. -/
def rightArc : Path.Homotopic.Quotient basePoint (chart outerPoint) :=
  mapClass chartMap chartMap_right chartMap_outer (.mk rightOuter)

theorem leftArc_eq : leftArc = imageClass wide (basePoint_eq exp_pi) wide_two_pi := by
  have hπ := Real.pi_pos
  have hh := height_mem
  have key (t : I) := arc_bounds (leftOuter t).2 (e := 1 - t)
    ⟨by linarith [t.2.2], by linarith [t.2.1]⟩ (by rw [(leftOuter_re_im t).1]; ring)
    (by rw [(leftOuter_re_im t).2]; ring) (-(π / 2))
    (by rw [Real.cos_neg, Real.cos_pi_div_two]) (by
      rw [Real.sin_neg, Real.sin_pi_div_two, (leftOuter_re_im t).1]; linarith [t.2.2])
  refine mk_eq_wide ((leftOuter.map chartMap.continuous).cast chartMap_left.symm
    chartMap_outer.symm) (r := -(π / 2)) (fun t => (key t).1) (fun t => (key t).2) ?_ ?_ ?_
    height_mem_Icc _ _
  · constructor <;> dsimp only <;> linarith
  · constructor <;> dsimp only <;> linarith
  · constructor <;> dsimp only <;> linarith [hh.2]

theorem rightArc_eq : rightArc = imageClass wide (basePoint_eq exp_pi) wide_height := by
  have hπ := Real.pi_pos
  have hh := height_mem
  have key (t : I) := arc_bounds (rightOuter t).2 (e := 1 - t)
    ⟨by linarith [t.2.2], by linarith [t.2.1]⟩ (by rw [(rightOuter_re_im t).1])
    (by rw [(rightOuter_re_im t).2]; ring) (π / 2) Real.cos_pi_div_two (by
      rw [Real.sin_pi_div_two, (rightOuter_re_im t).1]; linarith [t.2.2])
  refine mk_eq_wide ((rightOuter.map chartMap.continuous).cast chartMap_right.symm
    chartMap_outer.symm) (r := π / 2) (fun t => (key t).1) (fun t => (key t).2) ?_ ?_ ?_
    height_mem_Icc _ _
  · constructor <;> dsimp only <;> linarith
  · constructor <;> dsimp only <;> linarith
  · constructor <;> dsimp only <;> linarith [hh.2]

/-- The two arcs form the loop along the seam. -/
theorem seamClass_eq : seamClass = rightArc.symm.trans leftArc := by
  rw [rightArc_eq, leftArc_eq, imageClass_symm, imageClass_trans, seamClass]

theorem pi_mem : π ∈ Icc (π / 2) (3 * π / 2) :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem pi_div_two_mem' : π / 2 ∈ Icc height (2 * π - height) :=
  ⟨height_mem.2.le, by linarith [height_mem.2, Real.pi_pos]⟩

theorem tall_basePoint : tall (π, π / 2) = basePoint :=
  (wide_eq_tall pi_mem pi_div_two_mem').symm.trans (basePoint_eq exp_pi)

/-- The loop along the curve at the point of the marking. -/
def coreClass : Path.Homotopic.Quotient basePoint basePoint :=
  imageClass tall tall_basePoint ((tall_add _ _).trans tall_basePoint)

/-- The loop along the curve, brought to the marked point on the right. -/
theorem curveClass_eq : curveClass = rightArc.symm.trans (coreClass.trans rightArc) := by
  have h1 := wide_eq_tall pi_div_two_mem height_mem_Icc
  have h2 : rightArc.symm = sidePath.trans (imageClass tall rfl tall_basePoint) := by
    rw [rightArc_eq, imageClass_symm, ← imageClass_wide ⟨pi_div_two_mem, height_mem_Icc⟩
      ⟨pi_mem, pi_div_two_mem'⟩ h1 (basePoint_eq exp_pi), sidePath, imageClass_trans]
  have h3 : rightArc = (imageClass tall tall_basePoint rfl).trans sidePath.symm := by
    rw [← symm_symm_eq rightArc, h2, symm_trans_eq, imageClass_symm]
  have h4 := imageClass_comp (f := tall) (f' := tall) (a := (π, π / 2)) (b := (π / 2, height))
    (a' := (π, π / 2 + 2 * π)) (b' := (π / 2, height + 2 * π))
    ⟨fun p : ℝ × ℝ => (p.1, p.2 + 2 * π), by fun_prop⟩ (fun p => tall_add _ _) rfl rfl
    tall_basePoint rfl ((tall_add _ _).trans tall_basePoint) (tall_add _ _)
  rw [h2, h3, curveClass, coreClass, h4, ← imageClass_trans rfl tall_basePoint (tall_add _ _),
    ← imageClass_trans tall_basePoint ((tall_add (π) (π / 2)).trans tall_basePoint) (tall_add _ _)]
  simp only [trans_assoc]

/-- Loops in the curve are powers of one loop. -/
theorem exists_mk_eq_coreClass (γ : Path basePoint basePoint) (h : ∀ t, γ t ∈ curve) :
    ∃ k : ℤ, .mk γ = (show FundamentalGroup Body basePoint from coreClass) ^ k := by
  obtain ⟨k, hk⟩ := exists_mk_eq_tall γ (fun t => by
    rw [coe_toTorus_fst, show (γ t : ℂ × ℂ).1 = -1 from h t]
    norm_num) (a := (π, π / 2)) (b := (π, π / 2)) pi_mem pi_mem tall_basePoint tall_basePoint
  exact ⟨k, hk.trans (tall_zpow _ _ k _)⟩

/-- Powers of the loop along the curve, brought to the marked point. -/
theorem rightArc_coreClass (k : ℤ) : rightArc.symm.trans (Path.Homotopic.Quotient.trans
    ((show FundamentalGroup Body basePoint from coreClass) ^ k) rightArc) = curveClass ^ k := by
  have := carry_zpow rightArc.symm (show FundamentalGroup Body basePoint from coreClass) k
  rw [symm_symm_eq] at this
  rw [this, ← curveClass_eq]

section Arcs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- The class of a path without double points is determined by its image. -/
theorem mapClass_eq_of_mem_range {g : C(X, Y)} {p q : X} {p' q' : Y} {γ : Path p q} {δ : Path p' q'}
    (hδ : Injective δ) (h : ∀ t, g (γ t) ∈ range δ) (hp : g p = p') (hq : g q = q') :
    mapClass g hp hq (.mk γ) = .mk δ := by
  have he := (δ.continuous.isClosedEmbedding hδ).isEmbedding
  let e := he.toHomeomorph
  have hs (t : I) : δ (e.symm ⟨g (γ t), h t⟩) = g (γ t) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨g (γ t), h t⟩)
  have h0 : e.symm ⟨g (γ 0), h 0⟩ = 0 := hδ ((hs 0).trans (by rw [γ.source, hp, δ.source]))
  have h1 : e.symm ⟨g (γ 1), h 1⟩ = 1 := hδ ((hs 1).trans (by rw [γ.target, hq, δ.target]))
  have hc : Continuous fun t => e.symm ⟨g (γ t), h t⟩ := by fun_prop
  have heq : (γ.map g.continuous).cast hp.symm hq.symm = δ.reparam _ hc h0 h1 :=
    Path.ext (funext fun t => (hs t).symm)
  exact (congrArg Path.Homotopic.Quotient.mk heq).trans
    (Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.reparam δ _ hc h0 h1).symm⟩)

end Arcs

/-- The left arc as a path. -/
def leftPath : Path basePoint (chart outerPoint) :=
  (leftOuter.map chartMap.continuous).cast chartMap_left.symm chartMap_outer.symm

/-- The right arc as a path. -/
def rightPath : Path basePoint (chart outerPoint) :=
  (rightOuter.map chartMap.continuous).cast chartMap_right.symm chartMap_outer.symm

theorem leftPath_apply (t : I) : leftPath t = chart (fill (0, t)) := by
  have h0 : clamp 0 = 0 := clamp_of_mem (left_mem_Icc.2 zero_le_one)
  refine congrArg chart (Complex.ext ?_ ?_)
  · rw [(leftOuter_re_im t).1]
    simp [fill, h0, clamp_of_mem t.2]
  · rw [(leftOuter_re_im t).2]
    simp [fill, clamp_of_mem t.2]
    ring

theorem rightPath_apply (t : I) : rightPath t = chart (fill (1, t)) := by
  have h0 : clamp 1 = 1 := clamp_of_mem (right_mem_Icc.2 zero_le_one)
  refine congrArg chart (Complex.ext ?_ ?_)
  · rw [(rightOuter_re_im t).1]
    simp [fill, h0, clamp_of_mem t.2]
    norm_num
  · rw [(rightOuter_re_im t).2]
    simp [fill, clamp_of_mem t.2]
    ring

theorem range_leftPath : range leftPath = arc 0 := by
  rw [show ⇑leftPath = fun t : I => chart (fill (0, t)) from funext leftPath_apply]
  exact (image_eq_range (fun t : ℝ => chart (fill (0, t))) I).symm

theorem range_rightPath : range rightPath = arc 1 := by
  rw [show ⇑rightPath = fun t : I => chart (fill (1, t)) from funext rightPath_apply]
  exact (image_eq_range (fun t : ℝ => chart (fill (1, t))) I).symm

theorem injective_leftPath : Injective leftPath := fun s t h => by
  rw [leftPath_apply, leftPath_apply] at h
  exact Subtype.ext (injOn_arc (.inl rfl) s.2 t.2 h)

theorem injective_rightPath : Injective rightPath := fun s t h => by
  rw [rightPath_apply, rightPath_apply] at h
  exact Subtype.ext (injOn_arc (.inr rfl) s.2 t.2 h)

variable {h k : homeoGroup eSurface.orientation (∅ : Set Body)}

/-- The action on loops is determined by two of them. -/
theorem loopAction_ext (hc : loopAction h curveClass = loopAction k curveClass)
    (hs : loopAction h seamClass = loopAction k seamClass) : loopAction h = loopAction k := by
  obtain ⟨e, he0, he1⟩ := exists_mulEquiv_freeGroup
  have : (loopAction h).toMonoidHom.comp e.toMonoidHom =
      (loopAction k).toMonoidHom.comp e.toMonoidHom := FreeGroup.ext_hom _ _ fun i => by
    fin_cases i
    · simpa [he0] using hc
    · simpa [he1] using hs
  refine MulEquiv.ext fun a => ?_
  obtain ⟨b, rfl⟩ := e.surjective a
  exact DFunLike.congr_fun this b

/-- The images of the arcs and of the loop along the curve determine the action on loops. -/
theorem loopAction_of_arcs {hp : (h : Body ≃ₜ Body) basePoint = basePoint} :
    loopAction h seamClass = (mapClass ((h : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer
        rightArc).symm.trans
          (mapClass ((h : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer leftArc) ∧
      loopAction h curveClass = (mapClass ((h : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer
        rightArc).symm.trans ((mapClass ((h : Body ≃ₜ Body) : C(Body, Body)) hp hp coreClass).trans
          (mapClass ((h : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer rightArc)) := by
  constructor
  · rw [loopAction_apply, seamClass_eq, mapClass_trans _ _ hp, mapClass_symm]
  · rw [loopAction_apply, curveClass_eq, mapClass_trans _ _ hp, mapClass_trans _ _ hp,
      mapClass_symm]

/-- The loop along the curve as a path. -/
theorem exists_corePath :
    ∃ γ : Path basePoint basePoint, (∀ t, γ t ∈ curve) ∧ .mk γ = coreClass := by
  refine ⟨((Path.segment (π, π / 2) (π, π / 2 + 2 * π)).map tall.continuous).cast
    tall_basePoint.symm ((tall_add _ _).trans tall_basePoint).symm, fun t => ?_,
    mk_eq_imageClass _ _ _ (Path.segment _ _) fun t => rfl⟩
  have h1 : Path.segment (π, π / 2) (π, π / 2 + 2 * π) t ∈ ({π} : Set ℝ) ×ˢ (univ : Set ℝ) :=
    segment_mem ((convex_singleton _).prod convex_univ) ⟨rfl, mem_univ _⟩ ⟨rfl, mem_univ _⟩ t
  show (tall (Path.segment (π, π / 2) (π, π / 2 + 2 * π) t) : ℂ × ℂ).1 = -1
  rw [← Prod.mk.eta (p := Path.segment (π, π / 2) (π, π / 2 + 2 * π) t), mem_singleton_iff.1 h1.1,
    ← coe_toTorus_fst, toTorus_tall pi_mem, exp_pi]
  rfl

/-- The image of the loop along the curve. -/
theorem exists_mapClass_coreClass (hp : (h : Body ≃ₜ Body) basePoint = basePoint)
    (hc : (h : Body ≃ₜ Body) '' curve = curve) :
    ∃ k : ℤ, mapClass ((h : Body ≃ₜ Body) : C(Body, Body)) hp hp coreClass =
      (show FundamentalGroup Body basePoint from coreClass) ^ k := by
  obtain ⟨γ, hγ, hcl⟩ := exists_corePath
  obtain ⟨k, hk⟩ := exists_mk_eq_coreClass
    ((γ.map (h : Body ≃ₜ Body).continuous).cast hp.symm hp.symm) fun t =>
      hc.subset (mem_image_of_mem _ (hγ t))
  exact ⟨k, (congrArg (mapClass _ hp hp) hcl.symm).trans hk⟩

/-- **The stabiliser of the marking** acts trivially on loops. -/
theorem loopAction_eq_one_of_isImage
    (hh : Marking.IsImage (X := eSurface) (h : Body ≃ₜ Body) marking marking) :
    loopAction h = 1 := by
  have hp := apply_basePoint hh
  have hl : mapClass ((h : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer leftArc = leftArc :=
    mapClass_eq_of_mem_range injective_leftPath (fun t => by
      rw [range_leftPath, ← image_arc_of_isImage hh (.inl rfl), ← range_leftPath]
      exact mem_image_of_mem _ (mem_range_self t)) _ _
  have hr : mapClass ((h : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer rightArc = rightArc :=
    mapClass_eq_of_mem_range injective_rightPath (fun t => by
      rw [range_rightPath, ← image_arc_of_isImage hh (.inr rfl), ← range_rightPath]
      exact mem_image_of_mem _ (mem_range_self t)) _ _
  obtain ⟨k, hk⟩ := exists_mapClass_coreClass hp (image_curve_of_isImage hh)
  obtain ⟨hs, hc⟩ := loopAction_of_arcs (hp := hp)
  rw [hl, hr, ← seamClass_eq] at hs
  rw [hr, hk, rightArc_coreClass] at hc
  obtain ⟨D, hD⟩ := exists_torusHom
  have h1 : D (loopAction h curveClass) = _ := hD _ _ (representsLoop_curveClass.map_of_eq
    ((h : Body ≃ₜ Body) : C(Body, Body)) apply_outer)
  rw [torusClass_comp_of_isImage hh, hc, map_zpow, hD _ _ representsLoop_curveClass,
    torusClass_curveLoop] at h1
  have h2 : k = 1 := by simpa using congrFun (congrArg Multiplicative.toAdd h1) 1
  rw [← map_one loopAction]
  refine loopAction_ext ?_ ?_
  · rw [hc, h2, zpow_one, map_one]
    rfl
  · rw [hs, map_one]
    rfl

end AdditionalLemmas.Lego
