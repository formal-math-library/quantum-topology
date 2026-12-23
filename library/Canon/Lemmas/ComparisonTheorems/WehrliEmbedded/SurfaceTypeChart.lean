/-
Charts of neat surfaces at points of the boundary of the cylinder.
-/
import Canon.BarNatan.CylinderCobordism
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.TopManifold.ModelWithCorners
import Canon.Lemmas.TopManifold.SubtypeChart
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Charts of neat surfaces

A neat surface in the solid cylinder is near each of its points a quarter of the plane, whose edges
are the parts of the surface on the side wall and on the two discs.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_quadrantChart`
* `ComparisonTheorems.WehrliEmbedded.isTopologicalManifold_of_isNeatSurface`: a compact neat surface is a
  surface with boundary.
-/

open Set Filter Topology BarNatan BarNatan.CylinderCobordism
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- The function that vanishes on the side wall and is positive inside. -/
def wallFun (q : ℂ × ℝ) : ℝ := 1 - (q.1.re ^ 2 + q.1.im ^ 2)

/-- A function that is positive between the two discs and vanishes on the disc of height `t`. -/
def levelFun (t : ℝ) (q : ℂ × ℝ) : ℝ := if t = 1 then 1 - q.2 else q.2

/-- The function `wallFun` is smooth. -/
theorem contDiff_wallFun : ContDiff ℝ ∞ wallFun :=
  contDiff_const.sub (((Complex.reCLM.contDiff.comp contDiff_fst).pow 2).add
    ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2))

/-- The function `levelFun` is smooth. -/
theorem contDiff_levelFun (t : ℝ) : ContDiff ℝ ∞ (levelFun t) := by
  unfold levelFun
  split_ifs
  exacts [contDiff_const.sub contDiff_snd, contDiff_snd]

/-- The derivative of `wallFun`. -/
theorem fderiv_wallFun (p v : ℂ × ℝ) :
    fderiv ℝ wallFun p v = -2 * (p.1.re * v.1.re + p.1.im * v.1.im) := by
  have hr : HasFDerivAt (fun q : ℂ × ℝ => q.1.re)
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have hi : HasFDerivAt (fun q : ℂ × ℝ => q.1.im)
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have h : HasFDerivAt wallFun _ p := ((hr.pow 2).add (hi.pow 2)).const_sub 1
  rw [h.fderiv]
  simp
  ring

/-- The derivative of `levelFun` does not vanish on the vertical direction. -/
theorem fderiv_levelFun_eq_zero {t : ℝ} {p v : ℂ × ℝ} (h : fderiv ℝ (levelFun t) p v = 0) :
    v.2 = 0 := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) p := hasFDerivAt_snd
  unfold levelFun at h
  split_ifs at h
  · rw [(h1.const_sub 1).fderiv] at h
    simpa using h
  · rw [h1.fderiv] at h
    simpa using h

/-- An affine function on the disc that takes the value `1` at the point `p`. -/
def planeFun (x y : ℝ) (p q : ℂ × ℝ) : ℝ := 1 + (x * (q.1.re - p.1.re) + y * (q.1.im - p.1.im))

/-- The function `planeFun` is smooth. -/
theorem contDiff_planeFun (x y : ℝ) (p : ℂ × ℝ) : ContDiff ℝ ∞ (planeFun x y p) :=
  contDiff_const.add ((contDiff_const.mul ((Complex.reCLM.contDiff.comp contDiff_fst).sub
    contDiff_const)).add (contDiff_const.mul ((Complex.imCLM.contDiff.comp contDiff_fst).sub
      contDiff_const)))

/-- The derivative of `planeFun`. -/
theorem fderiv_planeFun (x y : ℝ) (p v : ℂ × ℝ) :
    fderiv ℝ (planeFun x y p) p v = x * v.1.re + y * v.1.im := by
  have hr : HasFDerivAt (fun q : ℂ × ℝ => q.1.re)
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have hi : HasFDerivAt (fun q : ℂ × ℝ => q.1.im)
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have h : HasFDerivAt (planeFun x y p) _ p := (((hr.sub_const p.1.re).const_mul x).add
    ((hi.sub_const p.1.im).const_mul y)).const_add 1
  rw [h.fderiv]
  rfl

/-- The value of a linear form in coordinates. -/
theorem apply_eq_of_coords (L : ℂ × ℝ →L[ℝ] ℝ) (v : ℂ × ℝ) :
    L v = v.1.re * L ((1 : ℂ), (0 : ℝ)) + v.1.im * L (Complex.I, (0 : ℝ)) +
      v.2 * L ((0 : ℂ), (1 : ℝ)) := by
  have hv : v = v.1.re • ((1 : ℂ), (0 : ℝ)) + v.1.im • (Complex.I, (0 : ℝ)) +
      v.2 • ((0 : ℂ), (1 : ℝ)) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  conv_lhs => rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
  rfl

/-- The function `wallFun` in terms of the distance from the axis. -/
theorem wallFun_eq (q : ℂ × ℝ) : wallFun q = (1 - ‖q.1‖) * (1 + ‖q.1‖) := by
  have h := Complex.sq_norm q.1
  rw [Complex.normSq_apply] at h
  unfold wallFun
  linarith

/-- Near a point of the solid cylinder, the cylinder is given by two inequalities, of which one
stands for the side wall and one for the two discs. -/
theorem eventually_mem_solidCylinder_iff {p : ℂ × ℝ} (hp : p ∈ solidCylinder) {a b : ℂ × ℝ → ℝ}
    (ha : (‖p.1‖ = 1 ∧ a = wallFun) ∨ (‖p.1‖ ≠ 1 ∧ 0 < a p ∧ Continuous a))
    (hb : b = levelFun p.2 ∨ (p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ 0 < b p ∧ Continuous b)) :
    (∀ᶠ q in 𝓝 p, q ∈ solidCylinder ↔ 0 ≤ a q ∧ 0 ≤ b q) ∧
      (a p = 0 ∨ b p = 0 ↔ ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1) := by
  obtain ⟨hp1, hp2⟩ := hp
  rw [mem_closedBall_zero_iff] at hp1
  have hw : (∀ᶠ q in 𝓝 p, ‖q.1‖ ≤ 1 ↔ 0 ≤ a q) ∧ (a p = 0 ↔ ‖p.1‖ = 1) := by
    rcases ha with ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩
    · refine ⟨.of_forall fun q => ?_, ?_⟩
      · rw [wallFun_eq, mul_nonneg_iff_of_pos_right (by positivity), sub_nonneg]
      · rw [wallFun_eq, h1]
        norm_num
    · refine ⟨?_, iff_of_false h2.ne' h1⟩
      filter_upwards [(continuous_fst.norm.tendsto p).eventually_lt_const (hp1.lt_of_ne h1),
        (h3.tendsto p).eventually_const_lt h2] with q hq1 hq2
      exact iff_of_true hq1.le hq2.le
  have hl : (∀ᶠ q in 𝓝 p, q.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ b q) ∧ (b p = 0 ↔ p.2 = 0 ∨ p.2 = 1) := by
    have hc := continuous_snd.tendsto p
    rcases hb with rfl | ⟨h1, h2, h3, h4⟩
    · unfold levelFun
      split_ifs with h
      · refine ⟨?_, by rw [h]; norm_num⟩
        filter_upwards [hc.eventually_const_lt (h ▸ zero_lt_one)] with q hq
        rw [mem_Icc, sub_nonneg]
        exact and_iff_right hq.le
      · refine ⟨?_, (or_iff_left h).symm⟩
        filter_upwards [hc.eventually_lt_const (hp2.2.lt_of_ne h)] with q hq
        exact and_iff_left hq.le
    · refine ⟨?_, iff_of_false h3.ne' (not_or.2 ⟨h1, h2⟩)⟩
      filter_upwards [hc.eventually_lt_const (hp2.2.lt_of_ne h2),
        hc.eventually_const_lt (hp2.1.lt_of_ne' h1), (h4.tendsto p).eventually_const_lt h3]
        with q hq1 hq2 hq3
      exact iff_of_true ⟨hq2.le, hq1.le⟩ hq3.le
  refine ⟨?_, or_congr hw.2 hl.2⟩
  filter_upwards [hw.1, hl.1] with q hq1 hq2
  rw [← hq1, ← hq2]
  exact and_congr_left' mem_closedBall_zero_iff

/-- At a point where a linear form `L` does not vanish on the tangent vectors of the cylinder there
are two functions that describe the cylinder and are coordinates together with `L`. -/
theorem exists_sideFunctions {p : ℂ × ℝ} (hp : p ∈ solidCylinder) {L : ℂ × ℝ →L[ℝ] ℝ} {v : ℂ × ℝ}
    (hv : IsTangentToCylinder p v) (hL : L v ≠ 0) :
    ∃ a b : ℂ × ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
      (∀ w, L w = 0 → fderiv ℝ a p w = 0 → fderiv ℝ b p w = 0 → w = 0) ∧
      (∀ᶠ q in 𝓝 p, q ∈ solidCylinder ↔ 0 ≤ a q ∧ 0 ≤ b q) ∧
      (a p = 0 ∨ b p = 0 ↔ ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1) := by
  obtain ⟨hv1, hv2⟩ := hv
  have hform := apply_eq_of_coords L
  generalize L ((1 : ℂ), (0 : ℝ)) = x at hform
  generalize L (Complex.I, (0 : ℝ)) = y at hform
  generalize L ((0 : ℂ), (1 : ℝ)) = t at hform
  rw [hform] at hL
  have hext : ∀ w : ℂ × ℝ, w.1.re = 0 → w.1.im = 0 → w.2 = 0 → w = 0 := fun w h1 h2 h3 =>
    Prod.ext (Complex.ext h1 h2) h3
  by_cases hz : ‖p.1‖ = 1
  · have hz' : p.1.re ^ 2 + p.1.im ^ 2 = 1 := by
      have := wallFun_eq p
      rw [hz, sub_self, zero_mul, wallFun] at this
      linarith
    have hv1' := hv1 hz
    -- a vector that is orthogonal to `p.1` and to its quarter turn vanishes
    have hturn : ∀ w : ℂ × ℝ, p.1.re * w.1.re + p.1.im * w.1.im = 0 →
        -p.1.im * w.1.re + p.1.re * w.1.im = 0 → w.1.re = 0 ∧ w.1.im = 0 := fun w h1 h2 =>
      ⟨by linear_combination p.1.re * h1 - p.1.im * h2 - w.1.re * hz',
        by linear_combination p.1.im * h1 + p.1.re * h2 - w.1.im * hz'⟩
    have hplane : ∀ w : ℂ × ℝ, p.1.re * w.1.re + p.1.im * w.1.im = 0 →
        w.1.re * x + w.1.im * y =
          (-p.1.im * w.1.re + p.1.re * w.1.im) * (p.1.re * y - p.1.im * x) := fun w h1 => by
      linear_combination (p.1.re * x + p.1.im * y) * h1 - (w.1.re * x + w.1.im * y) * hz'
    rw [hplane v hv1'] at hL
    by_cases hs : p.1.re * y - p.1.im * x = 0
    · rw [hs, mul_zero, zero_add] at hL
      have hlev := mt hv2 (left_ne_zero_of_mul hL)
      rw [not_or] at hlev
      obtain ⟨h1, h2⟩ := eventually_mem_solidCylinder_iff hp (Or.inl ⟨hz, rfl⟩)
        (Or.inr ⟨hlev.1, hlev.2, by simp [planeFun],
          (contDiff_planeFun (-p.1.im) p.1.re p).continuous⟩)
      refine ⟨_, _, contDiff_wallFun, contDiff_planeFun _ _ _, fun w hw ha hb => ?_, h1, h2⟩
      rw [hform] at hw
      rw [fderiv_wallFun] at ha
      rw [fderiv_planeFun] at hb
      obtain ⟨h3, h4⟩ := hturn w (by linarith) hb
      rw [h3, h4, zero_mul, zero_mul, zero_add, zero_add] at hw
      exact hext w h3 h4 ((mul_eq_zero.1 hw).resolve_right (right_ne_zero_of_mul hL))
    · obtain ⟨h1, h2⟩ := eventually_mem_solidCylinder_iff hp (Or.inl ⟨hz, rfl⟩) (Or.inl rfl)
      refine ⟨_, _, contDiff_wallFun, contDiff_levelFun _, fun w hw ha hb => ?_, h1, h2⟩
      have hb' := fderiv_levelFun_eq_zero hb
      rw [fderiv_wallFun] at ha
      have ha' : p.1.re * w.1.re + p.1.im * w.1.im = 0 := by linarith
      rw [hform, hplane w ha', hb', zero_mul, add_zero] at hw
      obtain ⟨h3, h4⟩ := hturn w ha' ((mul_eq_zero.1 hw).resolve_right hs)
      exact hext w h3 h4 hb'
  · by_cases hs : x = 0 ∧ y = 0
    · rw [hs.1, hs.2, mul_zero, mul_zero, zero_add, zero_add] at hL
      have hlev := mt hv2 (left_ne_zero_of_mul hL)
      rw [not_or] at hlev
      obtain ⟨h1, h2⟩ := eventually_mem_solidCylinder_iff hp
        (Or.inr ⟨hz, by simp [planeFun], (contDiff_planeFun 1 0 p).continuous⟩)
        (Or.inr ⟨hlev.1, hlev.2, by simp [planeFun], (contDiff_planeFun 0 1 p).continuous⟩)
      refine ⟨_, _, contDiff_planeFun _ _ _, contDiff_planeFun _ _ _, fun w hw ha hb => ?_, h1, h2⟩
      rw [fderiv_planeFun] at ha hb
      have h3 : w.1.re = 0 := by linarith
      have h4 : w.1.im = 0 := by linarith
      rw [hform, h3, h4, zero_mul, zero_mul, zero_add, zero_add] at hw
      exact hext w h3 h4 ((mul_eq_zero.1 hw).resolve_right (right_ne_zero_of_mul hL))
    · obtain ⟨h1, h2⟩ := eventually_mem_solidCylinder_iff hp
        (Or.inr ⟨hz, by simp [planeFun], (contDiff_planeFun y (-x) p).continuous⟩) (Or.inl rfl)
      refine ⟨_, _, contDiff_planeFun _ _ _, contDiff_levelFun _, fun w hw ha hb => ?_, h1, h2⟩
      have hb' := fderiv_levelFun_eq_zero hb
      rw [fderiv_planeFun] at ha
      rw [hform, hb', zero_mul, add_zero] at hw
      have hxy : x ^ 2 + y ^ 2 ≠ 0 := fun h => hs
        ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
      refine hext w ((mul_eq_zero.1 (?_ : w.1.re * (x ^ 2 + y ^ 2) = 0)).resolve_right hxy)
        ((mul_eq_zero.1 (?_ : w.1.im * (x ^ 2 + y ^ 2) = 0)).resolve_right hxy) hb'
      · linear_combination x * hw + y * ha
      · linear_combination y * hw - x * ha

/-- **Charts of a neat surface.**  Near each of its points a neat surface is a quarter of the plane;
the point lies on an edge exactly when it lies on the boundary of the cylinder.  The chart and its
inverse are smooth. -/
theorem exists_quadrantChart {K : Set (ℂ × ℝ)} (hK : IsNeatSurface K) (p : K) :
    ∃ e : OpenPartialHomeomorph K (EuclideanQuadrant 2), p ∈ e.source ∧
      ((∃ i, (e p).1 i = 0) ↔ ‖p.1.1‖ = 1 ∨ p.1.2 = 0 ∨ p.1.2 = 1) ∧
      (∃ f : ℂ × ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ f ∧ ∀ q ∈ e.source, (e q).1 = f q) ∧
      ∃ h : EuclideanSpace ℝ (Fin 2) → ℂ × ℝ,
        ∀ y ∈ e.target, ContDiffAt ℝ ∞ h y.1 ∧ (e.symm y : ℂ × ℝ) = h y.1 := by
  obtain ⟨U, g, hU, hpU, hg, hv, hKU⟩ := hK p p.2
  have hmem : ∀ q ∈ U, (q ∈ K ↔ q ∈ solidCylinder ∧ g q = 0) := fun q hq => by
    have h := Set.ext_iff.1 hKU q
    exact ⟨fun h' => (h.1 ⟨h', hq⟩).2, fun h' => (h.2 ⟨hq, h'⟩).1⟩
  obtain ⟨v, hv, hgv⟩ := hv p hpU
  obtain ⟨a, b, ha, hb, hinj, hside, hbd⟩ := exists_sideFunctions ((hmem p hpU).1 p.2).1 hv hgv
  let Ψ : ℂ × ℝ → ℝ × ℝ × ℝ := fun q => (g q, a q, b q)
  have hΨ : ContDiff ℝ ∞ Ψ := hg.prodMk (ha.prodMk hb)
  let D : ℂ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (fderiv ℝ g p).prod ((fderiv ℝ a p).prod (fderiv ℝ b p))
  have hD : Function.Injective D := (injective_iff_map_eq_zero D).2 fun w hw =>
    hinj w (congrArg Prod.fst hw) (congrArg (fun z => z.2.1) hw) (congrArg (fun z => z.2.2) hw)
  let T : (ℂ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := (LinearMap.linearEquivOfInjective D.toLinearMap hD
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
  have hT : HasFDerivAt Ψ (T : (ℂ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) p := by
    have hd : ∀ {f : ℂ × ℝ → ℝ}, ContDiff ℝ ∞ f → HasFDerivAt f (fderiv ℝ f p) (p : ℂ × ℝ) :=
      fun hf => ((hf.differentiable (by simp)) _).hasFDerivAt
    exact (hd hg).prodMk ((hd ha).prodMk (hd hb))
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 hside
  let V : Set (ℂ × ℝ) := fderiv ℝ Ψ ⁻¹' range ((↑) : ((ℂ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ) → _)
  have hV : IsOpen V :=
    (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := ℂ × ℝ) (F := ℝ × ℝ × ℝ)).preimage
      (hΨ.continuous_fderiv (by simp))
  let Φ := (ContDiffAt.toOpenPartialHomeomorph Ψ hΨ.contDiffAt hT (by simp)).restrOpen (U ∩ W ∩ V)
    ((hU.inter hWo).inter hV)
  have hsrc : ∀ q ∈ Φ.source, q ∈ U ∧ q ∈ W := fun q hq => hq.2.1
  have hp : (p : ℂ × ℝ) ∈ Φ.source :=
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hΨ.contDiffAt hT (by simp), ⟨hpU, hpW⟩, T,
      hT.fderiv.symm⟩
  have hΦ : ∀ z ∈ Φ.target, ContDiffAt ℝ ∞ Φ.symm z := fun z hz => by
    obtain ⟨T', hT'⟩ := (Φ.map_target hz).2.2
    exact Φ.contDiffAt_symm hz (hT' ▸ (hΨ.differentiable (by simp) _).hasFDerivAt) hΨ.contDiffAt
  have hval : ∀ q, Φ q = (g q, a q, b q) := fun _ => rfl
  have hK' : ∀ q ∈ Φ.source, (q ∈ K ↔ (0 ≤ a q ∧ 0 ≤ b q) ∧ g q = 0) := fun q hq => by
    rw [hmem q (hsrc q hq).1, hW q (hsrc q hq).2]
  let f : ℂ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => !₂[a q, b q]
  let j : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ × ℝ := fun y => (0, y 0, y 1)
  have hj : Continuous j := by fun_prop
  have hf : Continuous f := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    exacts [ha.continuous, hb.continuous])
  have hjf : ∀ q ∈ Φ.source, q ∈ K → j (f q) = Φ q := fun q hq hqK => by
    rw [hval, ((hK' q hq).1 hqK).2]
    rfl
  refine ⟨TopManifold.subtypeChart (p := (· ∈ K)) (q := fun x => ∀ i, 0 ≤ x i) f
    (fun y => Φ.symm (j y)) Φ.source (j ⁻¹' Φ.target) p ⟨0, by simp⟩ Φ.open_source
    (Φ.open_target.preimage hj) (fun q hqK hq => ⟨?_, ?_⟩) (fun y hy hy' => ⟨?_, ?_⟩)
    (fun q hqK hq => ?_) (fun y hy hy' => ?_) hf.continuousOn
    (Φ.continuousOn_symm.comp hj.continuousOn fun y hy => hy.2), hp, ?_, ⟨f, ?_, fun q hq => ?_⟩,
    fun y => Φ.symm (j y), fun y hy => ⟨(hΦ _ hy).comp y.1 ?_, ?_⟩⟩
  · have h := ((hK' q hq).1 hqK).1
    intro i
    fin_cases i
    exacts [h.1, h.2]
  · rw [mem_preimage, hjf q hq hqK]
    exact Φ.map_source hq
  · have h := Φ.right_inv hy'
    rw [hval] at h
    have hy0 : a (Φ.symm (j y)) = y 0 := congrArg (fun z => z.2.1) h
    have hy1 : b (Φ.symm (j y)) = y 1 := congrArg (fun z => z.2.2) h
    exact (hK' _ (Φ.map_target hy')).2 ⟨⟨hy0 ▸ hy 0, hy1 ▸ hy 1⟩, congrArg Prod.fst h⟩
  · exact Φ.map_target hy'
  · rw [hjf q hq hqK, Φ.left_inv hq]
  · have h := Φ.right_inv hy'
    rw [hval] at h
    ext i
    fin_cases i
    exacts [congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2) h]
  · rw [← hbd, TopManifold.subtypeChart_apply hp, Fin.exists_fin_two]
    rfl
  · exact contDiff_euclidean.2 fun i => by
      fin_cases i
      exacts [ha, hb]
  · exact TopManifold.subtypeChart_apply hq
  · exact (contDiff_const.prodMk ((contDiff_piLp_apply 2).prodMk
      (contDiff_piLp_apply 2))).contDiffAt
  · exact TopManifold.subtypeChart_symm_apply hy

/-- A compact neat surface is a surface with boundary. -/
theorem isTopologicalManifold_of_isNeatSurface {K : Set (ℂ × ℝ)} (hc : IsCompact K)
    (hK : IsNeatSurface K) :
    TopManifold.IsTopologicalManifold 2 K ∧ ∀ x : K, Surface.IsPlanarAt x ↔
      ¬ (‖x.1.1‖ = 1 ∨ x.1.2 = 0 ∨ x.1.2 = 1) := by
  choose e he hbd _ using exists_quadrantChart hK
  let _ : ChartedSpace (EuclideanQuadrant 2) K :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  refine ⟨TopManifold.isTopologicalManifold_of_model (modelWithCornersEuclideanQuadrant 2) K
    (by simp), fun x => ?_⟩
  rw [Surface.isPlanarAt_iff_isInteriorPoint (modelWithCornersEuclideanQuadrant 2) (by simp), ← hbd]
  have h : extChartAt (modelWithCornersEuclideanQuadrant 2) x x = (e x x).1 := rfl
  have hr : interior (range (modelWithCornersEuclideanQuadrant 2)) =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 < y i} := by
    rw [← interior_euclideanQuadrant 2 2 0, ← range_euclideanQuadrant]
    rfl
  rw [ModelWithCorners.IsInteriorPoint, hr, h, not_exists]
  exact forall_congr' fun i => ((e x x).2 i).lt_iff_ne'

end ComparisonTheorems.WehrliEmbedded
