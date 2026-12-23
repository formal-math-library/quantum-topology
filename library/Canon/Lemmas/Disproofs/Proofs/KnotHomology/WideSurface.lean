/-
A chart of the three-torus round the surface of a closure.
-/
import Canon.Lemmas.GaugeAnalysis.WideChart
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.Disproofs.Proofs.KnotHomology.WideTorus
import Canon.Sutured.Models.ClosureLoops

/-!
# A chart of the three-torus round the surface of the closure

The angle round an axis, the angle round a circle about this axis and a function of the distance
from this circle map an open part of space injectively to the three-torus.  The image contains a
torus, the surface of the closure of the exterior of the great circle, and the loop of the first
angle crosses this surface once.  So in the atlas of all positive charts no connection is marked
by this loop, although the three-torus has a bundle dual to it.

## Main definitions and results

* `Disproofs.WideTorus.widePiece`: the chart.
* `Disproofs.WideTorus.surface_subset`: its image contains the surface of the closure.
* `Disproofs.WideTorus.loop`: the loop of the first angle.
* `Disproofs.WideTorus.isEmpty_markedConnection`: it marks no connection.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module
open InstantonWeb InstantonWeb.FlatModel InstantonFloer.Admissible
open InstantonFloer.Admissible.KnotTorusModel PlanarDomain Sutured
open Sutured.Test (productLoop)

noncomputable section

namespace Disproofs.WideTorus

/-- A complex number with real and imaginary part not both zero. -/
theorem add_mul_I_ne_zero {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) : (a + b * Complex.I : ℂ) ≠ 0 :=
  fun e => by
    have h1 : a = 0 := by simpa using congrArg Complex.re e
    have h2 : b = 0 := by simpa using congrArg Complex.im e
    simp [h1, h2] at h

/-- The rate at which the direction of a moving complex number turns. -/
theorem im_conj_dir {a b : Coord 3 → ℝ} {A B : Coord 3 →L[ℝ] ℝ} {x : Coord 3}
    (ha : HasFDerivAt a A x) (hb : HasFDerivAt b B x) (h0 : 0 < a x ^ 2 + b x ^ 2) (v : Coord 3) :
    ((starRingEnd ℂ) (dir (a x + b x * Complex.I)) *
      fderiv ℝ (fun q => (dir (a q + b q * Complex.I) : ℂ)) x v).im =
      (a x * B v - b x * A v) / (a x ^ 2 + b x ^ 2) := by
  set f : Coord 3 → ℂ := fun q => a q + b q * Complex.I with hf
  have hfx : f x ≠ 0 := add_mul_I_ne_zero h0
  have hd : HasFDerivAt f (A.smulRight (1 : ℂ) + B.smulRight Complex.I) x :=
    ((ha.smul_const (1 : ℂ)).add (hb.smul_const Complex.I)).congr_of_eventuallyEq
      (Eventually.of_forall fun q => by simp [hf])
  have hn : DifferentiableAt ℝ (fun q => ‖f q‖⁻¹) x :=
    ((contDiffAt_norm ℝ hfx).differentiableAt (by simp : (1 : WithTop ℕ∞) ≠ 0) |>.comp x
      hd.differentiableAt).inv (norm_ne_zero_iff.2 hfx)
  have he : (fun q => (dir (f q) : ℂ)) =ᶠ[𝓝 x] fun q => ‖f q‖⁻¹ • f q := by
    filter_upwards [hd.continuousAt.eventually_ne hfx] with q hq
    rw [coe_dir hq, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  have hre : (f x).re = a x := by simp [hf]
  have him : (f x).im = b x := by simp [hf]
  have hnn : ‖f x‖⁻¹ * ‖f x‖⁻¹ = (a x ^ 2 + b x ^ 2)⁻¹ := by
    rw [← mul_inv, ← sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sq, sq]
  have h1 : fderiv ℝ (fun q => (dir (f q) : ℂ)) x v =
      ‖f x‖⁻¹ • (A v • (1 : ℂ) + B v • Complex.I) +
        fderiv ℝ (fun q => ‖f q‖⁻¹) x v • f x := by
    rw [he.fderiv_eq, show fderiv ℝ (fun q => ‖f q‖⁻¹ • f q) x = _ from
      (hn.hasFDerivAt.smul hd).fderiv]
    rfl
  have h2 : (dir (f x) : ℂ) = ‖f x‖⁻¹ • f x := he.self_of_nhds
  show ((starRingEnd ℂ) (dir (f x)) * fderiv ℝ (fun q => (dir (f q) : ℂ)) x v).im = _
  rw [h1, h2, div_eq_mul_inv, ← hnn]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, hre, him]
  ring

/-- The square of the distance from the third axis. -/
def axisSq (x : Coord 3) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- A function that measures how far a point is from the unit circle about the third axis. -/
def ringSq (x : Coord 3) : ℝ := (axisSq x - 1) ^ 2 + x 2 ^ 2

/-- The point of the torus whose angles are a function of the distance from the unit circle about
the third axis, the angle round this circle and the angle round this axis. -/
def wideMap (s : ℝ) (x : Coord 3) : Torus :=
  EuclideanTorus.toTorus (SolidTorus.mk3
    (dir ((-1 : ℝ) + (s * (ringSq x - 1 / 4) : ℝ) * Complex.I),
      dir ((axisSq x - 1 : ℝ) + (x 2 : ℝ) * Complex.I), dir ((x 0 : ℝ) + (x 1 : ℝ) * Complex.I)))

theorem phase_wideMap (s : ℝ) (x : Coord 3) : phase (wideMap s x) =
    ![(dir ((-1 : ℝ) + (s * (ringSq x - 1 / 4) : ℝ) * Complex.I) : ℂ),
      (dir ((axisSq x - 1 : ℝ) + (x 2 : ℝ) * Complex.I) : ℂ),
      (dir ((x 0 : ℝ) + (x 1 : ℝ) * Complex.I) : ℂ)] := by
  simp only [phase, wideMap, Diffeomorph.symm_apply_apply, SolidTorus.coord3_mk3]

theorem hasFDerivAt_coord (k : Fin 3) (x : Coord 3) :
    HasFDerivAt (fun q : Coord 3 => q k) (EuclideanSpace.proj k : Coord 3 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj k : Coord 3 →L[ℝ] ℝ).hasFDerivAt

/-- The differential of `axisSq`. -/
def axisDeriv (x : Coord 3) : Coord 3 →L[ℝ] ℝ :=
  (2 * x 0) • EuclideanSpace.proj 0 + (2 * x 1) • EuclideanSpace.proj 1

theorem hasFDerivAt_axisSq (x : Coord 3) : HasFDerivAt axisSq (axisDeriv x) x := by
  refine HasFDerivAt.congr_fderiv (f := axisSq)
    (((hasFDerivAt_coord 0 x).pow 2).add ((hasFDerivAt_coord 1 x).pow 2)) ?_
  simp [axisDeriv]

/-- The differential of `ringSq`. -/
def ringDeriv (x : Coord 3) : Coord 3 →L[ℝ] ℝ :=
  (2 * (axisSq x - 1)) • axisDeriv x + (2 * x 2) • EuclideanSpace.proj 2

theorem hasFDerivAt_ringSq (x : Coord 3) : HasFDerivAt ringSq (ringDeriv x) x := by
  refine HasFDerivAt.congr_fderiv (f := ringSq)
    ((((hasFDerivAt_axisSq x).sub_const 1).pow 2).add ((hasFDerivAt_coord 2 x).pow 2)) ?_
  simp [ringDeriv]

theorem contDiff_axisSq : ContDiff ℝ ∞ axisSq := by
  unfold axisSq
  fun_prop

theorem contDiff_ringSq : ContDiff ℝ ∞ ringSq :=
  ((contDiff_axisSq.sub contDiff_const).pow 2).add (by fun_prop)

/-- The direction of a moving complex number is smooth off zero. -/
theorem contMDiffAt_dir_comp {a b : Coord 3 → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {x : Coord 3} (h0 : 0 < a x ^ 2 + b x ^ 2) :
    ContMDiffAt (𝓡 3) (𝓡 1) ∞ (fun q => dir (a q + b q * Complex.I)) x :=
  (contMDiffAt_dir (add_mul_I_ne_zero h0)).comp x (((Complex.ofRealCLM.contDiff.comp ha).add
    ((Complex.ofRealCLM.contDiff.comp hb).mul contDiff_const)).contDiffAt.contMDiffAt)

theorem contMDiffAt_wideMap (s : ℝ) {x : Coord 3} (h1 : 0 < axisSq x) (h2 : 0 < ringSq x) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (wideMap s) x := by
  refine EuclideanTorus.toTorus.contMDiff.contMDiffAt.comp x
    (SolidTorus.contMDiff_mk3.contMDiffAt.comp x (ContMDiffAt.prodMk ?_ (ContMDiffAt.prodMk ?_ ?_)))
  · exact contMDiffAt_dir_comp (a := fun _ => -1) (b := fun q => s * (ringSq q - 1 / 4))
      contDiff_const (contDiff_const.mul (contDiff_ringSq.sub contDiff_const)) (by positivity)
  · exact contMDiffAt_dir_comp (a := fun q => axisSq q - 1) (b := fun q => q 2)
      (contDiff_axisSq.sub contDiff_const) (by fun_prop) h2
  · exact contMDiffAt_dir_comp (a := fun q => q 0) (b := fun q => q 1)
      (by fun_prop) (by fun_prop) h1

/-- The determinant of the rates of the three angles. -/
theorem det_rates_wideMap {s : ℝ} (hs : |s| = 1) {x : Coord 3} (h1 : 0 < axisSq x)
    (h2 : 0 < ringSq x) :
    (rates s (wideMap s) x).det = 4 / (1 + (ringSq x - 1 / 4) ^ 2) := by
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  have e0 : ∀ v, ((starRingEnd ℂ) (phase (wideMap s x) 0) *
      fderiv ℝ (fun q => phase (wideMap s q) 0) x v).im =
      -(s * ringDeriv x v) / (1 + (ringSq x - 1 / 4) ^ 2) := by
    intro v
    simp only [phase_wideMap]
    refine (im_conj_dir (a := fun _ => -1) (b := fun q => s * (ringSq q - 1 / 4))
      (hasFDerivAt_const _ _) (((hasFDerivAt_ringSq x).sub_const _).const_mul s)
      (by positivity) v).trans ?_
    rw [show (-1 : ℝ) ^ 2 + (s * (ringSq x - 1 / 4)) ^ 2 = 1 + (ringSq x - 1 / 4) ^ 2 by
      rw [mul_pow, sq s, hss]
      ring]
    simp
  have e1 : ∀ v, ((starRingEnd ℂ) (phase (wideMap s x) 1) *
      fderiv ℝ (fun q => phase (wideMap s q) 1) x v).im =
      ((axisSq x - 1) * v 2 - x 2 * axisDeriv x v) / ringSq x := by
    intro v
    simp only [phase_wideMap]
    exact im_conj_dir (a := fun q => axisSq q - 1) (b := fun q => q 2)
      ((hasFDerivAt_axisSq x).sub_const _) (hasFDerivAt_coord 2 x) h2 v
  have e2 : ∀ v, ((starRingEnd ℂ) (phase (wideMap s x) 2) *
      fderiv ℝ (fun q => phase (wideMap s q) 2) x v).im =
      (x 0 * v 1 - x 1 * v 0) / axisSq x := by
    intro v
    simp only [phase_wideMap]
    exact im_conj_dir (a := fun q => q 0) (b := fun q => q 1) (hasFDerivAt_coord 0 x)
      (hasFDerivAt_coord 1 x) h1 v
  rw [Matrix.det_fin_three]
  simp only [rates, Matrix.of_apply, e0, e1, e2, ringDeriv]
  have hq : x 0 ^ 2 + x 1 ^ 2 = axisSq x := rfl
  have hp : (axisSq x - 1) ^ 2 + x 2 ^ 2 = ringSq x := rfl
  have h3 : 0 < 1 + (ringSq x - 1 / 4) ^ 2 := by positivity
  generalize 1 + (ringSq x - 1 / 4) ^ 2 = d at h3 ⊢
  generalize ringSq x = p at h2 hp ⊢
  generalize axisSq x = q at h1 hq hp ⊢
  trans s * s * 4 * (((q - 1) ^ 2 + x 2 ^ 2) * (x 0 ^ 2 + x 1 ^ 2)) / (d * p * q)
  · simp [factor, axisDeriv]
    ring
  · rw [hss, hp, hq]
    field_simp

/-- A complex number is given by its direction and its length. -/
theorem eq_of_dir_eq {a b a' b' : ℝ} (h : dir (a + b * Complex.I) = dir (a' + b' * Complex.I))
    (hn : a ^ 2 + b ^ 2 = a' ^ 2 + b' ^ 2) (h0 : 0 < a ^ 2 + b ^ 2) : a = a' ∧ b = b' := by
  have e : (a + b * Complex.I : ℂ) = a' + b' * Complex.I := by
    refine (norm_mul_dir (add_mul_I_ne_zero h0)).symm.trans
      (Eq.trans ?_ (norm_mul_dir (add_mul_I_ne_zero (hn ▸ h0))))
    rw [h, Complex.norm_add_mul_I, Complex.norm_add_mul_I, hn]
  exact ⟨by simpa using congrArg Complex.re e, by simpa using congrArg Complex.im e⟩

theorem injOn_wideMap {s : ℝ} (hs : |s| = 1) :
    InjOn (wideMap s) {x | 0 < axisSq x ∧ 0 < ringSq x} := by
  have hs0 : s ≠ 0 := fun e => by simp [e] at hs
  intro x hx y hy h
  have h' := SolidTorus.mk3_injective (EuclideanTorus.toTorus.injective h)
  simp only [Prod.mk.injEq] at h'
  obtain ⟨h0, h1, h2⟩ := h'
  have hp : ringSq x = ringSq y := by
    have hpos : ∀ t : ℝ, 0 < (-1 : ℝ) ^ 2 + t ^ 2 := fun t => by positivity
    have hre : ∀ t : ℝ, ((-1 : ℝ) + t * Complex.I : ℂ).re = -1 := fun t => by simp
    have e := congrArg (fun z : Circle => (z : ℂ).re) h0
    simp only [coe_dir (add_mul_I_ne_zero (hpos _))] at e
    rw [Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.norm_add_mul_I,
      Complex.norm_add_mul_I, hre, hre,
      div_eq_div_iff (Real.sqrt_pos.2 (hpos _)).ne' (Real.sqrt_pos.2 (hpos _)).ne'] at e
    have e' := (Real.sqrt_inj (hpos _).le (hpos _).le).1 (mul_left_cancel₀ (by norm_num) e).symm
    simpa [hs0] using (eq_of_dir_eq h0 e' (hpos _)).2
  obtain ⟨hq, hz⟩ := eq_of_dir_eq h1 hp hx.2
  obtain ⟨ha, hb⟩ := eq_of_dir_eq h2 (by simpa [axisSq] using hq) hx.1
  exact coord_ext fun k => by fin_cases k <;> assumption

theorem mem_image_wideMap (s : ℝ) (b c : Circle) :
    EuclideanTorus.toTorus (SolidTorus.mk3 (Circle.exp Real.pi, b, c)) ∈
      wideMap s '' {x | 0 < axisSq x ∧ 0 < ringSq x} := by
  have hunit : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := fun z => by
    rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
  have hb := hunit b
  set q : ℝ := 1 + (b : ℂ).re / 2 with hq
  have hq0 : 0 < q := by nlinarith [sq_nonneg ((b : ℂ).im)]
  set x : Coord 3 := WithLp.toLp 2 ![√q * (c : ℂ).re, √q * (c : ℂ).im, (b : ℂ).im / 2] with hx
  have h1 : axisSq x = q := by
    simp only [axisSq, hx]
    simp [mul_pow, Real.sq_sqrt hq0.le]
    rw [← mul_add, hunit c, mul_one]
  have h2 : ringSq x = 1 / 4 := by
    rw [ringSq, h1]
    simp [hx, hq]
    nlinarith
  refine ⟨x, ⟨h1 ▸ hq0, by rw [h2]; norm_num⟩, ?_⟩
  rw [wideMap, h1, h2]
  congr 2
  have hd : ∀ (r : ℝ) (z : Circle), 0 < r →
      dir ((r * (z : ℂ).re : ℝ) + (r * (z : ℂ).im : ℝ) * Complex.I) = z := fun r z hr =>
    (congrArg dir (by apply Complex.ext <;> simp)).trans (dir_mul_coe hr z)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [← hd 1 (Circle.exp Real.pi) one_pos]
    simp [Circle.coe_exp]
  · have e1 : q - 1 = 1 / 2 * (b : ℂ).re := by rw [hq]; ring
    have e2 : x 2 = 1 / 2 * (b : ℂ).im := by simp [hx]; ring
    rw [e1, e2]
    exact hd (1 / 2) b (by norm_num)
  · exact hd _ c (Real.sqrt_pos.2 hq0)

/-- The chart round the surface of the closure. -/
def widePiece {s : ℝ} (hs : |s| = 1) : Piece s where
  domain := {x | 0 < axisSq x ∧ 0 < ringSq x}
  map := wideMap s
  isOpen_domain := (isOpen_lt continuous_const contDiff_axisSq.continuous).inter
    (isOpen_lt continuous_const contDiff_ringSq.continuous)
  injOn := injOn_wideMap hs
  contMDiffOn _ hx := (contMDiffAt_wideMap s hx.1 hx.2).contMDiffWithinAt
  det_pos _ hx := by
    rw [det_rates_wideMap hs hx.1 hx.2]
    positivity

theorem surface_eq_image : EuclideanTorus.torusClosure.surface =
    EuclideanTorus.toTorus.toHomeomorph '' {y | (SolidTorus.coord3 y).1 = Circle.exp Real.pi} := by
  rw [← EuclideanTorus.surface_closure]
  exact SolidTorus.closure.surface_transport EuclideanTorus.toTorus
    (Manifold.ModelChange.preserves_equiv _ _ _)

/-- The image of the chart contains the surface of the closure. -/
theorem surface_subset {s : ℝ} (hs : |s| = 1) :
    EuclideanTorus.torusClosure.surface ⊆ (widePiece hs).map '' (widePiece hs).domain := by
  rw [surface_eq_image]
  rintro _ ⟨y, hy, rfl⟩
  rw [← SolidTorus.mk3_coord3 y, show SolidTorus.coord3 y =
    (Circle.exp Real.pi, (SolidTorus.coord3 y).2.1, (SolidTorus.coord3 y).2.2) from Prod.ext hy rfl]
  exact mem_image_wideMap s _ _

/-- The loop of the first angle. -/
def loop : C^∞⟮𝓡 1, Circle; 𝓡 3, Torus⟯ :=
  ⟨fun z => EuclideanTorus.toTorus (productLoop (Manifold.TorusOverHalfSpace.ofProd (1, 1)) z),
    EuclideanTorus.toTorus.contMDiff.comp (productLoop _).contMDiff⟩

/-- Along the loop the function dual to the surface turns at the rate one. -/
theorem angularForm_loop (t : ℝ) :
    Manifold.angularForm (𝓡 3) EuclideanTorus.torusClosure.dual (loop (Circle.exp t))
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r : ℝ => loop (Circle.exp r)) t (1 : ℝ)) =
      (2 * Real.pi)⁻¹ := by
  have h := Test.angularForm_productLoop (Manifold.TorusOverHalfSpace.ofProd (1, 1)) t
  have hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun r : ℝ => loop (Circle.exp r) :=
    loop.contMDiff.comp contMDiff_circleExp
  have hg' : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun r : ℝ =>
      productLoop (Manifold.TorusOverHalfSpace.ofProd (1, 1)) (Circle.exp r) :=
    (productLoop _).contMDiff.comp contMDiff_circleExp
  rw [Test.angularForm_comp (hg'.mdifferentiableAt (by simp)) (1 : ℝ)] at h
  refine Eq.trans (SuturedManifold.Closure.angularForm_comp
    ((EuclideanTorus.torusClosure.contMDiff_dual _).mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp)) (1 : ℝ)).symm (Eq.trans ?_ h)
  rfl

/-- The loop crosses the surface of the closure once, transversely. -/
theorem isOddCurve_range_loop : IsOddCurve EuclideanTorus.torusClosure (range loop) := by
  refine ⟨⟨1, fun _ => loop, fun _ => EuclideanTorus.toTorus.toHomeomorph.isEmbedding.comp
    (Test.isEmbedding_productLoop _), fun k l h => absurd (Subsingleton.elim k l) h,
    (iUnion_const _).symm, fun _ t => ?_⟩, ?_⟩
  · have h1 := angularForm_loop t
    have h2 : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    refine ⟨fun h => ?_, fun _ h => h2 (h1.symm.trans h)⟩
    rw [h, Test.angularForm_apply, map_zero, mul_zero, Complex.zero_im, mul_zero] at h1
    exact h2 h1.symm
  · have e : range loop = EuclideanTorus.toTorus.toHomeomorph ''
        range (productLoop (Manifold.TorusOverHalfSpace.ofProd (1, 1))) := by
      rw [← range_comp]
      rfl
    rw [surface_eq_image, e, ← image_inter EuclideanTorus.toTorus.toHomeomorph.injective,
      show range (productLoop (Manifold.TorusOverHalfSpace.ofProd (1, 1))) ∩
        {y | (SolidTorus.coord3 y).1 = Circle.exp Real.pi} = _ from
        Test.productLoop_inter_level _, image_singleton, ncard_singleton]
    exact odd_one

/-- **In the atlas of all positive charts no connection is marked by the loop.** -/
theorem isEmpty_markedConnection {s : ℝ} (hs : |s| = 1) :
    IsEmpty (MarkedConnection (atlas hs) univ (range loop)) := by
  have hsurf : EuclideanTorus.torusClosure.surface =
      {m | EuclideanTorus.torusClosure.dual m = 1} :=
    Set.ext fun m => (EuclideanTorus.torusClosure.dual_eq_one m).symm
  exact GaugeAnalysis.WideChart.isEmpty_markedConnection (isOriented_atlas hs)
    EuclideanTorus.torusClosure.contMDiff_dual EuclideanTorus.torusClosure.norm_dual
    EuclideanTorus.torusClosure.dual_regular isOddCurve_range_loop.1
    (hsurf ▸ isOddCurve_range_loop.2) (i := widePiece hs) (widePiece hs).injOn
    (hsurf ▸ surface_subset hs)

end Disproofs.WideTorus

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
