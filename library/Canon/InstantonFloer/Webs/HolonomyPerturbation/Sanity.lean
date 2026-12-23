/-
Tests for holonomy, cylinder functions and their gradients.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.BifoldConnection.Sanity
import Canon.InstantonFloer.Webs.HolonomyPerturbation
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples.DensityMean
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples.DiscMean
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples.FiniteSmoothness
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples.FlatLift
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples.JumpingGradient
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples.NonExamples
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples.Sharpness
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Compatible
import Canon.Lemmas.GaugeAnalysis.Marking.LinePairs
import Canon.Lemmas.GaugeAnalysis.WebEvalBound
import Canon.Lemmas.GaugeAnalysis.WebEvalSmooth
import Canon.Lemmas.GaugeAnalysis.WebGradientExamples.Gradient
import Canon.Lemmas.GaugeAnalysis.WebGradientExists
import Canon.Lemmas.GaugeAnalysis.WebGradientUnique
import Canon.Lemmas.GaugeAnalysis.WebValueGauge
import Canon.Lemmas.GaugeAnalysis.WebsExamples.EndTermDeriv
import Canon.Lemmas.GaugeAnalysis.WebsExamples.FoldGradient
import Canon.Lemmas.GaugeAnalysis.WebsExamples.FrameDirection
import Canon.Lemmas.GaugeAnalysis.WebsExamples.HessianPoint
import Canon.Lemmas.GaugeAnalysis.WebsExamples.TurnedFrames
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# Tests for holonomy perturbations

On space the product connection has trivial holonomy around every loop, in `SO(3)` and in the
lift, and the connection `x₁ J dx₀` turns an ellipse by a right angle, its lift by half of that.
The cylinder function of the real part of the lifted holonomy around a solid torus is `1` at the
product connection, and the perturbation with no terms has gradient zero.  Around a singular line
the holonomy is a half turn; a cylinder function is blind to changes of frames and its tori stay
in a compact part of the regular set; a gradient is unique and linear, and its inner product uses
the inverse metric and the volume.  The gradient of a linking cylinder function points along the
circles of the torus in the sense in which the function grows.  A cylinder function is an
integral over the disc against a bump of mass one of values that vary over it; only a loop in the
marked region sees the lift; the function is invariant under simultaneous conjugation alone; what is
differentiable finitely often belongs to no datum; a transport composes with changes of frames, and
the Hessian is taken at the given connection.
Cylinder functions and their gradients are smooth, and finite sums are the partial sums of the
series of a Banach space; if the tori agree on the base disc alone, a gradient need not exist.
-/

noncomputable section

namespace InstantonWeb

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory

namespace HolonomyPerturbationSanity

open FlatModel BifoldSanity BifoldConnectionSanity

/-- The lift in one piece on all of space. -/
def spaceLift : SpinLift trivialBundle (univ \ ((∅ : Set (Coord 3)) ∪ ∅)) :=
  flatLift (by simp)

/-- The components of the product connection. -/
def productForm : FrameOneForm (smoothAtlas 3) := fun _ _ _ => 0

/-- A quantity that is continuous on `[a, b]` with derivative zero inside is constant. -/
theorem constant_between {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) : f b = f a := by
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hI : Convex ℝ (Ioo a b) := convex_Ioo _ _
  have hdiff : DifferentiableOn ℝ f (Ioo a b) := fun t ht =>
    (hd t ht).differentiableAt.differentiableWithinAt
  have hz : ∀ t ∈ Ioo a b, derivWithin f (Ioo a b) t = 0 := fun t ht => by
    rw [derivWithin_of_isOpen isOpen_Ioo ht, (hd t ht).deriv]
  have e : EqOn f (fun _ => f ((a + b) / 2)) (Ioo a b) := fun t ht => by
    by_contra h
    have := hI.norm_image_sub_le_of_norm_derivWithin_le hdiff (fun x hx => by rw [hz x hx]; simp)
      (C := 0) hm ht
    simp [sub_eq_zero] at this
    exact h this
  have e' : EqOn f (fun _ => f ((a + b) / 2)) (Icc a b) :=
    e.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  exact (e' ⟨hab.le, le_rfl⟩).trans (e' ⟨le_rfl, hab.le⟩).symm

/-! ### Holonomy -/

/-- The holonomy of the product connection is trivial, and only trivial. -/
theorem isHolonomy_productForm {c : ℝ → Coord 3} (hc : ContDiff ℝ 1 c)
    (hper : c (2 * Real.pi) = c 0) (v : End3) :
    IsHolonomy trivialBundle productForm c () (c 0) v ↔ v = 1 := by
  constructor
  · rintro ⟨u, h0, h1, -, h3⟩
    obtain ⟨hcont, hd⟩ := h3 0 (2 * Real.pi) () c le_rfl le_rfl hc.contDiffOn
      fun t _ => ⟨⟨mem_univ _, isFree_empty _⟩, rfl⟩
    have := constant_between Real.two_pi_pos hcont fun t ht => by
      simpa [productForm, smul_zero_end] using hd t ht
    rw [hper, h0, h1] at this
    exact this
  · rintro rfl
    exact ⟨fun _ _ _ => 1, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ => (one_mul 1).symm,
      fun a b j γ _ _ _ _ => ⟨continuousOn_const, fun t _ => by
        simpa [productForm, smul_zero_end] using hasDerivAt_const t (1 : End3)⟩⟩

theorem spinValue_zero : spinValue 0 = 0 := by
  ext <;> simp [spin_re, spin_imI, spin_imJ, spin_imK]

/-- The holonomy of the product connection in the lift is trivial, and only trivial. -/
theorem isSpinHolonomy_productForm {c : ℝ → Coord 3} (hc : ContDiff ℝ 1 c)
    (hper : c (2 * Real.pi) = c 0) {p : (smoothAtlas 3).Index × Set (Coord 3)}
    (hp : p ∈ spaceLift.pieces) (v : ℍ[ℝ]) :
    IsSpinHolonomy spaceLift productForm c p (c 0) v ↔ v = 1 := by
  have hall : ∀ y, y ∈ p.2 := fun y => by
    obtain rfl : p = ((), univ \ (∅ ∪ ∅)) := hp
    simp
  constructor
  · rintro ⟨u, h0, h1, -, h3⟩
    obtain ⟨hcont, hd⟩ := h3 0 (2 * Real.pi) p c hp le_rfl le_rfl hc.contDiffOn
      fun t _ => ⟨hall _, rfl⟩
    have := constant_between Real.two_pi_pos hcont fun t ht => by
      simpa [productForm, spinValue_zero] using hd t ht
    rw [hper, h0, h1] at this
    exact this
  · rintro rfl
    exact ⟨fun _ _ _ => 1, rfl, rfl,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => (one_mul (1 : ℍ[ℝ])).symm,
      fun a b j γ _ _ _ _ _ => ⟨continuousOn_const, fun t _ => by
        simpa [productForm, spinValue_zero] using hasDerivAt_const t (1 : ℍ[ℝ])⟩⟩

/-- The components `x₁ J dx₀`. -/
def shearForm : FrameOneForm (smoothAtlas 3) :=
  fun _ x μ => if μ = 0 then x 1 • generator else 0

/-- An ellipse about the axis `x₀ = x₁ = 0`. -/
def ellipse (t : ℝ) : Coord 3 := pt (Real.cos t) (Real.sin t / 2) 0

/-- The angle turned along the ellipse until the time `t`. -/
def angle (t : ℝ) : ℝ := t / 4 - Real.sin t * Real.cos t / 4

theorem hasDerivAt_angle (t : ℝ) : HasDerivAt angle (Real.sin t ^ 2 / 2) t := by
  have h := ((hasDerivAt_id t).div_const 4).sub
    (((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).div_const 4)
  refine h.congr_deriv ?_
  linear_combination (1 / 4 : ℝ) * Real.sin_sq_add_cos_sq t * (-1)

theorem angle_end : angle (2 * Real.pi) = Real.pi / 2 := by
  simp [angle]
  ring

theorem deriv_path {a b t : ℝ} (ht : t ∈ Ioo a b) {γ : ℝ → Coord 3}
    (hγ : ∀ s ∈ Icc a b, γ s = ellipse s) (μ : Fin 3) :
    deriv γ t μ = ![-Real.sin t, Real.cos t / 2, 0] μ := by
  have e : γ =ᶠ[𝓝 t] ellipse := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hγ s hs
  have hd : HasDerivAt ellipse (pt (-Real.sin t) (Real.cos t / 2) 0) t := by
    have h : HasDerivAt (fun s => ![Real.cos s, Real.sin s / 2, 0])
        ![-Real.sin t, Real.cos t / 2, 0] t := by
      refine hasDerivAt_pi.2 fun k => ?_
      fin_cases k
      · exact Real.hasDerivAt_cos t
      · exact (Real.hasDerivAt_sin t).div_const 2
      · exact hasDerivAt_const t (0 : ℝ)
    exact
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  rw [e.deriv_eq, hd.deriv]
  rfl

theorem shear_velocity {a b t : ℝ} (ht : t ∈ Ioo a b) {γ : ℝ → Coord 3}
    (hγ : ∀ s ∈ Icc a b, γ s = ellipse s) :
    -(∑ μ, deriv γ t μ • shearForm () (γ t) μ) = (Real.sin t ^ 2 / 2) • generator := by
  simp only [Fin.sum_univ_three, deriv_path ht hγ, hγ t (Ioo_subset_Icc_self ht), shearForm]
  simp [ellipse, smul_smul, smul_zero_end]
  refine ContinuousLinearMap.ext fun v => coord_ext fun k => ?_
  simp
  ring_nf
  simp

/-- The connection `x₁ J dx₀` turns the ellipse by a right angle: transport solves
`u' = -B(γ') u`. -/
theorem isHolonomy_shearForm :
    IsHolonomy trivialBundle shearForm ellipse () (pt 1 0 0) (rotation (Real.pi / 2)) := by
  refine ⟨fun t _ _ => rotation (angle t), by simp [angle, rotation_zero], by simp [angle_end],
    fun _ _ _ _ _ _ _ _ _ _ => (one_mul _).symm, fun a b j γ _ _ _ hγ => ?_⟩
  have hd : ∀ t, HasDerivAt (fun s => rotation (angle s))
      ((Real.sin t ^ 2 / 2) • (generator * rotation (angle t))) t := fun t =>
    (hasDerivAt_rotation (angle t)).scomp t (hasDerivAt_angle t)
  refine ⟨(continuous_iff_continuousAt.2 fun t => (hd t).continuousAt).continuousOn, fun t ht => ?_⟩
  obtain ⟨⟩ := j
  have hγ' : ∀ s ∈ Icc a b, γ s = ellipse s := fun s hs => (hγ s hs).2
  rw [shear_velocity ht hγ']
  refine (hd t).congr_deriv ?_
  exact ContinuousLinearMap.ext fun v => rfl

/-- A quaternion over the rotation by the angle `θ` about the axis `0`. -/
def spinRotation (θ : ℝ) : ℍ[ℝ] :=
  Real.cos (θ / 2) • (1 : ℍ[ℝ]) + Real.sin (θ / 2) • unitI

theorem hasDerivAt_spinRotation (θ : ℝ) :
    HasDerivAt spinRotation ((1 / 2 : ℝ) • (unitI * spinRotation θ)) θ := by
  have h := (((Real.hasDerivAt_cos (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)).smul_const
    (1 : ℍ[ℝ])).add
    (((Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)).smul_const unitI)
  refine h.congr_deriv ?_
  ext <;> simp [spinRotation, unitI_re, unitI_imI, unitI_imJ, unitI_imK, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem spinValue_smul (c : ℝ) (a : End3) : spinValue (c • a) = c • spinValue a := by
  ext <;> simp [spin_re, spin_imI, spin_imJ, spin_imK] <;> ring

theorem spinValue_generator : spinValue generator = (1 / 2 : ℝ) • unitI := by
  ext <;> simp [spin_re, spin_imI, spin_imJ, spin_imK, unitI_re, unitI_imI, unitI_imJ, unitI_imK,
    generator, ofMatrix_apply]

/-- In the lift the ellipse is turned by half the angle. -/
theorem isSpinHolonomy_shearForm :
    IsSpinHolonomy spaceLift shearForm ellipse ((), univ \ (∅ ∪ ∅)) (pt 1 0 0)
      (spinRotation (Real.pi / 2)) := by
  refine ⟨fun t _ _ => spinRotation (angle t), by simp [angle, spinRotation], by simp [angle_end],
    fun _ _ _ _ _ _ _ _ _ _ _ _ => (one_mul _).symm, fun a b q γ hq _ _ _ hγ => ?_⟩
  obtain rfl : q = ((), univ \ (∅ ∪ ∅)) := hq
  have hd : ∀ t, HasDerivAt (fun s => spinRotation (angle s))
      ((Real.sin t ^ 2 / 2) • ((1 / 2 : ℝ) • (unitI * spinRotation (angle t)))) t := fun t =>
    (hasDerivAt_spinRotation (angle t)).scomp t (hasDerivAt_angle t)
  refine ⟨(continuous_iff_continuousAt.2 fun t => (hd t).continuousAt).continuousOn, fun t ht => ?_⟩
  have hγ' : ∀ s ∈ Icc a b, γ s = ellipse s := fun s hs => (hγ s hs).2
  have hv : -(∑ μ, deriv γ t μ • spinValue (shearForm () (γ t) μ)) =
      (Real.sin t ^ 2 / 2) • ((1 / 2 : ℝ) • unitI) := by
    simp only [← spinValue_smul]
    rw [← spinValue_generator, ← spinValue_smul,
      ← shear_velocity ht hγ']
    ext <;> simp [spin_re, spin_imI, spin_imJ, spin_imK, Fin.sum_univ_three] <;> ring
  rw [hv]
  refine (hd t).congr_deriv ?_
  simp

/-- The loop once round the singular line, at radius `a ^ 2`. -/
def meridian (a t : ℝ) : Coord 3 := square (pt 0 (a * Real.cos (t / 2)) (a * Real.sin (t / 2)))

/-- The meridian closes up; the path above it ends at the other preimage. -/
theorem meridian_end (a : ℝ) :
    pt 0 (a * Real.cos (2 * Real.pi / 2)) (a * Real.sin (2 * Real.pi / 2)) =
      signAct turn (pt 0 a 0) := by
  rw [signAct_turn, show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi, Real.sin_pi]
  exact coord_ext fun k => by fin_cases k <;> simp

/-- However small the meridian, parallel transport of the product connection round it is the half
turn: an element of order two. -/
theorem isHolonomy_meridian {a : ℝ} (ha : 0 < a) (v : End3) :
    IsHolonomy lineBundle (fun _ _ _ => 0) (meridian a) () (pt 0 a 0) v ↔ v = halfTurn := by
  set γ : ℝ → Coord 3 := fun t => pt 0 (a * Real.cos (t / 2)) (a * Real.sin (t / 2)) with hγdef
  have hγ : ContDiff ℝ 1 γ := by
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k
    · exact contDiff_const
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.div_const 2))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const 2))
  have hreg : ∀ t, lineAtlas.IsRegularPoint () (γ t) := fun t =>
    (lineAtlas_isRegularPoint _).2 fun h => by
      have h1 : a * Real.cos (t / 2) = 0 := by simpa [hγdef] using h.1
      have h2 : a * Real.sin (t / 2) = 0 := by simpa [hγdef] using h.2
      have := Real.sin_sq_add_cos_sq (t / 2)
      nlinarith [(mul_eq_zero.1 h1).resolve_left ha.ne', (mul_eq_zero.1 h2).resolve_left ha.ne']
  have h0 : γ 0 = pt 0 a 0 := by simp [hγdef]
  have h1 : γ (2 * Real.pi) = signAct turn (pt 0 a 0) := meridian_end a
  have hx : lineAtlas.IsRegularPoint () (pt 0 a 0) := h0 ▸ hreg 0
  have hne : signAct turn (pt 0 a 0) ≠ pt 0 a 0 := fun e => by
    have := congrArg (fun y : Coord 3 => y 1) e
    simp [turn] at this
    linarith
  have htrans : lineBundle.transition () () (γ (2 * Real.pi)) (pt 0 a 0) = halfTurn := by
    rw [h1]
    exact if_neg fun e => hne e.symm
  constructor
  · rintro ⟨u, hu0, hu1, hc, hd⟩
    obtain ⟨hcont, hderiv⟩ := hd 0 (2 * Real.pi) () γ le_rfl le_rfl hγ.contDiffOn
      fun t _ => ⟨hreg t, rfl⟩
    have hconst : u (2 * Real.pi) () (γ (2 * Real.pi)) = 1 := by
      rw [constant_between Real.two_pi_pos hcont fun t ht => by
        simpa [smul_zero_end] using hderiv t ht, h0, hu0]
    have e := hc (2 * Real.pi) ⟨Real.two_pi_pos.le, le_rfl⟩ () () (γ (2 * Real.pi)) (pt 0 a 0)
      (hreg _) hx rfl ((square_eq_iff _ _).2 (Or.inr h1))
    rw [hu1, htrans, hconst, mul_one] at e
    exact e
  · rintro rfl
    refine ⟨fun t j y => lineBundle.transition () j (γ t) y, ?_, htrans, ?_, ?_⟩
    · show lineBundle.transition () () (γ 0) (pt 0 a 0) = 1
      rw [h0]
      exact lineBundle.transition_self () _ hx
    · intro t _ j k y z hy hz ey ez
      exact (lineBundle.transition_comp () j k (γ t) y z (hreg t) hy hz ey.symm
        (ey.trans ez.symm)).symm
    · intro b c j δ _ _ hδ hm
      have hor : ∀ t ∈ Icc b c, δ t = γ t ∨ δ t = signAct turn (γ t) := fun t ht =>
        (square_eq_iff (γ t) (δ t)).1 (hm t ht).2.symm
      have hnt : ∀ t, signAct turn (γ t) ≠ γ t := fun t e => by
        refine (lineAtlas_isRegularPoint _).1 (hreg t) ⟨?_, ?_⟩
        · have := congrArg (fun y : Coord 3 => y 1) e; simp [turn] at this; linarith
        · have := congrArg (fun y : Coord 3 => y 2) e; simp [turn] at this; linarith
      have hval : ∀ t, lineBundle.transition () j (γ t) (δ t) =
          if δ t = γ t then 1 else halfTurn := fun _ => rfl
      have hc : ContinuousOn (fun t => lineBundle.transition () j (γ t) (δ t)) (Icc b c) := by
        intro t ht
        have cδ := hδ.continuousOn t ht
        have cγ : ContinuousWithinAt γ (Icc b c) t := hγ.continuous.continuousWithinAt
        have cflip : ContinuousWithinAt (fun s => signAct turn (γ s)) (Icc b c) t :=
          (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => continuous_const.mul
            (PiLp.continuous_apply 2 _ k))).comp hγ.continuous).continuousWithinAt
        rcases hor t ht with e | e
        · have : ∀ᶠ s in 𝓝[Icc b c] t, δ s = γ s := by
            filter_upwards [(cδ.prodMk cflip).eventually
              ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
                (show δ t ≠ signAct turn (γ t) from fun h => hnt t (h.symm.trans e))),
              eventually_mem_nhdsWithin] with s hs hsI
            exact (hor s hsI).resolve_right hs
          refine continuousWithinAt_const.congr_of_eventuallyEq (this.mono fun s hs => ?_)
            ((hval t).trans (if_pos e))
          exact (hval s).trans (if_pos hs)
        · have : ∀ᶠ s in 𝓝[Icc b c] t, δ s ≠ γ s :=
            (cδ.prodMk cγ).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
              (show δ t ≠ γ t from fun h => hnt t (e.symm.trans h)))
          refine continuousWithinAt_const.congr_of_eventuallyEq (this.mono fun s hs => ?_)
            ((hval t).trans (if_neg fun h => hnt t (e.symm.trans h)))
          exact (hval s).trans (if_neg hs)
      refine ⟨hc, fun t ht => ?_⟩
      have hn : Icc b c ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hd : ∀ᶠ s in 𝓝 t, lineBundle.transition () j (γ s) (δ s) =
          lineBundle.transition () j (γ t) (δ t) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        refine (isPreconnected_Icc.constant_of_mapsTo
          (Set.toFinite ({1, halfTurn} : Set End3)).isDiscrete
          hc (fun r _ => ?_) (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht))
        dsimp only
        rw [hval]
        split_ifs <;> simp
      simpa [smul_zero_end] using
        (hasDerivAt_const t (lineBundle.transition () j (γ t) (δ t))).congr_of_eventuallyEq hd

/-! ### Cylinder functions -/

/-- A point of the plane. -/
abbrev Disc : Type := EuclideanSpace ℝ (Fin 2)

/-- A solid torus about the axis `x₀ = x₁ = 0`. -/
def torus (t : ℝ) (y : Disc) : Coord 3 := pt ((2 + y 0) * Real.cos t) ((2 + y 0) * Real.sin t) (y 1)

theorem contDiff_torus : ContDiff ℝ ∞ fun p : ℝ × Disc => torus p.1 p.2 := by
  have c : ∀ k : Fin 2, ContDiff ℝ ∞ fun p : ℝ × Disc => p.2 k := fun k =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 => ℝ) (i := k)).comp contDiff_snd
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact (contDiff_const.add (c 0)).mul (Real.contDiff_cos.comp contDiff_fst)
  · exact (contDiff_const.add (c 0)).mul (Real.contDiff_sin.comp contDiff_fst)
  · exact c 1

theorem fderiv_torus (t : ℝ) (y : Disc) (v : ℝ × Disc) :
    fderiv ℝ (fun p : ℝ × Disc => torus p.1 p.2) (t, y) v =
      pt (v.2 0 * Real.cos t - (2 + y 0) * Real.sin t * v.1)
        (v.2 0 * Real.sin t + (2 + y 0) * Real.cos t * v.1) (v.2 1) := by
  have hd := ((contDiff_torus.differentiable (by simp)) (t, y)).hasFDerivAt
  have key : ∀ k, fderiv ℝ (fun p : ℝ × Disc => torus p.1 p.2 k) (t, y) v =
      fderiv ℝ (fun p : ℝ × Disc => torus p.1 p.2) (t, y) v k := fun k =>
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (t, y) hd).fderiv) v
  have c : ∀ k : Fin 2, HasFDerivAt (fun p : ℝ × Disc => p.2 k)
      ((EuclideanSpace.proj k : Disc →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Disc)) (t, y) :=
    fun k => ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.snd ℝ ℝ Disc)).hasFDerivAt
  have hf : HasFDerivAt (fun p : ℝ × Disc => p.1) (ContinuousLinearMap.fst ℝ ℝ Disc) (t, y) :=
    (ContinuousLinearMap.fst ℝ ℝ Disc).hasFDerivAt
  refine coord_ext fun k => ?_
  rw [← key k]
  fin_cases k
  · have e : HasFDerivAt (fun p : ℝ × Disc => torus p.1 p.2 0) _ (t, y) :=
      ((c 0).const_add 2).mul hf.cos
    simp [e.fderiv]
    ring
  · have e : HasFDerivAt (fun p : ℝ × Disc => torus p.1 p.2 1) _ (t, y) :=
      ((c 0).const_add 2).mul hf.sin
    simp [e.fderiv]
    ring
  · have e : HasFDerivAt (fun p : ℝ × Disc => torus p.1 p.2 2) _ (t, y) := c 1
    simp [e.fderiv]

/-- The bump of the density. -/
def discBump : ContDiffBump (0 : Disc) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The cylinder function of the real part of the lifted holonomy around the solid torus. -/
def torusDatum : CylinderDatum (smoothAtlas 3) univ ∅ where
  l := 1
  q _ := torus
  marked _ := true
  h p := (p.1 0).re
  μ := discBump.normed volume
  contMDiff_q _ := contDiff_torus.contMDiff
  periodic_q _ y t := by simp [torus]
  immersion_q _ t y hy := by
    rw [mfderiv_eq_fderiv]
    refine (injective_iff_map_eq_zero
      (fderiv ℝ (fun p : ℝ × Disc => torus p.1 p.2) (t, y))).2 fun v hv => ?_
    have h : |y 0| ≤ 1 := by
      have := PiLp.norm_apply_le y 0
      rw [Real.norm_eq_abs] at this
      exact this.trans hy
    have hr : 0 < 2 + y 0 := by linarith [(abs_le.1 h).1]
    rw [fderiv_torus] at hv
    have e0 := congrArg (fun z : Coord 3 => z 0) hv
    have e1 := congrArg (fun z : Coord 3 => z 1) hv
    have e2 := congrArg (fun z : Coord 3 => z 2) hv
    simp at e0 e1 e2
    have a : v.2 0 = 0 := by
      linear_combination Real.cos t * e0 + Real.sin t * e1 -
        v.2 0 * Real.sin_sq_add_cos_sq t
    have b : (2 + y 0) * v.1 = 0 := by
      linear_combination Real.cos t * e1 - Real.sin t * e0 -
        (2 + y 0) * v.1 * Real.sin_sq_add_cos_sq t
    refine Prod.ext ((mul_eq_zero.1 b).resolve_left hr.ne') ?_
    ext k
    fin_cases k
    · simpa using a
    · simpa using e2
  regular_q _ _ _ _ := id
  marked_q _ _ _ _ _ := ⟨mem_univ _, id⟩
  base_q _ _ _ _ := rfl
  contDiff_h := by
    have : ContDiff ℝ ∞ fun q : ℍ[ℝ] => q.re := by
      have e : (fun q : ℍ[ℝ] => q.re) = fun q => ⟪q, (1 : ℍ[ℝ])⟫ :=
        funext fun q => by simp [Quaternion.inner_def]
      rw [e]
      exact contDiff_id.inner ℝ contDiff_const
    exact this.comp ((contDiff_apply ℝ ℍ[ℝ] (0 : Fin 1)).comp contDiff_fst)
  invariant_h g R hg u v := by
    have hn : g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 = 1 := by
      have h := Quaternion.normSq_eq_norm_mul_self g
      rw [hg.1, Quaternion.normSq_def'] at h
      linarith
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    linear_combination (u 0).re * hn
  contDiff_μ := discBump.contDiff_normed
  nonneg_μ _ := discBump.nonneg_normed _
  support_μ := ⟨1 / 2, by norm_num, fun y hy => by
    refine Function.notMem_support.1 fun h => ?_
    rw [discBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
    exact absurd h (not_lt.2 hy)⟩
  integral_μ := discBump.integral_normed

/-- At the product connection the cylinder function of the real part of the holonomy is `1`. -/
theorem eval_torusDatum : torusDatum.eval spaceLift productForm = 1 := by
  have hp : ((), univ \ ((∅ : Set (Coord 3)) ∪ ∅)) ∈ spaceLift.pieces := rfl
  have hv : ∀ y, torusDatum.value spaceLift productForm y = 1 := fun y => by
    have hc : ContDiff ℝ 1 fun t => torus t y :=
      (contDiff_torus.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hper : torus (2 * Real.pi) y = torus 0 y := by simp [torus]
    have e : ∀ v, torusDatum.IsValue spaceLift productForm y v ↔ v = 1 := by
      intro v
      constructor
      · rintro ⟨p, x, g, R, -, hm, hk, rfl⟩
        obtain ⟨hp', -⟩ := hm ⟨(0 : Fin 1), rfl⟩
        obtain ⟨hx, -, hs, -⟩ := hk (0 : Fin 1)
        obtain rfl : x = torus 0 y := hx
        show (g (0 : Fin 1)).re = 1
        rw [(isSpinHolonomy_productForm hc hper hp' _).1 (hs rfl)]
        rfl
      · rintro rfl
        refine ⟨((), univ \ (∅ ∪ ∅)), torus 0 y, fun _ => 1, fun _ => 1,
          ⟨mem_univ _, isFree_empty _⟩, fun _ => ⟨hp, by simp⟩, fun k => ⟨rfl,
            (isHolonomy_productForm hc hper 1).2 rfl,
            fun _ => (isSpinHolonomy_productForm hc hper hp 1).2 rfl, fun _ => rfl⟩, rfl⟩
    have hu : ∃! v, torusDatum.IsValue spaceLift productForm y v :=
      ⟨1, (e 1).2 rfl, fun v hv => (e v).1 hv⟩
    rw [CylinderDatum.value, dif_pos hu]
    exact (e _).1 hu.choose_spec.1
  simp only [CylinderDatum.eval, hv, one_mul]
  exact torusDatum.integral_μ

/-- A perturbation is linear in its coefficients. -/
theorem eval_combination :
    Perturbation.eval [(2, torusDatum), (3, torusDatum)] spaceLift productForm = 5 ∧
      Perturbation.eval ([] : Perturbation (smoothAtlas 3) univ ∅) spaceLift productForm = 0 := by
  refine ⟨?_, rfl⟩
  simp [Perturbation.eval, eval_torusDatum]
  norm_num

/-- The tori of a cylinder function agree on a whole neighbourhood `[-η, η] × D²` of the base
disc. -/
theorem base_near (D : CylinderDatum (smoothAtlas 3) univ ∅) (k k' : Fin D.l) :
    ∃ η > 0, ∀ t y, |t| ≤ η → ‖y‖ ≤ 1 → D.q k t y = D.q k' t y := by
  have h : ∀ y ∈ Metric.closedBall (0 : Disc) 1, ∀ᶠ z : ℝ × Disc in 𝓝 ((0 : ℝ), y),
      ‖z.2‖ ≤ 1 → D.q k z.1 z.2 = D.q k' z.1 z.2 := fun y hy =>
    eventually_nhdsWithin_iff.1 (Quotient.exact (D.base_q k k' y (by simpa using hy)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_closedBall (0 : Disc) 1).eventually_forall_of_forall_eventually
      (P := fun (t : ℝ) (y : Disc) => ‖y‖ ≤ 1 → D.q k t y = D.q k' t y) h)
  refine ⟨ε / 2, half_pos hε, fun t y ht hy => hball ?_ y (by simpa using hy) hy⟩
  rw [dist_zero_right, Real.norm_eq_abs]
  linarith

/-- So the loops through one point of the disc leave their base point with one velocity. -/
theorem velocity_base (D : CylinderDatum (smoothAtlas 3) univ ∅) (k k' : Fin D.l) :
    deriv (fun t => D.q k t 0) 0 = deriv (fun t => D.q k' t 0) 0 := by
  obtain ⟨η, hη, h⟩ := base_near D k k'
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hη) hη] with t ht
  exact h t 0 (abs_le.2 ht) (by simp)

open GaugeAnalysis.CylinderExamples in
/-- Agreement on the base disc alone is too little.  Two solid tori, smooth, closed and immersed,
agree on that disc and leave it in different directions, and the mean over the disc of the trace of
the product of the two holonomies has no gradient at some smooth connection. -/
theorem agreement_on_disc_too_little :
    ∃ (q : Bool → ℝ → Disc → Coord 3) (f : FrameOneForm (smoothAtlas 3) → ℝ)
      (B : FrameOneForm (smoothAtlas 3)),
      (∀ k, ContDiff ℝ ∞ (fun p : ℝ × Disc => q k p.1 p.2) ∧
        (∀ y, Function.Periodic (fun t => q k t y) (2 * Real.pi)) ∧
        ∀ t y, ‖y‖ ≤ 1 → Function.Injective
          (fderiv ℝ (fun p : ℝ × Disc => q k p.1 p.2) (t, y))) ∧
      (∀ y, q true 0 y = q false 0 y) ∧
      (∀ (B' : FrameOneForm (smoothAtlas 3)) (R : Bool → Disc → End3),
        trivialBundle.IsConnection B' →
        (∀ k y, ‖y‖ ≤ 1 → IsHolonomy trivialBundle B' (fun t => q k t y) () (q k 0 y) (R k y)) →
        f B' = ∫ y, traceFun (R true y * R false y) * densityBump.normed volume y) ∧
      trivialBundle.IsConnection B ∧ ¬ ∃ ν, IsGradientOf f B ν :=
  exists_tori_without_gradient

/-- The loops of a cylinder function are immersed: none is constant. -/
theorem not_constant (D : CylinderDatum (smoothAtlas 3) univ ∅) (k : Fin D.l) (p : Coord 3) :
    ¬ ∀ t y, D.q k t y = p := fun h => by
  have hi := D.immersion_q k 0 0 (by simp)
  have e : (fun z : ℝ × Disc => D.q k z.1 z.2) = fun _ => p := funext fun z => h z.1 z.2
  rw [e, mfderiv_const] at hi
  have := hi (a₁ := ((1 : ℝ), (0 : Disc))) (a₂ := (0, 0)) rfl
  exact one_ne_zero (congrArg Prod.fst this)

open GaugeAnalysis.CylinderExamples in
/-- A torus that is immersed off its core and pinched along it is the torus of no datum. -/
theorem ne_coreTorus (D : CylinderDatum (smoothAtlas 3) univ ∅) (k : Fin D.l) :
    D.q k ≠ coreTorus :=
  q_ne_coreTorus D k

open GaugeAnalysis.CylinderExamples in
/-- In four-space with a singular plane, the torus whose core is a circle in that plane is the
torus of no datum, though it is immersed and its other loops avoid the plane. -/
theorem ne_planeTorus (A : BifoldAtlas 4 𝓘(ℝ, Coord 4) (Coord 4) {p | p 2 = 0 ∧ p 3 = 0})
    (D : CylinderDatum A univ ∅) (k : Fin D.l) : D.q k ≠ planeTorus :=
  q_ne_planeTorus A D k

/-- A circle about the axis. -/
def circle (t : ℝ) : Coord 3 := pt 0 (Real.cos t) (Real.sin t)

/-- Around the axis the twisted lift has monodromy `-1`: the lifted holonomy of the product
connection is not `1`. -/
theorem not_isSpinHolonomy_twistedLift :
    ¬ IsSpinHolonomy twistedLift productForm circle (piece 1) (circle 0) 1 := by
  rintro ⟨u, h0, h1, hc, h3⟩
  have hper : circle (2 * Real.pi) = circle 0 := by simp [circle]
  have hγ : ContDiff ℝ 1 circle := by
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k
    · exact contDiff_const
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
  have hpi := Real.pi_pos
  have seg : ∀ (σ : ℝ), piece σ ∈ twistedLift.pieces → ∀ a b, 0 ≤ a → a < b → b ≤ 2 * Real.pi →
      (∀ t ∈ Icc a b, circle t ∈ slit σ) →
      u b (piece σ) (circle b) = u a (piece σ) (circle a) := fun σ hσ a b ha hab hb hin => by
    obtain ⟨hcont, hd⟩ := h3 a b (piece σ) circle hσ ha hb hγ.contDiffOn
      fun t ht => ⟨hin t ht, rfl⟩
    exact constant_between hab hcont fun t ht => by
      simpa [productForm, spinValue_zero] using hd t ht
  have sl : ∀ σ t, Real.sin t ≠ 0 ∨ 0 < σ * Real.cos t → circle t ∈ slit σ := fun σ t h => by
    simpa [slit, circle] using h
  have p1 : piece 1 ∈ twistedLift.pieces := Or.inl rfl
  have p2 : piece (-1) ∈ twistedLift.pieces := Or.inr rfl
  have s1 := seg 1 p1 0 (Real.pi / 2) le_rfl (by linarith) (by linarith) fun t ht => sl 1 t <| by
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · exact Or.inr (by simp)
    · exact Or.inl (Real.sin_pos_of_pos_of_lt_pi h (by linarith [ht.2])).ne'
  have s2 := seg (-1) p2 (Real.pi / 2) (3 * Real.pi / 2) (by linarith) (by linarith) (by linarith)
    fun t ht => sl (-1) t <| by
      by_cases h : Real.sin t = 0
      · refine Or.inr ?_
        have : Real.cos t ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
        have h2 := Real.sin_sq_add_cos_sq t
        rw [h] at h2
        have : Real.cos t = -1 := by nlinarith
        linarith
      · exact Or.inl h
  have s3 := seg 1 p1 (3 * Real.pi / 2) (2 * Real.pi) (by linarith) (by linarith) le_rfl
    fun t ht => sl 1 t <| by
      rcases eq_or_lt_of_le ht.2 with rfl | h
      · exact Or.inr (by simp)
      · refine Or.inl ?_
        rw [show t = t - 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi]
        exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [ht.1])).ne
  have top : circle (Real.pi / 2) = pt 0 0 1 := by simp [circle]
  have bot : circle (3 * Real.pi / 2) = pt 0 0 (-1) := by
    have : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
    simp [circle, this, Real.sin_add, Real.cos_add]
  have g1 := hc (Real.pi / 2) ⟨by linarith, by linarith⟩ (piece 1) p1 (piece (-1)) p2
    (circle (Real.pi / 2)) (sl 1 _ (Or.inl (by simp)))
    (circle (Real.pi / 2)) (sl _ _ (Or.inl (by simp))) rfl rfl
  have g2 := hc (3 * Real.pi / 2) ⟨by linarith, by linarith⟩ (piece (-1)) p2 (piece 1) p1
    (circle (3 * Real.pi / 2)) (Or.inl (by simp [bot]))
    (circle (3 * Real.pi / 2)) (Or.inl (by simp [bot])) rfl rfl
  have e1 : twistedLift.lift (piece 1) (piece (-1)) (circle (Real.pi / 2))
      (circle (Real.pi / 2)) = 1 := by
    simp [twistedLift, slit_ne, heightSign, top]
  have e2 : twistedLift.lift (piece (-1)) (piece 1) (circle (3 * Real.pi / 2))
      (circle (3 * Real.pi / 2)) = -1 := by
    simp [twistedLift, Ne.symm slit_ne, heightSign, bot]
  rw [hper, h1] at s3
  rw [g2, s2, g1, s1, h0, e1, e2] at s3
  have := congrArg (fun q : ℍ[ℝ] => q.re) s3
  simp at this
  linarith

/-- The second imaginary unit. -/
def unitJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

theorem unitJ_coords : unitJ.re = 0 ∧ unitJ.imI = 0 ∧ unitJ.imJ = 1 ∧ unitJ.imK = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The quaternion `g` turns by a half turn about the axis `0`, which reverses a lifted component
across that axis: no such component is the function of a cylinder datum. -/
theorem not_component_datum :
    ¬ ∃ (D : CylinderDatum (smoothAtlas 3) univ ∅) (k : Fin D.l),
      D.h = fun p => (p.1 k).imJ := by
  rintro ⟨D, k, e⟩
  have := D.invariant_h unitI halfTurn liftsRotation_halfTurn.1
    (fun _ => unitJ) (fun _ => 1)
  obtain ⟨h0, h1, h2, h3⟩ := unitJ_coords
  simp [e, h0, h1, h2, h3, unitI_re, unitI_imI, unitI_imJ, unitI_imK, Quaternion.re_mul,
    Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] at this
  norm_num at this

/-- A cylinder function, marked loops and all, takes one value on isomorphic marked connections. -/
theorem eval_isomorphic {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas n I M S}
    (D : CylinderDatum A U w) {c c' : MarkedConnection A U w} {τ : FrameZeroForm A}
    (h : c.IsIso c' τ) :
    D.eval c.spin c.form = D.eval c'.spin c'.form :=
  GaugeAnalysis.eval_eq_of_isBundleIso h.1 h.2.1 c.isConnection c'.isConnection
    (GaugeAnalysis.MarkedExamples.isOpen_range c.spin) h.2.2 fun k hk t y hy =>
      ⟨(D.marked_q k t y hk hy).1, fun hm => hm.elim (D.regular_q k t y hy)
        (D.marked_q k t y hk hy).2⟩

/-- So does a finite sum of cylinder functions. -/
theorem eval_isomorphic_sum {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas n I M S}
    (π : Perturbation A U w) {c c' : MarkedConnection A U w} {τ : FrameZeroForm A}
    (h : c.IsIso c' τ) :
    π.eval c.spin c.form = π.eval c'.spin c'.form := by
  simp [Perturbation.eval, eval_isomorphic _ h]

/-- The tori of a finite sum of cylinder functions fill a compact set of regular points. -/
theorem isCompact_support {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}
    (π : List (ℝ × CylinderDatum A U w)) :
    ∃ C, IsCompact C ∧ Disjoint C S ∧ ∀ e ∈ π,
      ∀ k t y, t ∈ Icc 0 (2 * Real.pi) → ‖y‖ ≤ 1 → e.2.q k t y ∈ C := by
  induction π with
  | nil => exact ⟨∅, isCompact_empty, disjoint_bot_left, fun e he => absurd he List.not_mem_nil⟩
  | cons e π ih =>
    obtain ⟨C, hC, hS, hmem⟩ := ih
    refine ⟨(⋃ k, (fun p : ℝ × Disc => e.2.q k p.1 p.2) ''
      (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 1)) ∪ C,
      (isCompact_iUnion fun k => (isCompact_Icc.prod (isCompact_closedBall _ _)).image
        (e.2.contMDiff_q k).continuous).union hC, disjoint_union_left.2 ⟨?_, hS⟩, ?_⟩
    · simp only [disjoint_iUnion_left]
      refine fun k => disjoint_left.2 ?_
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      exact e.2.regular_q k p.1 p.2 (by simpa using hp)
    · intro e' he' k t y ht hy
      rcases List.mem_cons.1 he' with rfl | he'
      · exact Or.inl (mem_iUnion.2 ⟨k, (t, y), ⟨ht, by simpa using hy⟩, rfl⟩)
      · exact Or.inr (hmem e' he' k t y ht hy)

/-- The value of a joined list is the sum of the values, so the order of the terms is immaterial. -/
theorem eval_append {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}
    (π π' : List (ℝ × CylinderDatum A U w))
    {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A) :
    Perturbation.eval (π ++ π') L B =
      Perturbation.eval π L B + Perturbation.eval π' L B := by
  simp [Perturbation.eval, List.map_append, List.sum_append]

/-- The real multiples of a sum of cylinder functions are such sums. -/
theorem eval_map_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}
    (c : ℝ) (π : Perturbation A U w)
    {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A) :
    Perturbation.eval (List.map (fun e => (c * e.1, e.2)) π) L B =
      c * Perturbation.eval π L B := by
  induction π with
  | nil => simp [Perturbation.eval]
  | cons e π ih => simp_all [Perturbation.eval, mul_add, mul_assoc]

/-- Without loops and with the function one a cylinder function is one, and with the coefficient
`-1` it is the perturbation `-1`: coefficients keep their signs. -/
theorem eval_without_loops (D : CylinderDatum (smoothAtlas 3) univ ∅) (hl : D.l = 0)
    (hh : ∀ v, D.h v = 1) (L : SpinLift trivialBundle (univ \ ((∅ : Set (Coord 3)) ∪ ∅)))
    (B : FrameOneForm (smoothAtlas 3)) : Perturbation.eval [(-1, D)] L B = -1 := by
  have hv : ∀ y, D.value L B y = 1 := fun y => by
    have : IsEmpty (Fin D.l) := hl ▸ Fin.isEmpty'
    have h : D.IsValue L B y 1 :=
      ⟨((), univ), 0, isEmptyElim, isEmptyElim, ⟨mem_univ _, isFree_empty 0⟩,
        fun ⟨k, _⟩ => isEmptyElim k, fun k => isEmptyElim k, (hh _).symm⟩
    have hu : ∃! v, D.IsValue L B y v :=
      ⟨1, h, fun v ⟨_, _, _, _, _, _, _, hw⟩ => hw.trans (hh _)⟩
    rw [CylinderDatum.value, dif_pos hu]
    exact hu.unique hu.choose_spec.1 h
  simp [Perturbation.eval, CylinderDatum.eval, hv, D.integral_μ]

/-- Cylinder functions are smooth: along the connections `B + ∑ zⱼ bⱼ` such a function depends
smoothly on the coefficients. -/
theorem eval_smooth {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas n I M S}
    (D : CylinderDatum A U w) {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
    {B : FrameOneForm A} (hB : P.IsConnection B) {N : ℕ} {b : Fin N → FrameOneForm A}
    (hb : ∀ j, P.IsOneForm (b j)) :
    ContDiff ℝ ∞ fun z : Fin N → ℝ => D.eval L (B + ∑ j, z j • b j) :=
  GaugeAnalysis.contDiff_eval D L
    (fun _ => GaugeAnalysis.isConnection_add hB
      (GaugeAnalysis.isOneForm_sum _ fun j _ => GaugeAnalysis.isOneForm_smul _ (hb j)))
    (GaugeAnalysis.isSmoothFormFamily_affine hB hb)

/-- Finite sums of cylinder functions are the partial sums of the series `∑ πᵢ fᵢ` over a Banach
space of sequences: for cylinder functions `fᵢ` there are weights `Cᵢ` such that the series
converges, uniformly on all connections, for every sequence `π` with `∑ Cᵢ |πᵢ|` finite. -/
theorem partial_sums {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas n I M S}
    (D : ℕ → CylinderDatum A U w) :
    ∃ C : ℕ → ℝ, (∀ i, 0 < C i) ∧ ∀ π : ℕ → ℝ, (Summable fun i => C i * |π i|) →
      ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ (P : BifoldBundle A) (L : SpinLift P (U \ (S ∪ w)))
        (B : FrameOneForm A), P.IsConnection B → (Summable fun i => π i * (D i).eval L B) ∧
          |(∑' i, π i * (D i).eval L B) -
            Perturbation.eval ((List.range k).map fun i => (π i, D i)) L B| < ε := by
  choose C hC using fun i => GaugeAnalysis.exists_abs_eval_le (D i)
  refine ⟨fun i => |C i| + 1, fun i => by positivity, fun π hπ ε hε => ?_⟩
  have hle : ∀ i (x : {x : Σ P : BifoldBundle A, SpinLift P (U \ (S ∪ w)) × FrameOneForm A //
      x.1.IsConnection x.2.2}),
      ‖π i * (D i).eval x.1.2.1 x.1.2.2‖ ≤ (|C i| + 1) * |π i| := fun i x => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (((hC i _ x.1.2.1 _ x.2).trans (le_abs_self _)).trans
      (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformly_iff.1 (tendstoUniformly_tsum_nat hπ hle) ε hε)
  refine ⟨N, fun k hk P L B hB => ⟨.of_norm_bounded hπ fun i => hle i ⟨⟨P, L, B⟩, hB⟩, ?_⟩⟩
  have h := hN k hk ⟨⟨P, L, B⟩, hB⟩
  rw [Real.dist_eq] at h
  convert h using 3
  simp [Perturbation.eval, Function.comp_def, Finset.sum, Multiset.range]

/-- A gradient of each of two sums gives one of their sum. -/
theorem isGradient_append {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}
    {π π' : List (ℝ × CylinderDatum A U w)} {g : BifoldMetric A} {P : BifoldBundle A}
    {L : SpinLift P (U \ (S ∪ w))} {B ν ν' : FrameOneForm A}
    (h : Perturbation.IsGradient π g L B ν) (h' : Perturbation.IsGradient π' g L B ν') :
    Perturbation.IsGradient (π ++ π') g L B (ν + ν') := by
  refine ⟨GaugeAnalysis.isOneForm_add h.1 h'.1, fun i K hK hreg hinj b hb hb0 => ?_⟩
  have hi := fun {a : FrameOneForm A} (ha : P.IsOneForm a) =>
    GaugeAnalysis.integrableOn_innerDensity g ha hb hK fun x hx => (hreg x hx).1
  simp only [GaugeAnalysis.innerDensity_add_left, eval_append]
  rw [integral_add (hi h.1) (hi h'.1)]
  exact (h.2 i K hK hreg hinj b hb hb0).add (h'.2 i K hK hreg hinj b hb hb0)

/-- A gradient of a sum gives one of each of its real multiples. -/
theorem isGradient_map_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}
    {π : Perturbation A U w} {g : BifoldMetric A} {P : BifoldBundle A}
    {L : SpinLift P (U \ (S ∪ w))} {B ν : FrameOneForm A}
    (h : π.IsGradient g L B ν) (c : ℝ) :
    Perturbation.IsGradient (List.map (fun e => (c * e.1, e.2)) π) g L B (c • ν) := by
  refine ⟨GaugeAnalysis.isOneForm_smul _ h.1, fun i K hK hreg hinj b hb hb0 => ?_⟩
  simp only [GaugeAnalysis.innerDensity_smul_left, eval_map_smul, integral_const_mul]
  exact (h.2 i K hK hreg hinj b hb hb0).const_mul c

/-- The gradient is linear where it exists. -/
theorem gradient_linear {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}
    [IsManifold I ∞ M] [T2Space M]
    {π π' : List (ℝ × CylinderDatum A U w)} {g : BifoldMetric A} {P : BifoldBundle A}
    {L : SpinLift P (U \ (S ∪ w))} {B ν ν' : FrameOneForm A}
    (h : Perturbation.IsGradient π g L B ν) (h' : Perturbation.IsGradient π' g L B ν') (c : ℝ) :
    Perturbation.gradient (List.map (fun e => (c * e.1, e.2)) π ++ π') g L B =
      c • Perturbation.gradient π g L B + Perturbation.gradient π' g L B := by
  rw [GaugeAnalysis.gradient_eq_of_isGradient h, GaugeAnalysis.gradient_eq_of_isGradient h',
    GaugeAnalysis.gradient_eq_of_isGradient (isGradient_append (isGradient_map_smul h c) h')]

/-- Space with the first axis stretched to twice its length. -/
def stretchedMetric : BifoldMetric (smoothAtlas 3) where
  gram _ _ := Matrix.diagonal ![4, 1, 1]
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.posDef_diagonal_iff.2 fun k => by fin_cases k <;> simp
  gram_lift i j V ψ hl r hr := by
    have e : ψ =ᶠ[𝓝 r] id := by
      filter_upwards [hl.1.mem_nhds hr] with q hq
      exact hl.2.2.2.2 q hq
    have : jacobian ψ r = 1 := by
      rw [← jacobian_id r]; ext a b; simp [jacobian, e.fderiv_eq]
    simp [this]

/-- The generator in the direction of one coordinate. -/
def directedForm (k : Fin 3) : FrameOneForm (smoothAtlas 3) :=
  fun _ _ μ => if μ = k then generator else 0

/-- The density of the inner product of forms is the root of the determinant times the inverse
metric: when the first axis is stretched by two, `dx₀` has density `1/2` and `dx₁` density `2`. -/
theorem innerDensity_stretched (x : Coord 3) :
    Perturbation.innerDensity stretchedMetric () (directedForm 0) (directedForm 0) x = 1 / 2 ∧
      Perturbation.innerDensity stretchedMetric () (directedForm 1) (directedForm 1) x = 2 := by
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hi : (Matrix.diagonal ![(4 : ℝ), 1, 1])⁻¹ = Matrix.diagonal ![4⁻¹, 1, 1] :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext k; fin_cases k <;> simp)
  have hl : ∀ a : End3, innerEnd a 0 = 0 := fun a => by simp [innerEnd]
  have hr : ∀ a : End3, innerEnd 0 a = 0 := fun a => by simp [innerEnd]
  constructor <;>
    simp [Perturbation.innerDensity, stretchedMetric, directedForm, hi, hs, hl, hr,
      Fin.sum_univ_three, Matrix.det_diagonal, Fin.prod_univ_three, innerEnd_generator.1]
  norm_num

/-- Space with a constant metric in which the first two axes meet at an angle of `45°`: their inner
product is `1`, and the second has length `√2`. -/
def shearedMetric : BifoldMetric (smoothAtlas 3) where
  gram _ _ := !![1, 1, 0; 1, 2, 0; 0, 0, 1]
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := by
    have h := Matrix.PosDef.conjTranspose_mul_self (!![1, 1, 0; 0, 1, 0; 0, 0, 1] : Matrix _ _ ℝ)
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2
        (by simp [Matrix.det_fin_three])))
    convert h using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  gram_lift i j V ψ hl r hr := by
    have e : ψ =ᶠ[𝓝 r] id := by
      filter_upwards [hl.1.mem_nhds hr] with q hq
      exact hl.2.2.2.2 q hq
    have : jacobian ψ r = 1 := by
      rw [← jacobian_id r]; ext a b; simp [jacobian, e.fderiv_eq]
    simp [this]

/-- Forms in different directions have an inner product where the axes are not orthogonal. -/
theorem innerDensity_sheared (x : Coord 3) :
    Perturbation.innerDensity shearedMetric () (directedForm 0) (directedForm 1) x = -1 := by
  have hi : (!![1, 1, 0; 1, 2, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ =
      !![2, -1, 0; -1, 1, 0; 0, 0, 1] :=
    Matrix.inv_eq_right_inv (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
  have hl : ∀ a : End3, innerEnd a 0 = 0 := fun a => by simp [innerEnd]
  have hr : ∀ a : End3, innerEnd 0 a = 0 := fun a => by simp [innerEnd]
  have hd : (!![1, 1, 0; 1, 2, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
    simp [Matrix.det_fin_three]
    norm_num
  simp [Perturbation.innerDensity, shearedMetric, directedForm, hi, hd, hl, hr,
      Fin.sum_univ_three, innerEnd_generator.1]

open GaugeAnalysis.CylinderExamples in
/-- A marked loop that links `w`: its cylinder function is `-1` at the product connection, the
monodromy of the marking, and `-cos (πc)` at winding `c`; with the unmarked loop added the values
differ. -/
theorem eval_linking :
    linkingDatum.eval twistedLift (fun _ _ _ => 0) = -1 ∧
      (∀ c, linkingDatum.eval twistedLift (windingConnection c) = -Real.cos (Real.pi * c)) ∧
      pairDatum.eval twistedLift (windingConnection 1) = 4 :=
  ⟨eval_linkingDatum_product, eval_linkingDatum, eval_whole_turn.2.1⟩

/-- A marked loop does not meet `w`. -/
theorem crossing_unmarked (D : CylinderDatum (smoothAtlas 3) univ FlatModel.axis) (k : Fin D.l)
    (h : D.q k = GaugeAnalysis.CylinderExamples.crossingTorus) : D.marked k = false :=
  GaugeAnalysis.CylinderExamples.eq_false_of_crossing D k h

open GaugeAnalysis.CylinderExamples in
/-- What is no datum: a torus that folds up inside the disc though its core is immersed, a helix,
which does not close up, and a density that reaches the boundary of the disc. -/
theorem not_datum {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w) (k : Fin D.l) :
    D.q k ≠ pinchedTorus ∧ D.q k ≠ helix ∧ D.μ ≠ wideBump.normed volume :=
  ⟨q_ne_pinchedTorus D k, q_ne_helix D k, μ_ne_wideDensity D⟩

open GaugeAnalysis.CylinderExamples in
/-- The function of the holonomies is smooth: `r ^ m * |r|` at the real part `r` of one of them,
which is differentiable finitely often, is the function of no datum. -/
theorem not_finite_function {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w)
    (k : Fin D.l) (m : ℕ) : D.h ≠ fun p => (p.1 k).re ^ m * |(p.1 k).re| :=
  h_ne_pow_mul_abs D k m

open GaugeAnalysis.CylinderExamples in
/-- The density is smooth: one that is bent along a diameter, and differentiable finitely often,
is the density of no datum. -/
theorem not_bent_density {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w) (m : ℕ)
    {c : ℝ} (hc : c ≠ 0) : D.μ ≠ bentDensity m c :=
  μ_ne_bentDensity D m hc

open GaugeAnalysis.CylinderExamples in
/-- The tori are smooth: one that is bent along a diameter of the disc, and differentiable finitely
often, belongs to no datum. -/
theorem not_bent_torus {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w) (k : Fin D.l)
    (m : ℕ) : D.q k ≠ bentTorus m :=
  q_ne_bentTorus D k m

/-- On a three-dimensional bifold a finite sum of cylinder functions has exactly one gradient at
every connection. -/
theorem existsUnique_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {S U w : Set M} {A : BifoldAtlas 3 I M S}
    (π : Perturbation A U w) (g : BifoldMetric A) {P : BifoldBundle A}
    (L : SpinLift P (U \ (S ∪ w))) {B : FrameOneForm A} (hB : P.IsConnection B) :
    ∃! ν, π.IsGradient g L B ν :=
  GaugeAnalysis.existsUnique_isGradient π g L hB

/-- The gradient is a smooth vector field: along the connections `B + ∑ zⱼ bⱼ` it depends smoothly
on the coefficients and on the point together. -/
theorem gradient_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {S U w : Set M} {A : BifoldAtlas 3 I M S}
    (π : Perturbation A U w) (g : BifoldMetric A) {P : BifoldBundle A}
    (L : SpinLift P (U \ (S ∪ w))) {B : FrameOneForm A} (hB : P.IsConnection B) {N : ℕ}
    {b : Fin N → FrameOneForm A} (hb : ∀ j, P.IsOneForm (b j)) (i : A.Index) (μ : Fin 3) :
    ContDiffOn ℝ ∞ (fun r : (Fin N → ℝ) × Coord 3 =>
      π.gradient g L (B + ∑ j, r.1 j • b j) i r.2 μ) (univ ×ˢ A.domain i) :=
  GaugeAnalysis.contDiffOn_gradient
    (fun _ => GaugeAnalysis.isConnection_add hB
      (GaugeAnalysis.isOneForm_sum _ fun j _ => GaugeAnalysis.isOneForm_smul _ (hb j)))
    (GaugeAnalysis.isSmoothFormFamily_affine hB hb) π g L i μ

/-- The gradient is forced: a 1-form with the property of the gradient is the gradient. -/
theorem gradient_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {S U w : Set M} {A : BifoldAtlas n I M S}
    {π : Perturbation A U w} {g : BifoldMetric A} {P : BifoldBundle A}
    {L : SpinLift P (U \ (S ∪ w))} {B ν : FrameOneForm A} (h : π.IsGradient g L B ν) :
    π.gradient g L B = ν :=
  GaugeAnalysis.gradient_eq_of_isGradient h

open GaugeAnalysis.CylinderExamples in
/-- At winding one half the gradient of the linking cylinder function in the metric `a² δ` is, on
the core, a positive multiple of `a⁻¹` along the circle: the function `-cos (π c)` grows with
`c`. -/
theorem gradient_linking {a : ℝ} (ha : 0 < a) (g : BifoldMetric (smoothAtlas 3))
    (hg : ∀ i x, g.gram i x = a ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    ∃ r > 0, Perturbation.gradient [(1, linkingDatum)] g twistedLift (windingConnection (1 / 2))
      () (pt 0 2 0) 2 = (a⁻¹ * r) • generator :=
  GaugeAnalysis.GradientExamples.gradient_linkingDatum_core ha g hg

open GaugeAnalysis.CylinderExamples in
/-- That gradient is not zero. -/
theorem gradient_linking_ne_zero {a : ℝ} (ha : 0 < a) :
    Perturbation.gradient [(1, linkingDatum)] (GaugeAnalysis.GradientExamples.scaledMetric a ha.ne')
      twistedLift (windingConnection (1 / 2)) () (pt 0 2 0) 2 ≠ 0 :=
  GaugeAnalysis.GradientExamples.gradient_scaledMetric_ne_zero ha

/-- The perturbation with no terms has gradient zero. -/
theorem gradient_nil (B : FrameOneForm (smoothAtlas 3)) :
    Perturbation.gradient ([] : Perturbation (smoothAtlas 3) univ ∅) flatMetric spaceLift B = 0 :=
  gradient_nil_eq flatMetric spaceLift B

open GaugeAnalysis.WebsExamples in
/-- Parallel transport composes with the changes of frames as the covariant derivative `d + B`
asks: two connections that are pure frame changes have trivial holonomy around every closed loop,
read in the first chart, in `SO(3)` and in the lift. -/
theorem holonomy_frame_changes {c : ℝ → Coord 3} (hc : c (2 * Real.pi) = c 0) :
    (IsHolonomy changeBundle changeForm c false (c 0) 1 ∧
        IsHolonomy flippedBundle turnedForm c false (c 0) 1) ∧
      IsSpinHolonomy changeLift changeForm c (false, univ) (c 0) 1 ∧
        IsSpinHolonomy turnedLift turnedForm c (false, univ) (c 0) 1 :=
  ⟨⟨isHolonomy_changeForm hc, isHolonomy_turnedForm hc⟩,
    isSpinHolonomy_changeForm hc, isSpinHolonomy_turnedForm hc⟩

open GaugeAnalysis.CylinderExamples in
/-- Each point of the disc has a value of its own, and the cylinder function integrates them: a
winding that varies over the disc gives another number than the value at the centre. -/
theorem value_varies_over_disc :
    (∀ y, ‖y‖ ≤ 1 →
        linkingDatum.value twistedLift tiltedConnection y = -Real.cos (Real.pi * y 1)) ∧
      linkingDatum.eval twistedLift tiltedConnection ≠
        linkingDatum.value twistedLift tiltedConnection 0 :=
  ⟨fun _ hy => value_tiltedConnection hy, value_core_lt_eval.ne'⟩

open GaugeAnalysis.CylinderExamples in
/-- A cylinder function is bounded by the values that it averages. -/
theorem abs_eval_le_of_values {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w)
    {P : BifoldBundle (smoothAtlas 3)} (L : SpinLift P (U \ (∅ ∪ w)))
    (B : FrameOneForm (smoothAtlas 3)) (C : ℝ) (h : ∀ y, ‖y‖ ≤ 1 → |D.value L B y| ≤ C) :
    |D.eval L B| ≤ C :=
  abs_eval_le D L B C h

open GaugeAnalysis.CylinderExamples in
/-- The density is a bump of the open disc of total mass one: its closed support is compact and
inside the disc, no set has mass outside `[0, 1]`, and it has no step. -/
theorem density_bump {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w) :
    (HasCompactSupport D.μ ∧ tsupport D.μ ⊆ Metric.ball 0 1) ∧
      (∀ s, ∫ y in s, D.μ y ∈ Icc 0 1) ∧
        ∀ c : ℝ, c ≠ 0 →
          D.μ ≠ (Metric.ball (0 : Disc) (1 / 2)).indicator fun _ => c := by
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  have hs : tsupport D.μ ⊆ Metric.closedBall 0 r := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    exact le_of_not_ge fun h => hy (hμ y h)
  exact ⟨⟨(isCompact_closedBall 0 r).of_isClosed_subset (isClosed_tsupport _) hs,
      hs.trans (Metric.closedBall_subset_ball hr)⟩,
    setIntegral_density_mem_Icc D, fun _ hc => μ_ne_step D hc⟩

open GaugeAnalysis.CylinderExamples in
/-- The circle is traversed once: the linking torus at half speed is no torus of a datum. -/
theorem not_half_turn {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w)
    (k : Fin D.l) : D.q k ≠ halfSpeedTorus :=
  q_ne_halfSpeed D k

open GaugeAnalysis.CylinderExamples in
/-- Only loops inside the marked region take holonomy in the lift. -/
theorem not_marked_outside (D : CylinderDatum (smoothAtlas 3) {p | 0 < p 1} FlatModel.axis)
    (k : Fin D.l) : ¬ (D.q k = linkingTorus ∧ D.marked k = true) := fun h => by
  simp [eq_false_of_leaving D k h.1] at h

open Classical GaugeAnalysis.CylinderExamples in
/-- Neither a function that depends on the frame nor one that jumps is the function of a datum. -/
theorem not_class_function {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w)
    (k : Fin D.l) :
    D.h ≠ (fun p => p.2 k (EuclideanSpace.single 1 1) 0) ∧
      D.h ≠ fun p => if (p.1 k).re = 1 then 1 else 0 :=
  ⟨h_ne_entry D k, h_ne_jump D k⟩

open GaugeAnalysis.CylinderExamples in
/-- The holonomies share one frame at the base disc, so only a simultaneous conjugation is asked to
fix the function: that of the product of two holonomies changes when they are turned apart. -/
theorem invariant_simultaneous :
    (∀ g R, LiftsRotation g R → ∀ u v,
        productDatum.h (fun k => g * u k * star g, fun k => R * v k * star R) =
          productDatum.h (u, v)) ∧
      ∃ (g : Fin 2 → ℍ[ℝ]) (R : Fin 2 → End3) (u : Fin 2 → ℍ[ℝ]) (v : Fin 2 → End3),
        (∀ k, LiftsRotation (g k) (R k)) ∧
          productDatum.h (fun k => g k * u k * star (g k), fun k => R k * v k * star (R k)) ≠
            productDatum.h (u, v) :=
  ⟨productDatum.invariant_h, productDatum_not_separate⟩

open GaugeAnalysis.CylinderExamples in
/-- So the real part of the product of two lifted holonomies is the function of a datum. -/
theorem exists_product_datum :
    ∃ (D : CylinderDatum (smoothAtlas 3) univ FlatModel.axis) (k k' : Fin D.l), k ≠ k' ∧
      D.h = fun p => (p.1 k * p.1 k').re :=
  ⟨productDatum, (0 : Fin 2), (1 : Fin 2), zero_ne_one (α := Fin 2), rfl⟩

open GaugeAnalysis.CylinderExamples FarTopology.Excision.CircleModel in
/-- A cylinder datum may have different tori, as long as they agree near the base disc, and its
function may join the holonomy in the lift of one with the rotation of another: here the rotation
of the second moves the axis of the first. -/
theorem exists_two_tori :
    ∃ (D : CylinderDatum (smoothAtlas 3) univ FlatModel.axis) (k k' : Fin D.l) (t : ℝ),
      D.q k t 0 ≠ D.q k' t 0 ∧
        ∀ u v x, imQuaternion x = (u k).im → D.h (u, v) = ⟪x, v k' x⟫ := by
  -- the linking torus slid along the axis on its far side
  let φ : ℝ → ℝ := fun t => Real.smoothTransition (-Real.cos t)
  let slid : ℝ → Disc → Coord 3 := fun t y => linkingTorus t y + φ t • pt 1 0 0
  let vec : ℍ[ℝ] → EuclideanSpace ℝ (Fin 3) := fun u => pt u.imI u.imJ u.imK
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp Real.contDiff_cos.neg
  have hslid : ContDiff ℝ ∞ fun p : ℝ × Disc => slid p.1 p.2 :=
    contDiff_linkingTorus.add ((hφ.comp contDiff_fst).smul contDiff_const)
  have hderiv (t : ℝ) (y : Disc) (v : ℝ × Disc) :
      fderiv ℝ (fun p : ℝ × Disc => slid p.1 p.2) (t, y) v =
        fderiv ℝ (fun p : ℝ × Disc => linkingTorus p.1 p.2) (t, y)
          (v.1, v.2 + EuclideanSpace.single 1 (deriv φ t * v.1)) := by
    have h1 := (contDiff_linkingTorus.differentiable (by simp) (t, y)).hasFDerivAt
    have h0 : HasFDerivAt (fun p : ℝ × Disc => p.1) (ContinuousLinearMap.fst ℝ ℝ Disc) (t, y) :=
      (ContinuousLinearMap.fst ℝ ℝ Disc).hasFDerivAt
    have h2 : HasFDerivAt (fun p : ℝ × Disc => φ p.1)
        (deriv φ t • ContinuousLinearMap.fst ℝ ℝ Disc) (t, y) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := φ) (t, y)
        (hφ.differentiable (by simp) t).hasDerivAt h0
    have h3 : HasFDerivAt (fun p : ℝ × Disc => slid p.1 p.2) _ (t, y) :=
      h1.add (h2.smul_const (pt 1 0 0))
    rw [h3.fderiv, fderiv_linkingTorus]
    simp only [add_apply, fderiv_linkingTorus]
    refine coord_ext fun k => ?_
    fin_cases k <;> simp
  have hinj (t : ℝ) (y : Disc) (hy : ‖y‖ ≤ 1) : Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × Disc) 𝓘(ℝ, Coord 3) (fun p : ℝ × Disc => slid p.1 p.2) (t, y)) := by
    have h := injective_mfderiv_linkingTorus t (neg_one_le hy)
    rw [mfderiv_eq_fderiv] at h ⊢
    refine fun v w hvw => ?_
    have e := h ((hderiv t y v).symm.trans (hvw.trans (hderiv t y w)))
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [show v.1 = w.1 from e1, add_left_inj] at e2
    exact Prod.ext e1 e2
  have hbase (y : Disc) : (fun p : ℝ × Disc => slid p.1 p.2)
      =ᶠ[𝓝[{p : ℝ × Disc | ‖p.2‖ ≤ 1}] ((0 : ℝ), y)] fun p => linkingTorus p.1 p.2 := by
    have hc : ∀ᶠ p : ℝ × Disc in 𝓝 ((0 : ℝ), y), 0 < Real.cos p.1 :=
      (Real.continuous_cos.comp continuous_fst).continuousAt.eventually_const_lt (by simp)
    filter_upwards [nhdsWithin_le_nhds hc] with p hp
    simp [slid, φ, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hp.le)]
  have hvec {g : ℍ[ℝ]} {R : End3} (hR : LiftsRotation g R) (u : ℍ[ℝ]) :
      vec (g * u * star g) = R (vec u) := by
    have h1 : u = (u.re : ℍ[ℝ]) + imQuaternion (vec u) := by
      ext <;> simp [vec, im_re, im_imI, im_imJ, im_imK]
    have h2 : g * star g = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hR.1]
      simp
    have h3 : g * u * star g = (u.re : ℍ[ℝ]) + imQuaternion (R (vec u)) := by
      rw [hR.2]
      conv_lhs => rw [h1]
      rw [mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc, h2, mul_one]
    rw [h3]
    refine coord_ext fun k => ?_
    fin_cases k <;> simp [vec, im_imI, im_imJ, im_imK]
  have hsmooth : ContDiff ℝ ∞ vec := by
    have h (k : Fin 3) : (fun u => vec u k) =
        fun u => ⟪u, imQuaternion (EuclideanSpace.single k 1)⟫ := by
      funext u
      fin_cases k <;> simp [vec, Quaternion.inner_def, im_re, im_imI, im_imJ, im_imK]
    refine contDiff_euclidean.2 fun k => ?_
    rw [h]
    exact contDiff_id.inner ℝ contDiff_const
  let q : Fin 2 → ℝ → Disc → Coord 3 := fun k => if k = 0 then linkingTorus else slid
  have hq (k : Fin 2) (y : Disc) : (fun p : ℝ × Disc => q k p.1 p.2)
      =ᶠ[𝓝[{p : ℝ × Disc | ‖p.2‖ ≤ 1}] ((0 : ℝ), y)] fun p => linkingTorus p.1 p.2 := by
    fin_cases k
    · exact EventuallyEq.rfl
    · exact hbase y
  have hu : ContDiff ℝ ∞ fun p : (Fin 2 → ℍ[ℝ]) × (Fin 2 → End3) => vec (p.1 0) :=
    hsmooth.comp ((contDiff_apply ℝ ℍ[ℝ] (0 : Fin 2)).comp contDiff_fst)
  refine ⟨{ l := 2
            q := q
            marked := fun k => decide (k = 0)
            h := fun p => ⟪vec (p.1 0), p.2 1 (vec (p.1 0))⟫
            μ := densityBump.normed volume
            contMDiff_q := fun k => ?_
            periodic_q := fun k y t => ?_
            immersion_q := fun k t y hy => ?_
            regular_q := fun _ _ _ _ => id
            marked_q := fun k t y hk hy => ?_
            base_q := fun k k' y _ => Germ.coe_eq.2 ((hq k y).trans (hq k' y).symm)
            contDiff_h := hu.inner ℝ
              (((contDiff_apply ℝ End3 (1 : Fin 2)).comp contDiff_snd).clm_apply hu)
            invariant_h := fun g R hg u v => ?_
            contDiff_μ := densityBump.contDiff_normed
            nonneg_μ := fun _ => densityBump.nonneg_normed _
            support_μ := ⟨1 / 2, by norm_num, fun _ => density_eq_zero⟩
            integral_μ := densityBump.integral_normed },
    (0 : Fin 2), (1 : Fin 2), Real.pi, ?_, ?_⟩
  · fin_cases k
    · exact contDiff_linkingTorus.contMDiff
    · exact hslid.contMDiff
  · fin_cases k <;> simp [q, slid, φ, linkingTorus]
  · fin_cases k
    · exact injective_mfderiv_linkingTorus t (neg_one_le hy)
    · exact hinj t y hy
  · obtain rfl : k = 0 := of_decide_eq_true hk
    exact ⟨mem_univ _, linkingTorus_notMem_axis t (neg_one_le hy)⟩
  · have h : star R * R = 1 := FarTopology.Excision.ParallelFrame.star_mul_self_of_lifts hg
    have h' (x : EuclideanSpace ℝ (Fin 3)) : (star R) (R x) = x := DFunLike.congr_fun h x
    show ⟪vec (g * u 0 * star g), R (v 1 ((star R) (vec (g * u 0 * star g))))⟫ = _
    rw [hvec hg, h', ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, h']
  · intro h
    have := congrArg (fun z : Coord 3 => z 0) h
    simp [q, slid, φ, linkingTorus] at this
  · intro u v x hx
    obtain rfl : x = vec (u (0 : Fin 2)) := by
      have := congrArg (fun z : ℍ[ℝ] => (z.imI, z.imJ, z.imK)) hx
      simp only [imQuaternion, Prod.mk.injEq] at this
      refine coord_ext fun k => ?_
      fin_cases k
      · exact this.1
      · exact this.2.1
      · exact this.2.2
    rfl

open GaugeAnalysis.CylinderExamples in
/-- Perturbations see the marking: at one connection of one bundle they differ for the lift with
monodromy around the axis and the one without. -/
theorem exists_eval_ne_of_lift :
    ∃ (L L' : SpinLift trivialBundle (univ \ (∅ ∪ FlatModel.axis)))
      (B : FrameOneForm (smoothAtlas 3)) (π : Perturbation (smoothAtlas 3) univ FlatModel.axis),
      π.eval L B ≠ π.eval L' B :=
  ⟨twistedLift, flatLift isOpen_offLine, fun _ _ _ => 0, [(1, linkingDatum)], by
    norm_num [Perturbation.eval, eval_linkingDatum_product, eval_linkingDatum_flatLift]⟩

open GaugeAnalysis.CylinderExamples in
/-- A marked loop sees the monodromy `-1` of the marking, an unmarked one only the rotation. -/
theorem eval_marked_unmarked :
    linkingDatum.eval twistedLift (windingConnection 0) = -1 ∧
      ∀ c, unmarkedDatum.eval twistedLift (windingConnection c) = 1 :=
  ⟨by simp [eval_linkingDatum], eval_unmarkedDatum⟩

open GaugeAnalysis.WebsExamples in
/-- The gradient is an `L²` pairing on a piece where the chart is injective: the two sheets of a
fold lie over one ball, and over both together the pairing is not the derivative. -/
theorem gradient_one_sheet :
    (foldChart true '' foldSheet = foldChart true '' foldSheet' ∧
        Disjoint foldSheet foldSheet') ∧
      ∃ c ν, Perturbation.IsGradient [(1, foldDatum)] foldMetric foldSpin (foldForm c) ν ∧
        ¬ HasDerivAt
          (fun s : ℝ => Perturbation.eval [(1, foldDatum)] foldSpin (foldForm c + s • foldForm 1))
          (∫ x in foldSheet ∪ foldSheet',
            Perturbation.innerDensity foldMetric true ν (foldForm 1) x) 0 :=
  ⟨⟨foldSheets.2.2.2.2.2.1.trans foldSheets.2.2.2.2.2.2.1.symm, foldSheets.2.2.2.2.2.2.2⟩,
    exists_gradient_sheets⟩

open GaugeAnalysis.CylinderExamples GaugeAnalysis.GradientExamples in
/-- The Hessian of the linking function: along the winding it has the sign of `cos (π c)`, so it
is positive at winding zero and negative at winding one. -/
theorem gradientDeriv_linking (x : Coord 3) (μ : Fin 3) :
    Perturbation.gradientDeriv [(1, linkingDatum)] (scaledMetric 1 one_ne_zero) twistedLift
        (windingConnection 0) (windingConnection 1) () x μ =
      (Real.pi / 2 * tubeWeight x * turnField x μ) • generator ∧
    Perturbation.gradientDeriv [(1, linkingDatum)] (scaledMetric 1 one_ne_zero) twistedLift
        (windingConnection 1) (windingConnection 1) () x μ =
      (-(Real.pi / 2 * tubeWeight x * turnField x μ)) • generator := by
  simp [GaugeAnalysis.WebsExamples.gradientDeriv_winding, neg_div, neg_mul]

/-- Each part of `w` is tested for monodromy: a lift around one of two parallel lines is no marking
by both. -/
theorem not_isMarking_second_line :
    ¬ GaugeAnalysis.Marking.parallelLift.IsMarking univ
      (FlatModel.axis ∪ GaugeAnalysis.Marking.upperLine) :=
  GaugeAnalysis.Marking.not_isMarking_parallelLift

end HolonomyPerturbationSanity

end InstantonWeb

end
