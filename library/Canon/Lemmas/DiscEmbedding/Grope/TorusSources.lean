import Canon.Lemmas.DiscEmbedding.Grope.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The tori dual to stages and caps

A framed circle carries the torus of its normal circles, with all of its parallels, as a tube
with periods the Gaussian integers. It lies as close to the circle as wished, misses the surface
along which the circle runs and meets a half normal strip across the circle in one point. The
boxes at the double points of plumbed discs, in which Clifford tori live, are embedded and
disjoint.

## Main results

* `DiscEmbedding.isTube_comp`: a tube from a change of parameters.
* `DiscEmbedding.IsTube.squeeze`: the parallels of a tube in a disc of fibre coordinates.
* `DiscEmbedding.IsTube.gridCircle`: a framed circle along a line of a framed torus.
* `DiscEmbedding.IsTube.circleTorus`: the torus of normal circles of a framed circle.
* `DiscEmbedding.PlumbedDiscs.injOn_box`, `DiscEmbedding.PlumbedDiscs.box_ne_box`: the boxes at
  the double points.
-/

open Set Metric Function Complex Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- The point of the unit circle at `θ` turns. -/
def circlePoint (θ : ℝ) : ℂ := exp ((2 * Real.pi * θ : ℝ) * I)

/-- The point of the unit circle has norm one. -/
theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 := norm_exp_ofReal_mul_I _

/-- No point of the circle is zero. -/
theorem circlePoint_ne_zero (θ : ℝ) : circlePoint θ ≠ 0 := exp_ne_zero _

/-- Turns add. -/
theorem circlePoint_add (a b : ℝ) : circlePoint (a + b) = circlePoint a * circlePoint b := by
  rw [circlePoint, circlePoint, circlePoint, ← exp_add]
  congr 1
  push_cast
  ring

/-- A point of the circle is one exactly at the integers. -/
theorem circlePoint_eq_one_iff {θ : ℝ} : circlePoint θ = 1 ↔ ∃ n : ℤ, θ = n := by
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [circlePoint, exp_eq_one_iff]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg Complex.im h
    simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, intCast_re, intCast_im, re_ofNat,
      im_ofNat, mul_re] at h'
    nlinarith
  · subst h
    push_cast
    ring

/-- Two turns are equal exactly when they differ by an integer. -/
theorem circlePoint_eq_circlePoint_iff {a b : ℝ} : 
    circlePoint a = circlePoint b ↔ ∃ n : ℤ, b - a = n := by
  rw [← circlePoint_eq_one_iff]
  have h : circlePoint b = circlePoint a * circlePoint (b - a) := by
    rw [← circlePoint_add, add_sub_cancel]
  constructor
  · intro he
    rw [← mul_right_inj' (circlePoint_ne_zero a), mul_one, ← h, he]
  · intro he
    rw [h, he, mul_one]

/-- Membership of the periods of a framed circle. -/
theorem mem_circlePeriods {z : ℂ} : z ∈ circlePeriods ↔ ∃ n : ℤ, (n : ℂ) = z := by
  simp [circlePeriods, AddSubgroup.mem_zmultiples_iff]

/-- Membership of the periods of a framed torus. -/
theorem mem_gaussLattice {z : ℂ} :
    z ∈ gaussLattice ↔ (∃ m : ℤ, z.re = m) ∧ ∃ n : ℤ, z.im = n := by
  rw [gaussLattice, AddSubgroup.mem_closure_pair]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, by simp⟩, n, by simp⟩
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    exact ⟨m, n, Complex.ext (by simp [hm]) (by simp [hn])⟩

/-- The polar coordinates of the plane, the angle counted in turns. -/
def polarPoint (q : ℝ × ℝ) : ℂ := q.1 * circlePoint q.2

/-- Polar coordinates are smooth. -/
theorem contDiff_polarPoint : ContDiff ℝ ∞ polarPoint := by
  unfold polarPoint circlePoint
  exact (ofRealCLM.contDiff.comp contDiff_fst).mul
    ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const).cexp

/-- The norm of a point of positive radius. -/
theorem norm_polarPoint {q : ℝ × ℝ} (h : 0 ≤ q.1) : ‖polarPoint q‖ = q.1 := by
  simp [polarPoint, norm_circlePoint, abs_of_nonneg h]

/-- Polar coordinates are injective modulo turns at positive radii. -/
theorem polarPoint_eq_polarPoint_iff {q q' : ℝ × ℝ} (h : 0 < q.1) (h' : 0 < q'.1) :
    polarPoint q = polarPoint q' ↔ q.1 = q'.1 ∧ ∃ n : ℤ, q'.2 - q.2 = n := by
  refine ⟨fun he => ?_, fun ⟨he, hn⟩ => by
    rw [polarPoint, polarPoint, he, circlePoint_eq_circlePoint_iff.2 hn]⟩
  have h1 : q.1 = q'.1 := by rw [← norm_polarPoint h.le, he, norm_polarPoint h'.le]
  refine ⟨h1, circlePoint_eq_circlePoint_iff.1 ?_⟩
  rw [polarPoint, polarPoint, h1] at he
  exact mul_left_cancel₀ (ofReal_ne_zero.2 h'.ne') he

/-- The differential of polarPoint coordinates is injective away from radius zero. -/
theorem exists_hasFDerivAt_polarPoint {q : ℝ × ℝ} (h : q.1 ≠ 0) :
    ∃ L : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt polarPoint L q ∧ Injective L := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ))
      (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
  set A : ℝ × ℝ →L[ℝ] ℂ := ((2 * Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight I with hA
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => ((2 * Real.pi * p.2 : ℝ) : ℂ) * I) A q := by
    refine A.hasFDerivAt.congr_of_eventuallyEq (.of_forall fun p => ?_)
    simp [hA, real_smul]
  refine ⟨_, h1.mul h2.cexp, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  have h0 : circlePoint q.2 * ((v.1 : ℂ) + q.1 * (2 * Real.pi * v.2 * I)) = 0 := by
    refine Eq.trans ?_ hv
    simp [hA, circlePoint, real_smul, smul_eq_mul]
    ring
  have h' := (mul_eq_zero.1 h0).resolve_left (circlePoint_ne_zero _)
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp [h, Real.pi_ne_zero] at hre him
  exact Prod.ext hre him

/-- The inclusion of a disc, as the whole plane, has injective differential. -/
theorem exists_hasFDerivAt_univBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) {r : ℝ} (hr : 0 < r) (v : E) :
    ∃ L : E →L[ℝ] E, HasFDerivAt (OpenPartialHomeomorph.univBall c r) L v ∧ Injective L := by
  set φ := OpenPartialHomeomorph.univBall c r
  have hmem : φ v ∈ ball c r :=
    OpenPartialHomeomorph.univBall_target c hr ▸ φ.map_source (by simp [φ])
  have hs : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ v)) (φ v) :=
    (((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
      (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt φ (fderiv ℝ φ v) v :=
    ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by simp) v).hasFDerivAt
  have hid : (fderiv ℝ φ.symm (φ v)).comp (fderiv ℝ φ v) = ContinuousLinearMap.id ℝ E :=
    (hs.comp v hd).unique ((hasFDerivAt_id v).congr_of_eventuallyEq
      (.of_forall fun x => φ.left_inv (by simp [φ])))
  exact ⟨_, hd, fun a b hab => by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hab] using
      (DFunLike.congr_fun hid a).symm.trans (by
        rw [ContinuousLinearMap.comp_apply, hab]
        exact DFunLike.congr_fun hid b)⟩

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A regular map of an open set, read in parameters of full rank which separate its points up to
periods, is a tube. -/
theorem isTube_comp {Λ : AddSubgroup ℂ} {O : Set (ℂ × ℂ)} (hO : IsOpen O) {R : ℂ × ℂ → M}
    (hR : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ R O)
    (hbij : ∀ p ∈ O, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J R p))
    (hint : ∀ p ∈ O, R p ∈ J.interior M) {φ : ℂ × ℂ → ℂ × ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ p, ∃ L : ℂ × ℂ →L[ℝ] ℂ × ℂ, HasFDerivAt φ L p ∧ Injective L)
    (hmem : ∀ p, φ p ∈ O)
    (heq : ∀ p q, R (φ p) = R (φ q) ↔ p.2 = q.2 ∧ q.1 - p.1 ∈ Λ) :
    IsTube J Λ (R ∘ φ) where
  contMDiff := hR.comp_contMDiff hφ.contMDiff hmem
  bijective_mfderiv p := by
    obtain ⟨L, hL, hinj⟩ := hφ' p
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J R (φ p) :=
      (hR.contMDiffAt (hO.mem_nhds (hmem p))).mdifferentiableAt (by simp)
    rw [(hd.hasMFDerivAt.comp p hL.hasMFDerivAt).mfderiv]
    have hsurj : Surjective (L : ℂ × ℂ → ℂ × ℂ) :=
      (LinearMap.injective_iff_surjective (K := ℝ) (V := ℂ × ℂ)
        (f := (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hinj
    exact (hbij _ (hmem p)).comp ⟨hinj, hsurj⟩
  mem_interior p := hint _ (hmem p)
  eq_iff := heq

/-- The fibre coordinates moved into a disc have injective differential. -/
theorem exists_hasFDerivAt_prodMap_univBall (c : ℂ) {r : ℝ} (hr : 0 < r) (p : ℂ × ℂ) :
    ∃ L : ℂ × ℂ →L[ℝ] ℂ × ℂ,
      HasFDerivAt (fun q : ℂ × ℂ => (q.1, OpenPartialHomeomorph.univBall c r q.2)) L p ∧
        Injective L := by
  obtain ⟨L, hL, hinj⟩ := exists_hasFDerivAt_univBall c hr p.2
  exact ⟨(ContinuousLinearMap.id ℝ ℂ).prodMap L,
    (hasFDerivAt_fst.prodMk (hL.comp p hasFDerivAt_snd)), Prod.map_injective.2 ⟨injective_id, hinj⟩⟩

/-- Fibre coordinates moved into a disc stay in it. -/
theorem univBall_mem_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E)
    {r : ℝ} (hr : 0 < r) (v : E) : OpenPartialHomeomorph.univBall c r v ∈ ball c r :=
  OpenPartialHomeomorph.univBall_target c hr ▸
    (OpenPartialHomeomorph.univBall c r).map_source (by simp)

/-- The fibre coordinates of a disc determine the original ones. -/
theorem univBall_injective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E)
    (r : ℝ) : Injective (OpenPartialHomeomorph.univBall c r) := fun a b h =>
  (OpenPartialHomeomorph.univBall c r).injOn (by simp) (by simp) h

/-- The squeeze of the line into a segment about zero increases. -/
theorem strictMono_univBall_real {r : ℝ} (hr : 0 < r) :
    StrictMono (OpenPartialHomeomorph.univBall (0 : ℝ) r) := by
  refine (OpenPartialHomeomorph.continuous_univBall (0 : ℝ) r).strictMono_of_inj
    (univBall_injective _ _) |>.resolve_right fun h => ?_
  have h1 := h (show (0 : ℝ) < 1 by norm_num)
  simp [OpenPartialHomeomorph.univBall, hr, OpenPartialHomeomorph.univUnitBall_apply,
    OpenPartialHomeomorph.unitBallBall] at h1
  have : 0 < r * (√(1 + 1))⁻¹ := by positivity
  linarith

namespace IsTube

variable {Λ : AddSubgroup ℂ} {R : ℂ × ℂ → M}

/-- A tube repeats along its periods. -/
theorem apply_add (h : IsTube J Λ R) {l : ℂ} (hl : l ∈ Λ) (z w : ℂ) : R (z + l, w) = R (z, w) :=
  ((h.eq_iff (z, w) (z + l, w)).2 ⟨rfl, by simpa using hl⟩).symm

/-- The parallels of a tube with fibre coordinates in a disc form a tube. -/
theorem squeeze (h : IsTube J Λ R) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsTube J Λ fun p => R (p.1, OpenPartialHomeomorph.univBall c r p.2) :=
  isTube_comp isOpen_univ h.contMDiff.contMDiffOn (fun p _ => h.bijective_mfderiv p)
    (fun p _ => h.mem_interior p)
    (contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd))
    (exists_hasFDerivAt_prodMap_univBall c hr) (fun _ => mem_univ _)
    fun p q => by
      rw [h.eq_iff]
      exact and_congr_left fun _ => (univBall_injective c r).eq_iff

/-- A neighbourhood of the image of a compact part of the zero section holds a thin tube over it. -/
theorem exists_forall_mem (h : IsTube J Λ R) {K : Set ℂ} (hK : IsCompact K) {U : Set M}
    (hU : IsOpen U) (hKU : ∀ k ∈ K, R (k, 0) ∈ U) :
    ∃ δ > (0 : ℝ), ∀ k ∈ K, ∀ a w : ℂ, ‖a‖ < δ → ‖w‖ < δ → R (k + a, w) ∈ U := by
  have hK' : IsCompact ((fun k => (k, (0 : ℂ))) '' K) := hK.image (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := hK'.exists_thickening_subset_open (hU.preimage h.contMDiff.continuous)
    (by rintro _ ⟨k, hk, rfl⟩; exact hKU k hk)
  refine ⟨δ, hδ, fun k hk a w ha hw => hsub (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hk, ?_⟩)⟩
  rw [dist_eq_norm, Prod.norm_def]
  simp [ha, hw]

/-- A neighbourhood of a framed circle holds a thin tube of it. -/
theorem exists_circle_mem {C : ℂ × ℂ → M} (h : IsTube J circlePeriods C) {U : Set M}
    (hU : IsOpen U) (hCU : ∀ s : ℝ, C (s, 0) ∈ U) :
    ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → C (z, w) ∈ U := by
  obtain ⟨δ, hδ, hmem⟩ := h.exists_forall_mem (isCompact_Icc.image continuous_ofReal :
    IsCompact ((fun s : ℝ => (s : ℂ)) '' Icc 0 1)) hU (by rintro _ ⟨s, -, rfl⟩; exact hCU s)
  refine ⟨δ, hδ, fun z w hz hw => ?_⟩
  have h1 := hmem _ (mem_image_of_mem (fun s : ℝ => (s : ℂ))
    ⟨Int.fract_nonneg z.re, (Int.fract_lt_one z.re).le⟩) (z.im * I) w (by simpa using hz) hw
  have h2 := h.apply_add (mem_circlePeriods.2 ⟨⌊z.re⌋, rfl⟩) 
    (((Int.fract z.re : ℝ) : ℂ) + z.im * I) w
  rw [show ((Int.fract z.re : ℝ) : ℂ) + z.im * I + (⌊z.re⌋ : ℂ) = z from
    Complex.ext (by simp) (by simp)] at h2
  rwa [h2]

end IsTube

/-- The parameters of the tori of normal circles: turns along the first coordinate move along the
circle, turns along the second go round it; the fibre coordinate is the radius and the offset. -/
def circleTurn (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1.re + p.2.im * I, polarPoint (p.2.re, p.1.im))

/-- The radius and the offset of the parallels of a normal circle torus: the radius increases with
the real part from `0` to `2 * ε` and is `ε` at `0`, the offset stays within `ε`. -/
def circleRadii (ε : ℝ) (v : ℂ) : ℂ :=
  (2 * ε * Real.sigmoid v.re : ℝ) + (OpenPartialHomeomorph.univBall (0 : ℝ) ε v.im : ℝ) * I

/-- The torus of normal circles of radius `ε` of a framed circle, with its parallels, which close
down on the circle as the real part of the fibre coordinate tends to minus infinity. -/
def circleTorus (C : ℂ × ℂ → M) (ε : ℝ) (p : ℂ × ℂ) : M :=
  C (circleTurn (p.1, circleRadii ε p.2))

/-- The circle through `c` along `a` on a framed torus, framed by the direction across it in the
torus and by the fibre. -/
def gridCircle (R : ℂ × ℂ → M) (c a : ℂ) (δ : ℝ) (p : ℂ × ℂ) : M :=
  R (c + a * (p.1.re + OpenPartialHomeomorph.univBall (0 : ℝ) δ p.1.im * I), p.2)

/-- The parameters of the normal circle torus have injective differential. -/
theorem exists_hasFDerivAt_circleTurn (p : ℂ × ℂ) (h : p.2.re ≠ 0) :
    ∃ L : ℂ × ℂ →L[ℝ] ℂ × ℂ, HasFDerivAt circleTurn L p ∧ Injective L := by
  obtain ⟨P, hP, hinj⟩ := exists_hasFDerivAt_polarPoint (q := (p.2.re, p.1.im)) h
  set A : ℂ × ℂ →L[ℝ] ℂ :=
    ofRealCLM.comp (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
      (imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight I with hA
  set B : ℂ × ℂ →L[ℝ] ℝ × ℝ :=
    (reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
      (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) with hB
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => (q.1.re : ℂ) + q.2.im * I) A p :=
    A.hasFDerivAt.congr_of_eventuallyEq (.of_forall fun q => by simp [hA])
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => (q.2.re, q.1.im)) B p := B.hasFDerivAt
  have h3 : HasFDerivAt (fun q : ℂ × ℂ => polarPoint (q.2.re, q.1.im)) (P.comp B) p :=
    HasFDerivAt.comp (f := fun q : ℂ × ℂ => (q.2.re, q.1.im)) (g := polarPoint) p (by exact hP) h2
  refine ⟨_, h1.prodMk h3, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  have hv1 : A v = 0 := congrArg Prod.fst hv
  have hv2 : B v = 0 := hinj (by simpa using congrArg Prod.snd hv)
  simp [hA, hB, Complex.ext_iff, Prod.ext_iff] at hv1 hv2 ⊢
  tauto

/-- The parameters of the normal circle torus are smooth. -/
theorem contDiff_circleTurn : ContDiff ℝ ∞ circleTurn :=
  ((ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_fst)).add
    ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_snd)).mul contDiff_const)).prodMk
    (contDiff_polarPoint.comp ((reCLM.contDiff.comp contDiff_snd).prodMk
      (imCLM.contDiff.comp contDiff_fst)))

/-- The radius is positive and less than `2 * ε`, the offset less than `ε`. -/
theorem circleRadii_mem {ε : ℝ} (hε : 0 < ε) (v : ℂ) :
    0 < (circleRadii ε v).re ∧ (circleRadii ε v).re < 2 * ε ∧ |(circleRadii ε v).im| < ε := by
  have hu : |OpenPartialHomeomorph.univBall (0 : ℝ) ε v.im| < ε := by
    simpa using univBall_mem_ball (0 : ℝ) hε v.im
  refine ⟨?_, ?_, by simpa [circleRadii] using hu⟩ <;> simp [circleRadii]
  · exact mul_pos (by positivity) (Real.sigmoid_pos _)
  · exact mul_lt_of_lt_one_right (by positivity) (Real.sigmoid_lt_one _)

/-- Radius and offset determine the fibre coordinate. -/
theorem circleRadii_injective {ε : ℝ} (hε : 0 < ε) : Injective (circleRadii ε) := fun v w h => by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [circleRadii, hε.ne'] at hre him
  exact Complex.ext hre (univBall_injective 0 ε him)

/-- Radius and offset are smooth. -/
theorem contDiff_circleRadii (ε : ℝ) : ContDiff ℝ ∞ (circleRadii ε) :=
  (ofRealCLM.contDiff.comp (contDiff_const.mul
    ((contDiff_sigmoid.of_le le_top).comp reCLM.contDiff))).add
    ((ofRealCLM.contDiff.comp (OpenPartialHomeomorph.contDiff_univBall.comp imCLM.contDiff)).mul
      contDiff_const)

/-- The change to radius and offset has injective differential. -/
theorem exists_hasFDerivAt_circleRadii {ε : ℝ} (hε : 0 < ε) (v : ℂ) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (circleRadii ε) L v ∧ Injective L := by
  obtain ⟨U, hU, hinj⟩ := exists_hasFDerivAt_univBall (0 : ℝ) hε v.im
  have hs := (((Real.hasDerivAt_sigmoid v.re).const_mul (2 * ε)).comp_hasFDerivAt v
    (Complex.reCLM.hasFDerivAt (x := v)))
  refine ⟨_, (ofRealCLM.hasFDerivAt.comp v hs).add
    ((ofRealCLM.hasFDerivAt.comp v (hU.comp v imCLM.hasFDerivAt)).mul_const I),
    (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  simp [hε.ne', (Real.sigmoid_pos v.re).ne',
    (sub_pos.2 (Real.sigmoid_lt_one v.re)).ne'] at hre him
  exact Complex.ext hre (hinj (by simpa using him))

/-- The parameters with radius and offset have injective differential. -/
theorem exists_hasFDerivAt_circleTurn_radii {ε : ℝ} (hε : 0 < ε) (p : ℂ × ℂ) :
    ∃ L : ℂ × ℂ →L[ℝ] ℂ × ℂ,
      HasFDerivAt (fun q : ℂ × ℂ => circleTurn (q.1, circleRadii ε q.2)) L p ∧ Injective L := by
  obtain ⟨A, hA, hAinj⟩ := exists_hasFDerivAt_circleRadii hε p.2
  obtain ⟨B, hB, hBinj⟩ :=
    exists_hasFDerivAt_circleTurn (p.1, circleRadii ε p.2) (circleRadii_mem hε p.2).1.ne'
  have hin : HasFDerivAt (fun q : ℂ × ℂ => (q.1, circleRadii ε q.2))
      ((ContinuousLinearMap.id ℝ ℂ).prodMap A) p :=
    hasFDerivAt_fst.prodMk (hA.comp p hasFDerivAt_snd)
  exact ⟨B.comp ((ContinuousLinearMap.id ℝ ℂ).prodMap A),
    HasFDerivAt.comp (g := circleTurn) p (by exact hB) hin,
    hBinj.comp (Prod.map_injective.2 ⟨injective_id, hAinj⟩)⟩

namespace IsTube

variable {C R : ℂ × ℂ → M} {ε δ : ℝ}

/-- **The torus of normal circles of a framed circle.** -/
theorem circleTorus (h : IsTube J circlePeriods C) (hε : 0 < ε) :
    IsTube J gaussLattice (circleTorus C ε) := by
  refine isTube_comp (φ := fun q => circleTurn (q.1, circleRadii ε q.2))
    isOpen_univ h.contMDiff.contMDiffOn (fun p _ => h.bijective_mfderiv p)
    (fun p _ => h.mem_interior p)
    (contDiff_circleTurn.comp (contDiff_fst.prodMk ((contDiff_circleRadii ε).comp contDiff_snd)))
    (exists_hasFDerivAt_circleTurn_radii hε) (fun _ => mem_univ _) fun p q => ?_
  set u := circleRadii ε p.2 with hup
  set u' := circleRadii ε q.2 with huq
  rw [h.eq_iff, circleTurn, circleTurn, mem_circlePeriods, mem_gaussLattice,
    polarPoint_eq_polarPoint_iff (q := (u.re, p.1.im)) (q' := (u'.re, q.1.im))
      (circleRadii_mem hε p.2).1 (circleRadii_mem hε q.2).1]
  constructor
  · rintro ⟨⟨h1, h2⟩, n, hn⟩
    have hre := congrArg Complex.re hn
    have him := congrArg Complex.im hn
    simp at h1 hre him
    have hv : p.2 = q.2 := circleRadii_injective hε (Complex.ext h1 (by linarith) : u = u')
    exact ⟨hv, ⟨n, by simp [hre]⟩, h2.imp fun m hm => by simpa using hm⟩
  · rintro ⟨hv, ⟨m, hm⟩, n, hn⟩
    have huu : u = u' := by rw [hup, huq, hv]
    simp at hm hn
    exact ⟨⟨by simp [huu], n, hn⟩, m, Complex.ext (by simp [hm]) (by simp [huu])⟩

omit [TopologicalSpace M] in
/-- The base torus is the circle pushed to the radius `ε` at every angle. -/
theorem circleTorus_apply_zero (z : ℂ) :
    DiscEmbedding.circleTorus C ε (z, 0) = C (z.re, ε * circlePoint z.im) := by
  simp [DiscEmbedding.circleTorus, circleTurn, circleRadii, polarPoint, Real.sigmoid_zero,
    mul_right_comm _ _ (2⁻¹ : ℂ)]

omit [TopologicalSpace M] in
/-- The normal circle torus stays in the punctured tube about the circle, its radius given by the
real part of the fibre coordinate. -/
theorem exists_circleTorus_eq (hε : 0 < ε) (p : ℂ × ℂ) :
    ∃ z w : ℂ, DiscEmbedding.circleTorus C ε p = C (z, w) ∧ |z.im| < ε ∧
      ‖w‖ = 2 * ε * Real.sigmoid p.2.re := by
  obtain ⟨h0, -, him⟩ := circleRadii_mem hε p.2
  refine ⟨_, _, rfl, by simpa using him, ?_⟩
  rw [norm_polarPoint (q := (_, _)) h0.le]
  simp [circleRadii]

omit [TopologicalSpace M] in
/-- If near the circle a set lies in the half strips across it along the positive real normal
ray, then the thin normal circle tori meet it at most over the point `0` modulo periods. -/
theorem mem_gaussLattice_of_circleTorus_mem {S : Set M} (hε : 0 < ε)
    (hεδ : 2 * ε ≤ δ) (hS : ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → C (z, w) ∈ S →
      (∃ n : ℤ, z.re = n) ∧ w.im = 0 ∧ 0 ≤ w.re) {p : ℂ × ℂ}
    (hp : DiscEmbedding.circleTorus C ε p ∈ S) : p.1 ∈ gaussLattice := by
  obtain ⟨h0, h2, him'⟩ := circleRadii_mem hε p.2
  set r := (circleRadii ε p.2).re
  obtain ⟨hn, him, hre⟩ := hS (p.1.re + (circleRadii ε p.2).im * I) (polarPoint (r, p.1.im))
    (by simpa using him'.trans_le (by linarith))
    (by rw [norm_polarPoint (q := (_, _)) h0.le]; linarith) hp
  refine mem_gaussLattice.2 ⟨by simpa using hn, ?_⟩
  have hreal : (r : ℂ) * circlePoint p.1.im = (r : ℝ) := by
    refine Complex.ext ?_ (by simpa [polarPoint] using him)
    have := norm_circlePoint p.1.im
    rw [Complex.norm_eq_sqrt_sq_add_sq] at this
    simp [polarPoint, h0.ne'] at him hre ⊢
    have h2 : 0 ≤ (circlePoint p.1.im).re := nonneg_of_mul_nonneg_right hre h0
    rwa [him, zero_pow two_ne_zero, add_zero, Real.sqrt_sq h2] at this
  exact circlePoint_eq_one_iff.1 ((mul_eq_left₀ (ofReal_ne_zero.2 h0.ne')).1 hreal)

/-- A framed circle along a horizontal or vertical line of a framed torus. -/
theorem gridCircle (h : IsTube J gaussLattice R) (c : ℂ) {a : ℂ} (ha : a = 1 ∨ a = I)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) : IsTube J circlePeriods (gridCircle R c a δ) := by
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> simp
  have hu : ∀ t : ℝ, |OpenPartialHomeomorph.univBall (0 : ℝ) δ t| < δ := fun t => by
    simpa using univBall_mem_ball (0 : ℝ) hδ t
  refine isTube_comp (φ := fun q : ℂ × ℂ =>
      (c + a * (q.1.re + OpenPartialHomeomorph.univBall (0 : ℝ) δ q.1.im * I), q.2))
    isOpen_univ h.contMDiff.contMDiffOn (fun p _ => h.bijective_mfderiv p)
    (fun p _ => h.mem_interior p) ?_ (fun p => ?_) (fun _ => mem_univ _) fun p q => ?_
  · exact (contDiff_const.add (contDiff_const.mul
      ((ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_fst)).add
        ((ofRealCLM.contDiff.comp (OpenPartialHomeomorph.contDiff_univBall.comp
          (imCLM.contDiff.comp contDiff_fst))).mul contDiff_const)))).prodMk contDiff_snd
  · obtain ⟨L, hL, hinj⟩ := exists_hasFDerivAt_univBall (0 : ℝ) hδ p.1.im
    set B : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
      (a • (ofRealCLM.comp (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
        ((L.comp imCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight I)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ) with hB
    refine ⟨B, ?_, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
    · have hre : HasFDerivAt (fun q : ℂ × ℂ => ((q.1.re : ℝ) : ℂ))
          (ofRealCLM.comp (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) p :=
        (ofRealCLM.comp (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))).hasFDerivAt
      have him := (ofRealCLM.hasFDerivAt.comp p
        (hL.comp p (imCLM.hasFDerivAt.comp p hasFDerivAt_fst))).mul_const I
      refine (((hre.add him).const_mul a).const_add c).prodMk hasFDerivAt_snd |>.congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      simp [hB]
      exact Or.inl (by ring)
    · have h1 : a • ((v.1.re : ℂ) + L v.1.im • I) = 0 := by
        simpa [hB, mul_add] using congrArg Prod.fst hv
      have h2 : v.2 = 0 := by simpa [hB] using congrArg Prod.snd hv
      have h3 := (smul_eq_zero.1 h1).resolve_left ha0
      simp [Complex.ext_iff] at h3
      exact Prod.ext (Complex.ext h3.1 (hinj (by simpa using h3.2))) h2
  · rw [h.eq_iff, mem_circlePeriods, mem_gaussLattice]
    refine and_congr_right fun _ => ?_
    have hp := abs_lt.1 (hu p.1.im)
    have hq := abs_lt.1 (hu q.1.im)
    constructor
    · rintro ⟨⟨m, hm⟩, n, hn⟩
      rcases ha with rfl | rfl <;> simp at hm hn
      · have h0 : n = 0 := by
          have h1 : (n : ℝ) < 1 := by linarith
          have h2 : (-1 : ℝ) < n := by linarith
          exact_mod_cast (show n = 0 by
            have h1' : n < 1 := by exact_mod_cast h1
            have h2' : -1 < n := by exact_mod_cast h2
            omega)
        subst h0
        have := univBall_injective (0 : ℝ) δ (by simp at hn; linarith :
          OpenPartialHomeomorph.univBall (0 : ℝ) δ p.1.im = _)
        exact ⟨m, Complex.ext (by simp; linarith) (by simp [this])⟩
      · have h0 : m = 0 := by
          have h1 : (m : ℝ) < 1 := by linarith
          have h2 : (-1 : ℝ) < m := by linarith
          have h1' : m < 1 := by exact_mod_cast h1
          have h2' : -1 < m := by exact_mod_cast h2
          omega
        subst h0
        have := univBall_injective (0 : ℝ) δ (by simp at hm; linarith :
          OpenPartialHomeomorph.univBall (0 : ℝ) δ p.1.im = _)
        exact ⟨n, Complex.ext (by simp; linarith) (by simp [this])⟩
    · rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      have him := congrArg Complex.im hn
      simp at hre him
      have he : q.1.im = p.1.im := by linarith
      rcases ha with rfl | rfl
      · exact ⟨⟨n, by simp [he]; linarith⟩, 0, by simp [he]⟩
      · exact ⟨⟨0, by simp [he]⟩, n, by simp [he]; linarith⟩

end IsTube

namespace PlumbedDiscs

variable {ι : Type*} {D : PlumbedDiscs J M ι} {pq : (ι × ℂ) × (ι × ℂ)} {ε : ℝ}

/-- The coordinate change at a double point keeps norms. -/
theorem norm_sheetFlip (b : Bool) (z : ℂ) : ‖sheetFlip b z‖ = ‖z‖ := by
  cases b <;> simp [sheetFlip]

/-- The point at the box of a pair, on the first sheet, is in the closed disc. -/
theorem add_mem_closedBall_fst (h : pq ∈ D.pairs) {a : ℂ} (ha : ‖a‖ < D.radius) :
    pq.1.2 + a ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans (by linarith [(D.norm_pairs pq h).1]))

/-- The point at the box of a pair, on the second sheet, is in the closed disc. -/
theorem add_mem_closedBall_snd (h : pq ∈ D.pairs) {a : ℂ} (ha : ‖a‖ < D.radius) :
    pq.2.2 + a ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans (by linarith [(D.norm_pairs pq h).2]))

/-- Close preimages of first double points belong to one pair. -/
theorem eq_of_norm_sub_lt (h : pq ∈ D.pairs) {pq' : (ι × ℂ) × (ι × ℂ)} (h' : pq' ∈ D.pairs)
    (hi : pq.1.1 = pq'.1.1) {x : ℂ} (hx : ‖x - pq.1.2‖ < D.radius)
    (hx' : ‖x - pq'.1.2‖ < D.radius) : pq = pq' := by
  by_contra hne
  have := (D.separated pq h pq' h').1 hi hne
  linarith [norm_sub_le_norm_sub_add_norm_sub pq.1.2 x pq'.1.2, norm_sub_rev x pq.1.2]

/-- A point is not close to a first and to a second preimage of double points. -/
theorem false_of_norm_sub_lt (h : pq ∈ D.pairs) {pq' : (ι × ℂ) × (ι × ℂ)} (h' : pq' ∈ D.pairs)
    (hi : pq.1.1 = pq'.2.1) {x : ℂ} (hx : ‖x - pq.1.2‖ < D.radius)
    (hx' : ‖x - pq'.2.2‖ < D.radius) : False := by
  have := (D.separated pq h pq' h').2.2 hi
  linarith [norm_sub_le_norm_sub_add_norm_sub pq.1.2 x pq'.2.2, norm_sub_rev x pq.1.2]

/-- The box at a double point is embedded. -/
theorem injOn_box (h : pq ∈ D.pairs) :
    InjOn (D.toFun pq.1.1) (ball pq.1.2 D.radius ×ˢ ball 0 D.radius) := by
  rintro ⟨x, v⟩ ⟨hx, hv⟩ ⟨y, w⟩ ⟨hy, hw⟩ he
  rw [mem_ball_zero_iff] at hv hw
  rw [mem_ball, dist_eq_norm] at hx hy
  have hx1 := add_mem_closedBall_fst h hx
  have hy1 := add_mem_closedBall_fst h hy
  rw [add_sub_cancel] at hx1 hy1
  obtain ⟨-, rfl, rfl⟩ | ⟨pq', h', ⟨-, hj, -, hy'⟩ | ⟨hj, -, hx', -⟩⟩ :=
    D.eq_imp _ _ x hx1 y hy1 v w hv hw he
  · rfl
  · exact (false_of_norm_sub_lt h h' hj.symm hy hy').elim
  · exact (false_of_norm_sub_lt h h' hj.symm hx hx').elim

/-- A box point off both sheets lies on no disc. -/
theorem box_notMem_support (h : pq ∈ D.pairs) {a b : ℂ} (ha : ‖a‖ < D.radius)
    (hb : ‖b‖ < D.radius) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    D.toFun pq.1.1 (pq.1.2 + a, b) ∉ D.support := by
  simp only [support, disc, mem_iUnion, mem_image]
  rintro ⟨j, y, hy, he⟩
  have hr := D.radius_pos
  obtain ⟨-, -, h0⟩ | ⟨pq', h', ⟨hi, hj, hx, hy'⟩ | ⟨hi, -, hx, -⟩⟩ :=
    D.eq_imp _ _ _ (add_mem_closedBall_fst h ha) y hy b 0 hb (by simpa) he.symm
  · exact hb0 h0
  · obtain rfl := eq_of_norm_sub_lt h h' hi.symm (x := pq.1.2 + a) (by simpa) hx
    subst hj
    have hflip := D.plumbed pq h 0 (sheetFlip (D.sign pq) (y - pq.2.2)) (by simpa)
      (by rwa [norm_sheetFlip])
    rw [sheetFlip_sheetFlip, add_sub_cancel, show sheetFlip (D.sign pq) 0 = 0 by simp [sheetFlip],
      he] at hflip
    have := injOn_box h (x₁ := (pq.1.2 + a, b)) (x₂ := (pq.1.2 + 0, _))
      (mk_mem_prod (by simpa using ha) (by simpa using hb))
      (mk_mem_prod (by simpa using hr) (by simpa [norm_sheetFlip] using hy')) hflip.symm
    simp [ha0] at this
  · exact false_of_norm_sub_lt h h' hi.symm (x := pq.1.2 + a) (by simpa) hx

/-- The boxes at different pairs are disjoint. -/
theorem box_ne_box (h : pq ∈ D.pairs) {pq' : (ι × ℂ) × (ι × ℂ)} (h' : pq' ∈ D.pairs)
    (hne : pq ≠ pq') {a b a' b' : ℂ} (ha : ‖a‖ < D.radius) (hb : ‖b‖ < D.radius)
    (ha' : ‖a'‖ < D.radius) (hb' : ‖b'‖ < D.radius) :
    D.toFun pq.1.1 (pq.1.2 + a, b) ≠ D.toFun pq'.1.1 (pq'.1.2 + a', b') := by
  intro he
  obtain ⟨hi, hx, -⟩ | ⟨pq'', h'', ⟨-, hj, -, hy⟩ | ⟨hi, -, hx, -⟩⟩ :=
    D.eq_imp _ _ _ (add_mem_closedBall_fst h ha) _ (add_mem_closedBall_fst h' ha') b b' hb hb' he
  · exact hne (eq_of_norm_sub_lt h h' hi (x := pq.1.2 + a) (by simpa) (by simpa [hx]))
  · exact false_of_norm_sub_lt h' h'' hj.symm (x := pq'.1.2 + a') (by simpa) hy
  · exact false_of_norm_sub_lt h h'' hi.symm (x := pq.1.2 + a) (by simpa) hx

end PlumbedDiscs

end DiscEmbedding
