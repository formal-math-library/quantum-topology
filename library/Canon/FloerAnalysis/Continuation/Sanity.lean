/-
Tests for the moduli spaces of strips that are holomorphic for a varying almost complex structure.
-/
import Canon.FloerAnalysis.Continuation
import Canon.HeegaardFloer.Holomorphic.Moduli.Sanity
import Canon.Lemmas.HeegaardFloer.ShearedStructure
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for `FloerAnalysis.continuationModuli`

* The coordinates: the point of the disk over `s + i t` has time `t`, so the centre has time `0`
  and times are positive exactly in the upper half disk.
* The autonomous case: for a family that does not depend on `t` the space is the moduli space
  `HeegaardFloer.moduliSpace`.
* The source's form: a disk of the class lies in the space when its map of the strip satisfies
  `∂U/∂s + J(s, t) ∂U/∂t = 0`; a member has the source's boundary lines and limits at the ends,
  and lies in one class only.
* Simple values: multiplication by `i` at all parameters is a family and has the inclusion of
  the disk as a member; for multiplication by `2`, and for a family that jumps from `i` to `-i` at
  the time `1/2`, not even constant disks are members.
* Smoothness: for the structures that are sheared by `f t` at the time `t` the constant disk is a
  member exactly when `f` is smooth.
* An example and a non-example: on the plane, for a structure that is sheared only where `t > 0`
  and `Im p < 0` the inclusion of the disk is a member, and for one that is sheared where `t < 0`
  and `Im p < 0` it is not; for one that is sheared where `s > 1/2` and `Re p < 0` it is a
  member.
-/

namespace FloerAnalysis

namespace ContinuationSanity

open scoped Manifold ContDiff Real Topology

open Complex Metric Set HeegaardFloer ModelDisk ModuliSanity

/-- Value. The point over `s + i t` has time `t`. -/
theorem stripTime_stripMap {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    stripTime (stripMap w) = w.im := by
  rw [stripTime, ← halfPlanePoint, halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero h0 h1),
    norm_exp, Real.log_exp, show ((π : ℂ) * I * w).re = -(π * w.im) by simp, neg_neg,
    mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-- Value. The centre of the disk has time `0`. -/
theorem stripTime_zero : stripTime 0 = 0 := by
  simp [stripTime]

/-- Value. Times are non-negative in the upper half disk. -/
theorem stripTime_nonneg {z : ℂ} (hz : ‖z‖ < 1) (him : 0 ≤ z.im) : 0 ≤ stripTime z := by
  have hne : 1 - I * z ≠ 0 := one_sub_I_mul_ne_zero fun h => by simp [h] at hz
  have h : ‖1 + I * z‖ ≤ ‖1 - I * z‖ := by
    rw [norm_def, norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [normSq_apply, add_re, sub_re, one_re, mul_re, I_re, zero_mul, I_im, one_mul,
      zero_sub, add_im, sub_im, one_im, mul_im, zero_add]
    nlinarith
  rw [stripTime, norm_div, norm_mul, norm_I, one_mul]
  refine div_nonneg (neg_nonneg.2 (Real.log_nonpos (by positivity) ?_)) Real.pi_pos.le
  rwa [div_le_one (norm_pos_iff.2 hne)]

/-- Value. Times are negative in the lower half disk. -/
theorem stripTime_neg {z : ℂ} (hz : ‖z‖ < 1) (him : z.im < 0) : stripTime z < 0 := by
  have hne : 1 - I * z ≠ 0 := one_sub_I_mul_ne_zero fun h => by simp [h] at hz
  have h : ‖1 - I * z‖ < ‖1 + I * z‖ := by
    rw [norm_def, norm_def]
    refine Real.sqrt_lt_sqrt (normSq_nonneg _) ?_
    simp only [normSq_apply, add_re, sub_re, one_re, mul_re, I_re, zero_mul, I_im, one_mul,
      zero_sub, add_im, sub_im, one_im, mul_im, zero_add]
    nlinarith
  rw [stripTime, norm_div, norm_mul, norm_I, one_mul]
  refine div_neg_of_neg_of_pos (neg_lt_zero.2 (Real.log_pos ?_)) Real.pi_pos
  rwa [one_lt_div (norm_pos_iff.2 hne)]

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {Tα Tβ : Set X} {x y : X}

/-- A family that does not depend on `t` is one of almost complex structures exactly when the
path is. -/
theorem isAlmostComplexFamily_const_iff
    (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p) :
    IsAlmostComplexFamily I (fun s _ => J s) ↔ IsAlmostComplexPath I J := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs => h1 s hs 0, ?_⟩
    exact h2.comp (((contMDiff_fst.prodMk_space contMDiff_const).prodMk
      contMDiff_snd).contMDiffOn (f := fun a : ℝ × TangentBundle I X => ((a.1, (0 : ℝ)), a.2)))
      fun a ha => ⟨⟨ha.1, mem_univ _⟩, mem_univ _⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs _ => h1 s hs, ?_⟩
    exact h2.comp (((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffOn (f := fun a : (ℝ × ℝ) × TangentBundle I X => (a.1.1, a.2)))
      fun a ha => ⟨ha.1.1, mem_univ _⟩

/-- The autonomous case. For a family independent of `t` the space is the moduli space of
holomorphic disks. -/
theorem continuationModuli_const (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
    (φ : WhitneyClass Tα Tβ x y) :
    continuationModuli I (fun s _ => J s) Tα Tβ x y φ = moduliSpace I J Tα Tβ x y φ := by
  ext u
  unfold continuationModuli moduliSpace
  simp only [mem_ofPred_eq, IsHolomorphicDisk, isAlmostComplexFamily_const_iff]

/-- The source's form. A disk of the class whose map `U` of the open strip satisfies
`∂U/∂s + J(s, t) ∂U/∂t = 0` is a member. -/
theorem mem_continuationModuli_of_strip
    {J : ℝ → ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
    (hJ : IsAlmostComplexFamily I J) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u)
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension u) (ball 0 1))
    (heq : ∀ w : ℂ, 0 < w.re → w.re < 1 →
      mfderiv 𝓘(ℝ, ℂ) I (diskExtension u ∘ stripMap) w (1 : ℂ) +
        J w.re w.im ((diskExtension u ∘ stripMap) w)
          (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u ∘ stripMap) w Complex.I) = 0) :
    u ∈ continuationModuli I J Tα Tβ x y (Quot.mk _ ⟨u, hu⟩) := by
  refine ⟨hJ, hu, rfl, hs, fun z hz => ?_⟩
  obtain ⟨w, h0, h1, rfl⟩ : ∃ w : ℂ, 0 < w.re ∧ w.re < 1 ∧ stripMap w = z :=
    ⟨stripInv z, re_stripInv_pos (mem_ball_zero_iff.1 hz),
      re_stripInv_lt_one (mem_ball_zero_iff.1 hz), stripMap_stripInv (mem_ball_zero_iff.1 hz)⟩
  have hE := exp_pi_I_mul_add_I_ne_zero h0.le h1.le
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) I (diskExtension u) (stripMap w) :=
    (hs.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hj := hJ.1 w.re ⟨h0.le, h1.le⟩ w.im ((diskExtension u ∘ stripMap) w)
  have h2 := congrArg (J w.re w.im ((diskExtension u ∘ stripMap) w)) (heq w h0 h1)
  rw [map_add, hj, map_zero] at h2
  rw [stripCoordinate_stripMap h0.le h1.le, stripTime_stripMap h0.le h1.le]
  exact mfderiv_I_eq_of_comp (j := J w.re w.im ((diskExtension u ∘ stripMap) w)) hj hf
    (hasDerivAt_stripMap hE) (deriv_stripMap_ne_zero hE)
    (neg_add_eq_zero.1 (by rwa [add_comm] at h2))

/-- The source's form, conversely: a member satisfies the equation on the strip. -/
theorem strip_of_mem_continuationModuli
    {J : ℝ → ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
    {φ : WhitneyClass Tα Tβ x y} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ continuationModuli I J Tα Tβ x y φ) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    mfderiv 𝓘(ℝ, ℂ) I (diskExtension u ∘ stripMap) w (1 : ℂ) +
      J w.re w.im ((diskExtension u ∘ stripMap) w)
        (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u ∘ stripMap) w Complex.I) = 0 := by
  obtain ⟨hJ, -, -, hs, heq⟩ := hu
  have hz : stripMap w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_stripMap_lt h0 h1)
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) I (diskExtension u) (stripMap w) :=
    (hs.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hj := hJ.1 w.re ⟨h0.le, h1.le⟩ w.im ((diskExtension u ∘ stripMap) w)
  have h := heq _ hz
  rw [stripCoordinate_stripMap h0.le h1.le, stripTime_stripMap h0.le h1.le] at h
  rw [mfderiv_comp_I_eq (j := J w.re w.im ((diskExtension u ∘ stripMap) w)) hj hf
    (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero h0.le h1.le)) h, hj]
  exact add_neg_cancel _

/-- The source's side conditions. A member `u` carries the line `s = 1` of the strip into `Tα`
and the line `s = 0` into `Tβ`, tends to `x` for `t → -∞` and to `y` for `t → +∞` along every
line of the strip, and represents the class and no other. -/
theorem boundary_and_ends_of_mem_continuationModuli
    {J : ℝ → ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
    {φ : WhitneyClass Tα Tβ x y} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ continuationModuli I J Tα Tβ x y φ) :
    (∀ w : ℂ, w.re = 1 → diskExtension u (stripMap w) ∈ Tα) ∧
      (∀ w : ℂ, w.re = 0 → diskExtension u (stripMap w) ∈ Tβ) ∧
      (∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 →
        Filter.Tendsto (fun t : ℝ => diskExtension u (stripMap (w + t * Complex.I))) Filter.atBot
            (𝓝 x) ∧
          Filter.Tendsto (fun t : ℝ => diskExtension u (stripMap (w + t * Complex.I)))
            Filter.atTop (𝓝 y)) ∧
      ∀ φ' : WhitneyClass Tα Tβ x y, u ∈ continuationModuli I J Tα Tβ x y φ' → φ' = φ := by
  obtain ⟨-, h, hφ, -, -⟩ := hu
  have hmem : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → stripMap w ∈ closedBall (0 : ℂ) 1 :=
    fun w h0 h1 => mem_closedBall_zero_iff.2 (norm_stripMap_le h0 h1)
  have hext : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), diskExtension u z = u ⟨z, hz⟩ :=
    fun z hz => dif_pos hz
  have hcont : ContinuousOn (diskExtension u) (closedBall (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact u.continuous.congr fun z => (hext z z.2).symm
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w h0 h1 => ?_, fun φ' h' => ?_⟩
  · rw [hext _ (hmem w (by linarith) hw.le)]
    exact h.2.2.1 _ (norm_stripMap_of_re_eq_one hw) (re_stripMap_pos_of_re_eq_one hw).le
  · rw [hext _ (hmem w hw.ge (by linarith))]
    exact h.2.2.2 _ (norm_stripMap_of_re_eq_zero hw) (re_stripMap_neg_of_re_eq_zero hw).le
  · have key : ∀ (l : Filter ℝ) (c : ℂ), c ∈ closedBall (0 : ℂ) 1 →
        Filter.Tendsto (fun t : ℝ => stripMap (w + t * Complex.I)) l (𝓝 c) →
          Filter.Tendsto (fun t : ℝ => diskExtension u (stripMap (w + t * Complex.I))) l
            (𝓝 (diskExtension u c)) := fun l c hc hl =>
      (hcont c hc).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hl, Filter.Eventually.of_forall fun t => hmem _ (by simpa using h0) (by simpa using h1)⟩)
    have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 norm_I.le
    have hnI : -Complex.I ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (by rw [norm_neg, norm_I])
    constructor
    · have h2 := key _ _ hnI (tendsto_stripMap_atBot w)
      rwa [hext _ hnI, h.1 _ rfl] at h2
    · have h2 := key _ _ hI (tendsto_stripMap_atTop w)
      rwa [hext _ hI, h.2.1 _ rfl] at h2
  · obtain ⟨-, _, hφ', -, -⟩ := h'
    exact hφ'.symm.trans hφ

end General

section Plane

/-- Multiplication by `c` on the tangent spaces of the plane, at all parameters. -/
noncomputable def scalarFamily (c : ℂ) :
    ℝ → ℝ → ∀ p : ℂ, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p :=
  fun _ _ _ => (c • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)

/-- Example. Multiplication by `i`, at all parameters, is a family of almost complex structures. -/
theorem isAlmostComplexFamily_mul_I :
    IsAlmostComplexFamily 𝓘(ℝ, ℂ) (X := ℂ) (scalarFamily Complex.I) :=
  (isAlmostComplexFamily_const_iff _).2 (isAlmostComplexPath_mulStructure Complex.I_mul_I)

/-- Example. The inclusion of the disk is a member for multiplication by `i`. -/
theorem incl_mem_continuationModuli_mul_I :
    ∃ φ : WhitneyClass {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} (-Complex.I)
        Complex.I,
      incl ∈ continuationModuli 𝓘(ℝ, ℂ) (scalarFamily Complex.I) _ _ _ _ φ := by
  refine ⟨Quot.mk _ ⟨incl, isWhitneyDisk_incl⟩,
    (Set.ext_iff.1 (continuationModuli_const (mulStructure Complex.I) _) incl).2
      ⟨isAlmostComplexPath_mulStructure Complex.I_mul_I, isWhitneyDisk_incl, rfl, ?_⟩⟩
  rw [isHolomorphicDisk_mulStructure_I_iff]
  exact differentiable_id.differentiableOn.congr fun z hz =>
    diskExtension_incl (ball_subset_closedBall hz)

/-- Non-example. For multiplication by `2`, no family of almost complex structures, the constant
disk is no member of any class. -/
theorem const_notMem_continuationModuli :
    ∀ φ : WhitneyClass (univ : Set ℂ) univ 0 0,
      ContinuousMap.const (closedBall (0 : ℂ) 1) (0 : ℂ) ∉
        continuationModuli 𝓘(ℝ, ℂ) (scalarFamily 2) univ univ 0 0 φ :=
  fun _ h => not_isAlmostComplexPath_mulStructure_two ((isAlmostComplexFamily_const_iff _).1 h.1)

/-- Non-example. For every `t₀` the family that is multiplication by `i` for the times `t ≤ t₀` and
by `-i` for `t > t₀` is a smooth path of almost complex structures at each time, but it jumps, so
it is no smooth family and not even constant disks are members. -/
theorem const_notMem_continuationModuli_jump (t₀ : ℝ) :
    (∀ t : ℝ, IsAlmostComplexPath 𝓘(ℝ, ℂ) (X := ℂ)
        fun s => scalarFamily (if t₀ < t then -I else I) s t) ∧
      ∀ φ : WhitneyClass (univ : Set ℂ) univ 0 0,
        ContinuousMap.const (closedBall (0 : ℂ) 1) (0 : ℂ) ∉ continuationModuli 𝓘(ℝ, ℂ)
          (fun s t => scalarFamily (if t₀ < t then -I else I) s t) univ univ 0 0 φ := by
  refine ⟨fun t => isAlmostComplexPath_mulStructure (by split_ifs <;> simp), fun φ h => ?_⟩
  have hsnd : Continuous fun x : TangentBundle 𝓘(ℝ, ℂ) ℂ => (x.2 : ℂ) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℂ 𝓘(ℝ, ℂ)).continuous
  have hγ : Continuous fun t : ℝ =>
      (((0, t + (t₀ - 1 / 2)), ⟨0, (1 : ℂ)⟩) : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
    (continuous_const.prodMk (continuous_id.add continuous_const)).prodMk continuous_const
  refine not_continuousOn_jump ((hsnd.comp_continuousOn
    (h.1.2.continuousOn.comp hγ.continuousOn fun t _ =>
      ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, mem_univ _⟩)).congr fun t _ => ?_)
  have ht : t₀ < t + (t₀ - 1 / 2) ↔ 1 / 2 < t := by constructor <;> intro h' <;> linarith
  refine Eq.trans ?_ (mul_one (if t₀ < t + (t₀ - 1 / 2) then -I else I)).symm
  simp only [ht]

/-- The structure of the plane with the matrix `(a, -(1 + a²); 1, -a)`. -/
noncomputable def shear (a : ℝ) : ℂ →L[ℝ] ℂ :=
  (a • reCLM - (1 + a ^ 2) • imCLM).smulRight (1 : ℂ) + (reCLM - a • imCLM).smulRight Complex.I

/-- The square of the sheared structure is `-1`. -/
theorem shear_shear (a : ℝ) (v : ℂ) : shear a (shear a v) = -v := by
  apply Complex.ext <;> simp [shear, -Complex.ofReal_pow] <;> ring

/-- The family that shears, at the time `t` and the point `p`, by an amount that is positive
exactly when `σ t > 0` and `Im p < 0`. -/
noncomputable def shearFamily (σ : ℝ) : ℝ → ℝ → ∀ p : ℂ,
    TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p :=
  fun _ t p => shear (expNegInvGlue (σ * t) * expNegInvGlue (-p.im))

/-- The family of the sheared structures by the amounts `f (s, t, p)`, for smooth `f`, is a
smooth family of almost complex structures. -/
theorem isAlmostComplexFamily_shear {f : (ℝ × ℝ) × ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsAlmostComplexFamily 𝓘(ℝ, ℂ) (X := ℂ) (fun s t p => shear (f ((s, t), p))) := by
  constructor
  · exact fun s _ t p v => shear_shear _ v
  · refine ContMDiff.contMDiffOn fun a => ?_
    let L : (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ := fun q => shear (f q)
    have hL : ContDiff ℝ ∞ L := by
      unfold L shear
      exact (((hf.smul contDiff_const).sub ((contDiff_const.add (hf.pow 2)).smul
        contDiff_const)).smulRight contDiff_const).add
          ((contDiff_const.sub (hf.smul contDiff_const)).smulRight contDiff_const)
    have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ).tangent) 𝓘(ℝ, ℂ) ∞
        (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, ℂ) ℂ => a.2.proj) :=
      (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ))).comp contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ).tangent) 𝓘(ℝ, ℂ) ∞
        (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, ℂ) ℂ => L (a.1, a.2.1) a.2.2) :=
      (hL.contMDiff.comp (contMDiff_fst.prodMk_space h1)).clm_apply
        ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)).comp contMDiff_snd)
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨h1.contMDiffAt, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact h2.contMDiffAt

/-- Smoothness.  For the structures that are sheared by `f t` at the time `t` the constant disk is a
member exactly when `f` is smooth. -/
theorem exists_const_mem_continuationModuli_shear_iff (f : ℝ → ℝ) :
    (∃ φ : WhitneyClass (univ : Set ℂ) univ 0 0,
      ContinuousMap.const (closedBall (0 : ℂ) 1) (0 : ℂ) ∈
        continuationModuli 𝓘(ℝ, ℂ) (fun _ t _ => shear (f t)) univ univ 0 0 φ) ↔
      ContDiff ℝ ∞ f := by
  constructor
  · rintro ⟨φ, ⟨-, hJ⟩, -⟩
    have hcurve : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ).tangent) ∞
        (fun t : ℝ => (((0, t), ⟨0, (1 : ℂ)⟩) : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, ℂ) ℂ)) :=
      ContMDiff.prodMk (contDiff_prodMk_right 0).contMDiff contMDiff_const
    have hvalue := (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)).comp_contMDiffOn
      (hJ.comp hcurve.contMDiffOn (s := univ) fun t _ => by simp)
    rw [← contDiffOn_univ]
    refine (reCLM.contDiff.comp_contDiffOn hvalue.contDiffOn).congr fun t _ => ?_
    change f t = (shear (f t) 1).re
    simp [shear]
  · intro hf
    have hw : IsWhitneyDisk univ univ (0 : ℂ) 0 (ContinuousMap.const (closedBall (0 : ℂ) 1) 0) := by
      simp [IsWhitneyDisk]
    refine ⟨Quot.mk _ ⟨_, hw⟩, isAlmostComplexFamily_shear (f := fun q => f q.1.2) (by fun_prop),
      hw, rfl, (isHolomorphicDisk_const (fun _ _ => 0) (0 : ℂ)).1, fun z _ => ?_⟩
    have hc : diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) (0 : ℂ)) = fun _ => 0 :=
      funext fun _ => by simp [diskExtension]
    rw [hc, mfderiv_const]
    exact (map_zero (shear (f (stripTime z)))).symm

/-- The structures sheared by a sign of `t` form a smooth family of almost complex structures. -/
theorem isAlmostComplexFamily_shearFamily (σ : ℝ) :
    IsAlmostComplexFamily 𝓘(ℝ, ℂ) (X := ℂ) (shearFamily σ) :=
  isAlmostComplexFamily_shear
    (f := fun q : (ℝ × ℝ) × ℂ => expNegInvGlue (σ * q.1.2) * expNegInvGlue (-q.2.im))
    ((expNegInvGlue.contDiff.comp (contDiff_const.mul (contDiff_snd.comp contDiff_fst))).mul
      (expNegInvGlue.contDiff.comp (imCLM.contDiff.comp contDiff_snd).neg))

/-- The family that shears, at the parameter `s` and the point `p`, by an amount that is
positive exactly when `s > 1/2` and `Re p < 0`. -/
noncomputable def sideFamily : ℝ → ℝ → ∀ p : ℂ,
    TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p :=
  fun s _ p => shear (expNegInvGlue (s - 1 / 2) * expNegInvGlue (-p.re))

/-- The equation at a point of the open disk, for the inclusion. -/
theorem incl_equation_iff (f : ℝ → ℝ → ℂ → ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension incl) z Complex.I =
        shear (f (stripCoordinate z) (stripTime z) (diskExtension incl z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension incl) z (1 : ℂ)) ↔
      f (stripCoordinate z) (stripTime z) z = 0 := by
  have hev : diskExtension incl =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw =>
      dif_pos (ball_subset_closedBall hw)
  rw [mfderiv_eq_fderiv, hev.fderiv_eq, fderiv_id, diskExtension_incl (ball_subset_closedBall hz)]
  change Complex.I = shear _ (1 : ℂ) ↔ _
  simp [Complex.ext_iff, shear, -Complex.ofReal_pow]

/-- Example. The inclusion of the disk is holomorphic for the family sheared only where `t > 0`
and `Im p < 0`, as these never meet along it. -/
theorem incl_mem_continuationModuli :
    ∃ φ : WhitneyClass {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} (-Complex.I)
        Complex.I,
      incl ∈ continuationModuli 𝓘(ℝ, ℂ) (shearFamily 1) _ _ _ _ φ := by
  refine ⟨Quot.mk _ ⟨incl, isWhitneyDisk_incl⟩, isAlmostComplexFamily_shearFamily 1,
    isWhitneyDisk_incl, rfl, ?_, fun z hz => ?_⟩
  · refine contMDiff_id.contMDiffOn.congr fun z hz => ?_
    exact dif_pos (ball_subset_closedBall hz)
  · refine (incl_equation_iff
      (fun _ t p => expNegInvGlue (1 * t) * expNegInvGlue (-p.im)) hz).2 (mul_eq_zero.2 ?_)
    rw [one_mul]
    rcases le_or_gt 0 z.im with h | h
    · exact Or.inr (expNegInvGlue.zero_of_nonpos (neg_nonpos.2 h))
    · exact Or.inl (expNegInvGlue.zero_of_nonpos (stripTime_neg (mem_ball_zero_iff.1 hz) h).le)

/-- Non-example. It is not holomorphic for the family sheared where `t < 0` and `Im p < 0`:
at `-i / 2` both hold. -/
theorem incl_notMem_continuationModuli :
    ∀ φ : WhitneyClass {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} (-Complex.I)
        Complex.I,
      incl ∉ continuationModuli 𝓘(ℝ, ℂ) (shearFamily (-1)) _ _ _ _ φ := by
  rintro φ ⟨-, -, -, -, h⟩
  have hn : ‖-(Complex.I / 2)‖ < 1 := by norm_num
  have hz : -(Complex.I / 2) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hn
  have him : (-(Complex.I / 2)).im < 0 := by norm_num
  have h0 := (incl_equation_iff
    (fun _ t p => expNegInvGlue (-1 * t) * expNegInvGlue (-p.im)) hz).1 (h _ hz)
  refine (mul_pos (expNegInvGlue.pos_of_pos ?_) (expNegInvGlue.pos_of_pos ?_)).ne' h0
  · linarith [stripTime_neg hn him]
  · linarith

/-- Example. The inclusion of the disk is holomorphic for the family sheared only where `s > 1/2`
and `Re p < 0`: the side `s = 1` of the strip is the one of non-negative real part. -/
theorem incl_mem_continuationModuli_sideFamily :
    ∃ φ : WhitneyClass {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} (-Complex.I)
        Complex.I,
      incl ∈ continuationModuli 𝓘(ℝ, ℂ) sideFamily _ _ _ _ φ := by
  refine ⟨Quot.mk _ ⟨incl, isWhitneyDisk_incl⟩,
    isAlmostComplexFamily_shear
      (f := fun q : (ℝ × ℝ) × ℂ => expNegInvGlue (q.1.1 - 1 / 2) * expNegInvGlue (-q.2.re))
      ((expNegInvGlue.contDiff.comp ((contDiff_fst.comp contDiff_fst).sub contDiff_const)).mul
        (expNegInvGlue.contDiff.comp (reCLM.contDiff.comp contDiff_snd).neg)),
    isWhitneyDisk_incl, rfl, ?_, fun z hz => ?_⟩
  · refine contMDiff_id.contMDiffOn.congr fun z hz => ?_
    exact dif_pos (ball_subset_closedBall hz)
  · refine (incl_equation_iff
      (fun s _ p => expNegInvGlue (s - 1 / 2) * expNegInvGlue (-p.re)) hz).2 (mul_eq_zero.2 ?_)
    rcases le_or_gt 0 z.re with h | h
    · exact Or.inr (expNegInvGlue.zero_of_nonpos (neg_nonpos.2 h))
    · refine Or.inl (expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ?_))
      have hne : 1 - Complex.I * z ≠ 0 :=
        one_sub_I_mul_ne_zero fun h' => by simp [h'] at hz
      have hre : 0 ≤ (halfPlanePoint z).re := by
        rw [re_halfPlanePoint]
        exact div_nonneg (by linarith) (normSq_nonneg _)
      rw [stripCoordinate, div_le_iff₀ Real.pi_pos, one_div_mul_eq_div]
      exact (le_abs_self _).trans (abs_arg_le_pi_div_two_iff.2 hre)

end Plane

end ContinuationSanity

end FloerAnalysis
