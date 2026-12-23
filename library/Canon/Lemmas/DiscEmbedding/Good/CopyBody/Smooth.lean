/-
The coordinates of the caps are local diffeomorphisms.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Coincidences
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The coordinates of caps are local diffeomorphisms

Across the band of a cap the fibres change smoothly, by linear turns and by increasing changes of
one coordinate, so the coordinates of the cap are local diffeomorphisms near the whole disc.

## Main results

* `DiscEmbedding.isLocalDiffeomorphAt_capBandMap`: the change of coordinates.
* `DiscEmbedding.CappedBody.Radii.isLocalDiffeomorphAt_capMap`.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

theorem contDiffAt_offInv {a : ℝ} (ha : |a| < 1 / 4) : ContDiffAt ℝ ∞ offInv a :=
  (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := (0 : ℝ)) (r := 1 / 4)).contDiffAt
    (isOpen_ball.mem_nhds (by simpa using ha))

/-- The squeeze is undone increasingly, with positive speed. -/
theorem exists_hasDerivAt_offInv {a : ℝ} (ha : |a| < 1 / 4) :
    ∃ c > 0, HasDerivAt offInv c a := by
  have hd : DifferentiableAt ℝ offInv a := (contDiffAt_offInv ha).differentiableAt (by simp)
  have hmem : Ioo (-(1 / 4 : ℝ)) (1 / 4) ∈ 𝓝 a := Ioo_mem_nhds (abs_lt.1 ha).1 (abs_lt.1 ha).2
  have h0 : 0 ≤ deriv offInv a := by
    rw [← derivWithin_of_mem_nhds hmem]
    exact strictMonoOn_offInv.monotoneOn.derivWithin_nonneg
  refine ⟨deriv offInv a, h0.lt_of_ne fun h => ?_, hd.hasDerivAt⟩
  have hu := ((OpenPartialHomeomorph.contDiff_univBall (c := (0 : ℝ)) (r := 1 / 4)
    (n := 1)).differentiable (by simp) (offInv a)).hasDerivAt
  have he : (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) ∘ offInv) =ᶠ[𝓝 a] id := by
    filter_upwards [hmem] with b hb
    exact univBall_offInv (abs_lt.2 hb)
  have h1 := ((hu.comp a hd.hasDerivAt).congr_of_eventuallyEq he.symm).unique (hasDerivAt_id a)
  rw [← h, mul_zero] at h1
  exact zero_ne_one h1

/-- The change of coordinates across the band of width `b`. -/
def capBandMap (turn : Bool) (b : ℝ) (u : ℂ × ℂ) : ℂ × ℂ :=
  (u.1, bandFibre turn (collarLevel b u.1) u.2)

variable {turn : Bool} {b : ℝ} {u : ℂ × ℂ}

theorem contDiffAt_collarLevel (hb : 0 < b) (hb' : b ≤ 1 / 4) (x : ℂ) :
    ContDiffAt ℝ ∞ (collarLevel b) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 - 2 * b by linarith)] with y hy
    exact collarLevel_eq_one hb (mem_ball_zero_iff.1 hy).le
  · exact Real.smoothTransition.contDiff.contDiffAt.comp x
      (((contDiffAt_const.sub (contDiffAt_norm ℝ hx)).sub contDiffAt_const).div_const b)

theorem contDiffAt_capBandMap (hb : 0 < b) (hb' : b ≤ 1 / 4) (hu : |u.2.re| < 1 / 4) :
    ContDiffAt ℝ ∞ (capBandMap turn b) u := by
  have hl : ContDiffAt ℝ ∞ (fun v : ℂ × ℂ => collarLevel b v.1) u :=
    (contDiffAt_collarLevel hb hb' u.1).comp u contDiffAt_fst
  have hre : ContDiffAt ℝ ∞ (fun v : ℂ × ℂ => v.2.re) u :=
    reCLM.contDiff.contDiffAt.comp u contDiffAt_snd
  have him : ContDiffAt ℝ ∞ (fun v : ℂ × ℂ => v.2.im) u :=
    imCLM.contDiff.contDiffAt.comp u contDiffAt_snd
  have hcast : ∀ {f : ℂ × ℂ → ℝ}, ContDiffAt ℝ ∞ f u →
      ContDiffAt ℝ ∞ (fun v => (f v : ℂ)) u :=
    fun hf => ofRealCLM.contDiff.contDiffAt.comp u hf
  unfold capBandMap bandFibre
  simp only [Complex.mk_eq_add_mul_I]
  refine contDiffAt_fst.prodMk (ContDiffAt.mul ?_ (ContDiffAt.add (hcast ?_)
    ((hcast him).mul contDiffAt_const)))
  · refine Complex.contDiff_exp.contDiffAt.comp u ((hcast ?_).mul contDiffAt_const)
    cases turn
    · exact contDiffAt_const
    · exact contDiffAt_const.mul (contDiffAt_const.sub hl)
  · exact ((contDiffAt_const.sub hl).mul ((contDiffAt_offInv hu).comp u hre)).add (hl.mul hre)

/-- At each level the fibre coordinate has injective differential. -/
theorem exists_hasFDerivAt_bandFibre {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (hw : |w.re| < 1 / 4) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (bandFibre turn l) L w ∧ ∀ v, L v = 0 → v = 0 := by
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_offInv hw
  set e : ℂ := exp ((if turn then Real.pi * (1 - l) else 0 : ℝ) * I)
  set K : ℂ →L[ℝ] ℂ := ofRealCLM.comp (((1 - l) * c + l) • reCLM) + I • ofRealCLM.comp imCLM
  have h : HasFDerivAt (fun z : ℂ => ((1 - l) * offInv z.re + l * z.re : ℝ) + (z.im : ℂ) * I)
      K w := by
    have h1 : HasFDerivAt (fun z : ℂ => (1 - l) * offInv z.re + l * z.re)
        (((1 - l) * c + l) • reCLM) w :=
      ((hd.const_mul (1 - l)).add ((hasDerivAt_id w.re).const_mul l)).comp_hasFDerivAt w
        reCLM.hasFDerivAt |>.congr_fderiv (by ext; simp)
    refine ((ofRealCLM.hasFDerivAt.comp w h1).add
      ((ofRealCLM.hasFDerivAt.comp w imCLM.hasFDerivAt).mul_const I)).congr_fderiv ?_
    rfl
  refine ⟨e • K, ?_, fun v hv => ?_⟩
  · have he := h.const_smul e
    exact he.congr_of_eventuallyEq (Eventually.of_forall fun z => by
      simp [bandFibre, Complex.mk_eq_add_mul_I, e])
  · have hv' : K v = 0 := (smul_eq_zero.1 hv).resolve_left (exp_ne_zero _)
    have hpos : 0 < (1 - l) * c + l := by
      rcases eq_or_lt_of_le hl.1 with h0 | h0
      · rw [← h0]; linarith
      · nlinarith [hl.2]
    have hre := congrArg Complex.re hv'
    have him := congrArg Complex.im hv'
    simp [K] at hre him
    exact Complex.ext (hre.resolve_left hpos.ne') him

/-- The change of coordinates is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_capBandMap (hb : 0 < b) (hb' : b ≤ 1 / 4) (hu : |u.2.re| < 1 / 4) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (capBandMap turn b) u := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (((isOpen_lt (continuous_abs.comp (continuous_re.comp continuous_snd))
      continuous_const).eventually_mem hu).mono fun v hv =>
        (contDiffAt_capBandMap hb hb' hv).contMDiffAt) ?_
  have hd := ((contDiffAt_capBandMap (turn := turn) hb hb' hu).differentiableAt
    (by simp)).hasFDerivAt
  rw [mfderiv_eq_fderiv]
  set L := fderiv ℝ (capBandMap turn b) u
  obtain ⟨K, hK, hKinj⟩ := exists_hasFDerivAt_bandFibre (turn := turn)
    (collarLevel_mem b u.1) hu
  have hf : HasFDerivAt (fun v => (capBandMap turn b v).1)
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp L) u := hasFDerivAt_fst.comp u hd
  have hi : HasFDerivAt (fun w : ℂ => (u.1, w))
      ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ)) u.2 :=
    (hasFDerivAt_const (𝕜 := ℝ) u.1 u.2).prodMk (hasFDerivAt_id u.2)
  have hg : HasFDerivAt (fun w => (capBandMap turn b (u.1, w)).2)
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        (L.comp ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ)))) u.2 :=
    hasFDerivAt_snd.comp u.2 (HasFDerivAt.comp (g := capBandMap turn b) u.2 hd hi)
  have h1 : ∀ a, (L a).1 = a.1 := fun a =>
    congrArg (fun T : ℂ × ℂ →L[ℝ] ℂ => T a) (hf.unique (hasFDerivAt_fst (𝕜 := ℝ)))
  have h2 : ∀ w, (L (0, w)).2 = K w := fun w =>
    congrArg (fun T : ℂ →L[ℝ] ℂ => T w) (hg.unique hK)
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun a ha => ?_
    have ha1 : a.1 = 0 := by rw [← h1, ha]; rfl
    have ha0 : ((0 : ℂ), a.2) = a := Prod.ext ha1.symm rfl
    have ha2 : a.2 = 0 := hKinj _ (by rw [← h2, ha0, ha]; rfl)
    exact Prod.ext ha1 ha2
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)) hinj⟩

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]
  {κ : Type} {B : CappedBody J M κ} {R : B.Radii} {δ : ℝ}

/-- **The coordinates of a cap are local diffeomorphisms** near the whole disc. -/
theorem CappedBody.Radii.isLocalDiffeomorphAt_capMap (hs : R.IsSmall δ)
    (k : Σ c, B.ChildPair c × Bool) {u : ℂ × ℂ} (h₁ : ‖u.1‖ ≤ 1) (h₂ : squareNorm u.2 < δ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (R.capMap k) u := by
  have hz : capBandMap k.2.2 (B.capWidth k.1.2 k.2.2) u ∈
      ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) (B.cap k.1.2 k.2.2).radius :=
    ⟨mem_ball_zero_iff.2 (h₁.trans_lt one_lt_two), mem_ball_zero_iff.2
      ((hs.norm_bandFibre_le (collarLevel_mem _ _) h₂).trans_lt
        (by linarith [hs.le_cap k.1.2 k.2.2, hs.pos]))⟩
  exact IsLocalDiffeomorphAt.comp J M
    (isLocalDiffeomorphAt_capBandMap (B.capWidth_pos _ _) (min_le_left _ _)
      (((le_max_left _ _).trans_lt h₂).trans_le (by linarith [hs.le])))
    ((B.cap k.1.2 k.2.2).isLocalDiffeomorphAt_toFun (B.capIndex k) hz)

end DiscEmbedding
