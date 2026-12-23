/-
A smooth complex function that cuts out a knot of the 3-sphere with winding number one.
-/
import Canon.Lemmas.Knot.ComplementCircleMap
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Topology.CircleLift
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Homotopy.Lifting

/-!
# A defining function of a knot

A knot `K` of the 3-sphere is the zero set on the sphere of a smooth function `g : ℝ⁴ → ℂ` which
in a tube around the knot is `g (T (t, w)) = w e^{ikt}` near the core and whose phase winds once
along the meridians.  The roots of `g` of a given order make the cyclic branched covers.

The phase is the circle-valued map `u` of `Knot.Link.exists_circle_map_complement`: in the tube
it is the angle of `w e^{ikt}` plus a real function, which is cut off near the core.

* `Knot.Tube.exists_contMDiff_extend`: periodic functions on a tube define functions on the
  manifold.
* `Knot.Link.map_meridian_eq_of_tube`: the winding number of one meridian is that of all.
* `Knot.Link.exists_definingFunction`: the function `g`.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Knot

/-- **The model on the tube.**  A smooth real function on `ℝ × ℂ` that grows by `2π` along
`2πi` and by `2πk` along `2π` gives a periodic smooth function that is `w e^{ikt}` for
`‖w‖ < 1/2` and the exponential of the function at `log w` for `1 ≤ ‖w‖`. -/
theorem exists_periodic_model {φ : ℝ × ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) {k : ℤ}
    (ht : ∀ t z, φ (t + 2 * π, z) = φ (t, z) + 2 * π * k)
    (hz : ∀ t z, φ (t, z + 2 * π * Complex.I) = φ (t, z) + 2 * π) :
    ∃ G : ℝ × ℂ → ℂ, ContDiff ℝ ∞ G ∧ (∀ t w, G (t + 2 * π, w) = G (t, w)) ∧
      (∀ t w, G (t, w) = 0 ↔ w = 0) ∧
      (∀ t w, ‖w‖ < 1 / 2 → G (t, w) = w * Complex.exp (k * t * Complex.I)) ∧
      ∀ t w, 1 ≤ ‖w‖ → G (t, w) = (Circle.exp (φ (t, Complex.log w)) : ℂ) := by
  -- the periodic part
  set ψ : ℝ × ℂ → ℝ := fun q => φ q - q.2.im - k * q.1 with hψ
  have hψs : ContDiff ℝ ∞ ψ :=
    (hφ.sub (Complex.imCLM.contDiff.comp contDiff_snd)).sub (contDiff_const.mul contDiff_fst)
  have hψt : ∀ t z, ψ (t + 2 * π, z) = ψ (t, z) := by
    intro t z
    simp only [hψ, ht]
    ring
  have hψz : ∀ t z (m : ℤ), ψ (t, z + m * (2 * π * Complex.I)) = ψ (t, z) := by
    intro t z m
    have hp : Function.Periodic (fun z => ψ (t, z)) (2 * π * Complex.I) := fun z => by
      simp only [hψ, hz, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    exact hp.int_mul m z
  -- it descends along the exponential
  have hdesc : ∀ t (w : ℂ), w ≠ 0 →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ψ (q.1, Complex.log q.2)) (t, w) := by
    intro t w hw
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ψ (q.1, Complex.log (q.2 / w) + Complex.log w))
        (t, w) := by
      refine hψs.contDiffAt.comp _ (contDiffAt_fst.prodMk (ContDiffAt.add ?_ contDiffAt_const))
      refine ContDiffAt.comp (t, w) ((Complex.contDiffAt_log ?_).restrict_scalars ℝ)
        (contDiffAt_snd.div_const w)
      simp [div_self hw]
    refine h1.congr_of_eventuallyEq ?_
    have hne : ∀ᶠ q in 𝓝 (t, w), q.2 ≠ 0 := continuousAt_snd.eventually_ne hw
    filter_upwards [hne] with q hq
    have : Complex.exp (Complex.log q.2) = Complex.exp (Complex.log (q.2 / w) + Complex.log w) := by
      rw [Complex.exp_add, Complex.exp_log hq, Complex.exp_log (div_ne_zero hq hw),
        Complex.exp_log hw, div_mul_cancel₀ _ hw]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
    show ψ (q.1, Complex.log q.2) = _
    rw [hm, hψz]
  let χ : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set A : ℂ → ℝ := fun w => χ w * ‖w‖ + (1 - χ w) with hA
  set G : ℝ × ℂ → ℂ := fun q => (A q.2 : ℂ) * (q.2 / (‖q.2‖ : ℂ)) *
    Complex.exp (((k * q.1 + (1 - χ q.2) * ψ (q.1, Complex.log q.2) : ℝ) : ℂ) * Complex.I) with hG
  have hsmall : ∀ t w, ‖w‖ < 1 / 2 → G (t, w) = w * Complex.exp (k * t * Complex.I) := by
    intro t w hw
    have h1 : χ w = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw.le)
    simp only [hG, hA, h1]
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · have : (‖w‖ : ℂ) ≠ 0 := by simpa using hw0
      push_cast
      simp only [sub_self, zero_mul, add_zero, one_mul]
      field_simp
  have hApos : ∀ w : ℂ, w ≠ 0 → 0 < A w := by
    intro w hw
    have h0 : 0 ≤ χ w := χ.nonneg
    have h1 : χ w ≤ 1 := χ.le_one
    have := norm_pos_iff.2 hw
    simp only [hA]
    rcases h0.lt_or_eq with h | h
    · nlinarith
    · rw [← h]; norm_num
  refine ⟨G, contDiff_iff_contDiffAt.2 ?_, fun t w => ?_, fun t w => ?_, hsmall, fun t w hw => ?_⟩
  · rintro ⟨t, w⟩
    by_cases hw : w = 0
    · subst hw
      have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.2 * Complex.exp (k * q.1 * Complex.I))
          (t, 0) := contDiffAt_snd.mul ((contDiffAt_const.mul
            (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst)).mul
              contDiffAt_const).cexp
      refine h1.congr_of_eventuallyEq ?_
      have hn : ∀ᶠ q : ℝ × ℂ in 𝓝 (t, 0), ‖q.2‖ < 1 / 2 :=
        (continuous_norm.comp continuous_snd).continuousAt.eventually (gt_mem_nhds (by simp))
      filter_upwards [hn] with q hq
      exact hsmall q.1 q.2 hq
    · have hn : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖) (t, w) :=
        (contDiffAt_norm ℝ hw).comp _ contDiffAt_snd
      have hχ : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => χ q.2) (t, w) :=
        χ.contDiff.contDiffAt.comp _ contDiffAt_snd
      have hAs : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => A q.2) (t, w) :=
        (hχ.mul hn).add (contDiffAt_const.sub hχ)
      refine ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hAs).mul (contDiffAt_snd.mul
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hn).inv (by simpa using hw)))).mul
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((contDiffAt_const.mul contDiffAt_fst).add
          ((contDiffAt_const.sub hχ).mul (hdesc t w hw)))).mul contDiffAt_const).cexp
  · simp only [hG, hψt]
    have : ((k * (t + 2 * π) + (1 - χ w) * ψ (t, Complex.log w) : ℝ) : ℂ) * Complex.I =
        ((k * t + (1 - χ w) * ψ (t, Complex.log w) : ℝ) : ℂ) * Complex.I +
          k * (2 * π * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · refine ⟨fun h => by_contra fun hw => ?_, fun h => by subst h; simp [hG]⟩
    refine mul_ne_zero (mul_ne_zero ?_ (div_ne_zero hw (by simpa using hw)))
      (Complex.exp_ne_zero _) h
    exact_mod_cast (hApos w hw).ne'
  · have h0 : χ w = 0 := χ.zero_of_le_dist (by simpa using hw)
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw; linarith
    have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using hw0
    have hpol : w / (‖w‖ : ℂ) = Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
      rw [div_eq_iff hn, mul_comm, Complex.norm_mul_exp_arg_mul_I]
    simp only [hG, hA, h0, hψ, hpol, Circle.coe_exp, Complex.log_im]
    simp only [zero_mul, sub_zero, zero_add, Complex.ofReal_one, one_mul]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

namespace Tube

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- **Functions on a tube.**  A periodic smooth function on the parameters of a tube, equal for
`1 ≤ ‖w‖` to a function `f` that is smooth off the core, gives a smooth function on the
manifold. -/
theorem exists_contMDiff_extend (T : Tube L) (i : Fin n) {G : ℝ × ℂ → ℂ} (hG : ContDiff ℝ ∞ G)
    (hper : ∀ t w, G (t + 2 * π, w) = G (t, w)) {f : M → ℂ}
    (hf : ∀ x, x ∉ range (fun t => L i t) → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f x)
    (hfG : ∀ t w, 1 ≤ ‖w‖ → f (T i (t, w)) = G (t, w)) :
    ∃ h : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ h ∧ (∀ t w, h (T i (t, w)) = G (t, w)) ∧
      ∀ x, x ∉ range (T i) → h x = f x := by
  classical
  let h : M → ℂ := fun x => if hx : x ∈ range (T i) then G hx.choose else f x
  have hT : ∀ t w, h (T i (t, w)) = G (t, w) := by
    intro t w
    have hx : T i (t, w) ∈ range (T i) := mem_range_self _
    simp only [h, dif_pos hx]
    generalize hq : hx.choose = q
    have hspec : T i q = T i (t, w) := hq ▸ hx.choose_spec
    obtain ⟨-, hw, m, hm⟩ := T.injective (s := q.1) (w := q.2) hspec
    have hp : Function.Periodic (fun s => G (s, w)) (2 * π) := fun s => hper s w
    calc G q = G (t + m * (2 * π), w) := by rw [← hm, add_sub_cancel, ← hw]
      _ = G (t, w) := hp.int_mul m t
  refine ⟨h, fun x => ?_, hT, fun x hx => by simp only [h, dif_neg hx]⟩
  by_cases hx : x ∈ range (T i)
  · obtain ⟨p, rfl⟩ := hx
    refine Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) ((T.contMDiff_self i) p)
      (T.mfderiv_self_bijective i p) hG.contMDiff.contMDiffAt
      (Eventually.of_forall fun q => hT q.1 q.2)
  · -- off the tube
    have hC : IsCompact (T i '' (univ ×ˢ closedBall (0 : ℂ) 1)) := by
      have : T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
          T i '' (Icc 0 (2 * π) ×ˢ closedBall (0 : ℂ) 1) := by
        refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
        rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
        have hp : Function.Periodic (fun s => T i (s, w)) (2 * π) := fun s => T.periodic i s w
        obtain ⟨s, hs, hts⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
        exact ⟨(s, w), ⟨Ico_subset_Icc_self hs, hw⟩, hts.symm⟩
      rw [this]
      exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image (T.continuous i)
    have hxC : x ∉ T i '' (univ ×ˢ closedBall (0 : ℂ) 1) := fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩
    refine (hf x fun ⟨t, ht⟩ => hx ⟨(t, 0), (T.core i t).trans ht⟩).congr_of_eventuallyEq ?_
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hxC] with y hy
    by_cases hyr : y ∈ range (T i)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hyr
      rw [hT, hfG t w]
      by_contra hlt
      exact hy ⟨(t, w), ⟨mem_univ _, by simpa using (not_le.1 hlt).le⟩, rfl⟩
    · simp only [h, dif_neg hyr]

end Tube

/-- A smooth function on the 3-sphere extends to a smooth function on `ℝ⁴`. -/
theorem exists_contDiff_extend_sphere {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → ℂ, ContDiff ℝ ∞ g ∧
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, g x = f x := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨x₁⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let π₀ : U → EuclideanSpace ℝ (Fin 4) := fun x => ‖(x : EuclideanSpace ℝ (Fin 4))‖⁻¹ • x.1
  have hπmem : ∀ x : U, π₀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x => by
    simp [π₀, norm_smul, (show (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 from x.2)]
  have hπs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ π₀ :=
    fun x => contMDiffAt_subtype_iff.2 (((contDiffAt_norm ℝ
      (show (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 from x.2)).inv
        (norm_ne_zero_iff.2 x.2)).smul contDiffAt_id).contMDiffAt
  let P : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x =>
    if hx : x ∈ U then ⟨π₀ ⟨x, hx⟩, hπmem _⟩ else x₁
  have hP : ∀ x : U, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 3) ∞ P x.1 := fun x => by
    refine contMDiffAt_subtype_iff.1 ?_
    refine ((hπs.codRestrict_sphere hπmem) x).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    simp [P, Set.codRestrict, y.2]
  refine ⟨fun x => Real.smoothTransition (4 * ‖x‖ ^ 2 - 1) • f (P x),
    contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_⟩
  · by_cases hx : x = 0
    · subst hx
      refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 4))
        (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      rw [mem_ball_zero_iff] at hy
      rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y]), zero_smul]
    · exact (Real.smoothTransition.contDiffAt.comp x (((contDiff_const.mul
        (contDiff_norm_sq ℝ)).sub contDiff_const).contDiffAt)).smul
        ((hf.contMDiffAt.comp x (hP ⟨x, hx⟩)).contDiffAt)
  · have hn : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hxU : (x : EuclideanSpace ℝ (Fin 4)) ∈ U := fun h => by
      rw [Set.mem_singleton_iff.1 h, norm_zero] at hn
      exact zero_ne_one hn
    have hPx : P x = x := by simp [P, dif_pos hxU, π₀, hn]
    show Real.smoothTransition _ • f (P x) = f x
    rw [hPx, Real.smoothTransition.one_of_one_le (by rw [hn]; norm_num), one_smul]

namespace Link

/-- A circle-valued map on a knot complement that winds once along the meridian of one oriented
tube winds once along every meridian. -/
theorem map_meridian_eq_of_tube (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (u : C(↥K.complement, Circle)) (T : Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hu : Circle.fundamentalGroupEquiv (u (T.basePoint 0))
      (FundamentalGroup.map u (T.basePoint 0) (T.meridianClass 0)) = Multiplicative.ofAdd 1)
    (x : K.complement) (g : FundamentalGroup K.complement x) (hg : K.IsMeridian 0 g) :
    Circle.fundamentalGroupEquiv (u x) (FundamentalGroup.map u x g) = Multiplicative.ofAdd 1 := by
  have hpc := K.pathConnectedSpace_complement_sphere
  obtain ⟨ψ, -, hψk, hψm⟩ := K.exists_monoidHom_meridian x
  let g₁ : FundamentalGroup K.complement x :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath (hpc.somePath (T.basePoint 0) x)
      (T.meridianClass 0)
  have hg₁ : K.IsMeridian 0 g₁ := ⟨T, hT, _, rfl⟩
  let w : FundamentalGroup K.complement x →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (u x)).toMonoidHom.comp (FundamentalGroup.map u x)
  have hker : ψ.ker ≤ w.ker := hψk ▸ Abelianization.commutator_subset_ker w
  have h1 : g₁⁻¹ * g ∈ ψ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hψm 0 g hg, hψm 0 g₁ hg₁, inv_mul_cancel]
  have h2 := MonoidHom.mem_ker.1 (hker h1)
  rw [map_mul, map_inv, inv_mul_eq_one] at h2
  show w g = _
  rw [← h2, ← hu]
  show Circle.fundamentalGroupEquiv (u x) (FundamentalGroup.map u x g₁) = _
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    Circle.fundamentalGroupEquiv_mulEquivOfPath]

/-- **A defining function of a knot.**  The knot `K` is the zero set on the sphere of a smooth
`g : ℝ⁴ → ℂ`, which near the core of an oriented tube is `g (T (t, w)) = w e^{ikt}` and whose
phase winds once along every meridian. -/
theorem exists_definingFunction (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (g : EuclideanSpace ℝ (Fin 4) → ℂ) (T : Tube K) (k : ℤ) (u : C(↥K.complement, Circle)),
      ContDiff ℝ ∞ g ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, g x = 0 ↔ x ∈ K.carrier) ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ t w, ‖w‖ < 1 / 2 →
        g (T 0 (t, w) : EuclideanSpace ℝ (Fin 4)) = w * Complex.exp (k * t * Complex.I)) ∧
      (∀ x : K.complement, (u x : ℂ) =
        g (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) /
          ‖g (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)‖) ∧
      ∀ (x : K.complement) (γ : FundamentalGroup K.complement x), K.IsMeridian 0 γ →
        Circle.fundamentalGroupEquiv (u x) (FundamentalGroup.map u x γ) =
          Multiplicative.ofAdd 1 := by
  classical
  obtain ⟨u₀, hu₀, hu₀m⟩ := K.exists_circle_map_complement
  obtain ⟨T, -, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  have hmem : ∀ q : ℝ × ℂ, T 0 (q.1, Complex.exp q.2) ∈ K.complement := fun q =>
    T.mem_complement 0 q.1 (Complex.exp_ne_zero _)
  let f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun x =>
    if hx : x ∈ K.complement then (u₀ ⟨x, hx⟩ : ℂ) else 0
  have hfu : ∀ x : K.complement, f x.1 = (u₀ x : ℂ) := fun x => dif_pos x.2
  have hfs : ∀ x : K.complement, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f x.1 := fun x =>
    contMDiffAt_subtype_iff.1 ((hu₀ x).congr_of_eventuallyEq (Eventually.of_forall hfu))
  -- the lift on the tube
  let c : ℝ × ℂ → Circle := fun q => u₀ ⟨_, hmem q⟩
  have hc : ContDiff ℝ ∞ fun q => (c q : ℂ) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × ℂ => f (T 0 (q.1, Complex.exp q.2)) :=
      fun q => (hfs ⟨_, hmem q⟩).comp q (((T.contMDiff_self 0) _).comp q
        (contDiff_fst.prodMk
          ((Complex.contDiff_exp (𝕜 := ℝ)).comp contDiff_snd)).contMDiff.contMDiffAt)
    simpa only [c, hfu ⟨_, hmem _⟩] using h1.contDiff
  obtain ⟨φ, hφ, hφc⟩ := Circle.exists_contDiff_lift hc
  have hv : ∀ v : ℝ × ℂ, (∀ q : ℝ × ℂ,
      T 0 ((q + v).1, Complex.exp (q + v).2) = T 0 (q.1, Complex.exp q.2)) →
      ∀ q, φ (q + v) = φ q + (φ v - φ 0) ∧ ∃ m : ℤ, φ v - φ 0 = 2 * π * m := by
    intro v hv q
    have h : ∀ x, Circle.exp (φ (x + v)) = Circle.exp (φ x) := fun x => by
      rw [hφc, hφc]
      exact congrArg u₀ (Subtype.ext (hv x))
    refine ⟨Circle.lift_add_eq hφ.continuous h q, ?_⟩
    have h0 := h 0
    rw [zero_add] at h0
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h0
    exact ⟨m, by rw [hm]; ring⟩
  have hper1 : ∀ q : ℝ × ℂ, T 0 ((q + (2 * π, 0)).1, Complex.exp (q + (2 * π, 0)).2) =
      T 0 (q.1, Complex.exp q.2) := fun q => by
    simp [T.periodic]
  have hper2 : ∀ q : ℝ × ℂ, T 0 ((q + ((0 : ℝ), 2 * π * Complex.I)).1,
      Complex.exp (q + ((0 : ℝ), 2 * π * Complex.I)).2) = T 0 (q.1, Complex.exp q.2) := fun q => by
    simp [Complex.exp_add]
  obtain ⟨k, hk⟩ := (hv _ hper1 0).2
  obtain ⟨a, ha⟩ := (hv _ hper2 0).2
  -- the winding number along the meridian
  let Γ : C(unitInterval, ℝ) := ⟨fun s => φ (0, (2 * π * (s : ℝ) : ℂ) * Complex.I),
    hφ.continuous.comp (by fun_prop)⟩
  have hΓ : ∀ s : unitInterval, Circle.exp (Γ s) = u₀ (T.torusLoop 0 1 0 s) := fun s => by
    show Circle.exp (φ _) = _
    rw [hφc]
    refine congrArg u₀ (Subtype.ext ?_)
    simp [Tube.torusLoop]
  have hΓd : Γ 1 - Γ 0 = φ (0, 2 * π * Complex.I) - φ 0 := by
    simp [Γ, Prod.mk_zero_zero]
  have key := fun m : ℤ => Circle.fundamentalGroupEquiv_apply_eq_iff
    ((T.torusLoop 0 1 0).map u₀.continuous) Γ hΓ m
  have hm : Circle.fundamentalGroupEquiv (u₀ (T.basePoint 0))
      (FundamentalGroup.map u₀ (T.basePoint 0) (T.meridianClass 0)) = Multiplicative.ofAdd 1 :=
    hu₀m _ _ ⟨T, ho, Path.refl _,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
  have h1 : Γ 1 - Γ 0 = 2 * π * 1 := by
    rw [(key 1).1 hm]
    push_cast
    ring
  have ha1 : φ (0, 2 * π * Complex.I) - φ 0 = 2 * π := by rw [← hΓd, h1, mul_one]
  obtain ⟨G, hG, hGper, hG0, hGsmall, hGbig⟩ := exists_periodic_model hφ (k := k)
    (fun t z => by simpa [hk] using (hv _ hper1 (t, z)).1)
    (fun t z => by simpa [ha1] using (hv _ hper2 (t, z)).1)
  have hfG : ∀ t w, 1 ≤ ‖w‖ → f (T 0 (t, w)) = G (t, w) := by
    intro t w hw
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw; linarith
    have := hfu ⟨_, hmem (t, Complex.log w)⟩
    simp only [Complex.exp_log hw0] at this
    rw [hGbig t w hw, hφc, this]
    simp only [c, Complex.exp_log hw0]
  have hrange : ∀ x, x ∉ range (fun t => K 0 t) → x ∈ K.complement := fun x hx => by
    rw [K.mem_complement]
    intro i t ht
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact hx ⟨t, ht⟩
  obtain ⟨gS, hgS, hgT, hgoff⟩ := T.exists_contMDiff_extend 0 hG hGper
    (fun x hx => hfs ⟨x, hrange x hx⟩) hfG
  have hzero : ∀ x, gS x = 0 ↔ x ∈ K.carrier := by
    intro x
    have hcar : x ∈ K.carrier ↔ ∃ t, K 0 t = x := by simp [Link.carrier]
    rw [hcar]
    by_cases hx : x ∈ range (T 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hx
      rw [hgT, hG0]
      refine ⟨fun h => ⟨t, by rw [h, T.core]⟩, ?_⟩
      rintro ⟨s, hs⟩
      rw [← T.core] at hs
      exact (T.disc_eq_of_apply_eq hs).symm
    · have hnot : ¬ ∃ t, K 0 t = x := fun ⟨t, ht⟩ => hx ⟨(t, 0), (T.core 0 t).trans ht⟩
      rw [hgoff x hx, hfu ⟨x, hrange x hnot⟩]
      exact iff_of_false (Circle.coe_ne_zero _) hnot
  obtain ⟨g, hg, hgx⟩ := exists_contDiff_extend_sphere hgS
  have hne : ∀ x : K.complement, g (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ 0 := by
    intro x h
    rw [hgx, hzero] at h
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    exact (K.mem_complement x.1).1 x.2 i t ht
  have hcontg : Continuous fun x : K.complement =>
      g (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    hg.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  let u : C(↥K.complement, Circle) :=
    ⟨fun x => ⟨g (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) /
        ‖g (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)‖,
      mem_sphere_zero_iff_norm.2 (by simp [hne x])⟩,
    (hcontg.div (Complex.continuous_ofReal.comp hcontg.norm)
      fun x => by simpa using hne x).subtype_mk _⟩
  refine ⟨g, T, k, u, hg, fun x => by rw [hgx, hzero], ho,
    fun t w hw => by rw [hgx, hgT, hGsmall t w hw], fun x => rfl,
    K.map_meridian_eq_of_tube u T ho ?_⟩
  have hagree : ∀ s, u (T.torusLoop 0 1 0 s) = u₀ (T.torusLoop 0 1 0 s) := fun s => by
    apply Subtype.ext
    have h2 : g ((T.torusLoop 0 1 0 s).1 : EuclideanSpace ℝ (Fin 4)) =
        (u₀ (T.torusLoop 0 1 0 s) : ℂ) := by
      rw [hgx, ← hfu]
      show gS (T 0 _) = f (T 0 _)
      rw [hgT, hfG _ _ (by simp [Complex.norm_exp])]
    exact (congrArg (fun z : ℂ => z / (‖z‖ : ℂ)) h2).trans
      (by rw [Circle.norm_coe, Complex.ofReal_one, div_one])
  exact (Circle.fundamentalGroupEquiv_apply_eq_iff ((T.torusLoop 0 1 0).map u.continuous) Γ
    (fun s => (hΓ s).trans (hagree s).symm) 1).2 (by push_cast; linarith)

end Link

end Knot
