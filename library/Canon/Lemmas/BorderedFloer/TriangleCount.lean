/-
The triangle with one chord is the only curve of its kind.
-/
import Canon.Lemmas.BorderedFloer.CurveLocalDegree
import Canon.Lemmas.BorderedFloer.CurveProjection
import Canon.Lemmas.BorderedFloer.EastInfinity
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.TriangleCurve
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.Kleinian.Uniformisation.JordanDomain
import Mathlib.Analysis.Complex.Schwarz

/-!
# The count of the triangle

For the complex structure of the torus the curves on `diagonalTorus` between the corners of the
triangle with the chord from the first point to the second are the translates of the triangle.
The domain near the puncture makes the surface projection a map of degree one onto the closed
triangle, and the strip projection is a map of degree one onto the strip.  Read in the disc they
differ by an automorphism fixing `1` and `-1`, which is a translation of the strip.

## Main results

* `BorderedFloer.TriangleCurve.exists_image_eq_translate`: uniqueness up to translation.
* `BorderedFloer.TriangleCurve.curveCount_triangle`: the count is one.
-/

noncomputable section

open Set Filter Metric HeegaardFloer HeegaardFloer.AngleTorus
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace BorderedFloer.TriangleCurve

open AnalyticDiagramTest Canon.Models Canon.Models.CayleyDisc DiscBranchedCover
open TrivialStrip (bottom top strip)

/-! ### The disc -/

/-- The squares of the norms in the Möbius transformation of the disc. -/
theorem mobius_normSq (a z : ℂ) :
    ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

/-- The Möbius transformation of a point of the disc keeps the disc and its closure. -/
theorem mobius_norm_le {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 ∧ ‖(z - a) / (1 - conj a * z)‖ ≤ 1 ∧
      (‖z‖ < 1 → ‖(z - a) / (1 - conj a * z)‖ < 1) := by
  have hne : 1 - conj a * z ≠ 0 := fun h => by
    have h1 : ‖conj a * z‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [norm_nonneg a, norm_nonneg z]
    rw [← sub_eq_zero.1 h, norm_one] at h1
    exact lt_irrefl 1 h1
  have hp : 0 < ‖1 - conj a * z‖ := norm_pos_iff.2 hne
  have ha' : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have key := mobius_normSq a z
  refine ⟨hne, ?_, fun hz' => ?_⟩
  · rw [norm_div, div_le_one hp, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    nlinarith [norm_nonneg z, mul_nonneg ha'.le (show (0 : ℝ) ≤ 1 - ‖z‖ ^ 2 by
      nlinarith [norm_nonneg z])]
  · rw [norm_div, div_lt_one hp, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    nlinarith [norm_nonneg z, mul_pos ha' (show (0 : ℝ) < 1 - ‖z‖ ^ 2 by
      nlinarith [norm_nonneg z])]

/-- The Möbius transformation by `-a` undoes that by `a`. -/
theorem mobius_mobius {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ((z - a) / (1 - conj a * z) - -a) / (1 - conj (-a) * ((z - a) / (1 - conj a * z))) = z := by
  have e1 := (mobius_norm_le ha hz).1
  have hs : 1 - conj a * a ≠ 0 := (mobius_norm_le ha ha.le).1
  have n1 : (z - a) / (1 - conj a * z) - -a = z * (1 - conj a * a) / (1 - conj a * z) := by
    rw [eq_div_iff e1, sub_mul, div_mul_cancel₀ _ e1]
    ring
  have n2 : 1 - conj (-a) * ((z - a) / (1 - conj a * z)) =
      (1 - conj a * a) / (1 - conj a * z) := by
    rw [eq_div_iff e1, sub_mul, mul_assoc, div_mul_cancel₀ _ e1, map_neg]
    ring
  rw [n1, n2, div_div_div_cancel_right₀ e1, mul_div_cancel_right₀ _ hs]

/-- An automorphism of the disc fixing `1` and `-1` moves the origin along the real axis. -/
theorem exists_real_mobius {h : ℂ → ℂ} (hc : ContinuousOn h (closedBall 0 1))
    (hd : DifferentiableOn ℂ h (ball 0 1)) (hb : BijOn h (ball 0 1) (ball 0 1))
    (h1 : h 1 = 1) (h2 : h (-1) = -1) :
    ∃ a : ℝ, |a| < 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, h z = (z - a) / (1 - a * z) := by
  obtain ⟨a, ha, ha0⟩ := hb.surjOn (mem_ball_self (zero_lt_one' ℝ) : (0 : ℂ) ∈ ball 0 1)
  rw [mem_ball_zero_iff] at ha
  set M : ℂ → ℂ := fun z => (z - a) / (1 - conj a * z) with hM
  set N : ℂ → ℂ := fun z => (z - -a) / (1 - conj (-a) * z) with hN
  have hball : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → ‖z‖ < 1 := mem_ball_zero_iff.1
  have hMb : MapsTo M (ball 0 1) (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 ((mobius_norm_le ha (hball hz).le).2.2 (hball hz))
  have hNb : MapsTo N (ball 0 1) (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 ((mobius_norm_le (by rwa [norm_neg]) (hball hz).le).2.2 (hball hz))
  have hNM : ∀ z ∈ ball (0 : ℂ) 1, N (M z) = z := fun z hz => mobius_mobius ha (hball hz).le
  have hMd : DifferentiableOn ℂ M (ball 0 1) := fun z hz =>
    ((differentiableAt_id.sub_const a).div ((differentiableAt_id.const_mul _).const_sub 1)
      (mobius_norm_le ha (hball hz).le).1).differentiableWithinAt
  have hNd : DifferentiableOn ℂ N (ball 0 1) := fun z hz =>
    ((differentiableAt_id.sub_const (-a)).div ((differentiableAt_id.const_mul _).const_sub 1)
      (mobius_norm_le (by rwa [norm_neg]) (hball hz).le).1).differentiableWithinAt
  set g := Function.invFunOn h (ball 0 1)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    have := Kleinian.Uniformisation.differentiableOn_invFunOn isOpen_ball hd hb.injOn
    rwa [hb.image_eq] at this
  have hgb : MapsTo g (ball 0 1) (ball 0 1) := fun w hw =>
    Function.invFunOn_mem (hb.surjOn hw)
  have hgh : ∀ z ∈ ball (0 : ℂ) 1, g (h z) = z := hb.injOn.leftInvOn_invFunOn
  set k : ℂ → ℂ := h ∘ N with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := hd.comp hNd hNb
  have hk0 : k 0 = 0 := by simpa [hk, hN] using ha0
  have hkb : MapsTo k (ball 0 1) (closedBall 0 1) := fun z hz =>
    ball_subset_closedBall (hb.mapsTo (hNb hz))
  have hle : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ ‖M z‖ ∧ ‖M z‖ ≤ ‖h z‖ := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have := Complex.norm_le_norm_of_mapsTo_ball hkd hkb hk0 (hball (hMb hz))
      simpa [hk, hNM z hz] using this
    · have h0 : (M ∘ g) 0 = 0 := by
        have : g 0 = a := ha0 ▸ hgh a (mem_ball_zero_iff.2 ha)
        simp [hM, this]
      have := Complex.norm_le_norm_of_mapsTo_ball (f := M ∘ g) (hMd.comp hgd hgb)
        (fun w hw => ball_subset_closedBall (hMb (hgb hw))) h0 (hball (hb.mapsTo hz))
      simpa [hgh z hz] using this
  have hhalf : N (1 / 2) ∈ ball (0 : ℂ) 1 := hNb (by norm_num)
  have hMN : M (N (1 / 2)) = 1 / 2 := by
    simpa [hN, hM] using mobius_mobius (a := -a) (z := 1 / 2) (by rwa [norm_neg]) (by norm_num)
  have hnorm : ‖dslope k 0 (1 / 2)‖ = 1 / 1 := by
    obtain ⟨l1, l2⟩ := hle _ hhalf
    rw [hMN] at l1 l2
    rw [dslope_of_ne _ (by norm_num), slope_def_field, hk0, sub_zero, sub_zero, norm_div,
      show k (1 / 2) = h (N (1 / 2)) from rfl, le_antisymm l1 l2, div_self (by norm_num), div_one]
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div (c := 0) (R₁ := 1) (R₂ := 1)
    hkd (by rwa [hk0]) (by norm_num : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1) hnorm
  set μ := dslope k 0 (1 / 2)
  have heq : EqOn h (fun z => M z * μ) (ball 0 1) := fun z hz => by
    have := haff (hMb hz)
    simp only [hk0, zero_add, sub_zero, smul_eq_mul] at this
    simpa [hk, hNM z hz] using this
  have hMc : ContinuousOn (fun z => M z * μ) (closedBall 0 1) := by
    refine ((continuousOn_id.sub continuousOn_const).div ?_ fun z hz =>
      (mobius_norm_le ha (mem_closedBall_zero_iff.1 hz)).1).mul continuousOn_const
    fun_prop
  have hall : EqOn h (fun z => M z * μ) (closedBall 0 1) :=
    heq.of_subset_closure hc hMc ball_subset_closedBall
      (closure_ball (0 : ℂ) one_ne_zero).ge
  have e1 := hall (show (1 : ℂ) ∈ closedBall (0 : ℂ) 1 by simp)
  have e2 := hall (show (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 by simp)
  have n1 := (mobius_norm_le (z := 1) ha (by simp)).1
  have n2 := (mobius_norm_le (z := -1) ha (by simp)).1
  simp only [hM, h1, mul_one] at e1 n1
  rw [div_mul_eq_mul_div, eq_div_iff n1, one_mul] at e1
  simp only [hM, h2, div_mul_eq_mul_div, eq_div_iff n2] at e2
  have hμ : μ = 1 := by linear_combination (-e1 + e2) / 2
  rw [hμ] at e1
  have hreal : conj a = a := by linear_combination -e1
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.1 hreal
  refine ⟨r, by simpa using ha, fun z hz => ?_⟩
  simpa [hM, hμ] using hall hz

/-- In the disc a translation of the strip is a real Möbius transformation. -/
theorem exists_translation {a : ℝ} (ha : |a| < 1) :
    ∃ r : ℝ, ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 →
      StripCover.toDisc (w + r * Complex.I) =
        (StripCover.toDisc w - a) / (1 - a * StripCover.toDisc w) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  set t : ℝ := (1 - a) / (1 + a) with ht
  have htp : 0 < t := div_pos (by linarith) (by linarith)
  refine ⟨-Real.log t / π, fun w hw => ?_⟩
  have hexp : Complex.exp (Complex.I * π * (w + ((-Real.log t / π : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (Complex.I * π * w) * t := by
    have harg : Complex.I * π * (w + ((-Real.log t / π : ℝ) : ℂ) * Complex.I) =
        Complex.I * π * w + (Real.log t : ℝ) := by
      have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
      linear_combination -(Real.log t : ℂ) * Complex.I_sq
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log htp]
  have hE := StripCover.exp_add_I_ne_zero hw
  have hE' := StripCover.exp_add_I_ne_zero
    (w := w + ((-Real.log t / π : ℝ) : ℂ) * Complex.I) (by simpa using hw)
  simp only [StripCover.toDisc, hexp] at hE' ⊢
  set E := Complex.exp (Complex.I * π * w) with hEdef
  have hden : (1 : ℂ) - a * ((E - Complex.I) / (E + Complex.I)) ≠ 0 := by
    have := (mobius_norm_le (a := (a : ℂ)) (z := (E - Complex.I) / (E + Complex.I)) (by simpa)
      (StripCover.norm_toDisc_le hw)).1
    simpa using this
  have htc : (t : ℂ) * (1 + a) = 1 - a := by
    rw [ht]
    push_cast
    rw [div_mul_cancel₀]
    exact_mod_cast (show (1 + a : ℝ) ≠ 0 by linarith)
  rw [eq_div_iff hden, div_mul_eq_mul_div, div_eq_iff hE']
  field_simp
  linear_combination (2 * E * Complex.I) * htc

/-- The point of the disc is the disc coordinate of its point of the strip. -/
theorem toDisc_strip {z : CayleyDisc.Surface} (hz : z ∉ bottom ∪ top) :
    StripCover.toDisc (strip 1 z) = val z := by
  have h0 : TrivialStrip.coord z ≠ 0 := fun h => hz ((TrivialStrip.coord_eq_zero_iff z).1 h)
  have hk : (π : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
  have he : Complex.exp (Complex.I * π * strip 1 z) = TrivialStrip.coord z := by
    rw [TrivialStrip.strip_one_eq, mul_comm Complex.I (π : ℂ), mul_div_cancel₀ _ hk,
      Complex.exp_log h0]
  rw [StripCover.toDisc, he]
  have := invCayley_cayley (b := true) (z := val z)
    fun h => hz (Or.inl (val_injective h))
  simpa [invCayley, centre, TrivialStrip.coord] using this

/-! ### Maps of degree one to the disc -/

/-- A map to the disc with one simple fibre of one point is bijective. -/
theorem bijOn_of_simple_fibre {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
    {f : X → ℂ} (hf : IsDiscMap f) (hnc : IsNowhereConstant f) {w₀ : ℂ} (hw₀ : ‖w₀‖ ≤ 1)
    (hs : ∀ q, f q = w₀ → IsSimplePoint f q) (h1 : (f ⁻¹' {w₀}).ncard = 1) :
    BijOn f univ (closedBall 0 1) := by
  obtain ⟨d, hd⟩ := hf.exists_degree hnc
  have hd1 : d = 1 := ((hd w₀ hw₀).2 hs).symm.trans h1
  subst hd1
  have hinj : Function.Injective f := fun p q e => by
    have hle := (hd (f p) (hf.norm_le p)).1
    exact (ncard_le_one (hf.finite_fibre hnc _)).1 hle p rfl q e.symm
  refine ⟨fun q _ => mem_closedBall_zero_iff.2 (hf.norm_le q), hinj.injOn, fun w hw => ?_⟩
  have h := (hd w (mem_closedBall_zero_iff.1 hw)).2 fun q _ => ⟨univ, univ_mem, hinj.injOn⟩
  obtain ⟨q, hq⟩ := nonempty_of_ncard_ne_zero (h.trans_ne one_ne_zero)
  exact ⟨q, trivial, hq⟩

/-- Two maps of degree one to the disc differ by a map of the disc. -/
theorem exists_real_mobius_comp {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
    {c e : X → ℂ} (hc : IsDiscMap c) (he : IsDiscMap e) (hcn : IsNowhereConstant c)
    (hen : IsNowhereConstant e) (hcb : BijOn c univ (closedBall 0 1))
    (heb : BijOn e univ (closedBall 0 1)) {p q : X} (hcp : c p = 1) (hep : e p = 1)
    (hcq : c q = -1) (heq : e q = -1) :
    ∃ a : ℝ, |a| < 1 ∧ ∀ r, e r = (c r - a) / (1 - a * c r) := by
  have : Nonempty X := ⟨p⟩
  have hinv : ∀ r, Function.invFun c (c r) = r :=
    Function.leftInverse_invFun fun _ _ h => hcb.injOn trivial trivial h
  set h : ℂ → ℂ := fun w => e (Function.invFun c w) with hh
  have hhc : ∀ r, h (c r) = e r := fun r => congrArg e (hinv r)
  have hcont : ContinuousOn h (closedBall 0 1) := by
    have hemb : Topology.IsClosedEmbedding c := hc.continuous.isClosedEmbedding
      fun _ _ h => hcb.injOn trivial trivial h
    rw [← hcb.image_eq, image_univ, continuousOn_iff_continuous_domRestrict]
    refine (he.continuous.comp hemb.isEmbedding.toHomeomorph.symm.continuous).congr fun w => ?_
    obtain ⟨_, r, rfl⟩ := w
    have hr : hemb.isEmbedding.toHomeomorph.symm ⟨c r, r, rfl⟩ = r := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext rfl
    simp [hr, hhc]
  have hin : ∀ {f : X → ℂ}, IsDiscMap f → IsNowhereConstant f → ∀ r,
      f r ∈ ball (0 : ℂ) 1 ↔ r ∈ (𝓡∂ 2).interior X := fun {f} hf hfn r => by
    rw [mem_ball_zero_iff, ← (𝓡∂ 2).compl_boundary]
    exact ⟨fun h' hb => h'.ne (hf.norm_boundary r hb),
      fun h' => (hf.norm_le r).lt_of_ne fun h1 => h' (hf.mem_boundary_of_norm_eq_one hfn h1)⟩
  have hdiff : DifferentiableOn ℂ h (ball 0 1) := by
    intro w hw
    obtain ⟨r, -, rfl⟩ := hcb.surjOn (ball_subset_closedBall hw)
    have hi := (hin hc hcn r).1 hw
    set ψ := chartAt (EuclideanHalfSpace 2) r
    have hψ : ψ ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ r
    have hr : r ∈ ψ.source := mem_chart_source _ r
    set S := BorderedRiemannSurface.insideTarget ψ
    set P := BorderedRiemannSurface.insideParam ψ
    have hS : IsOpen S := BorderedRiemannSurface.isOpen_insideTarget ψ
    set z := EuclideanHalfSpace.toComplex (ψ r)
    have hz : z ∈ S := BorderedRiemannSurface.toComplex_mem_insideTarget hψ hr hi
    have hzr : P z = r := BorderedRiemannSurface.insideParam_toComplex hr
    have hfd : DifferentiableOn ℂ (c ∘ P) S := hc.holomorphic ψ hψ
    have hed : DifferentiableOn ℂ (e ∘ P) S := he.holomorphic ψ hψ
    have hinj : InjOn (c ∘ P) S := fun a ha b hb hab => by
      rw [← BorderedRiemannSurface.toComplex_insideParam ha,
        ← BorderedRiemannSurface.toComplex_insideParam hb]
      exact congrArg (fun t => (ψ t).toComplex) (hcb.injOn trivial trivial hab)
    have himg : (c ∘ P) '' S ∈ 𝓝 (c r) := by
      rcases (hfd.analyticAt (hS.mem_nhds hz)).eventually_constant_or_nhds_le_map_nhds
        with hcon | hop
      · exfalso
        obtain ⟨y, hy, hyz⟩ := ((hcon.and (hS.mem_nhds hz)).filter_mono
          (nhdsWithin_le_nhds (s := {z}ᶜ))).and self_mem_nhdsWithin |>.exists
        exact hyz (hinj hy.2 hz hy.1)
      · rw [← hzr]
        exact hop (image_mem_map (hS.mem_nhds hz))
    have hg := Kleinian.Uniformisation.differentiableOn_invFunOn hS hfd hinj
    have hgS : MapsTo (Function.invFunOn (c ∘ P) S) ((c ∘ P) '' S) S := fun y hy =>
      Function.invFunOn_mem hy
    refine (((hed.comp hg hgS).differentiableAt himg).congr_of_eventuallyEq ?_)
      |>.differentiableWithinAt
    filter_upwards [himg] with y hy
    obtain ⟨y, hy', rfl⟩ := hy
    show h ((c ∘ P) y) = (e ∘ P) (Function.invFunOn (c ∘ P) S ((c ∘ P) y))
    rw [hinj.leftInvOn_invFunOn hy']
    exact hhc _
  have hbij : BijOn h (ball 0 1) (ball 0 1) := by
    refine ⟨fun w hw => ?_, fun w hw w' hw' hww => ?_, fun w hw => ?_⟩
    · obtain ⟨r, -, rfl⟩ := hcb.surjOn (ball_subset_closedBall hw)
      rw [hhc]
      exact (hin he hen r).2 ((hin hc hcn r).1 hw)
    · obtain ⟨r, -, rfl⟩ := hcb.surjOn (ball_subset_closedBall hw)
      obtain ⟨r', -, rfl⟩ := hcb.surjOn (ball_subset_closedBall hw')
      rw [hhc, hhc] at hww
      rw [heb.injOn trivial trivial hww]
    · obtain ⟨r, -, rfl⟩ := heb.surjOn (ball_subset_closedBall hw)
      exact ⟨c r, (hin hc hcn r).2 ((hin he hen r).1 hw), hhc r⟩
  obtain ⟨a, ha, hm⟩ := exists_real_mobius hcont hdiff hbij
    ((congrArg h hcp.symm).trans ((hhc p).trans hep))
    ((congrArg h hcq.symm).trans ((hhc q).trans heq))
  exact ⟨a, ha, fun r => by rw [← hhc]; exact hm _ (hcb.mapsTo trivial)⟩

/-! ### The torus -/

/-- The complex structure of the torus is split over every set. -/
theorem structureFamily_mem (V : Set diagonalTorus.Surface) :
    (structureFamily : EndomorphismPath 𝓘(ℝ, ℂ) diagonalTorus.Surface) ∈
      diagonalTorus.structuresSplitOver V := by
  refine ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, fun s _ =>
    ⟨fun a v hv => ?_, fun _ _ _ => rfl⟩⟩
  show 0 < ((starRingEnd ℂ) v * (Complex.I * v)).im
  rw [mul_left_comm, Complex.conj_mul']
  simpa [← Complex.ofReal_pow] using pow_pos (norm_pos_iff.2 hv) 2

/-- A small quadrant at the puncture is in the chart at the puncture. -/
theorem proj_mem_endChart {z : ℂ} (hz : ‖z‖ < 1) :
    proj z ∈ diagonalTorus.endChart.source := by
  have hw : rotation z ∈ (endChart (AngleTorus.mk 1 1)).target := by
    rw [endChart_target, mem_ball_zero_iff, norm_rotation]
    exact hz
  have he : (endChart (AngleTorus.mk 1 1)).symm (rotation z) = proj z := by
    show (AngleTorus.chart (AngleTorus.mk 1 1)).symm (rotation.symm (rotation z)) = _
    rw [rotation.symm_apply_apply, AngleTorus.chart_symm_apply]
    show AngleTorus.mk (1 * _) (1 * _) = _
    rw [one_mul, one_mul]
    rfl
  exact he ▸ (endChart (AngleTorus.mk 1 1)).map_target hw

/-- Every non-empty open set meets the complement of the curves and of a countable set. -/
theorem exists_mem_open_off {O : Set diagonalTorus.Surface} (hO : IsOpen O) (hne : O.Nonempty)
    {B : Set diagonalTorus.Surface} (hB : B.Countable) :
    ∃ a ∈ O, a ∉ diagonalTorus.alphaSet ∪ diagonalTorus.betaSet ∪ B := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨x₀, hx₀⟩ := Circle.exp_surjective a.1
  obtain ⟨y₀, hy₀⟩ := Circle.exp_surjective a.2
  have hc : Continuous fun p : ℝ × ℝ => proj ⟨p.1, p.2⟩ :=
    continuous_proj.comp Complex.equivRealProdCLM.symm.continuous
  have ha' : (x₀, y₀) ∈ (fun p : ℝ × ℝ => proj ⟨p.1, p.2⟩) ⁻¹' O := by
    show proj ⟨x₀, y₀⟩ ∈ O
    rwa [show proj ⟨x₀, y₀⟩ = a from Prod.ext hx₀ hy₀]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hc) _ ha'
  have hfib : ∀ c : Circle, {x : ℝ | Circle.exp x = c}.Countable := fun c => by
    obtain ⟨x₁, rfl⟩ := Circle.exp_surjective c
    refine (countable_range fun m : ℤ => x₁ + m * (2 * π)).mono fun x hx => ?_
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hx
    exact ⟨m, hm.symm⟩
  have hbad : ({x : ℝ | Circle.exp x = 1} ∪ {x | Circle.exp x ∈ Prod.fst '' B}).Countable := by
    refine (hfib 1).union (((hB.image (Prod.fst : AngleTorus → Circle)).biUnion fun c _ => hfib c).mono fun x hx => ?_)
    exact mem_biUnion hx rfl
  have hI : ∀ (x : ℝ) {S : Set ℝ}, S.Countable → ∃ y ∈ ball x ε, y ∉ S := fun x S hS => by
    obtain ⟨y, hy, hy'⟩ := (hS.dense_compl ℝ).inter_open_nonempty _ isOpen_ball
      ⟨x, mem_ball_self hε⟩
    exact ⟨y, hy, hy'⟩
  obtain ⟨x, hx, hx'⟩ := hI x₀ hbad
  obtain ⟨y, hy, hy'⟩ := hI y₀ ((hfib 1).union (hfib (Circle.exp x * Circle.exp π)))
  simp only [mem_union, mem_ofPred_eq, not_or] at hx' hy'
  refine ⟨proj ⟨x, y⟩, hball (show (x, y) ∈ ball (x₀, y₀) ε by
    rw [← ball_prod_same]; exact ⟨hx, hy⟩), ?_⟩
  rintro ((((h | h) | h) | h) | h)
  · exact hx'.1 (congrArg Prod.fst h)
  · obtain ⟨i, -⟩ := mem_iUnion.1 h
    exact i.elim0
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    fin_cases i
    · exact hy'.1 ((Set.ext_iff.1 (range_horizontal 1) _).1 hi)
    · exact hx'.1 ((Set.ext_iff.1 (range_vertical 1) _).1 hi)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact hy'.2 ((Set.ext_iff.1 range_diagonal _).1 hj)
  · exact hx'.2 ⟨_, h, rfl⟩

/-- The closed triangle of the plane, with the inside of the disc its inside. -/
theorem mem_ball_of_lift_nhds {z : ℂ} (hz : ‖z‖ ≤ 1) {U : Set ℂ} (hU : U ∈ 𝓝 (lift z))
    (hsub : U ⊆ lift '' closedBall 0 1) : ‖z‖ < 1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have key : ∀ w : ℂ, ‖w‖ < ε → 0 ≤ (lift z + w).re ∧ (lift z + w).im ≤ 0 ∧
      (lift z + w).re - (lift z + w).im ≤ π := fun w hw => by
    obtain ⟨p, hp, e⟩ := hsub (hball (show lift z + w ∈ ball (lift z) ε by
      simpa [dist_eq_norm] using hw))
    exact e ▸ lift_mem (mem_closedBall_zero_iff.1 hp)
  have hn : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have k1 := (key (-((ε / 2 : ℝ) : ℂ)) (by rwa [norm_neg])).1
  have k2 := (key (((ε / 2 : ℝ) : ℂ) * Complex.I) (by simpa using hn)).2.1
  have k3 := (key ((ε / 2 : ℝ) : ℂ) hn).2.2
  simp at k1 k2 k3
  obtain ⟨p, hp, e⟩ := exists_lift_eq (w := lift z) (by linarith) (by linarith) (by linarith)
  rwa [← lift_spec.2.1 hp.le hz e]

/-! ### The curves -/

section Unique

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [CompactSpace X] [BorderedRiemannSurface X] {Pm Pp E : Set X}
  {u : X → diagonalTorus.Surface} {v : X → ℂ}
  (h : diagonalTorus.IsEmbeddedCurve structureFamily start finish
    [{((0 : Fin 4), (1 : Fin 4))}] Pm Pp E u v)

include h

/-- The projection to the strip, read in the disc, is bijective. -/
theorem bijOn_completion : BijOn (StripCover.completion v Pm Pp) univ (closedBall 0 1) := by
  have hv := CurveProjection.isStripMap h
  refine bijOn_of_simple_fibre hv.isDiscMap hv.isNowhereConstant (w₀ := 1) norm_one.le
    (fun q hq => hv.isDiscMap.isSimplePoint_of_mem_boundary hv.isNowhereConstant
      (hv.subset_boundary (Or.inl (hv.completion_eq_one_iff.1 hq)))) ?_
  rw [show StripCover.completion v Pm Pp ⁻¹' {1} = Pm from
    Set.ext fun q => hv.completion_eq_one_iff]
  exact (CurveProjection.ncard_punctures h).1

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- The two punctures at the ends. -/
theorem exists_ends : ∃ p ∈ Pm, ∃ q ∈ Pp,
    u p = triangleMap (pole true) ∧ u q = triangleMap (pole false) := by
  obtain ⟨⟨-, h1⟩, -, h2⟩ := h.asymptotic
  obtain ⟨p, hp, ep⟩ : triangleMap (pole true) ∈ u '' Pm := h1 ▸ triangleMap_poles.1
  obtain ⟨q, hq, eq⟩ : triangleMap (pole false) ∈ u '' Pp := h2 ▸ triangleMap_poles.2
  exact ⟨p, hp, q, hq, ep, eq⟩

/-- The source is connected, and so is its inside. -/
theorem isPreconnected_source :
    IsPreconnected (univ : Set X) ∧ IsPreconnected ((𝓡∂ 2).interior X) := by
  have hv := CurveProjection.isStripMap h
  set c := StripCover.completion v Pm Pp
  have hb := bijOn_completion h
  have hemb : Topology.IsEmbedding c := (hv.continuous_completion.isClosedEmbedding
    fun _ _ e => hb.injOn trivial trivial e).isEmbedding
  refine ⟨(hemb.isInducing.isPreconnected_image).1 ?_, (hemb.isInducing.isPreconnected_image).1 ?_⟩
  · rw [hb.image_eq]
    exact (convex_closedBall _ _).isPreconnected
  · rw [show c '' (𝓡∂ 2).interior X = ball 0 1 from ?_]
    · exact (convex_ball _ _).isPreconnected
    have hbd : ∀ r, r ∈ (𝓡∂ 2).interior X ↔ ‖c r‖ < 1 := fun r => by
      rw [← (𝓡∂ 2).compl_boundary]
      exact ⟨fun h' => (hv.isDiscMap.norm_le r).lt_of_ne fun h1 =>
          h' (hv.isDiscMap.mem_boundary_of_norm_eq_one hv.isNowhereConstant h1),
        fun h' hb => h'.ne (hv.isDiscMap.norm_boundary r hb)⟩
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact mem_ball_zero_iff.2 ((hbd r).1 hr)
    · obtain ⟨r, -, rfl⟩ := hb.surjOn (ball_subset_closedBall hw)
      exact mem_image_of_mem c ((hbd r).2 (mem_ball_zero_iff.1 hw))

/-- The projection to the torus is constant near no interior point. -/
theorem not_eventually_const_surface {q : X} (hq : q ∈ (𝓡∂ 2).interior X) :
    ¬ ∀ᶠ r in 𝓝 q, u r = u q := by
  intro hev
  have hJ := structureFamily_mem univ
  set S := {r : X | ∀ᶠ s in 𝓝 r, u s = u q}
  have hS : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hclosed : closure S ∩ (𝓡∂ 2).interior X ⊆ S := by
    rintro r ⟨hr, hri⟩
    have hru : u r = u q := closure_minimal (fun p hp => hp.self_of_nhds)
      (isClosed_singleton.preimage h.continuous.1) hr
    rw [← (𝓡∂ 2).compl_boundary] at hri
    rcases CurveLocalDegree.local_cases hJ h hri with hc | ⟨hne, -⟩
    · exact hc.mono fun s hs => hs.trans hru
    · by_contra hrS
      obtain ⟨s, hs, hsS⟩ := ((mem_closure_iff_frequently.1 hr).and_eventually
        (eventually_nhdsWithin_iff.1 hne)).exists
      refine hsS (fun hsr => hrS ?_) (hs.self_of_nhds.trans hru.symm)
      exact (mem_singleton_iff.1 hsr) ▸ hs
  have hall : (𝓡∂ 2).interior X ⊆ S :=
    (isPreconnected_source h).2.subset_of_closure_inter_subset hS ⟨q, hq, hev⟩ hclosed
  have hconst : ∀ r, u r = u q := by
    intro r
    refine closure_minimal (fun p hp => (hall hp).self_of_nhds)
      (isClosed_singleton.preimage h.continuous.1) (mem_closure_iff_frequently.2 ?_)
    exact BorderedRiemannSurface.frequently_mem_interior r |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨p, -, p', -, e, e'⟩ := exists_ends h
  have := congrArg val (triangleMap_injective ((e.symm.trans (hconst p)).trans
    ((hconst p').symm.trans e')))
  norm_num [val_pole, centre] at this

variable {n : diagonalTorus.Surface → ℤ} (hn : diagonalTorus.IsDomain u n)

include hn

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- The domain is that of the triangle. -/
theorem domain_eq {a : diagonalTorus.Surface}
    (ha : a ∉ diagonalTorus.alphaSet ∪ diagonalTorus.betaSet) : n a = multiplicity a := by
  have hπ := Real.pi_gt_three
  have hnear : ∀ (T : Set ℂ) (x y : ℝ),
      (T = upperTriangle ∨ T = middleBand ∨ T = lowerTriangle) → |x| < 1 / 2 → |y| < 1 / 2 →
      (∃ z ∈ T, proj z = proj ⟨x, y⟩) → ∀ w ∈ T, n (proj w) = multiplicity (proj w) := by
    rintro T x y hT hx hy ⟨z, hz, ez⟩ w hw
    obtain ⟨hconv, hoff⟩ := pieces_spec hT
    have hzo := (hoff ⟨z, hz, rfl⟩).2
    have hwz : proj w ∈ connectedComponentIn (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet)ᶜ
        (proj z) := (hconv.isPreconnected.image proj continuous_proj.continuousOn)
      |>.subset_connectedComponentIn ⟨z, hz, rfl⟩ (fun p hp => (hoff hp).2) ⟨w, hw, rfl⟩
    rw [hn.1 _ hzo _ hwz, isDomain_triangle.1 _ hzo _ hwz]
    refine EastInfinity.domain_eq_of_chords_eq isCurve_triangle h (V := univ) univ_mem
      (fun _ _ _ _ _ => rfl) isDomain_triangle hn _ ⟨?_, fun hA => hzo (Or.inl hA)⟩
    rw [ez]
    refine proj_mem_endChart ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_)
    simp only
    linarith
  obtain ⟨z, rfl, hz | hz | hz⟩ := exists_piece ha
  · exact hnear _ (1 / 4) (-(1 / 4)) (Or.inl rfl) (by norm_num) (by norm_num)
      ⟨⟨1 / 4, 2 * π - 1 / 4⟩, ⟨by norm_num, by simp only; linarith, by simp only; linarith⟩,
        by simp [proj, sub_eq_neg_add, Circle.periodic_exp (-4⁻¹)]⟩ z hz
  · exact hnear _ (1 / 4) (1 / 4) (Or.inr (Or.inl rfl)) (by norm_num) (by norm_num)
      ⟨⟨1 / 4, 1 / 4⟩, ⟨by norm_num, by simp only; linarith, by norm_num, by simp only; linarith,
        by simp only; linarith, by simp only; linarith⟩, rfl⟩ z hz
  · exact hnear _ (-(1 / 4)) (1 / 4) (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num)
      ⟨⟨2 * π - 1 / 4, 1 / 4⟩, ⟨by simp only; linarith, by norm_num, by simp only; linarith⟩,
        by simp [proj, sub_eq_neg_add, Circle.periodic_exp (-4⁻¹)]⟩ z hz

/-- The curve lies over the closed triangle. -/
theorem mem_range_triangleMap (q : X) : u q ∈ range triangleMap := by
  classical
  have hclosed : IsClosed (range triangleMap) :=
    (isCompact_range continuous_triangleMap).isClosed
  suffices hin : (𝓡∂ 2).interior X ⊆ u ⁻¹' range triangleMap from
    closure_minimal hin (hclosed.preimage h.continuous.1) (mem_closure_iff_frequently.2
      ((BorderedRiemannSurface.frequently_mem_interior q).filter_mono nhdsWithin_le_nhds))
  intro q hq
  by_contra hout
  have hq' : q ∉ (𝓡∂ 2).boundary X := by rwa [← (𝓡∂ 2).compl_boundary] at hq
  rcases CurveLocalDegree.local_cases (structureFamily_mem univ) h hq' with hc | ⟨-, hopen, -⟩
  · exact not_eventually_const_surface h hq hc
  · have himg : u '' univ ∩ (range triangleMap)ᶜ ∈ 𝓝 (u q) :=
      inter_mem (hopen univ univ_mem) (hclosed.isOpen_compl.mem_nhds hout)
    obtain ⟨O, hO, hOo, hqO⟩ := _root_.mem_nhds_iff.1 himg
    obtain ⟨B, hB, hcount⟩ := hn.2
    obtain ⟨a, haO, ha⟩ := exists_mem_open_off hOo ⟨_, hqO⟩ hB
    have hA : a ∉ proj '' upperTriangle := fun hA => (hO haO).2 <| by
      obtain ⟨p, -, hp⟩ := exists_triangleMap_eq hA
      exact ⟨p, hp⟩
    have h0 : ((u ⁻¹' {a}).ncard : ℤ) = 0 := by
      rw [← hcount a ha, domain_eq h hn fun h' => ha (Or.inl h'), multiplicity, if_neg hA]
    obtain ⟨r, -, hr⟩ := (hO haO).1
    rw [Nat.cast_eq_zero, ncard_eq_zero
      (CurveLocalDegree.finite_fibre (structureFamily_mem univ) h fun h' => ha (Or.inl h'))] at h0
    exact notMem_empty r (h0 ▸ hr)

/-- The point of the disc over which a point of the curve lies. -/
theorem exists_discPoint : ∃ φ : X → CayleyDisc.Surface, Continuous φ ∧
    ∀ q, triangleMap (φ q) = u q := by
  choose φ hφ using mem_range_triangleMap h hn
  have hemb := (continuous_triangleMap.isClosedEmbedding triangleMap_injective).isEmbedding
  refine ⟨φ, hemb.continuous_iff.2 ?_, hφ⟩
  rw [show triangleMap ∘ φ = u from funext hφ]
  exact h.continuous.1

omit hn in
/-- The surface projection, read in the disc through the conformal map. -/
theorem isDiscMap_discPoint {φ : X → CayleyDisc.Surface} (hφc : Continuous φ)
    (hφ : ∀ q, triangleMap (φ q) = u q) :
    IsDiscMap (val ∘ φ) ∧ IsNowhereConstant (val ∘ φ) := by
  have hnorm : ∀ q, ‖val (φ q)‖ ≤ 1 := fun q => norm_val_le _
  have hlc : Continuous fun q => lift (val (φ q)) := continuous_lift_val.comp hφc
  have hbdry : ∀ q ∈ (𝓡∂ 2).boundary X, ‖val (φ q)‖ = 1 := by
    intro q hq
    refine (hnorm q).eq_of_not_lt fun hlt => ?_
    have hT := triangleMap_interior hlt
    rw [hφ] at hT
    have hoff := ((pieces_spec (Or.inl rfl)).2 hT).2
    by_cases hP : q ∈ Pm ∪ Pp ∪ E
    · rcases hP with (hP | hP) | hP
      · have : u q ∈ start.1 := h.asymptotic.1.2 ▸ mem_image_of_mem u hP
        exact hoff (Or.inl (start.2.1 this).1.1)
      · have : u q ∈ finish.1 := h.asymptotic.2.2 ▸ mem_image_of_mem u hP
        exact hoff (Or.inl (finish.2.1 this).1.1)
      · exact hoff (Or.inl (Or.inl (Or.inl ((h.eq_puncture_iff q).2 hP))))
    · rcases h.boundary q ⟨hq, hP⟩ with h' | h'
      · exact hoff (Or.inl h'.2)
      · exact hoff (Or.inr h'.2)
  have hhol : ∀ ψ ∈ atlas (EuclideanHalfSpace 2) X,
      DifferentiableOn ℂ (val ∘ φ ∘ BorderedRiemannSurface.insideParam ψ)
        (BorderedRiemannSurface.insideTarget ψ) := by
    intro ψ hψ z₀ hz₀
    set P := BorderedRiemannSurface.insideParam ψ
    set S := BorderedRiemannSurface.insideTarget ψ
    have hS : IsOpen S := BorderedRiemannSurface.isOpen_insideTarget ψ
    have hi : P z₀ ∈ (𝓡∂ 2).interior X :=
      BorderedRiemannSurface.insideParam_mem_interior hψ hz₀
    obtain ⟨hU, -, heq⟩ := h.holomorphic ψ hψ
    set g : ℂ → diagonalTorus.Surface := u ∘ P
    have hgc : ContinuousAt g z₀ := h.continuous.1.continuousAt.comp
      (BorderedRiemannSurface.continuousAt_insideParam hz₀.2)
    set p := g z₀
    set k : ℂ := ((p.1 : ℂ).arg : ℂ) + ((p.2 : ℂ).arg : ℂ) * Complex.I
    set ℓ : ℂ → ℂ := fun z => lift (val (φ (P z)))
    have hℓc : ContinuousAt ℓ z₀ := hlc.continuousAt.comp
      (BorderedRiemannSurface.continuousAt_insideParam hz₀.2)
    have hℓ : ∀ z, proj (ℓ z) = g z := fun z => hφ (P z)
    set W₀ : ℂ → ℂ := fun z => chartAt ℂ p (g z) + k with hW₀
    set W : ℂ → ℂ := fun z => W₀ z + (ℓ z₀ - W₀ z₀) with hW
    have hsrc : ∀ᶠ z in 𝓝 z₀, g z ∈ (chartAt ℂ p).source :=
      hgc.eventually ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
    have hproj₀ : ∀ {z}, g z ∈ (chartAt ℂ p).source → proj (W₀ z) = g z := fun {z} hz =>
      (chart_symm_eq_proj p (chartAt ℂ p (g z))).symm.trans ((chartAt ℂ p).left_inv hz)
    have hd₀ : Circle.exp (ℓ z₀ - W₀ z₀).re = 1 ∧ Circle.exp (ℓ z₀ - W₀ z₀).im = 1 := by
      have he := (hℓ z₀).trans (hproj₀ hsrc.self_of_nhds).symm
      simp only [Complex.sub_re, Complex.sub_im, Circle.exp_sub]
      exact ⟨div_eq_one.2 (congrArg Prod.fst he), div_eq_one.2 (congrArg Prod.snd he)⟩
    have hprojW : ∀ᶠ z in 𝓝 z₀, proj (W z) = g z := hsrc.mono fun z hz => by
      rw [← hproj₀ hz]
      simp only [hW, proj, Complex.add_re, Complex.add_im, Circle.exp_add, hd₀.1, hd₀.2, mul_one]
    have hgs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z₀ := (hU z₀ hz₀).contMDiffAt (hS.mem_nhds hz₀)
    have hch : ContDiffAt ℝ ∞ (fun z => chartAt ℂ p (g z)) z₀ := by
      have := (contMDiffAt_iff.1 hgs).2
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        Function.comp_id, modelWithCornersSelf_coe, range_id, id] at this
      exact contDiffWithinAt_univ.1 this
    have hWd : DifferentiableAt ℝ W z₀ :=
      ((hch.differentiableAt (by simp)).add_const k).add_const _
    have hWc : ContinuousAt W z₀ := hWd.continuousAt
    have hcomplex : ∀ z ∈ S, (∀ᶠ w in 𝓝 z, proj (W w) = g w) → DifferentiableAt ℝ W z →
        DifferentiableAt ℂ W z := fun z hz hz' hWz => by
      refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hWz, ?_⟩
      have hm := ((TorusDisk.hasMFDerivAt_proj_comp hWz.hasFDerivAt).congr_of_eventuallyEq
        (hz'.mono fun w hw => hw.symm)).mfderiv
      exact ((DFunLike.congr_fun hm Complex.I).symm.trans (heq z hz).1).trans
        (congrArg (fun t : ℂ => Complex.I • t) (DFunLike.congr_fun hm (1 : ℂ)))
    have hWℂ : DifferentiableAt ℂ W z₀ := hcomplex z₀ hz₀ hprojW hWd
    have hWℓ : ∀ᶠ z in 𝓝 z₀, W z = ℓ z := by
      have hsub : ContinuousAt (fun z => W z - ℓ z) z₀ := hWc.sub hℓc
      have h0 : W z₀ - ℓ z₀ = 0 := by simp [hW]
      filter_upwards [hprojW, hsub.eventually (ball_mem_nhds (W z₀ - ℓ z₀) Real.pi_pos)]
        with z hz hz'
      rw [h0, dist_zero_right] at hz'
      have he := hz.trans (hℓ z).symm
      refine Complex.ext ((exp_eq_exp_iff ?_).1 (congrArg Prod.fst he))
        ((exp_eq_exp_iff ?_).1 (congrArg Prod.snd he))
      · exact ((Complex.sub_re _ _ ▸ Complex.abs_re_le_norm _).trans_lt hz').trans
          (by linarith [Real.pi_pos])
      · exact ((Complex.sub_im _ _ ▸ Complex.abs_im_le_norm _).trans_lt hz').trans
          (by linarith [Real.pi_pos])
    have hlt : ‖val (φ (P z₀))‖ < 1 := by
      by_contra hge
      have hnc : ¬ ∀ᶠ z in 𝓝 z₀, W z = W z₀ := fun hc => by
        refine not_eventually_const_surface h hi ?_
        rw [← BorderedRiemannSurface.map_insideParam_nhds hz₀, eventually_map]
        filter_upwards [hc, hprojW] with z hz hz'
        show g z = g z₀
        rw [← hz', hz, hprojW.self_of_nhds]
      have han : AnalyticAt ℂ W z₀ := by
        rw [Complex.analyticAt_iff_eventually_differentiableAt]
        filter_upwards [hS.mem_nhds hz₀, eventually_eventually_nhds.2 hprojW,
          eventually_eventually_nhds.2 hsrc] with z hz hz' hzs
        have hgz : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z := (hU z hz).contMDiffAt (hS.mem_nhds hz)
        have hWz : DifferentiableAt ℝ W z := by
          have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => chartAt ℂ p (g w)) z :=
            (mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hzs.self_of_nhds).comp z
              (hgz.mdifferentiableAt (by simp))
          exact ((mdifferentiableAt_iff_differentiableAt.1 hmd).add_const k).add_const _
        exact hcomplex z hz hz' hWz
      rcases han.eventually_constant_or_nhds_le_map_nhds with hc | hop
      · exact hnc hc
      · refine hge (mem_ball_of_lift_nhds (hnorm _) (U := W '' {z | W z = ℓ z}) ?_ ?_)
        · rw [show lift (val (φ (P z₀))) = W z₀ from hWℓ.self_of_nhds.symm]
          exact hop (image_mem_map hWℓ)
        · rintro _ ⟨z, hz, rfl⟩
          exact ⟨_, mem_closedBall_zero_iff.2 (hnorm _), (hz : W z = ℓ z).symm⟩
    have hinj : InjOn lift (ball 0 1) := lift_spec.2.1.mono fun z hz =>
      (mem_ball_zero_iff.1 hz).le
    have hinv := Kleinian.Uniformisation.differentiableOn_invFunOn isOpen_ball
      lift_spec.2.2.1 hinj
    have himg : lift '' ball 0 1 ∈ 𝓝 (W z₀) := by
      rw [lift_spec.2.2.2.1]
      refine ConformalTriangle.openTriangle_spec.1.mem_nhds ?_
      rw [show W z₀ = ℓ z₀ from hWℓ.self_of_nhds, ← lift_spec.2.2.2.1]
      exact mem_image_of_mem lift (mem_ball_zero_iff.2 hlt)
    refine (((hinv.differentiableAt himg).comp z₀ hWℂ).congr_of_eventuallyEq ?_)
      |>.differentiableWithinAt
    have hcφ : ContinuousAt (fun z => val (φ (P z))) z₀ := (continuous_val.comp hφc).continuousAt.comp
      (BorderedRiemannSurface.continuousAt_insideParam hz₀.2)
    filter_upwards [hWℓ, hcφ.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt))]
      with z hz hzb
    show val (φ (P z)) = Function.invFunOn lift (ball 0 1) (W z)
    rw [hz, hinj.leftInvOn_invFunOn hzb]
  have hd : IsDiscMap (val ∘ φ) := ⟨continuous_val.comp hφc, hhol, hnorm, hbdry⟩
  refine ⟨hd, hd.isNowhereConstant fun q => ?_⟩
  obtain ⟨p, hp⟩ := (BorderedRiemannSurface.frequently_mem_interior q).exists
  refine ⟨p, ?_, fun hc => not_eventually_const_surface h hp ?_⟩
  · have : PreconnectedSpace X := ⟨(isPreconnected_source h).1⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  · filter_upwards [hc] with r hr
    rw [← hφ r, ← hφ p, val_injective (show val (φ r) = val (φ p) from hr)]

/-- **Uniqueness.** The curve is a translate of the triangle. -/
theorem exists_image_eq_translate :
    ∃ r : ℝ, (fun q => (u q, v q + r * Complex.I)) '' (Pm ∪ Pp ∪ E)ᶜ =
      (fun z => (triangleMap z, strip 1 z)) '' (bottom ∪ top ∪ {vertex})ᶜ := by
  have hv := CurveProjection.isStripMap h
  obtain ⟨φ, hφc, hφ⟩ := exists_discPoint h hn
  obtain ⟨hd, hnc⟩ := isDiscMap_discPoint h hφc hφ
  obtain ⟨p, hp, q, hq, ep, eq⟩ := exists_ends h
  have hφp : φ p = pole true := triangleMap_injective ((hφ p).trans ep)
  have hφq : φ q = pole false := triangleMap_injective ((hφ q).trans eq)
  obtain ⟨B, hB, hcount⟩ := hn.2
  have hsimple : ((val ∘ φ) '' {s | ¬ IsSimplePoint (val ∘ φ) s}).Finite :=
    (hd.finite_not_isSimplePoint hnc).image _
  have hpre : {z : CayleyDisc.Surface | triangleMap z ∈ B}.Countable :=
    hB.preimage triangleMap_injective
  obtain ⟨w, hw, hw'⟩ := ((hsimple.countable.union (hpre.image val)).dense_compl
    ℝ).inter_open_nonempty _ (isOpen_ball (x := (0 : ℂ)) (ε := 1))
    ⟨0, mem_ball_self one_pos⟩
  let z : CayleyDisc.Surface := ⟨w, ball_subset_closedBall hw⟩
  have hzi : ‖val z‖ < 1 := mem_ball_zero_iff.1 hw
  have haT := triangleMap_interior hzi
  have haoff : triangleMap z ∉ diagonalTorus.alphaSet ∪ diagonalTorus.betaSet ∪ B := by
    rintro (h' | h')
    · exact ((pieces_spec (Or.inl rfl)).2 haT).2 h'
    · exact hw' (Or.inr ⟨z, h', rfl⟩)
  have hfib : (val ∘ φ) ⁻¹' {w} = u ⁻¹' {triangleMap z} := by
    ext s
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, ← hφ s,
      triangleMap_injective.eq_iff, ← val_injective.eq_iff]
    rfl
  have hone : (u ⁻¹' {triangleMap z}).ncard = 1 := by
    classical
    have := (hcount _ haoff).symm.trans (domain_eq h hn fun h' => haoff (Or.inl h'))
    rw [multiplicity, if_pos haT] at this
    exact_mod_cast this
  have heb := bijOn_of_simple_fibre hd hnc (w₀ := w) hzi.le
    (fun s hs => by_contra fun hns => hw' (Or.inl ⟨s, hns, hs⟩)) (hfib ▸ hone)
  obtain ⟨a, ha, hm⟩ := exists_real_mobius_comp hv.isDiscMap hd hv.isNowhereConstant hnc
    (bijOn_completion h) heb (StripCover.IsStripMap.completion_of_mem_bot hp)
    (by simp [hφp, val_pole, centre]) (hv.completion_of_mem_top hq)
    (by simp [hφq, val_pole, centre])
  obtain ⟨r, hr⟩ := exists_translation ha
  have hφinj : Function.Injective φ := fun s t e => heb.injOn trivial trivial (congrArg val e)
  have hφsurj : Function.Surjective φ := fun s => by
    obtain ⟨t, -, ht⟩ := heb.surjOn (mem_closedBall_zero_iff.2 (norm_val_le s))
    exact ⟨t, val_injective ht⟩
  have hPm : ∀ s, s ∈ Pm ↔ φ s ∈ bottom := fun s => by
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [show s = p from (bijOn_completion h).injOn trivial trivial
        ((StripCover.IsStripMap.completion_of_mem_bot hs).trans
          (StripCover.IsStripMap.completion_of_mem_bot hp).symm)]
      exact hφp
    · rwa [hφinj ((hs : φ s = pole true).trans hφp.symm)]
  have hPp : ∀ s, s ∈ Pp ↔ φ s ∈ top := fun s => by
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [show s = q from (bijOn_completion h).injOn trivial trivial
        ((hv.completion_of_mem_top hs).trans (hv.completion_of_mem_top hq).symm)]
      exact hφq
    · rwa [hφinj ((hs : φ s = pole false).trans hφq.symm)]
  have hE : ∀ s, s ∈ E ↔ φ s = vertex := fun s => by
    rw [← h.eq_puncture_iff, ← hφ s, triangleMap_eq_puncture_iff]
  have hmem : ∀ s, s ∈ (Pm ∪ Pp ∪ E)ᶜ ↔ φ s ∈ (bottom ∪ top ∪ {vertex})ᶜ := fun s => by
    simp only [mem_compl_iff, mem_union, hPm, hPp, hE, mem_singleton_iff]
  have hheight : ∀ s ∈ (Pm ∪ Pp ∪ E)ᶜ,
      (u s, v s + r * Complex.I) = (triangleMap (φ s), strip 1 (φ s)) := by
    intro s hs
    have hs' : s ∉ Pm ∪ Pp := fun h' => hs (Or.inl h')
    have hp' : φ s ∉ bottom ∪ top := fun h' => (hmem s).1 hs (Or.inl h')
    refine Prod.ext (hφ s).symm (StripCover.toDisc_inj (by simpa using h.strip s hs')
      (TrivialStrip.strip_re_mem 1 _) ?_)
    rw [hr _ (h.strip s hs'), toDisc_strip hp', ← StripCover.IsStripMap.completion_of_notMem hs']
    exact (hm s).symm
  refine ⟨r, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨φ s, (hmem s).1 hs, (hheight s hs).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, rfl⟩ := hφsurj t
    exact ⟨s, (hmem s).2 ht, hheight s ((hmem s).2 ht)⟩

end Unique

/-- The translates of a translate are the translates. -/
theorem translates_translate (C : Set (diagonalTorus.Surface × ℂ)) (r : ℝ) :
    diagonalTorus.translates ((fun w => (w.1, w.2 + r * Complex.I)) '' C) =
      diagonalTorus.translates C := by
  have key : ∀ s : ℝ, (fun w : diagonalTorus.Surface × ℂ => (w.1, w.2 + s * Complex.I)) ''
      ((fun w => (w.1, w.2 + r * Complex.I)) '' C) =
      (fun w => (w.1, w.2 + (r + s : ℝ) * Complex.I)) '' C := fun s => by
    rw [image_image]
    refine image_congr fun w _ => Prod.ext rfl ?_
    push_cast
    ring
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, rfl⟩
    exact ⟨r + s, (key s).symm⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨s - r, (key (s - r)).trans (by rw [add_sub_cancel])⟩

/-- **The count of the triangle is one.** -/
theorem curveCount_triangle :
    diagonalTorus.curveCount structureFamily start finish [{((0 : Fin 4), (1 : Fin 4))}] = 1 := by
  have key : {O | ∃ n, diagonalTorus.embeddedIndex start finish n
      [{((0 : Fin 4), (1 : Fin 4))}] = 1 ∧ O ∈ diagonalTorus.imageModuliSpace structureFamily start
        finish n [{((0 : Fin 4), (1 : Fin 4))}]} =
      {diagonalTorus.translates
        ((fun z => (triangleMap z, strip 1 z)) '' (bottom ∪ top ∪ {vertex})ᶜ)} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨multiplicity, embeddedIndex_triangle,
      mem_image_of_mem _ ⟨_, _, _, _, _, _, triangleMap, strip 1, isCurve_triangle,
        isDomain_triangle, rfl⟩⟩, ?_⟩
    rintro O ⟨n, -, C, ⟨X, _, _, Pm, Pp, E, u, v, hC, hn, rfl⟩, rfl⟩
    have := hC.source.1
    have := hC.source.2
    obtain ⟨r, hr⟩ := exists_image_eq_translate hC hn
    rw [← hr, ← translates_translate _ r, image_image]
  rw [AnalyticBorderedDiagram.curveCount_eq_imageCount ⟨univ, Filter.univ_mem,
    structureFamily_mem univ⟩, AnalyticBorderedDiagram.imageCount, key, ncard_singleton,
    Nat.cast_one]

end BorderedFloer.TriangleCurve

end
