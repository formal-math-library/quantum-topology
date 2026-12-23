/-
The tube of a slice disc, conical near the sphere and beyond.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.CutOut
import Canon.Lemmas.Kirby.ZeroTrace.HandleMap
import Canon.Lemmas.Knot.DiscTube
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.Knot.SliceDiscParam
import Canon.Lemmas.Knot.SphereGerm

/-!
# Conical tubes of slice discs

A slice disc can be moved by a diffeomorphism of `ℝ⁴` that keeps the ball so that its tube becomes
the cone on a tube of the knot near the sphere.  The cone continues it outside the ball, so the
disc becomes a properly embedded plane with an embedded tube `ℂ × B²` whose radial coordinate is,
off a smaller ball, the modulus of the first coordinate.

## Main definitions and results

* `Knot.ConicalTube K`: such a tube.
* `Knot.IsSlice.nonempty_conicalTube`: every slice knot has one.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Knot

/-- A tube `ℂ × B²` of a plane of `ℝ⁴` that is the cone on a tube of `K` off a smaller ball. -/
structure ConicalTube (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) where
  /-- The tube. -/
  toFun : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)
  /-- The tube of the knot on which it is a cone. -/
  tube : Tube K
  /-- The number of twists between the two. -/
  twist : ℤ
  /-- The width of the shell in which the tube is conical. -/
  δ : ℝ
  δ_pos : 0 < δ
  δ_lt_one : δ < 1
  contDiffOn : ContDiffOn ℝ ∞ toFun (univ ×ˢ ball (0 : ℂ) 1)
  injOn : InjOn toFun (univ ×ˢ ball (0 : ℂ) 1)
  bijective_fderiv : ∀ q ∈ (univ : Set ℂ) ×ˢ ball (0 : ℂ) 1, Bijective (fderiv ℝ toFun q)
  /-- Inside, the tube stays inside the smaller ball. -/
  norm_le : ∀ z w, ‖z‖ ≤ 1 - δ → ‖w‖ < 1 → ‖toFun (z, w)‖ ≤ 1 - δ
  /-- Outside the smaller disc the tube is a cone. -/
  radial : ∀ z w, 1 - δ ≤ ‖z‖ → ‖w‖ < 1 →
    toFun (z, w) = ‖z‖ • toFun (‖z‖⁻¹ • z, w)
  /-- On the sphere it is the twisted tube of the knot. -/
  rim : ∀ (θ : ℝ) (w : ℂ), ‖w‖ < 1 →
    toFun ((Circle.exp θ : ℂ), w) = tube 0 (θ, (Circle.exp (twist * θ) : ℂ) * w)
  preserves : tube.PreservesOrientation (Manifold.sphereOrientation 3)

namespace IsSlice

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A smooth map that crosses the sphere outwards along the circle keeps the sides nearby. -/
theorem exists_outward_shell {F : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} (hF : ContDiff ℝ ∞ F) (ρ : ℝ)
    (hn : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ ρ → ‖F ((a : ℂ), b)‖ = 1)
    (hd : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ ρ →
      0 < ⟪F ((a : ℂ), b), fderiv ℝ F ((a : ℂ), b) ((a : ℂ), 0)⟫_ℝ) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ q : ℂ × ℂ, ‖q.2‖ ≤ ρ → 1 - d < ‖q.1‖ → ‖q.1‖ < 1 + d →
      ‖F q‖ = 1 → ‖q.1‖ = 1 := by
  set P : Set (ℂ × ℂ) := {q | 0 < ⟪F q, fderiv ℝ F q (q.1, 0)⟫_ℝ}
  have hP : IsOpen P := isOpen_lt continuous_const
    (hF.continuous.inner ((hF.continuous_fderiv (by simp)).clm_apply
      (continuous_fst.prodMk continuous_const)))
  have hC : IsCompact (sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ρ) :=
    (isCompact_sphere 0 1).prod (isCompact_closedBall 0 ρ)
  obtain ⟨η, hη, hηP⟩ := hC.exists_thickening_subset_open hP (fun q hq => by
    exact hd ⟨q.1, hq.1⟩ q.2 (mem_closedBall_zero_iff.1 hq.2))
  refine ⟨min η (1 / 2), lt_min hη one_half_pos, (min_le_right _ _).trans_lt one_half_lt_one,
    fun q hb h1 h2 h3 => ?_⟩
  have hη1 := min_le_left η (1 / 2 : ℝ)
  have hη2 := min_le_right η (1 / 2 : ℝ)
  set d := min η (1 / 2 : ℝ)
  obtain ⟨x, hx, -⟩ := Kirby.HandleMap.exists_circle_eq_smul (a := q.1)
    (norm_pos_iff.1 (by linarith))
  set g : ℝ → ℝ := fun s => ‖F (s • (x : ℂ), q.2)‖ ^ 2
  have hg : ∀ s, HasDerivAt g
      (2 * ⟪F (s • (x : ℂ), q.2), fderiv ℝ F (s • (x : ℂ), q.2) ((x : ℂ), 0)⟫_ℝ) s := fun s => by
    have hl : HasDerivAt (fun s : ℝ => (s • (x : ℂ), q.2)) ((x : ℂ), (0 : ℂ)) s := by
      simpa using ((hasDerivAt_id s).smul_const (x : ℂ)).prodMk (hasDerivAt_const s q.2)
    exact ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hl).norm_sq
  have hmono : StrictMonoOn g (Ioo (1 - d) (1 + d)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun s _ => (hg s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ioo] at hs
    rw [(hg s).deriv]
    have hs0 : 0 < s := by linarith [hs.1]
    have hmem : (s • (x : ℂ), q.2) ∈ P := hηP (mem_thickening_iff.2 ⟨((x : ℂ), q.2),
      ⟨x.2, mem_closedBall_zero_iff.2 hb⟩, by
      rw [dist_prod_same_right, dist_eq_norm,
        show s • (x : ℂ) - (x : ℂ) = (s - 1) • (x : ℂ) by rw [sub_smul, one_smul],
        norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)
    change 0 < ⟪F _, fderiv ℝ F _ (s • (x : ℂ), 0)⟫_ℝ at hmem
    rw [show ((s • (x : ℂ)), (0 : ℂ)) = s • ((x : ℂ), (0 : ℂ)) by simp, map_smul,
      real_inner_smul_right] at hmem
    exact mul_pos two_pos (pos_of_mul_pos_right hmem hs0.le)
  refine hmono.injOn ⟨h1, h2⟩ ⟨by linarith, by linarith⟩ ?_
  simp only [g, one_smul, ← hx, h3, hn x q.2 hb]

/-- A diffeomorphism keeping the ball makes a disc tube conical near the rim of the disc. -/
theorem exists_conical_diffeomorph {Δ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {r : ℝ} (hr : 0 < r)
    (hΔ : ContDiff ℝ ∞ Δ) (hi : InjOn Δ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) r))
    (hb : ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) r, Bijective (fderiv ℝ Δ q))
    (hn : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r → ‖Δ ((a : ℂ), b)‖ = 1)
    (hout : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r →
      0 < ⟪Δ ((a : ℂ), b), fderiv ℝ Δ ((a : ℂ), b) ((a : ℂ), 0)⟫_ℝ) :
    ∃ Θ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ Θ ∧ Injective Θ ∧
      (∀ x, Bijective (fderiv ℝ Θ x)) ∧ (∀ x, ‖Θ x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
      (∀ x, ‖Θ x‖ = 1 ↔ ‖x‖ = 1) ∧
      ∀ᶠ q in 𝓝ˢ (sphere (0 : ℂ) 1 ×ˢ {(0 : ℂ)}),
        Θ (Δ q) = ‖q.1‖ • Δ (‖q.1‖⁻¹ • q.1, q.2) := by
  -- the modulus, smoothed at the origin
  set ν : ℂ → ℝ := fun z => √(‖z‖ ^ 2 + (1 - Real.smoothTransition (16 * ‖z‖ ^ 2))) with hνdef
  have hν0 : ∀ z : ℂ, 0 < ‖z‖ ^ 2 + (1 - Real.smoothTransition (16 * ‖z‖ ^ 2)) := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [Real.smoothTransition.zero_of_nonpos le_rfl]
    · have := Real.smoothTransition.le_one (16 * ‖z‖ ^ 2)
      have : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.2 hz) 2
      linarith
  have hνs : ContDiff ℝ ∞ ν :=
    (((contDiff_norm_sq ℝ).add (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_norm_sq ℝ))))).sqrt fun z => (hν0 z).ne')
  have hνe : ∀ z : ℂ, 1 / 4 ≤ ‖z‖ → ν z = ‖z‖ := fun z hz => by
    simp only [hνdef]
    rw [Real.smoothTransition.one_of_one_le (by nlinarith), sub_self, add_zero,
      Real.sqrt_sq (norm_nonneg z)]
  set L : ℂ × ℂ → EuclideanSpace ℝ (Fin 4) := fun q =>
    ν q.1 • Δ ((ν q.1)⁻¹ • q.1, q.2) with hLdef
  have hLs : ContDiff ℝ ∞ L :=
    (hνs.comp contDiff_fst).smul (hΔ.comp ((((hνs.comp contDiff_fst).inv
      fun q => (Real.sqrt_pos.2 (hν0 q.1)).ne').smul contDiff_fst).prodMk contDiff_snd))
  have hLe : ∀ q : ℂ × ℂ, 1 / 4 ≤ ‖q.1‖ → L q = ‖q.1‖ • Δ (‖q.1‖⁻¹ • q.1, q.2) := fun q hq => by
    simp only [hLdef, hνe _ hq]
  have hLc : ∀ (a : Circle) (b : ℂ), L ((a : ℂ), b) = Δ ((a : ℂ), b) := fun a b => by
    rw [hLe _ (by norm_num [Circle.norm_coe])]
    simp [Circle.norm_coe]
  -- injectivity and shells
  set K₀ : Set (ℂ × ℂ) := sphere (0 : ℂ) 1 ×ˢ {(0 : ℂ)}
  have hK₀ : IsCompact K₀ := (isCompact_sphere 0 1).prod isCompact_singleton
  have hK₀sub : K₀ ⊆ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) r :=
    prod_mono sphere_subset_closedBall (by simpa using hr.le)
  obtain ⟨t, ht, hti⟩ : ∃ t ∈ 𝓝ˢ K₀, InjOn Δ t :=
    InjOn.exists_mem_nhdsSet (hi.mono hK₀sub) hK₀ (fun q _ => hΔ.continuous.continuousAt)
      fun q hq => by
        obtain ⟨Γ, h1, -, h3, -⟩ :=
          Kirby.HandleMap.exists_localInverse hΔ (hb q (hK₀sub hq)) isOpen_univ (mem_univ _)
        exact ⟨Γ.source, Γ.open_source.mem_nhds h1,
          fun x hx y hy e => Γ.injOn hx hy (by rw [h3, h3, e])⟩
  have hbev : {q | Bijective (fderiv ℝ Δ q)} ∈ 𝓝ˢ K₀ := mem_nhdsSet_iff_forall.2 fun q hq =>
    Kirby.HandleMap.eventually_bijective_fderiv hΔ (hb q (hK₀sub hq))
  obtain ⟨O₁, hO₁, hK₀O₁, hO₁t⟩ := mem_nhdsSet_iff_exists.1 (inter_mem ht hbev)
  obtain ⟨d, hd0, hd1, hd⟩ := exists_outward_shell hΔ r hn hout
  set O := O₁ ∩ {q : ℂ × ℂ | (1 - d < ‖q.1‖ ∧ ‖q.1‖ < 1 + d) ∧ ‖q.2‖ < r}
  have hO : IsOpen O := hO₁.inter (((isOpen_lt continuous_const continuous_fst.norm).inter
    (isOpen_lt continuous_fst.norm continuous_const)).inter
    (isOpen_lt continuous_snd.norm continuous_const))
  have hK₀O : K₀ ⊆ O := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    refine ⟨hK₀O₁ ⟨hz, hw⟩, ⟨?_, ?_⟩, ?_⟩
    · simp only [mem_sphere_zero_iff_norm.1 hz]; linarith
    · simp only [mem_sphere_zero_iff_norm.1 hz]; linarith
    · simpa [show w = 0 from hw] using hr
  have hiO : InjOn Δ O := hti.mono fun q hq => (hO₁t hq.1).1
  obtain ⟨hUo, hinv⟩ := Kirby.HandleMap.isOpen_image_and_contDiffOn_invFunOn hΔ hO hiO
    fun q hq => (hO₁t hq.1).2
  set f := L ∘ invFunOn Δ O
  have hf : ∀ q ∈ O, f (Δ q) = L q := fun q hq => congrArg L (hiO.leftInvOn_invFunOn hq)
  have hv : Δ ((1 : ℂ), (r : ℂ)) ∉ Δ '' K₀ := by
    rintro ⟨q, hq, e⟩
    have h := hi (hK₀sub hq) ⟨by simp, by simpa using (abs_of_pos hr).le⟩ e
    have h2 := hq.2
    rw [h, mem_singleton_iff, Complex.ofReal_eq_zero] at h2
    exact hr.ne' h2
  obtain ⟨Θ, hΘ, hΘb, hΘd, hΘle, hΘeq, hΘf⟩ := exists_diffeomorph_extending_sphereGerm
    (hK₀.image hΔ.continuous) hUo (image_mono hK₀O)
    (by
      rintro x ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm, show w = 0 from hw]
      exact hn ⟨z, hz⟩ 0 (by simpa using hr.le))
    (v := Δ ((1 : ℂ), (r : ℂ))) (by simpa using hn 1 (r : ℂ) (by simpa using (abs_of_pos hr).le))
    hv (f := f) (hLs.comp_contDiffOn hinv)
    (by
      rintro x ⟨q, hq, rfl⟩ hx
      rw [hf q hq]
      obtain ⟨⟨h1, h2⟩, h3⟩ := hq.2
      exact hLc ⟨q.1, mem_sphere_zero_iff_norm.2 (hd q h3.le h1 h2 hx)⟩ q.2)
    (by
      rintro x ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      obtain rfl : w = 0 := hw
      obtain ⟨a, rfl⟩ : ∃ a : Circle, (a : ℂ) = z := ⟨⟨z, hz⟩, rfl⟩
      have hmem : ((a : ℂ), (0 : ℂ)) ∈ O := hK₀O ⟨hz, rfl⟩
      have hfd : DifferentiableAt ℝ f (Δ ((a : ℂ), 0)) :=
        ((hLs.comp_contDiffOn hinv).contDiffAt (hUo.mem_nhds ⟨_, hmem, rfl⟩)).differentiableAt
          (by simp)
      have heq : (fderiv ℝ f (Δ ((a : ℂ), 0))).comp (fderiv ℝ Δ ((a : ℂ), 0)) =
          fderiv ℝ L ((a : ℂ), 0) := by
        rw [← fderiv_comp _ hfd (hΔ.differentiable (by simp) _)]
        exact (eventuallyEq_of_mem (hO.mem_nhds hmem) fun y hy => hf y hy).fderiv_eq
      obtain ⟨u, hu⟩ := (hb _ (hK₀sub ⟨hz, rfl⟩)).2 (Δ ((a : ℂ), 0))
      have h1 : ⟪Δ ((a : ℂ), 0), fderiv ℝ Δ ((a : ℂ), 0) u⟫_ℝ = 1 := by
        rw [hu, real_inner_self_eq_norm_sq, hn a 0 (by simpa using hr.le), one_pow]
      rw [Kirby.HandleMap.inner_fderiv_eq hΔ hr hn] at h1
      have h2 : fderiv ℝ f (Δ ((a : ℂ), 0)) (Δ ((a : ℂ), 0)) = fderiv ℝ L ((a : ℂ), 0) u := by
        rw [← heq, ContinuousLinearMap.comp_apply, hu]
      have hL1 : fderiv ℝ L ((a : ℂ), 0) ((a : ℂ), 0) = Δ ((a : ℂ), 0) := by
        have hl : HasDerivAt (fun s : ℝ => (s • (a : ℂ), (0 : ℂ))) ((a : ℂ), (0 : ℂ)) 1 := by
          simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (a : ℂ)).prodMk
            (hasDerivAt_const (1 : ℝ) (0 : ℂ))
        have hcomp := (hLs.differentiable (by simp)
          ((a : ℂ), (0 : ℂ))).hasFDerivAt.comp_hasDerivAt_of_eq
          (1 : ℝ) hl (by simp)
        refine hcomp.unique (((hasDerivAt_id (1 : ℝ)).smul_const (Δ ((a : ℂ), 0))).congr_of_eventuallyEq
          ?_ |>.congr_deriv (one_smul ℝ _))
        filter_upwards [eventually_gt_nhds (show (1 / 4 : ℝ) < 1 by norm_num)] with s hs
        have hs0 : 0 < s := by linarith
        have hn1 : ‖s • (a : ℂ)‖ = s := by
          rw [norm_smul, Real.norm_of_nonneg hs0.le, Circle.norm_coe, mul_one]
        rw [comp_apply, hLe _ (by rw [hn1]; exact hs.le)]
        simp only [hn1, inv_smul_smul₀ hs0.ne', id_eq]
      rw [h2, real_inner_comm, ← hLc a 0,
        Kirby.HandleMap.inner_fderiv_eq hLs hr (fun a b hb' => by rw [hLc]; exact hn a b hb'),
        hL1, hLc, real_inner_self_eq_norm_sq, hn a 0 (by simpa using hr.le), one_pow, mul_one]
      exact pos_of_mul_pos_left (h1 ▸ one_pos) (hout a 0 (by simpa using hr.le)).le)
  refine ⟨Θ, hΘ, hΘb.1, hΘd, hΘle, hΘeq, ?_⟩
  rw [eventually_nhdsSet_iff_forall]
  intro q hq
  filter_upwards [hΔ.continuous.continuousAt.eventually
    (eventually_nhdsSet_iff_forall.1 hΘf _ ⟨q, hq, rfl⟩), hO.mem_nhds (hK₀O hq),
    (isOpen_lt continuous_const continuous_fst.norm).mem_nhds
      (show (1 / 4 : ℝ) < ‖q.1‖ by rw [mem_sphere_zero_iff_norm.1 hq.1]; norm_num)] with y hy hyO h4
  rw [hy, hf y hyO, hLe y h4.le]

/-- **Slice knots have conical tubes.** -/
theorem nonempty_conicalTube (hK : IsSlice K) : Nonempty (ConicalTube K) := by
  obtain ⟨C⟩ := CutOut.nonempty K
  obtain ⟨d, hd, hdi, hdd, hdin, hdK, hdout⟩ := hK.exists_disc
  obtain ⟨n, Δ₀, r₀, hr₀, -, hΔ, hΔi, hΔd, hΔin, hΔT, hΔout, -⟩ :=
    C.T.exists_discTube hd hdi hdd hdin hdK hdout
  have hn : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r₀ → ‖Δ₀ ((a : ℂ), b)‖ = 1 := fun a b hb => by
    obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = a := ⟨_, Circle.exp_arg a⟩
    rw [hΔT θ b hb]
    exact norm_eq_of_mem_sphere _
  obtain ⟨Θ, hΘ, hΘi, hΘd, hΘle, hΘeq, hΘΔ⟩ := exists_conical_diffeomorph hr₀ hΔ hΔi hΔd hn
    fun a b hb => hΔout a b (Circle.norm_coe a) hb
  obtain ⟨W, hW, hK₀W, hWeq⟩ := mem_nhdsSet_iff_exists.1 hΘΔ
  obtain ⟨η, hη, hηW⟩ := ((isCompact_sphere (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℂ)))).exists_thickening_subset_open hW hK₀W
  set r := min r₀ (η / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hη)
  set η' := min η (1 / 2)
  have hη' : 0 < η' := lt_min hη one_half_pos
  have hη'2 : η' ≤ 1 / 2 := min_le_right _ _
  have hshell : ∀ (z w : ℂ), |‖z‖ - 1| < η' → ‖w‖ ≤ r →
      Θ (Δ₀ (z, w)) = ‖z‖ • Δ₀ (‖z‖⁻¹ • z, w) := fun z w hz hw => by
    obtain ⟨x, -, hx⟩ := Kirby.HandleMap.exists_circle_eq_smul (a := z)
      (norm_pos_iff.1 (by linarith [abs_lt.1 hz]))
    refine hWeq (a := (z, w)) (hηW (mem_thickening_iff.2 ⟨((x : ℂ), 0), ⟨x.2, rfl⟩, ?_⟩))
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_eq_norm, hx]
      exact hz.trans_le (min_le_left _ _)
    · rw [dist_zero_right]
      linarith [min_le_right r₀ (η / 2)]
  have hTin : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ ≤ r₀ → ‖Θ (Δ₀ (z, w))‖ < 1 := fun z w hz hw =>
    lt_of_le_of_ne ((hΘle _).2 (hΔin z w hz hw).le) fun h =>
      (hΔin z w hz hw).ne ((hΘeq _).1 h)
  have hC : IsCompact (closedBall (0 : ℂ) (1 - η' / 2) ×ˢ closedBall (0 : ℂ) r) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨q₀, hq₀, hmax⟩ := hC.exists_isMaxOn (f := fun q => ‖Θ (Δ₀ q)‖)
    ⟨(0, 0), mem_closedBall_self (by linarith), mem_closedBall_self hr.le⟩
    (hΘ.continuous.comp hΔ.continuous).norm.continuousOn
  set c := ‖Θ (Δ₀ q₀)‖
  have hc : c < 1 := hTin q₀.1 q₀.2
    ((mem_closedBall_zero_iff.1 hq₀.1).trans_lt (by linarith))
    ((mem_closedBall_zero_iff.1 hq₀.2).trans (min_le_left _ _))
  set δ := min (η' / 2) (1 - c)
  have hδ : 0 < δ := lt_min (half_pos hη') (by linarith)
  have hδ1 : δ ≤ η' / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 - c := min_le_right _ _
  -- the tube, continued as a cone
  set E : ℂ × ℂ → EuclideanSpace ℝ (Fin 4) := fun q =>
    if ‖q.1‖ < 1 then Θ (Δ₀ (q.1, (r : ℂ) * q.2))
    else ‖q.1‖ • Θ (Δ₀ (‖q.1‖⁻¹ • q.1, (r : ℂ) * q.2)) with hEdef
  have hrw : ∀ w : ℂ, ‖w‖ < 1 → ‖(r : ℂ) * w‖ ≤ r := fun w hw => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hw.le
  have hEin : ∀ z w : ℂ, ‖z‖ < 1 → E (z, w) = Θ (Δ₀ (z, (r : ℂ) * w)) := fun z w hz => if_pos hz
  have hunit : ∀ z : ℂ, z ≠ 0 → ‖(‖z‖⁻¹ • z)‖ = 1 := fun z hz => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  have hfix : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ ≤ r → Θ (Δ₀ (a, b)) = Δ₀ (a, b) := fun a b ha hb => by
    have h := hshell a b (by rw [ha, sub_self, abs_zero]; exact hη') hb
    rwa [ha, one_smul, inv_one, one_smul] at h
  have hEcone : ∀ z w : ℂ, 1 - η' < ‖z‖ → ‖w‖ < 1 →
      E (z, w) = ‖z‖ • Δ₀ (‖z‖⁻¹ • z, (r : ℂ) * w) := fun z w hz hw => by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    rcases lt_or_ge ‖z‖ 1 with h | h
    · rw [hEin z w h, hshell z _ (abs_lt.2 ⟨by linarith, by linarith⟩) (hrw w hw)]
    · simp only [hEdef, not_lt.2 h, if_false, hfix _ _ (hunit z hz0) (hrw w hw)]
  have hlin : ContDiff ℝ ∞ fun q : ℂ × ℂ => (q.1, (r : ℂ) * q.2) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hin : ContDiff ℝ ∞ fun q : ℂ × ℂ => Θ (Δ₀ (q.1, (r : ℂ) * q.2)) :=
    hΘ.comp (hΔ.comp hlin)
  have hEnear : ∀ q : ℂ × ℂ, ‖q.1‖ < 1 → E =ᶠ[𝓝 q] fun q => Θ (Δ₀ (q.1, (r : ℂ) * q.2)) :=
    fun q hq => eventuallyEq_of_mem ((isOpen_lt continuous_fst.norm continuous_const).mem_nhds hq)
      fun p hp => hEin p.1 p.2 hp
  have hnorm : ∀ z w : ℂ, 1 - η' < ‖z‖ → ‖w‖ < 1 → ‖E (z, w)‖ = ‖z‖ := fun z w hz hw => by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [hEcone z w hz hw, norm_smul, norm_norm,
      hn ⟨_, mem_sphere_zero_iff_norm.2 (hunit z hz0)⟩ _ ((hrw w hw).trans (min_le_left _ _)),
      mul_one]
  have hmem : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ < 1 → (z, (r : ℂ) * w) ∈
      closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) r₀ := fun z w hz hw =>
    ⟨mem_closedBall_zero_iff.2 hz,
      mem_closedBall_zero_iff.2 ((hrw w hw).trans (min_le_left _ _))⟩
  have hbij : ∀ q : ℂ × ℂ, ‖q.1‖ ≤ 1 → ‖q.2‖ < 1 →
      Bijective (fderiv ℝ (fun q : ℂ × ℂ => Θ (Δ₀ (q.1, (r : ℂ) * q.2))) q) := fun q h1 h2 => by
    let A : (ℂ × ℂ) →L[ℝ] ℂ × ℂ :=
      (ContinuousLinearMap.id ℝ ℂ).prodMap (r • ContinuousLinearMap.id ℝ ℂ)
    have hA : (fun q : ℂ × ℂ => (q.1, (r : ℂ) * q.2)) = A :=
      funext fun q => Prod.ext rfl Complex.real_smul.symm
    have hd : HasFDerivAt (fun q : ℂ × ℂ => (q.1, (r : ℂ) * q.2)) A q := hA ▸ A.hasFDerivAt
    have h := ((hΘ.differentiable (by simp) _).hasFDerivAt.comp q
      (((hΔ.differentiable (by simp) _).hasFDerivAt).comp q hd)).fderiv
    change Bijective (fderiv ℝ (Θ ∘ Δ₀ ∘ fun q : ℂ × ℂ => (q.1, (r : ℂ) * q.2)) q)
    rw [h]
    refine (hΘd _).comp ((hΔd _ (hmem q.1 q.2 h1 h2)).comp ⟨fun u v e => ?_, fun v =>
      ⟨(v.1, r⁻¹ • v.2), Prod.ext rfl (smul_inv_smul₀ hr.ne' _)⟩⟩)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 (smul_right_injective ℂ hr.ne' e2)
  refine ⟨⟨E, C.T.scale r hr.ne', n, δ, hδ, by linarith, fun q hq => ?_, fun p hp q hq e => ?_,
    fun q hq => ?_, fun z w hz hw => ?_, fun z w hz hw => ?_, fun θ w hw => ?_,
    Tube.scale_preservesOrientation C.preserves hr⟩⟩
  · -- smoothness
    rcases lt_or_ge ‖q.1‖ 1 with h | h
    · exact (hin.contDiffAt.congr_of_eventuallyEq (hEnear q h)).contDiffWithinAt
    have h0 : q.1 ≠ 0 := norm_pos_iff.1 (by linarith)
    have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖) q :=
      (contDiffAt_norm ℝ h0).comp q contDiffAt_fst
    refine (((h1.smul (hΔ.contDiffAt.comp q (((h1.inv (norm_ne_zero_iff.2 h0)).smul
      contDiffAt_fst).prodMk ((contDiffAt_const (c := (r : ℂ))).mul
      contDiffAt_snd))))).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
      (show 1 - η' < ‖q.1‖ by linarith), (isOpen_lt continuous_snd.norm continuous_const).mem_nhds
      (show ‖q.2‖ < 1 from mem_ball_zero_iff.1 hq.2)] with p hp hp'
    exact hEcone p.1 p.2 hp hp'
  · -- injectivity
    have hp2 := mem_ball_zero_iff.1 hp.2
    have hq2 := mem_ball_zero_iff.1 hq.2
    have hiff : ∀ z w : ℂ, ‖w‖ < 1 → (‖E (z, w)‖ < 1 ↔ ‖z‖ < 1) := fun z w hw =>
      ⟨fun h => by_contra fun h' => by rw [hnorm z w (by linarith) hw] at h; linarith,
        fun h => hEin z w h ▸ hTin z _ h ((hrw w hw).trans (min_le_left _ _))⟩
    have hre : ∀ {z z' w w' : ℂ}, ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → ‖w‖ < 1 → ‖w'‖ < 1 →
        Δ₀ (z, (r : ℂ) * w) = Δ₀ (z', (r : ℂ) * w') → z = z' ∧ w = w' :=
      fun hz hz' hw hw' e' => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hΔi (hmem _ _ hz hw) (hmem _ _ hz' hw') e')
      exact ⟨e1, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') e2⟩
    have heq : ‖E (p.1, p.2)‖ = ‖E (q.1, q.2)‖ := congrArg norm e
    rcases lt_or_ge ‖p.1‖ 1 with h | h
    · have h' : ‖q.1‖ < 1 := (hiff _ _ hq2).1 (heq ▸ (hiff _ _ hp2).2 h)
      obtain ⟨e1, e2⟩ := hre h.le h'.le hp2 hq2 (hΘi (by rw [← hEin _ _ h, ← hEin _ _ h']; exact e))
      exact Prod.ext e1 e2
    · have h' : 1 ≤ ‖q.1‖ := not_lt.1 fun h' => by
        have := (hiff _ _ hp2).1 (heq.symm ▸ (hiff _ _ hq2).2 h')
        linarith
      rw [hnorm _ _ (by linarith) hp2, hnorm _ _ (by linarith) hq2] at heq
      have e' : E (p.1, p.2) = E (q.1, q.2) := e
      rw [hEcone _ _ (by linarith) hp2, hEcone _ _ (by linarith) hq2, heq] at e'
      have hq0 : q.1 ≠ 0 := norm_pos_iff.1 (by linarith)
      obtain ⟨e1, e2⟩ := hre (by rw [← heq, hunit p.1 (norm_pos_iff.1 (by linarith))])
        (hunit q.1 hq0).le hp2 hq2 (smul_right_injective _ (norm_ne_zero_iff.2 hq0) e')
      exact Prod.ext (smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 hq0)) e1) e2
  · -- the differential
    have hq2 := mem_ball_zero_iff.1 hq.2
    rcases lt_or_ge ‖q.1‖ 1 with h | h
    · rw [(hEnear q h).fderiv_eq]
      exact hbij q h.le hq2
    set s := ‖q.1‖
    have hs : 0 < s := by linarith
    let A : (ℂ × ℂ) →L[ℝ] ℂ × ℂ :=
      (s⁻¹ • ContinuousLinearMap.id ℝ ℂ).prodMap (ContinuousLinearMap.id ℝ ℂ)
    have hA1 : ‖(A q).1‖ = 1 := hunit q.1 (norm_pos_iff.1 hs)
    have hshape : E =ᶠ[𝓝 q]
        fun p => s • (fun q : ℂ × ℂ => Θ (Δ₀ (q.1, (r : ℂ) * q.2))) (A p) := by
      have hAc : Continuous fun p : ℂ × ℂ => ‖(A p).1‖ := (continuous_fst.comp A.continuous).norm
      filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
        (show 1 - η' < ‖q.1‖ by linarith),
        (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hq2,
        (hAc.isOpen_preimage _ (isOpen_Ioo (a := 1 - η') (b := 1 + η'))).mem_nhds
          (show ‖(A q).1‖ ∈ Ioo (1 - η') (1 + η') by rw [hA1]; exact ⟨by linarith, by linarith⟩)]
        with p hp hp' hp''
      show E (p.1, p.2) = s • Θ (Δ₀ (s⁻¹ • p.1, (r : ℂ) * p.2))
      rw [hEcone _ _ hp hp', hshell (s⁻¹ • p.1) _
        (abs_lt.2 ⟨by linarith [hp''.1, show ‖(A p).1‖ = ‖s⁻¹ • p.1‖ from rfl],
          by linarith [hp''.2, show ‖(A p).1‖ = ‖s⁻¹ • p.1‖ from rfl]⟩) (hrw _ hp')]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), smul_smul, smul_smul]
      congr 1
      · field_simp
      · congr 2
        have : ‖p.1‖ ≠ 0 := by linarith
        field_simp
    rw [hshape.fderiv_eq]
    have hd := ((hin.differentiable (by simp) (A q)).hasFDerivAt.comp q A.hasFDerivAt).const_smul s
    change Bijective (fderiv ℝ (s • (fun q : ℂ × ℂ => Θ (Δ₀ (q.1, (r : ℂ) * q.2))) ∘ A) q)
    rw [hd.fderiv]
    have hsm : Bijective fun v : EuclideanSpace ℝ (Fin 4) => s • v :=
      ⟨smul_right_injective _ hs.ne', fun v => ⟨s⁻¹ • v, smul_inv_smul₀ hs.ne' v⟩⟩
    refine hsm.comp ((hbij (A q) hA1.le (by exact hq2)).comp ⟨fun u v e => ?_, fun v =>
        ⟨(s • v.1, v.2), Prod.ext (inv_smul_smul₀ hs.ne' _) rfl⟩⟩)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext (smul_right_injective ℂ (inv_ne_zero hs.ne') e1) e2
  · -- inside the smaller ball
    rcases le_or_gt ‖z‖ (1 - η' / 2) with h | h
    · rw [hEin z w (by linarith)]
      exact (hmax (show (z, (r : ℂ) * w) ∈ closedBall (0 : ℂ) (1 - η' / 2) ×ˢ closedBall (0 : ℂ) r
        from ⟨mem_closedBall_zero_iff.2 h, mem_closedBall_zero_iff.2 (hrw w hw)⟩)).trans
          (by linarith)
    · rw [hnorm z w (by linarith) hw]
      exact hz
  · -- the cone
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [hEcone z w (by linarith) hw, hEcone _ w (by rw [hunit z hz0]; linarith) hw, hunit z hz0,
      inv_one, one_smul, one_smul]
  · -- the rim
    rw [hEcone _ w (by rw [Circle.norm_coe]; linarith) hw, Circle.norm_coe, inv_one, one_smul,
      one_smul, hΔT θ _ ((hrw w hw).trans (min_le_left _ _)), Tube.scale_apply]
    congr 3
    ring

end IsSlice

end Knot
