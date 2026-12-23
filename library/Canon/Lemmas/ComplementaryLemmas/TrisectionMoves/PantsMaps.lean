/-
Smooth self-maps of the disc with two holes that permute its boundary circles.
-/
import Canon.Lemmas.FloerAnalysis.MOV.PlanePants
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Published3.Braid.PlaneHalfTwist
import Mathlib.GroupTheory.Perm.Sign

/-!
# Permuting the boundary circles of a pair of pants

The outer circle and the two holes of the standard pair of pants play the same role: every
permutation of its three boundary circles is that of an embedding of the pair of pants into itself.
The two holes change places under a half twist about their midpoint.  The outer circle and the
hole about `0` change places under a map along the rays, which is an inversion near the circle of
the other hole.

## Main results

* `ComplementaryLemmas.TrisectionMoves.exists_isPantsMap`: the self-maps.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.TrisectionMoves

open FloerAnalysis

/-- The boundary circles of the disc with two holes, the outer one first. -/
def pantsCircle : Fin 3 → Set ℂ :=
  ![sphere 0 3, sphere 0 (1 / 4), sphere 1 (1 / 4)]

/-- The map `f` embeds the disc with two holes into itself, smoothly and with a smooth inverse,
and permutes the boundary circles by `σ`. -/
structure IsPantsMap (σ : Equiv.Perm (Fin 3)) (f : ℂ → ℂ) : Prop where
  /-- Near the disc with two holes the map is a local diffeomorphism. -/
  isLocalDiffeomorphOn : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (Manifold3.discWithHoles 2)
  /-- The map is injective on the disc with two holes. -/
  injOn : InjOn f (Manifold3.discWithHoles 2)
  /-- The disc with two holes goes into itself. -/
  mapsTo : MapsTo f (Manifold3.discWithHoles 2) (Manifold3.discWithHoles 2)
  /-- The boundary circles are permuted. -/
  image_circle : ∀ k, f '' pantsCircle k = pantsCircle (σ k)

/-- Self-maps of the disc with two holes compose. -/
theorem IsPantsMap.comp {σ τ : Equiv.Perm (Fin 3)} {f g : ℂ → ℂ} (hf : IsPantsMap σ f)
    (hg : IsPantsMap τ g) : IsPantsMap (σ * τ) (f ∘ g) where
  isLocalDiffeomorphOn x :=
    (hg.isLocalDiffeomorphOn x).comp _ _ (hf.isLocalDiffeomorphOn ⟨g x, hg.mapsTo x.2⟩)
  injOn := hf.injOn.comp hg.injOn hg.mapsTo
  mapsTo := hf.mapsTo.comp hg.mapsTo
  image_circle k := by
    rw [image_comp, hg.image_circle, hf.image_circle, Equiv.Perm.mul_apply]

/-- The image of a set is another one when an inverse leads back. -/
theorem image_eq_of_inverse {f g : ℂ → ℂ} {A B : Set ℂ} (h : ∀ z ∈ A, f z ∈ B)
    (h' : ∀ w ∈ B, g w ∈ A ∧ f (g w) = w) : f '' A = B :=
  Subset.antisymm (image_subset_iff.2 h) fun w hw => ⟨g w, h' w hw⟩

/-- A half twist exchanges the two holes. -/
theorem exists_isPantsMap_holes : ∃ f, IsPantsMap (Equiv.swap 1 2) f := by
  let ρ : Published3.TwistProfile :=
    { toFun := fun t => Real.smoothTransition ((2 - t) * (4 / 5))
      inner := 3 / 4
      outer := 2
      inner_pos := by norm_num
      contDiff := Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub contDiff_id).mul contDiff_const)
      eq_one := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
      eq_zero := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith) }
  let f := Published3.smoothHalfTwist ρ (1 / 2) 1
  have hf : ∀ z, f z = ρ.rotate (1 / 2) Real.pi z := fun z => by
    show ρ.rotate (1 / 2) ((1 : ℤ) * Real.pi) z = _
    rw [Int.cast_one, one_mul]
  have hn : ∀ z, ‖f z - 1 / 2‖ = ‖z - 1 / 2‖ := fun z => by rw [hf, ρ.norm_rotate_sub]
  have hin : ∀ z, ‖z - 1 / 2‖ ≤ 3 / 4 → f z = 1 - z := fun z hz => by
    rw [hf, Published3.TwistProfile.rotate, ρ.eq_one _ hz, mul_one, Complex.exp_pi_mul_I]
    ring
  have hout : ∀ z, 2 ≤ ‖z - 1 / 2‖ → f z = z := fun z hz => by
    rw [hf, Published3.TwistProfile.rotate, ρ.eq_zero _ hz]
    simp
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hd : ∀ z : ℂ, |‖z‖ - ‖z - 1 / 2‖| ≤ 1 / 2 ∧ |‖z - 1‖ - ‖z - 1 / 2‖| ≤ 1 / 2 := fun z => by
    constructor
    · simpa [h2] using abs_norm_sub_norm_le z (z - 1 / 2)
    · have := abs_norm_sub_norm_le (z - 1) (z - 1 / 2)
      rwa [show z - 1 - (z - 1 / 2) = -(1 / 2) by ring, norm_neg, h2] at this
  have hmaps : MapsTo f (Manifold3.discWithHoles 2) (Manifold3.discWithHoles 2) := by
    intro z hz
    rw [mem_discWithHoles_two] at hz ⊢
    obtain ⟨a, b⟩ := hd (f z)
    rw [hn, abs_le] at a b
    rcases le_or_gt ‖z - 1 / 2‖ (3 / 4) with h | h
    · rw [hin z h, norm_sub_rev 1 z, sub_sub_cancel_left, norm_neg]
      exact ⟨by linarith [(hd z).2, abs_le.1 (hd z).2], hz.2.2, hz.2.1⟩
    rcases le_or_gt 2 ‖z - 1 / 2‖ with h' | h'
    · rwa [hout z h']
    · exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨f, fun x => f.isLocalDiffeomorph x, f.injective.injOn, hmaps, fun k => ?_⟩
  have hturn : ∀ z, ‖z‖ = 1 / 4 ∨ ‖z - 1‖ = 1 / 4 → f z = 1 - z := fun z hz => by
    have h := hd z
    rw [abs_le, abs_le] at h
    exact hin z (hz.elim (fun e => by linarith) fun e => by linarith)
  fin_cases k
  · refine image_eq_of_inverse (g := id) (fun z hz => ?_) fun z hz => ⟨hz, ?_⟩
    all_goals
      have h3 : ‖z‖ = 3 := mem_sphere_zero_iff_norm.1 hz
      have := abs_le.1 (hd z).1
      have he := hout z (by linarith)
    · rw [he]
      exact hz
    · exact he
  · refine image_eq_of_inverse (g := fun w => 1 - w) (fun z hz => ?_) fun w hw => ?_
    · have h : ‖z‖ = 1 / 4 := mem_sphere_zero_iff_norm.1 hz
      show f z ∈ sphere (1 : ℂ) (1 / 4)
      rw [hturn z (.inl h), mem_sphere_iff_norm, sub_sub_cancel_left, norm_neg, h]
    · have h : ‖1 - w‖ = 1 / 4 := by rw [norm_sub_rev]; exact mem_sphere_iff_norm.1 hw
      exact ⟨mem_sphere_zero_iff_norm.2 h, by rw [hturn _ (.inl h), sub_sub_cancel]⟩
  · refine image_eq_of_inverse (g := fun w => 1 - w) (fun z hz => ?_) fun w hw => ?_
    · have h : ‖z - 1‖ = 1 / 4 := mem_sphere_iff_norm.1 hz
      show f z ∈ sphere (0 : ℂ) (1 / 4)
      rw [hturn z (.inr h), mem_sphere_zero_iff_norm, norm_sub_rev, h]
    · have h : ‖1 - w - 1‖ = 1 / 4 := by
        rw [sub_sub_cancel_left, norm_neg]
        exact mem_sphere_zero_iff_norm.1 hw
      exact ⟨mem_sphere_iff_norm.2 h, by rw [hturn _ (.inr h), sub_sub_cancel]⟩

/-- A profile for the exchange of the outer circle with a hole: increasing, the identity near the
other hole, and fitted to the two circles at both ends. -/
theorem exists_exchangeProfile : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
    φ (1 / 4) = 5 / 16 ∧ (∀ t ∈ Icc (3 / 4 : ℝ) (5 / 4), φ t = t) ∧ φ 3 = 15 / 4 := by
  have hs : ∀ a : ℝ, ContDiff ℝ ∞ fun t : ℝ => t + a := fun a => contDiff_id.add contDiff_const
  have hd : ∀ a t : ℝ, 0 < deriv (fun t : ℝ => t + a) t := fun a t => by simp
  obtain ⟨φ, hφ, hφ', hl, hr⟩ := RibbonGraphB.exists_smooth_increasing_glue (hs (1 / 16)) (hs 0)
    (hd _) (hd _) (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num)
  obtain ⟨ψ, hψ, hψ', hl', hr'⟩ := RibbonGraphB.exists_smooth_increasing_glue hφ (hs (3 / 4))
    hφ' (hd _) (a := 5 / 4) (b := 3) (by norm_num) (by rw [hr _ (by norm_num)]; norm_num)
  refine ⟨ψ, hψ, hψ', ?_, fun t ht => ?_, ?_⟩
  · rw [hl' _ (by norm_num), hl _ le_rfl]
    norm_num
  · rw [hl' t ht.2, hr t ht.1, add_zero]
  · rw [hr' _ le_rfl]
    norm_num

/-- A map along the rays exchanges the outer circle and the hole about zero. -/
theorem exists_isPantsMap_outer : ∃ f, IsPantsMap (Equiv.swap 0 1) f := by
  obtain ⟨φ, hφ, hφ', h4, hid, h3⟩ := exists_exchangeProfile
  have hm : StrictMono φ := strictMono_of_deriv_pos hφ'
  let h : ℝ → ℝ := fun r => 15 / 16 / φ r
  let f : ℂ → ℂ := radialMap fun r => h r / r
  have hpos : ∀ r, 1 / 4 ≤ r → 0 < φ r := fun r hr => by
    have := hm.monotone hr
    linarith
  have hne : ∀ {z : ℂ}, 1 / 4 ≤ ‖z‖ → z ≠ 0 := fun hz => norm_pos_iff.1 (by linarith)
  have hn : ∀ {z : ℂ}, 1 / 4 ≤ ‖z‖ → ‖f z‖ = 15 / 16 / φ ‖z‖ := fun hz =>
    norm_radialMap_div (hne hz) (div_nonneg (by norm_num) (hpos _ hz).le)
  have hloc : ∀ z : ℂ, 1 / 4 ≤ ‖z‖ → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z := fun z hz => by
    have hφd := (hφ.differentiable (by simp) ‖z‖).hasDerivAt
    have hh := (hasDerivAt_const ‖z‖ (15 / 16 : ℝ)).div hφd (hpos _ hz).ne'
    have hi : Injective (fderiv ℝ f z) :=
      injective_fderiv_radialMap_div (hne hz) hh (div_pos (by norm_num) (hpos _ hz)).ne'
        (div_ne_zero (by simpa using (hφ' _).ne') (pow_pos (hpos _ hz) 2).ne')
    have hs : ∀ y : ℂ, y ≠ 0 → φ ‖y‖ ≠ 0 → ContDiffAt ℝ ∞ f y := fun y hy hy' =>
      contDiffAt_radialMap hy ((contDiffAt_const.div hφ.contDiffAt hy').div contDiffAt_id
        (norm_ne_zero_iff.2 hy))
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective ?_
      ((hs z (hne hz) (hpos _ hz).ne').differentiableAt (by simp)).hasFDerivAt
      ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
    filter_upwards [isOpen_ne.mem_nhds (hne hz), (hφ.continuous.comp
      continuous_norm).continuousAt.eventually_ne (hpos _ hz).ne'] with y hy hy' using hs y hy hy'
  -- near the other hole the map is an inversion
  have hinv : ∀ {z : ℂ}, ‖z‖ ∈ Icc (3 / 4 : ℝ) (5 / 4) → f z = (15 / 16 / ‖z‖ ^ 2 : ℝ) • z :=
    fun {z} hz => by
      show (15 / 16 / φ ‖z‖ / ‖z‖) • z = _
      rw [hid _ hz, div_div, sq]
  have hcirc : ∀ {z : ℂ}, ‖z‖ ∈ Icc (3 / 4 : ℝ) (5 / 4) →
      ‖f z - 1‖ ^ 2 - 1 / 16 = 15 / 16 / ‖z‖ ^ 2 * (‖z - 1‖ ^ 2 - 1 / 16) := fun {z} hz => by
    have h0 : ‖z‖ ≠ 0 := by linarith [hz.1]
    rw [hinv hz]
    have e : ∀ w : ℂ, ‖w - 1‖ ^ 2 = ‖w‖ ^ 2 - 2 * w.re + 1 := fun w => by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      ring
    rw [e, e, norm_smul, Real.norm_of_nonneg (by positivity), Complex.smul_re, smul_eq_mul]
    field_simp
    ring
  have hmaps : MapsTo f (Manifold3.discWithHoles 2) (Manifold3.discWithHoles 2) := by
    intro z hz
    rw [mem_discWithHoles_two] at hz ⊢
    obtain ⟨hz3, hz4, hz1⟩ := hz
    have hp := hpos _ hz4
    refine ⟨?_, ?_, ?_⟩
    · rw [hn hz4, div_le_iff₀ hp]
      linarith [hm.monotone hz4]
    · rw [hn hz4, le_div_iff₀ hp]
      linarith [hm.monotone hz3]
    by_cases hr : ‖z‖ ∈ Icc (3 / 4 : ℝ) (5 / 4)
    · have h0 : 0 ≤ 15 / 16 / ‖z‖ ^ 2 * (‖z - 1‖ ^ 2 - 1 / 16) :=
        mul_nonneg (by positivity) (by nlinarith)
      rw [← hcirc hr] at h0
      exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
    · have h1 := abs_norm_sub_norm_le (f z) 1
      rw [norm_one, hn hz4] at h1
      refine le_trans ?_ h1
      rcases not_and_or.1 hr with h | h <;> rw [not_le] at h <;> have := hm h
      · rw [hid (3 / 4) (by norm_num)] at this
        have : 5 / 4 ≤ 15 / 16 / φ ‖z‖ := by
          rw [le_div_iff₀ hp]
          linarith
        exact le_trans (by linarith) (le_abs_self _)
      · rw [hid (5 / 4) (by norm_num)] at this
        have : 15 / 16 / φ ‖z‖ ≤ 3 / 4 := by
          rw [div_le_iff₀ hp]
          linarith
        exact le_trans (by linarith) (neg_le_abs _)
  have hinj : InjOn f (Manifold3.discWithHoles 2) := by
    intro z hz w hw e
    have hz4 := (mem_discWithHoles_two.1 hz).2.1
    have hw4 := (mem_discWithHoles_two.1 hw).2.1
    have e' := congrArg norm e
    rw [hn hz4, hn hw4, div_eq_div_iff (hpos _ hz4).ne' (hpos _ hw4).ne'] at e'
    have hr : ‖z‖ = ‖w‖ := hm.injective (by linarith)
    have e'' : (h ‖z‖ / ‖z‖) • z = (h ‖w‖ / ‖w‖) • w := e
    rw [hr] at e''
    exact smul_right_injective ℂ (div_ne_zero (div_pos (by norm_num) (hpos _ hw4)).ne'
      (norm_ne_zero_iff.2 (hne hw4))) e''
  refine ⟨f, fun x => hloc x (mem_discWithHoles_two.1 x.2).2.1, hinj, hmaps, fun k => ?_⟩
  fin_cases k
  · refine image_eq_of_inverse (g := fun w => (12 : ℝ) • w) (fun z hz => ?_) fun w hw => ?_
    · have hr : ‖z‖ = 3 := mem_sphere_zero_iff_norm.1 hz
      refine mem_sphere_zero_iff_norm.2 ?_
      rw [hn (by rw [hr]; norm_num), hr, h3]
      norm_num
    · have hr : ‖w‖ = 1 / 4 := mem_sphere_zero_iff_norm.1 hw
      have hr' : ‖(12 : ℝ) • w‖ = 3 := by
        rw [norm_smul, hr]
        norm_num
      refine ⟨mem_sphere_zero_iff_norm.2 hr', ?_⟩
      show (15 / 16 / φ ‖(12 : ℝ) • w‖ / ‖(12 : ℝ) • w‖) • (12 : ℝ) • w = w
      rw [hr', h3, smul_smul]
      norm_num
  · refine image_eq_of_inverse (g := fun w => (1 / 12 : ℝ) • w) (fun z hz => ?_) fun w hw => ?_
    · have hr : ‖z‖ = 1 / 4 := mem_sphere_zero_iff_norm.1 hz
      refine mem_sphere_zero_iff_norm.2 ?_
      rw [hn hr.ge, hr, h4]
      norm_num
    · have hr : ‖w‖ = 3 := mem_sphere_zero_iff_norm.1 hw
      have hr' : ‖(1 / 12 : ℝ) • w‖ = 1 / 4 := by
        rw [norm_smul, hr]
        norm_num
      refine ⟨mem_sphere_zero_iff_norm.2 hr', ?_⟩
      show (15 / 16 / φ ‖(1 / 12 : ℝ) • w‖ / ‖(1 / 12 : ℝ) • w‖) • (1 / 12 : ℝ) • w = w
      rw [hr', h4, smul_smul]
      norm_num
  · have hann : ∀ z : ℂ, ‖z - 1‖ = 1 / 4 → ‖z‖ ∈ Icc (3 / 4 : ℝ) (5 / 4) := fun z hz => by
      have h1 := abs_norm_sub_norm_le z 1
      rw [norm_one, hz, abs_le] at h1
      exact ⟨by linarith, by linarith⟩
    have hfix : ∀ z : ℂ, ‖z - 1‖ = 1 / 4 → ‖f z - 1‖ = 1 / 4 := fun z hz => by
      have h1 := hcirc (hann z hz)
      rw [hz] at h1
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num)]
      linarith
    refine image_eq_of_inverse (g := f) (fun z hz => mem_sphere_iff_norm.2
      (hfix z (mem_sphere_iff_norm.1 hz))) fun w hw => ?_
    have hw1 : ‖w - 1‖ = 1 / 4 := mem_sphere_iff_norm.1 hw
    have hw0 := hann w hw1
    have h0 : ‖w‖ ≠ 0 := by linarith [hw0.1]
    refine ⟨mem_sphere_iff_norm.2 (hfix w hw1), ?_⟩
    rw [hinv (hann _ (hfix w hw1)), hn (by linarith [hw0.1]), hid _ hw0, hinv hw0, smul_smul]
    convert one_smul ℝ w using 2
    field_simp

/-- **Every permutation of the boundary circles** of the disc with two holes is that of an
embedding of it into itself. -/
theorem exists_isPantsMap (σ : Equiv.Perm (Fin 3)) : ∃ f, IsPantsMap σ f := by
  have h : σ ∈ Submonoid.closure (range fun i : Fin 2 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    exacts [exists_isPantsMap_outer, exists_isPantsMap_holes]
  | one =>
    exact ⟨id, fun x => (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph x, injOn_id _,
      mapsTo_id _, fun k => image_id _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f, hf⟩ := hx
    obtain ⟨g, hg⟩ := hy
    exact ⟨f ∘ g, hf.comp hg⟩

end ComplementaryLemmas.TrisectionMoves
