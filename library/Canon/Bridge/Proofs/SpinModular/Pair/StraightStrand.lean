import Canon.Bridge.Proofs.SpinModular.Pair.Value
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Crossings
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ReframeCarried
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The strand through a meridian of a coloured graph made straight

A coloured graph that meets a ball only in the vertical axis, along one strand run upwards, has
there no coupon and vertical velocities. Its framing is turned, inside the ball and without moving
a point, into a constant horizontal vector pointing left, beside any graph that misses it.

## Main results

* `Canon.RibbonValue.exists_straight_strand`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein.RibbonLevel

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A field along an interval with horizontal part nowhere zero is deformed, keeping that so and
resting outside the interval, until it points left on a smaller one. -/
private lemma exists_turned_field {W : ℝ → EuclideanSpace ℝ (Fin 3)} {D : Set ℝ}
    (hW : ContDiffOn ℝ ∞ W D) {c p q d : ℝ} (hcp : c < p) (hpq : p ≤ q) (hqd : q < d)
    (hD : Icc c d ⊆ D) (hne : ∀ t ∈ Icc c d, ¬(W t 0 = 0 ∧ W t 1 = 0)) :
    ∃ F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => F x.1 x.2) (univ ×ˢ D) ∧
      (∀ t, F 0 t = W t) ∧ (∀ u t, t ∉ Icc c d → F u t = W t) ∧
      (∀ u, ∀ t ∈ Icc c d, ¬(F u t 0 = 0 ∧ F u t 1 = 0)) ∧
      ∀ t ∈ Icc p q, F 1 t = (-1 : ℝ) • EuclideanSpace.single 0 1 := by
  set σ := Real.smoothTransition
  set χ : ℝ → ℝ := fun t => σ ((t - c) / (p - c)) * σ ((d - t) / (d - q)) with hχdef
  have hχs : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hχ01 : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1 := fun t =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hχ0 : ∀ t, t ∉ Icc c d → χ t = 0 := fun t ht => by
    rcases not_and_or.1 ht with h | h
    · refine mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h]) (sub_pos.2 hcp).le
    · refine mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos ?_)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h]) (sub_pos.2 hqd).le
  have hχ1 : ∀ t ∈ Icc p q, χ t = 1 := fun t ht => by
    simp only [χ, σ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hcp)).2 (by linarith [ht.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hqd)).2 (by linarith [ht.2])),
      mul_one]
  -- the parameters are drawn towards `p`
  set κ : ℝ → ℝ → ℝ := fun u t => t - σ u * χ t * (t - p) with hκdef
  have hκ : ∀ u, ∀ t ∈ Icc c d, κ u t ∈ Icc c d := fun u t ht => by
    have hu := mul_nonneg (Real.smoothTransition.nonneg u) (hχ01 t).1
    have hu' : σ u * χ t ≤ 1 :=
      mul_le_one₀ (Real.smoothTransition.le_one u) (hχ01 t).1 (hχ01 t).2
    constructor
    · simp only [κ]; nlinarith [ht.1, ht.2]
    · simp only [κ]; nlinarith [ht.1, ht.2]
  have hκd : ∀ u, ∀ t ∈ D, κ u t ∈ D := fun u t ht => by
    by_cases h : t ∈ Icc c d
    · exact hD (hκ u t h)
    · simpa [κ, hχ0 t h] using ht
  set v : ℝ → ℂ := fun t => (W t 0 : ℂ) + (W t 1 : ℂ) * Complex.I with hvdef
  have hv : ∀ t ∈ Icc c d, v t ≠ 0 := fun t ht h =>
    hne t ht ⟨by simpa [v] using congrArg Complex.re h, by simpa [v] using congrArg Complex.im h⟩
  set L := Complex.log (-1 / v p) with hLdef
  set H : ℝ → ℝ → ℂ := fun u t => v (κ u t) * Complex.exp ((σ u * χ t : ℝ) * L) with hHdef
  set F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t =>
    !₂[(H u t).re, (H u t).im, (1 - σ u * χ t) * W t 2] with hFdef
  have hsame : ∀ u t, σ u * χ t = 0 → F u t = W t := fun u t h => by
    have hk : κ u t = t := by simp [κ, h]
    have hH : H u t = v t := by simp only [H, hk, h]; simp
    ext k
    fin_cases k <;> simp [F, hH, h, v]
  refine ⟨F, ?_, fun t => hsame 0 t (by simp [σ, Real.smoothTransition.zero_of_nonpos]),
    fun u t ht => hsame u t (by simp [hχ0 t ht]), fun u t ht h => ?_, fun t ht => ?_⟩
  · have hu : ContDiff ℝ ∞ fun x : ℝ × ℝ => σ x.1 * χ x.2 :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).mul (hχs.comp contDiff_snd)
    have hκs : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => W (κ x.1 x.2)) (univ ×ˢ D) :=
      hW.comp (contDiff_snd.sub (hu.mul (contDiff_snd.sub contDiff_const))).contDiffOn
        fun x hx => hκd x.1 x.2 hx.2
    have hW2 : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => W x.2) (univ ×ˢ D) :=
      hW.comp contDiff_snd.contDiffOn fun x hx => hx.2
    have hk : ∀ (k : Fin 3) {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)},
        ContDiffOn ℝ ∞ g (univ ×ˢ D) → ContDiffOn ℝ ∞ (fun x => g x k) (univ ×ˢ D) := fun k g hg =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hg
    have hH : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => H x.1 x.2) (univ ×ˢ D) :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hk 0 hκs)).add
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hk 1 hκs)).mul contDiffOn_const)).mul
        ((((Complex.ofRealCLM.contDiff.comp hu).mul contDiff_const).cexp).contDiffOn)
    refine contDiffOn_euclidean.2 fun k => ?_
    fin_cases k
    exacts [Complex.reCLM.contDiff.comp_contDiffOn hH, Complex.imCLM.contDiff.comp_contDiffOn hH,
      (contDiff_const.sub hu).contDiffOn.mul (hk 2 hW2)]
  · exact mul_ne_zero (hv _ (hκ u t ht)) (Complex.exp_ne_zero _)
      (Complex.ext (by simpa [F, H] using h.1) (by simpa [F, H] using h.2))
  · have h0 := hv p ⟨hcp.le, hpq.trans hqd.le⟩
    have hH : H 1 t = -1 := by
      simp only [H, κ, σ, Real.smoothTransition.one, hχ1 t ht, one_mul, sub_sub_cancel,
        Complex.ofReal_one]
      rw [hLdef, Complex.exp_log (div_ne_zero (neg_ne_zero.2 one_ne_zero) h0)]
      field_simp
    ext k
    fin_cases k <;> simp [F, hH, σ, Real.smoothTransition.one, hχ1 t ht]

/-- A coupon does not enter a ball that the graph meets only in the vertical axis. -/
private lemma lt_norm_coupon {R : ClosedGraph C} {a ρ : ℝ} (haρ : a < ρ)
    (haxis : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ ρ → x ∈ R.1.image → x 0 = 0 ∧ x 1 = 0)
    (k : Fin R.1.numCoupons) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    a < ‖R.1.coupon k p‖ := by
  by_contra hle
  have hcont : Continuous fun q => ‖R.1.coupon k q‖ := (R.1.smooth_coupon k).continuous.norm
  have hcl : p ∈ closure (interior (Icc (0 : ℝ × ℝ) 1)) := by
    rw [show Icc (0 : ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from Icc_prod_eq _ _,
      interior_prod_eq, interior_Icc, closure_prod_eq, closure_Ioo zero_ne_one]
    exact ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩
  obtain ⟨q, hq, hqi⟩ := mem_closure_iff.1 hcl _ (isOpen_lt hcont continuous_const)
    ((not_lt.1 hle).trans_lt haρ)
  have hU : ∀ᶠ x in 𝓝 q, R.1.coupon k x 0 = 0 ∧ R.1.coupon k x 1 = 0 := by
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hq,
      isOpen_interior.mem_nhds hqi] with x hx hxi
    exact haxis _ (le_of_lt hx) (.inr (mem_iUnion.2 ⟨k, x, interior_subset hxi, rfl⟩))
  have hdq : DifferentiableAt ℝ (R.1.coupon k) q :=
    mdifferentiableAt_iff_differentiableAt.1 ((R.1.smooth_coupon k).mdifferentiableAt (by simp))
  have hi := R.1.immersed_coupon k q (interior_subset hqi)
  rw [differential, mfderiv_eq_fderiv] at hi
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ (R.1.coupon k) q
  have hzero : ∀ j : Fin 3, (∀ᶠ x in 𝓝 q, R.1.coupon k x j = 0) → ∀ x, D x j = 0 :=
    fun j hj x => by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp q hdq.hasFDerivAt
      have h0 : fderiv ℝ (fun x => R.1.coupon k x j) q = 0 := by
        rw [(show (fun x => R.1.coupon k x j) =ᶠ[𝓝 q] fun _ => (0 : ℝ) from hj).fderiv_eq]
        simp
      exact DFunLike.congr_fun (h.fderiv.symm.trans h0) x
  have hl : ∀ x : ℝ × ℝ, D x 2 = 0 → x = 0 := fun x hx => hi <| by
    show D x = D 0
    rw [map_zero]
    ext j
    fin_cases j
    exacts [hzero 0 (hU.mono fun _ h => h.1) x, hzero 1 (hU.mono fun _ h => h.2) x, hx]
  have hker := hl (D (0, 1) 2, -(D (1, 0) 2)) (by
    rw [show ((D (0, 1) 2, -(D (1, 0) 2)) : ℝ × ℝ) =
      D (0, 1) 2 • ((1, 0) : ℝ × ℝ) + (-(D (1, 0) 2)) • ((0, 1) : ℝ × ℝ) by simp, map_add,
      map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring)
  exact absurd (hl (0, 1) (congrArg Prod.fst hker)) (by simp)

/-- Where a strand runs up a segment of the vertical axis its velocity points up. -/
private lemma exists_velocity_eq_smul {R : ClosedGraph C} {e : R.1.Strand} {t₁ t₂ : ℝ}
    (hI : Icc t₁ t₂ ⊆ interior (R.1.domain e))
    (h01 : ∀ u ∈ Icc t₁ t₂, R.1.curve e u 0 = 0 ∧ R.1.curve e u 1 = 0)
    (hmono : MonotoneOn (fun u => R.1.curve e u 2) (Icc t₁ t₂)) {t : ℝ} (ht : t ∈ Ioo t₁ t₂) :
    ∃ v : ℝ, 0 < v ∧ R.1.velocity e t = v • EuclideanSpace.single 2 1 := by
  have hti := hI (Ioo_subset_Icc_self ht)
  have hdiff : DifferentiableAt ℝ (R.1.curve e) t :=
    mdifferentiableAt_iff_differentiableAt.1
      ((R.1.contMDiffAt_curve hti).mdifferentiableAt (by simp))
  have hv : R.1.velocity e t = deriv (R.1.curve e) t := by
    rw [R.1.velocity_of_mem_interior hti, mfderiv_eq_fderiv]; rfl
  have hk : ∀ k : Fin 3, deriv (fun u => R.1.curve e u k) t = deriv (R.1.curve e) t k := fun k =>
    (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt).comp_hasDerivAt t hdiff.hasDerivAt).deriv
  have hnear : Icc t₁ t₂ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hz : ∀ k : Fin 3, (∀ u ∈ Icc t₁ t₂, R.1.curve e u k = 0) →
      deriv (R.1.curve e) t k = 0 := fun k hk' => by
    rw [← hk k, (show (fun u => R.1.curve e u k) =ᶠ[𝓝 t] fun _ => (0 : ℝ) from
      eventually_of_mem hnear hk').deriv_eq, deriv_const]
  have h2 : 0 ≤ deriv (R.1.curve e) t 2 := by
    rw [← hk 2, ← derivWithin_of_mem_nhds hnear]
    exact hmono.derivWithin_nonneg
  have heq : R.1.velocity e t = deriv (R.1.curve e) t 2 • EuclideanSpace.single 2 1 := by
    rw [hv]
    ext k
    fin_cases k <;> simp [hz 0 fun u hu => (h01 u hu).1, hz 1 fun u hu => (h01 u hu).2]
  refine ⟨_, h2.lt_of_ne fun h => ?_, heq⟩
  refine (R.1.linearIndependent_velocity e (interior_subset hti)).ne_zero 0 ?_
  simp [heq, ← h]

/-- A vertical vector is independent of a vector that is not vertical. -/
private lemma linearIndependent_of_vertical {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : ∃ v : ℝ, 0 < v ∧ x = v • EuclideanSpace.single 2 1) (hy : ¬(y 0 = 0 ∧ y 1 = 0)) :
    LinearIndependent ℝ ![x, y] := by
  obtain ⟨v, hv, rfl⟩ := hx
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have h0 : b * y 0 = 0 := by simpa using congrArg (fun z => z 0) h
  have h1 : b * y 1 = 0 := by simpa using congrArg (fun z => z 1) h
  have hb : b = 0 := by
    by_contra hb
    exact hy ⟨(mul_eq_zero.1 h0).resolve_left hb, (mul_eq_zero.1 h1).resolve_left hb⟩
  have h2 : a * v = 0 := by simpa [hb] using congrArg (fun z => z 2) h
  exact ⟨(mul_eq_zero.1 h2).resolve_right hv.ne', hb⟩

/-- A graph that meets the ball of radius `ρ` in the vertical axis, run upwards by one strand, is
reframed without moving a point, by an isotopy beside any graph that misses it, so that inside the
smaller ball of radius `a` it consists of that strand alone, with vertical velocity and with one
horizontal framing vector pointing left. -/
theorem exists_straight_strand (R : ClosedGraph C) (e : R.1.Strand) {a ρ : ℝ} (ha : 0 < a)
    (haρ : a < ρ)
    (haxis : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ ρ → x ∈ R.1.image → x 0 = 0 ∧ x 1 = 0)
    {s : ℝ → ℝ} (hs : StrictMono s) (hsc : Continuous s) (hsd : ∀ z, s z ∈ R.1.domain e)
    (hrun : ∀ z, |z| ≤ ρ → R.1.curve e (s z) = !₂[0, 0, z]) :
    ∃ (R' : ClosedGraph C) (e' : R'.1.Strand),
      R'.1.image = R.1.image ∧ R'.1.strandColour e' = R.1.strandColour e ∧
      (∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, a < ‖R'.1.coupon c p‖) ∧
      (∀ a', ∀ t ∈ R'.1.domain a', ‖R'.1.curve a' t‖ ≤ a → a' = e' ∧
        (∃ z, R'.1.curve a' t = !₂[0, 0, z]) ∧ t ∈ interior (R'.1.domain a') ∧
        (∃ v : ℝ, 0 < v ∧ R'.1.velocity a' t = v • EuclideanSpace.single 2 1) ∧
        (R'.1.band a' t).2 = (-1 : ℝ) • EuclideanSpace.single 0 1) ∧
      EmbeddedRibbonGraph.IsCarriedBy id R.1 R'.1 ∧
      ∀ (C : ClosedGraph C) (hd : Disjoint R.1.image C.1.image)
        (hd' : Disjoint R'.1.image C.1.image),
        ClosedEmbeddedRibbonGraph.IsIsotopic (R.union C hd) (R'.union C hd') := by
  -- the parameters of the axis are inner parameters of the strand
  have hconn : (R.1.domain e).OrdConnected := by
    rcases e with i | i
    exacts [ordConnected_univ, ordConnected_Icc]
  have hint : ∀ z, s z ∈ interior (R.1.domain e) := fun z =>
    interior_maximal (Ioo_subset_Icc_self.trans (hconn.out (hsd (z - 1)) (hsd (z + 1)))) isOpen_Ioo
      ⟨hs (by linarith), hs (by linarith)⟩
  have hsurj : ∀ t ∈ Icc (s (-ρ)) (s ρ), ∃ z, |z| ≤ ρ ∧ s z = t := fun t ht => by
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc (by linarith) hsc.continuousOn ht
    exact ⟨z, abs_le.2 hz, rfl⟩
  have hsub : Icc (s (-ρ)) (s ρ) ⊆ interior (R.1.domain e) := fun t ht => by
    obtain ⟨z, -, rfl⟩ := hsurj t ht
    exact hint z
  have hinj : InjOn (R.1.curve e) (Icc (s (-ρ)) (s ρ)) := fun t ht t' ht' h => by
    obtain ⟨z, hz, rfl⟩ := hsurj t ht
    obtain ⟨z', hz', rfl⟩ := hsurj t' ht'
    rw [hrun z hz, hrun z' hz'] at h
    exact congrArg s (by simpa using congrArg (fun q => q 2) h)
  have hvel : ∀ t ∈ Ioo (s (-ρ)) (s ρ),
      ∃ v : ℝ, 0 < v ∧ R.1.velocity e t = v • EuclideanSpace.single 2 1 := fun t ht =>
    exists_velocity_eq_smul hsub (fun u hu => by
      obtain ⟨z, hz, rfl⟩ := hsurj u hu
      rw [hrun z hz]; simp) (fun u hu u' hu' huu => by
      obtain ⟨z, hz, rfl⟩ := hsurj u hu
      obtain ⟨z', hz', rfl⟩ := hsurj u' hu'
      simp only [hrun z hz, hrun z' hz']
      simpa using hs.le_iff_le.1 huu) ht
  set c := s (-((a + ρ) / 2)) with hc
  set d := s ((a + ρ) / 2) with hd
  have hcd : Icc c d ⊆ Ioo (s (-ρ)) (s ρ) :=
    Icc_subset_Ioo (hs (by linarith)) (hs (by linarith))
  set W : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (R.1.band e t).2 with hWdef
  have hWs : ContDiffOn ℝ ∞ W (R.1.domain e) := fun t ht => by
    have h : ContMDiffWithinAt 𝓘(ℝ) (𝓡 3).tangent ∞ (R.1.band e) (R.1.domain e) t := by
      rcases e with i | i
      exacts [(R.1.isFramedLinkBand.smooth i t).contMDiffWithinAt, R.1.smooth_edge i t ht]
    exact contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiff_snd_tangentBundle_modelSpace _ (𝓡 3)).contMDiffAt.comp_contMDiffWithinAt t h)
  have hne : ∀ t ∈ Icc c d, ¬(W t 0 = 0 ∧ W t 1 = 0) := fun t ht h => by
    obtain ⟨v, hv, hvv⟩ := hvel t (hcd ht)
    have hli := R.1.linearIndependent_velocity e
      (interior_subset (hsub (Ioo_subset_Icc_self (hcd ht))))
    rw [hvv] at hli
    have hW : W t = (W t 2 / v) • (v • EuclideanSpace.single 2 1) := by
      ext k
      fin_cases k <;> simp [h.1, h.2, hv.ne']
    have h' := (LinearIndependent.pair_iff.1 hli (W t 2 / v) (-1) (by
      change (W t 2 / v) • (v • EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) +
        (-1 : ℝ) • W t = 0
      rw [← hW]; simp)).2
    norm_num at h'
  obtain ⟨F, hFs, hF0, hFout, hFne, hFeq⟩ := exists_turned_field hWs (c := c) (p := s (-a))
    (q := s a) (d := d) (hs (by linarith)) (hs.monotone (by linarith)) (hs (by linarith))
    (fun t ht => interior_subset (hsub (Ioo_subset_Icc_self (hcd ht)))) hne
  obtain ⟨Φ, hΦ, hΦs, hΦ0, hΦe⟩ := R.1.exists_framingFields_of_interval e
    (hcd.trans (Ioo_subset_Icc_self.trans hsub))
    (hinj.mono (hcd.trans Ioo_subset_Icc_self)) hFs (fun t _ => hF0 t) hFout
    fun u t ht => linearIndependent_of_vertical (hvel t (hcd ht)) (hFne u t ht)
  have hstep : ∀ (C : ClosedGraph C) (hd : Disjoint R.1.image C.1.image)
      (hd' : Disjoint (R.reframe (hΦ 1)).1.image C.1.image),
      ClosedEmbeddedRibbonGraph.IsIsotopic (R.union C hd) ((R.reframe (hΦ 1)).union C hd') :=
    fun C hd hd' => .rel _ _ (R.isotopyStep_reframe_family_union C hΦ hΦs hΦ0 hd hd')
  refine ⟨R.reframe (hΦ 1), e, R.1.image_reframe (hΦ 1), ?_, fun k p hp =>
    lt_norm_coupon haρ haxis k hp, fun a' t ht hle => ?_, ?_, hstep⟩
  · rcases e with i | i <;> rfl
  · replace hle : ‖R.1.curve a' t‖ ≤ a :=
      (congrArg norm (R.1.curve_reframe (hΦ 1) a' t)).symm.trans_le hle
    replace ht : t ∈ R.1.domain a' := by rcases a' with i | i <;> exact ht
    have hx := haxis _ (hle.trans haρ.le) (.inl (mem_iUnion.2 ⟨a', t, ht, rfl⟩))
    set z := R.1.curve a' t 2 with hz
    have hcz : R.1.curve a' t = !₂[0, 0, z] := by
      ext j; fin_cases j <;> simp [hx.1, hx.2, z]
    have hza : |z| ≤ a := by
      refine le_trans ?_ hle
      simpa using PiLp.norm_apply_le (R.1.curve a' t) 2
    have hzρ : |z| ≤ ρ := hza.trans haρ.le
    obtain ⟨rfl, m, hm, hbm, hvm, him⟩ := R.1.exists_period_of_curve_eq ht (hsd z)
      (hcz.trans (hrun z hzρ).symm)
    have hsz : s z ∈ Icc (s (-a)) (s a) :=
      ⟨hs.monotone (abs_le.1 hza).1, hs.monotone (abs_le.1 hza).2⟩
    refine ⟨rfl, ⟨z, ?_⟩, (him t).1 (hm ▸ hint z), ?_, ?_⟩
    · exact (R.1.curve_reframe (hΦ 1) a' t).trans hcz
    · obtain ⟨u, hu, huv⟩ := hvel (s z) ⟨hs (by linarith [(abs_le.1 hza).1]),
        hs (by linarith [(abs_le.1 hza).2])⟩
      exact ⟨u, hu, (R.1.velocity_reframe (hΦ 1) a' t).trans ((hvm t).symm.trans (hm ▸ huv))⟩
    · refine (congrArg (fun b : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
        (b.2 : EuclideanSpace ℝ (Fin 3))) (R.1.band_reframe (hΦ 1) a' t)).trans ?_
      exact (hΦe t ht (s z) ⟨hs.monotone (by linarith [(abs_le.1 hza).1]),
        hs.monotone (by linarith [(abs_le.1 hza).2])⟩ (hcz.trans (hrun z hzρ).symm) 1).trans
          (hFeq _ hsz)
  · exact R.1.isCarriedBy_id_reframe hΦ hΦs hΦ0

end Canon.RibbonValue

end
