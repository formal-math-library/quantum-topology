/-
The plane cut by rays into sectors.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.Rays
import Canon.Lemmas.DefectTQFT.Polyhedral.Side
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Sectors

Finitely many rays from the origin cut the plane into sectors.  Each sector is the image of a half
plane under a map that keeps the norm and multiplies the argument by a constant; a single ray has
one sector, of which both sides are this ray.

## Main results

* `CutOpen.exists_sectors`: the sectors.
* `CutOpen.isSide_of_norm_eq`: they are attached to the rays along half planes.
-/

open Set Filter Topology Complex
open scoped Real ComplexConjugate

noncomputable section

namespace CutOpen

variable {P : Set ℂ}

/-- Going round the circle one meets a first point of a finite set. -/
theorem exists_first (hP : P.Finite) (hne : P.Nonempty) (h1 : ∀ p ∈ P, ‖p‖ = 1) (θ : ℝ) :
    ∃ t ∈ Ioc 0 (2 * π), exp ((θ + t : ℝ) * I) ∈ P ∧
      ∀ s ∈ Ioo 0 t, exp ((θ + s : ℝ) * I) ∉ P := by
  let T : Set ℝ := {t ∈ Ioc 0 (2 * π) | exp ((θ + t : ℝ) * I) ∈ P}
  have hinj : InjOn (fun t : ℝ => exp ((θ + t : ℝ) * I)) T := by
    intro t ht s hs h
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    have h2 : θ + t = θ + s + n * (2 * π) := by simpa using congrArg im hn
    have h4 : |(n : ℝ)| < 1 := by
      rw [← mul_lt_mul_iff_left₀ Real.two_pi_pos, ← abs_of_pos Real.two_pi_pos, ← abs_mul,
        show (n : ℝ) * (2 * π) = t - s by linarith, abs_of_pos Real.two_pi_pos, one_mul, abs_lt]
      constructor <;> linarith [ht.1.1, ht.1.2, hs.1.1, hs.1.2]
    have h6 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    rw [h6, Int.cast_zero, zero_mul] at h2
    linarith
  have hT : T.Finite := .of_finite_image (hP.subset (image_subset_iff.2 fun t ht => ht.2)) hinj
  have hTn : T.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    refine ⟨toIocMod Real.two_pi_pos 0 (arg p - θ), ?_, ?_⟩
    · simpa using toIocMod_mem_Ioc Real.two_pi_pos 0 (arg p - θ)
    · rw [toIocMod, zsmul_eq_mul]
      convert hp using 1
      rw [show θ + (arg p - θ - (toIocDiv Real.two_pi_pos 0 (arg p - θ)) * (2 * π)) =
        arg p - (toIocDiv Real.two_pi_pos 0 (arg p - θ)) * (2 * π) by ring]
      push_cast
      rw [sub_mul, show (toIocDiv Real.two_pi_pos 0 (arg p - θ) : ℂ) * (2 * π) * I =
        (toIocDiv Real.two_pi_pos 0 (arg p - θ) : ℤ) * (2 * π * I) by ring,
        Complex.exp_periodic.sub_int_mul_eq]
      simpa [h1 p hp] using norm_mul_exp_arg_mul_I p
  obtain ⟨t, ht⟩ := hT.exists_minimal hTn
  exact ⟨t, ht.prop.1, ht.prop.2, fun s hs hsP =>
    (ht.le_of_le ⟨⟨hs.1, hs.2.le.trans ht.prop.1.2⟩, hsP⟩ hs.2.le).not_gt hs.2⟩

/-- The point with the norm of `z` and `c` times its argument. -/
def fan (c : ℝ) (z : ℂ) : ℂ := ‖z‖ * exp ((c * arg z : ℝ) * I)

variable {c : ℝ} {z w : ℂ}

@[simp]
theorem norm_fan : ‖fan c z‖ = ‖z‖ := by
  rw [fan, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_norm]

theorem continuousAt_fan (hz : z ∈ slitPlane) : ContinuousAt (fan c) z :=
  (continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).mul
    (continuous_exp.continuousAt.comp ((continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (continuousAt_arg hz))).mul continuousAt_const))

/-- The closed right half plane. -/
abbrev HalfPlane : Type := {z : ℂ // 0 ≤ z.re}

theorem continuous_fan : Continuous fun z : HalfPlane => fan c z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  refine ContinuousAt.comp (f := Subtype.val) (g := fan c) ?_ continuous_subtype_val.continuousAt
  by_cases h0 : (z : ℂ) = 0
  · rw [h0, ContinuousAt, show fan c 0 = 0 by simp [fan]]
    exact squeeze_zero_norm (fun w => norm_fan.le)
      (by simpa using (continuous_norm (E := ℂ)).tendsto 0)
  · refine continuousAt_fan ?_
    rcases z.2.eq_or_lt with h | h
    · exact Or.inr fun hi => h0 (Complex.ext h.symm hi)
    · exact Or.inl h

theorem arg_fan (hz : z ≠ 0) (h : |c * arg z| < π) : arg (fan c z) = c * arg z := by
  rw [fan, arg_real_mul _ (norm_pos_iff.2 hz), arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨(abs_lt.1 h).1, by linarith [(abs_lt.1 h).2]⟩

theorem fan_fan (hc : c ≠ 0) (hz : z ≠ 0) (h : |c * arg z| < π) : fan c⁻¹ (fan c z) = z := by
  rw [fan, arg_fan hz h, norm_fan, inv_mul_cancel_left₀ hc]
  exact norm_mul_exp_arg_mul_I z

/-- The wall of the right half plane. -/
def wall : Set HalfPlane := {z | z.1.re = 0}

theorem isOpenEmbedding_fan (hc : 0 < c) (hc2 : c ≤ 2) :
    IsOpenEmbedding (wallᶜ.domRestrict fun z : HalfPlane => fan c z) := by
  have hlt : ∀ z : ↥wallᶜ, 0 < (z : ℂ).re := fun z => z.1.2.lt_of_ne fun h => z.2 h.symm
  have h0 : ∀ z : ↥wallᶜ, (z : ℂ) ≠ 0 := fun z h => (hlt z).ne' (by rw [h, zero_re])
  have harg : ∀ z : ↥wallᶜ, |c * arg z| < π := fun z => by
    rw [abs_mul, abs_of_pos hc]
    nlinarith [abs_arg_lt_pi_div_two_iff.2 (Or.inl (hlt z)), abs_nonneg (arg z)]
  refine .of_continuous_injective_isOpenMap (continuous_fan.comp continuous_subtype_val)
    (fun z w h => Subtype.ext (Subtype.ext ?_)) fun U hU => isOpen_iff_mem_nhds.2 ?_
  · have := congrArg (fan c⁻¹) (show fan c z = fan c w from h)
    rwa [fan_fan hc.ne' (h0 z) (harg z), fan_fan hc.ne' (h0 w) (harg w)] at this
  · rintro _ ⟨z, hz, rfl⟩
    have hs : fan c z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨by
      rw [arg_fan (h0 z) (harg z)]
      exact ((le_abs_self _).trans_lt (harg z)).ne, norm_ne_zero_iff.1 (by simpa using h0 z)⟩
    have hz1 : fan c⁻¹ (fan c z) = z := fan_fan hc.ne' (h0 z) (harg z)
    have hcont : Tendsto (fan c⁻¹) (𝓝 (fan c z)) (𝓝 z) := by
      simpa only [ContinuousAt, hz1] using continuousAt_fan (c := c⁻¹) hs
    have ha : ∀ᶠ y in 𝓝 (fan c z), |c⁻¹ * arg y| < π := by
      refine ((continuousAt_arg hs).const_mul c⁻¹).abs.eventually_lt_const ?_
      simp only [arg_fan (h0 z) (harg z), inv_mul_cancel_left₀ hc.ne']
      linarith [abs_arg_lt_pi_div_two_iff.2 (Or.inl (hlt z)), Real.pi_pos]
    obtain ⟨V, hV, rfl⟩ := (IsInducing.subtypeVal.comp IsInducing.subtypeVal).isOpen_iff.1 hU
    filter_upwards [ha, hcont.eventually (hV.mem_nhds hz),
      hcont.eventually (continuous_re.continuousAt.eventually_const_lt (hlt z)),
      isOpen_ne.mem_nhds (slitPlane_ne_zero hs)] with y hy hyV hy0 hyn
    refine ⟨⟨⟨fan c⁻¹ y, hy0.le⟩, fun h => hy0.ne' h⟩, hyV, ?_⟩
    simpa using fan_fan (inv_ne_zero hc.ne') hyn hy

/-- Maps of the half plane that keep the norm and send the wall to rays are sides. -/
theorem isSide_of_norm_eq (hP : P.Finite) (h1 : ∀ p ∈ P, ‖p‖ = 1) {q : HalfPlane → ℂ}
    (hq : Continuous q) (hn : ∀ z, ‖q z‖ = ‖(z : ℂ)‖) (hmem : ∀ z, q z ∈ rays P ↔ z ∈ wall)
    (ho : IsOpenEmbedding (wallᶜ.domRestrict q)) {σ : Type*} {S : σ → Set ℂ}
    (hS : ∀ i, S i ⊆ {0} ∨ S i = rays P \ {0}) : IsSide (rays P) S wall q where
  continuous := hq
  mem_iff := hmem
  isOpenEmbedding := ho
  finite_fibre x hx := by
    refine ((toFinite {(‖x‖ * I : ℂ), -(‖x‖ * I : ℂ)}).preimage
      (f := fun z : HalfPlane => (z : ℂ)) Subtype.val_injective.injOn).subset fun z hz => ?_
    have hz' : q z = x := hz
    have hr : (z : ℂ).re = 0 := (hmem z).1 (hz' ▸ hx)
    have hn : |(z : ℂ).im| = ‖x‖ := by
      rw [← hz', hn, ← abs_im_eq_norm.2 hr]
    rcases abs_choice (z : ℂ).im with h | h
    · exact Or.inl (Complex.ext (by simp [hr]) (by simp [← hn, h]))
    · exact Or.inr (Complex.ext (by simp [hr]) (by simp [← hn, h]))
  isLocalHomeomorph i := by
    rcases hS i with h | h
    · have : Subsingleton (S i) := (subsingleton_singleton.anti h).coe_sort
      have : Subsingleton (q ⁻¹' S i) := by
        refine ((subsingleton_singleton (a := (0 : ℂ))).preimage
          (Subtype.val_injective (p := fun z : ℂ => 0 ≤ z.re))).anti ?_ |>.coe_sort
        intro z hz
        have := hn z
        rw [h hz, norm_zero] at this
        exact norm_eq_zero.1 this.symm
      exact isLocalHomeomorph_of_discreteTopology _
    · rw [h]
      refine .of_comp (g := fun z : ↥(rays P \ {0}) => ‖(z : ℂ)‖) ?_ ?_ hq.restrictPreimage
      · have hz0 (z : HalfPlane) : q z = 0 ↔ (z : ℂ) = 0 := by
          rw [← norm_eq_zero, hn, norm_eq_zero]
        have he : IsEmbedding fun z : q ⁻¹' (rays P \ {0}) => ((z : HalfPlane) : ℂ) :=
          IsEmbedding.subtypeVal.comp .subtypeVal
        convert isLocalHomeomorph_norm (P := {I, -I}) (toFinite _) (by simp) he
          (fun z hz => z.2.2 ((hz0 _).2 hz)) (fun z => ?_) (fun z t ht => ?_) using 1
        · exact funext fun z => hn z
        · have hr : (z : ℂ).re = 0 := (hmem z).1 z.2.1
          rcases abs_choice (z : ℂ).im with h | h
          · exact ⟨I, by simp, Complex.ext (by simp [hr]) (by simp [← abs_im_eq_norm.2 hr, h])⟩
          · exact ⟨-I, by simp, Complex.ext (by simp [hr]) (by simp [← abs_im_eq_norm.2 hr, h])⟩
        · have hr : (z : ℂ).re = 0 := (hmem z).1 z.2.1
          have hr' : (t • (z : ℂ)).re = 0 := by simp [hr]
          refine ⟨⟨⟨t • (z : ℂ), hr'.ge⟩, (hmem _).2 hr', fun h0 => z.2.2 ((hz0 _).2 ?_)⟩, rfl⟩
          exact (smul_eq_zero.1 ((hz0 _).1 h0)).resolve_left ht.ne'
      · refine isLocalHomeomorph_norm hP h1 .subtypeVal (fun z => z.2.2) (fun z => z.2.1)
          fun z t ht => ⟨⟨t • (z : ℂ), smul_mem_rays_of_mem z.2.1 ht,
            smul_ne_zero ht.ne' z.2.2⟩, rfl⟩

/-- The plane is cut by finitely many rays into sectors, which are images of half planes. -/
theorem exists_sectors (hP : P.Finite) (hne : P.Nonempty) (h1 : ∀ p ∈ P, ‖p‖ = 1) :
    ∃ q : P → HalfPlane → ℂ, (∀ p z, ‖q p z‖ = ‖(z : ℂ)‖) ∧ (∀ y ∉ rays P, ∃ p z, q p z = y) ∧
      ∀ p, Continuous (q p) ∧ (∀ z, q p z ∈ rays P ↔ z ∈ wall) ∧
        IsOpenEmbedding (wallᶜ.domRestrict (q p)) := by
  choose w hw hwP hwm using fun p : P => exists_first hP hne h1 (arg p)
  let q : P → HalfPlane → ℂ := fun p z => exp ((arg p + w p / 2 : ℝ) * I) * fan (w p / π) z
  have hq : ∀ p z, q p z = ‖(z : ℂ)‖ *
      exp ((arg p + (w p / 2 + w p / π * arg (z : ℂ)) : ℝ) * I) := by
    intro p z
    change exp _ * (_ * exp _) = _
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hnorm : ∀ p z, ‖q p z‖ = ‖(z : ℂ)‖ := fun p z => by
    rw [hq, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_norm]
  have hexp : ∀ p ∈ P, exp (arg p * I) = p := fun p hp => by
    simpa [h1 p hp] using norm_mul_exp_arg_mul_I p
  have hcov : ∀ y ∉ rays P, ∃ k h, q k h = y := by
    intro y hy
    have hy0 : y ≠ 0 := fun h => hy (h ▸ zero_mem_rays hne)
    have hyP : exp (arg y * I) ∉ P := fun h =>
      hy ⟨_, h, by rw [real_smul, norm_mul_exp_arg_mul_I]⟩
    have hconj : ∀ a : ℝ, exp ((-a : ℝ) * I) ∈ conj '' P ↔ exp (a * I) ∈ P := fun a => by
      have h : exp ((-a : ℝ) * I) = conj (exp (a * I)) := by
        rw [← exp_conj]
        simp
      rw [h, (starRingEnd ℂ).injective.mem_set_image]
    obtain ⟨t, ht, htP, htm⟩ := exists_first (P := conj '' P) (hP.image _) (hne.image _)
      (by rintro _ ⟨p, hp, rfl⟩; rw [norm_conj, h1 p hp]) (-arg y)
    rw [show -arg y + t = -(arg y - t) by ring, hconj] at htP
    replace htm : ∀ s ∈ Ioo 0 t, exp ((arg y - s : ℝ) * I) ∉ P := fun s hs h =>
      htm s hs (by rwa [show -arg y + s = -(arg y - s) by ring, hconj])
    let p : P := ⟨_, htP⟩
    have hp : ∀ s : ℝ, exp ((arg p + s : ℝ) * I) = exp ((arg y - (t - s) : ℝ) * I) := fun s => by
      rw [show arg y - (t - s) = arg y - t + s by ring, ofReal_add, ofReal_add (arg y - t), add_mul,
        add_mul, Complex.exp_add, Complex.exp_add, hexp p p.2]
    have htw : t < w p := by
      by_contra! hle
      have h := hwP p
      rw [hp] at h
      rcases hle.eq_or_lt with he | hlt
      · exact hyP (by simpa [he] using h)
      · exact htm _ ⟨sub_pos.2 hlt, by linarith [(hw p).1]⟩ h
    have hw0 := (hw p).1
    have hα : |(t - w p / 2) * π / w p| < π / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hw0, abs_of_pos Real.pi_pos, div_lt_iff₀ hw0]
      have : |t - w p / 2| < w p / 2 := abs_lt.2 ⟨by linarith [ht.1], by linarith⟩
      nlinarith [Real.pi_pos]
    let z : ℂ := ‖y‖ * exp (((t - w p / 2) * π / w p : ℝ) * I)
    have hz : ‖z‖ = ‖y‖ := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_norm]
    have harg : arg z = (t - w p / 2) * π / w p := by
      rw [arg_real_mul _ (norm_pos_iff.2 hy0), arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith [(abs_lt.1 hα).1, Real.pi_pos], by linarith [(abs_lt.1 hα).2, Real.pi_pos]⟩
    refine ⟨p, ⟨z, ?_⟩, ?_⟩
    · exact abs_arg_le_pi_div_two_iff.1 (harg ▸ hα.le)
    · rw [hq, hz, harg, hp]
      convert norm_mul_exp_arg_mul_I y using 5
      field_simp
      ring
  have hmem : ∀ p z, q p z ∈ rays P ↔ z ∈ wall := by
    intro p z
    by_cases hz : (z : ℂ) = 0
    · exact iff_of_true (by rw [hq, hz]; simpa using zero_mem_rays hne)
        (show (z : ℂ).re = 0 by rw [hz, zero_re])
    rw [hq, ← real_smul, smul_mem_rays (norm_exp_ofReal_mul_I _) (norm_pos_iff.2 hz)]
    have hw0 := (hw p).1
    constructor
    · refine not_imp_not.1 fun h => hwm p _ ?_
      have ha := abs_arg_lt_pi_div_two_iff.2 (Or.inl (z.2.lt_of_ne fun h' => h h'.symm))
      have hm : |w p / π * arg (z : ℂ)| < w p / 2 := by
        rw [abs_mul, abs_of_pos (div_pos hw0 Real.pi_pos), div_mul_eq_mul_div,
          div_lt_iff₀ Real.pi_pos]
        nlinarith
      exact ⟨by linarith [(abs_lt.1 hm).1], by linarith [(abs_lt.1 hm).2]⟩
    · intro h
      have hi : (z : ℂ).im ≠ 0 := fun hi => hz (Complex.ext h hi)
      rcases hi.lt_or_gt with hi | hi
      · rw [arg_eq_neg_pi_div_two_iff.2 ⟨h, hi⟩]
        have hp := p.2
        rw [← hexp p p.2] at hp
        convert hp using 4
        field_simp
        ring
      · rw [arg_eq_pi_div_two_iff.2 ⟨h, hi⟩]
        convert hwP p using 5
        field_simp
        ring
  exact ⟨q, hnorm, hcov, fun p => ⟨continuous_const.mul continuous_fan, hmem p,
    (Homeomorph.mulLeft₀ _ (exp_ne_zero _)).isOpenEmbedding.comp (isOpenEmbedding_fan
      (div_pos (hw p).1 Real.pi_pos) ((div_le_iff₀ Real.pi_pos).2 (hw p).2))⟩⟩

end CutOpen
