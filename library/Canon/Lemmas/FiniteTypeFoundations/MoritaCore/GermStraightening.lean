/-
Straight isotopies of germs extended with compact support.
-/
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Straight isotopies of germs

A map which fixes a compact set pointwise and whose differentials there are joined to the identity
through invertible ones by segments is, near the set, the end of a compactly supported family of
diffeomorphisms which fix the set; in the plane this straightens a map at a fixed point, a loop of
such maps, and a map fixing the unit circle.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_supportedFamily_segment`: the general statement.
* `FiniteTypeFoundations.MoritaCore.exists_supportedFamily_loop`: loops of germs at a point.
* `FiniteTypeFoundations.MoritaCore.exists_supportedFamily_circle`: germs along the circle.
* `FiniteTypeFoundations.MoritaCore.exists_supportedFamily_scale`: a compactly supported scaling.
-/

open Set Function Filter Metric Manifold
open scoped ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

/-- **Straight isotopy of a germ along a compact set.**  The family fixes the set and keeps every
linear coordinate that the germ keeps. -/
theorem exists_supportedFamily_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K W O V : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    {ψ : E → E} (hψ : ContDiffOn ℝ ∞ ψ W) (hψK : ∀ y ∈ K, ψ y = y)
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      Injective fun v => (1 - s) • v + s • fderiv ℝ ψ y v)
    (hO : IsOpen O) (hV : IsOpen V) (hfix : ∀ y ∈ V ∩ W, ψ y = y) (hKO : K ⊆ O ∪ V) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily O Θ ∧ (∀ t, ∀ y ∈ K, Θ t y = y) ∧
      (∀ (ℓ : E →L[ℝ] ℝ) (e : E), ℓ e = 1 → ‖ℓ‖ * ‖e‖ ≤ 1 → (∀ y ∈ W, ℓ (ψ y) = ℓ y) →
        ∀ t x, ℓ (Θ t x) = ℓ x) ∧
      ∀ᶠ y in 𝓝ˢ K, Θ 1 y = ψ y := by
  set f : ℝ → E → E := fun s y => (1 - s) • y + s • ψ y with hf
  have hfK : ∀ s, ∀ y ∈ K, f s y = y := fun s y hy => by
    rw [hf]
    simp only [hψK y hy, ← add_smul, sub_add_cancel, one_smul]
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, Bijective (fderiv ℝ (f s) y) := fun s hs y hy => by
    have h := ((hψ.differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds (hKW hy))).hasFDerivAt
    have hs' : HasFDerivAt (f s)
        ((1 - s) • ContinuousLinearMap.id ℝ E + s • fderiv ℝ ψ y) y :=
      ((hasFDerivAt_id y).const_smul (1 - s)).add (h.const_smul s)
    rw [hs'.fderiv]
    exact ⟨hder s hs y hy, LinearMap.injective_iff_surjective
      (f := (((1 - s) • ContinuousLinearMap.id ℝ E + s • fderiv ℝ ψ y : E →L[ℝ] E) :
        E →ₗ[ℝ] E)).1 (hder s hs y hy)⟩
  obtain ⟨Θ, τ, hΘ, hside, -, hτ, hτ0, hτ1, hτI, hnear⟩ :=
    exists_supportedFamily_extending_keeping hK hW hKW (f := f)
      (((contDiff_const.sub contDiff_fst).smul contDiff_snd).contDiffOn.add
        (contDiff_fst.contDiffOn.smul (hψ.comp contDiff_snd.contDiffOn fun p hp => hp.2)))
      (fun y _ => by simp [hf]) hO hV
      (fun s y hy => by simp only [hf, hfix y hy, ← add_smul, sub_add_cancel, one_smul])
      (fun s _ a ha b hb h => by rwa [hfK s a ha, hfK s b hb] at h) hd
      (fun s _ y hy => by rw [hfK s y hy]; exact hKO hy)
  refine ⟨Θ, hΘ, fun t y hy => (hnear.self_of_nhdsSet y hy t).trans (hfK _ y hy),
    fun ℓ e he hle hℓ t x => ?_, ?_⟩
  · have h := hside ℓ (ℓ x) e he hle (fun r _ y hy => by
      simp only [hf, map_add, map_smul, hℓ y hy, ← add_smul, sub_add_cancel, one_smul]) t x
    rw [sub_self, sign_zero, sign_eq_zero_iff] at h
    exact sub_eq_zero.1 h
  · filter_upwards [hnear] with y hy
    simp [hy 1, hτ1, hf]

/-- A linear map of the plane that keeps the positive real axis and the upper half plane is joined
to the identity by a segment of injective maps. -/
theorem injective_segment_of_upperTriangular (L : ℂ →L[ℝ] ℂ) {a : ℝ} (ha : 0 < a)
    (hone : L 1 = a) (hI : 0 < (L Complex.I).im) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Injective fun v => (1 - s) • v + s • L v := by
  intro v w h
  set u := v - w
  have hu : (1 - s) • u + s • L u = 0 := by
    have h' := sub_eq_zero.2 (show (1 - s) • v + s • L v = (1 - s) • w + s • L w from h)
    simp only [u, map_sub, smul_sub]
    linear_combination (norm := module) h'
  have hLu : L u = u.re • (a : ℂ) + u.im • L Complex.I := by
    conv_lhs => rw [← Complex.re_add_im u]
    rw [show (u.re : ℂ) = u.re • (1 : ℂ) by simp, show ((u.im : ℂ) * Complex.I) =
      u.im • Complex.I by simp, map_add, map_smul, map_smul, hone]
  rw [hLu] at hu
  have hp : ∀ c : ℝ, 0 < c → 0 < (1 - s) + s * c := fun c hc => by
    rcases hs.1.eq_or_lt with rfl | h0
    · norm_num
    · nlinarith [hs.2, mul_pos h0 hc]
  have him : u.im = 0 := by
    have e := congrArg Complex.im hu
    simp at e
    have : u.im * ((1 - s) + s * (L Complex.I).im) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (hp _ hI).ne'
  have hre : u.re = 0 := by
    have e := congrArg Complex.re hu
    simp [him] at e
    have : u.re * ((1 - s) + s * a) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (hp _ ha).ne'
  exact sub_eq_zero.1 (Complex.ext hre him)

/-- **A germ at a point.**  A map that fixes the origin with a differential keeping the positive
real axis and the upper half plane is, near the origin, the end of a supported family fixing it. -/
theorem exists_supportedFamily_point {ψ : ℂ → ℂ} {W O : Set ℂ} (hW : IsOpen W) (h0W : 0 ∈ W)
    (hψ : ContDiffOn ℝ ∞ ψ W) (h0 : ψ 0 = 0) {a : ℝ} (ha : 0 < a)
    (hone : fderiv ℝ ψ 0 1 = a) (hI : 0 < (fderiv ℝ ψ 0 Complex.I).im) (hO : IsOpen O)
    (h0O : 0 ∈ O) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily O Θ ∧ (∀ t, Θ t 0 = 0) ∧
      ∀ᶠ v in 𝓝 0, Θ 1 v = ψ v := by
  obtain ⟨Θ, hΘ, hK, -, hnear⟩ := exists_supportedFamily_segment isCompact_singleton hW
    (singleton_subset_iff.2 h0W) hψ (by simpa using h0)
    (fun s hs y hy => by
      rw [mem_singleton_iff.1 hy]
      exact injective_segment_of_upperTriangular _ ha hone hI hs)
    hO isOpen_empty (by simp) (by simpa using h0O)
  exact ⟨Θ, hΘ, fun t => hK t 0 rfl, by simpa using hnear⟩

/-- **A loop of germs at a point.**  A family of maps fixing the origin, the identity at the ends
and with differentials keeping the positive real axis and the upper half plane, is near the
origin a loop of diffeomorphisms with common compact support. -/
theorem exists_supportedFamily_loop {ψ : ℝ × ℂ → ℂ} {W : Set (ℝ × ℂ)} {O : Set ℂ}
    (hW : IsOpen W) (hKW : ∀ t ∈ Icc (0 : ℝ) 1, (t, 0) ∈ W) (hψ : ContDiffOn ℝ ∞ ψ W)
    (h0 : ∀ t, (t, 0) ∈ W → ψ (t, 0) = 0)
    (hfix : ∀ p ∈ W, p.1 < 1 / 4 ∨ 3 / 4 < p.1 → ψ p = p.2)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧ fderiv ℝ ψ (t, 0) (0, 1) = a ∧
      0 < (fderiv ℝ ψ (t, 0) (0, Complex.I)).im)
    (hO : IsOpen O) (h0O : 0 ∈ O) :
    ∃ q : ℝ → ℂ → ℂ, IsSupportedFamily O q ∧ (∀ v, q 1 v = v) ∧ (∀ t, q t 0 = 0) ∧
      ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ ball (0 : ℂ) r, (t, v) ∈ W ∧ q t v = ψ (t, v) := by
  set Ψ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, ψ p) with hΨ
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℂ),
      Injective fun v => (1 - s) • v + s • fderiv ℝ Ψ y v := by
    rintro s hs ⟨t, z⟩ ⟨ht, hz⟩
    obtain rfl : z = 0 := mem_singleton_iff.1 hz
    obtain ⟨a, ha, hone, hI⟩ := hL t ht
    have hd := ((hψ.differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds (hKW t ht))).hasFDerivAt
    rw [(hasFDerivAt_fst.prodMk hd).fderiv]
    set D := fderiv ℝ ψ (t, (0 : ℂ))
    have key := injective_segment_of_upperTriangular
      (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) ha hone hI hs
    rintro ⟨b, v⟩ ⟨b', v'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp [← add_mul] at h1
    subst h1
    refine Prod.ext rfl (key ?_)
    have e : ∀ u : ℂ, D (b, u) = D (b, 0) + D (0, u) := fun u => by rw [← map_add]; simp
    simp only [Prod.smul_snd, Prod.snd_add, ContinuousLinearMap.prod_apply,
      e v, e v', smul_add] at h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    linear_combination (norm := module) h2
  obtain ⟨Θ, hΘ, hK, hkeep, hnear⟩ := exists_supportedFamily_segment
    (isCompact_Icc.prod isCompact_singleton) hW (fun p hp => by
      obtain ⟨t, z⟩ := p
      obtain rfl : z = 0 := hp.2
      exact hKW t hp.1)
    (contDiff_fst.contDiffOn.prodMk hψ) (fun p hp => by
      obtain ⟨t, z⟩ := p
      obtain rfl : z = 0 := hp.2
      exact Prod.ext rfl (h0 t (hKW t hp.1)))
    hder (isOpen_Ioo.prod hO) (V := {p : ℝ × ℂ | p.1 < 1 / 4 ∨ 3 / 4 < p.1})
    ((isOpen_lt continuous_fst continuous_const).union
      (isOpen_lt continuous_const continuous_fst))
    (fun p hp => Prod.ext rfl (hfix p hp.2 hp.1))
    (fun p hp => by
      by_cases h : 0 < p.1 ∧ p.1 < 1
      · exact Or.inl ⟨h, (show p.2 = 0 from hp.2) ▸ h0O⟩
      · refine Or.inr ?_
        rcases not_and_or.1 h with h | h
        · exact Or.inl (by linarith [not_lt.1 h])
        · exact Or.inr (by linarith [not_lt.1 h]))
  have hfst : ∀ t p, (Θ t p).1 = p.1 := fun t p =>
    hkeep (ContinuousLinearMap.fst ℝ ℝ ℂ) (1, 0) rfl
      (by
        refine mul_le_one₀ (ContinuousLinearMap.norm_fst_le ℝ ℝ ℂ) (norm_nonneg _) ?_
        simp [Prod.norm_mk]) (fun _ _ => rfl) t p
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hfst' : ∀ t p, (Θ' t p).1 = p.1 := fun t p => by
    conv_rhs => rw [← (hinv t p).2]
    rw [hfst]
  obtain ⟨C, hC, hCO, hid⟩ := hΘ.2.2.2
  set q : ℝ → ℂ → ℂ := fun t v => (Θ 1 (t, v)).2
  have hq : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ∀ v, q t v = v := fun t ht v =>
    congrArg Prod.snd (hΘ.eq_of_notMem 1 fun h => ht h.1)
  have hqK : ∀ t, q t 0 = 0 := fun t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · exact congrArg Prod.snd (hK 1 (t, 0) ⟨Ioo_subset_Icc_self ht, rfl⟩)
    · exact hq t ht 0
  refine ⟨q, ⟨?_, fun v => hq 0 (by simp) v, ⟨fun t v => (Θ' 1 (t, v)).2, ?_, fun t v => ?_⟩,
    Prod.snd '' C, hC.image continuous_snd, ?_, fun t v hv => ?_⟩,
    fun v => hq 1 (by simp) v, hqK, ?_⟩
  · exact contDiff_snd.comp (hΘ.contDiff 1)
  · exact contDiff_snd.comp (hΘ'.contDiff 1)
  · have e : ∀ w : ℂ, ((Θ 1 (t, w)).1, (Θ 1 (t, w)).2) = Θ 1 (t, w) := fun _ => rfl
    have e' : ∀ w : ℂ, ((Θ' 1 (t, w)).1, (Θ' 1 (t, w)).2) = Θ' 1 (t, w) := fun _ => rfl
    simp only [hfst, hfst'] at e e'
    exact ⟨by simp only [q, e, (hinv 1 _).1], by simp only [q, e', (hinv 1 _).2]⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hCO hp).2
  · exact congrArg Prod.snd (hid 1 (t, v) fun h => hv ⟨_, h, rfl⟩)
  · obtain ⟨U, hU, hKU, hUW⟩ := eventually_nhdsSet_iff_exists.1 (hnear.and
      (hW.mem_nhdsSet.2 fun p (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℂ)) => by
        obtain ⟨t, z⟩ := p
        obtain rfl : z = 0 := hp.2
        exact hKW t hp.1))
    obtain ⟨A, B, -, hB, hA, h0B, hAB⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hU hKU
    obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 hB 0 (h0B rfl)
    refine ⟨r, hr, fun t ht v hv => ?_⟩
    obtain ⟨h1, h2⟩ := hUW (t, v) (hAB ⟨hA ht, hrB hv⟩)
    exact ⟨h2, congrArg Prod.snd h1⟩

/-- **A germ along the unit circle.**  A map that fixes the circle and pushes the radial
direction outwards is, near the circle, the end of a supported family fixing the circle. -/
theorem exists_supportedFamily_circle {ψ : ℂ → ℂ} {W O : Set ℂ} (hW : IsOpen W)
    (hSW : sphere (0 : ℂ) 1 ⊆ W) (hψ : ContDiffOn ℝ ∞ ψ W)
    (hfix : ∀ y ∈ sphere (0 : ℂ) 1, ψ y = y)
    (hout : ∀ y ∈ sphere (0 : ℂ) 1, 0 < (fderiv ℝ ψ y y * starRingEnd ℂ y).re)
    (hO : IsOpen O) (hSO : sphere (0 : ℂ) 1 ⊆ O) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily O Θ ∧ (∀ t, ∀ y ∈ sphere (0 : ℂ) 1, Θ t y = y) ∧
      (∀ t v, 1 ≤ ‖Θ t v‖ ↔ 1 ≤ ‖v‖) ∧
      ∀ᶠ y in 𝓝ˢ (sphere (0 : ℂ) 1), Θ 1 y = ψ y := by
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ sphere (0 : ℂ) 1,
      Injective fun v => (1 - s) • v + s • fderiv ℝ ψ y v := by
    intro s hs y hy
    have hy1 : y * starRingEnd ℂ y = 1 := by
      rw [Complex.mul_conj', mem_sphere_zero_iff_norm.1 hy]; norm_num
    set L := fderiv ℝ ψ y
    have htan : L (y * Complex.I) = y * Complex.I := by
      have hc : HasDerivAt (fun t : ℝ => y * Complex.exp (t * Complex.I)) (y * Complex.I) 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
          Complex.I).cexp.const_mul y
      have hd := ((hψ.differentiableOn (by simp)).differentiableAt
        (hW.mem_nhds (hSW hy))).hasFDerivAt
      have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd hc (by simp)
      have h2 : (ψ ∘ fun t : ℝ => y * Complex.exp (t * Complex.I)) =
          fun t : ℝ => y * Complex.exp (t * Complex.I) := funext fun t => hfix _ (by
        rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I,
          mem_sphere_zero_iff_norm.1 hy, one_mul])
      rw [h2] at h1
      exact h1.unique hc
    intro v w h
    set u := (v - w) * starRingEnd ℂ y
    have hvw : v - w = u.re • y + u.im • (y * Complex.I) := by
      have : v - w = y * u := by rw [mul_comm y, mul_assoc, mul_comm _ y, hy1, mul_one]
      conv_lhs => rw [this, ← Complex.re_add_im u]
      simp only [Complex.real_smul]
      ring
    have h0 : (1 - s) • (v - w) + s • L (v - w) = 0 := by
      have h' := sub_eq_zero.2 (show (1 - s) • v + s • L v = (1 - s) • w + s • L w from h)
      simp only [map_sub, smul_sub]
      linear_combination (norm := module) h'
    rw [hvw, map_add, map_smul, map_smul, htan] at h0
    have e := congrArg (fun z => z * starRingEnd ℂ y) h0
    simp only [Complex.real_smul, add_mul, mul_add, zero_mul, mul_assoc] at e
    rw [mul_comm Complex.I, ← mul_assoc y, hy1, one_mul] at e
    have hre : u.re = 0 := by
      have e1 := congrArg Complex.re e
      simp at e1
      have hp : 0 < (1 - s) + s * (L y * starRingEnd ℂ y).re := by
        rcases hs.1.eq_or_lt with rfl | h0'
        · norm_num
        · nlinarith [hs.2, mul_pos h0' (hout y hy)]
      have : u.re * ((1 - s) + s * (L y * starRingEnd ℂ y).re) = 0 := by
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at e1 ⊢
        linarith
      exact (mul_eq_zero.1 this).resolve_right hp.ne'
    have him : u.im = 0 := by
      have e1 := congrArg Complex.im e
      simp [hre] at e1
      linarith
    rw [hre, him, zero_smul, zero_smul, add_zero] at hvw
    exact sub_eq_zero.1 hvw
  obtain ⟨Θ, hΘ, hK, -, hnear⟩ := exists_supportedFamily_segment (isCompact_sphere _ _) hW hSW
    hψ hfix hder hO isOpen_empty (by simp) (hSO.trans subset_union_left)
  refine ⟨Θ, hΘ, hK, fun t v => ?_, hnear⟩
  rcases eq_or_ne ‖v‖ 1 with h | h
  · rw [hK t v (mem_sphere_zero_iff_norm.2 h)]
  -- the norm never crosses one along the family
  have hne : ∀ s, ‖Θ s v‖ ≠ 1 := fun s he => h <| by
    rw [(hΘ.bijective s).1 (hK s _ (mem_sphere_zero_iff_norm.2 he))] at he
    exact he
  have hc : Continuous fun s => ‖Θ s v‖ :=
    (hΘ.1.continuous.comp (continuous_id.prodMk continuous_const)).norm
  constructor <;> intro hle <;> by_contra hlt <;> rw [not_le] at hlt
  · obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hc
      (show (1 : ℝ) ∈ Icc ‖Θ 0 v‖ ‖Θ t v‖ from ⟨by rw [hΘ.2.1]; exact hlt.le, hle⟩)
    exact hne s hs
  · obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hc
      (show (1 : ℝ) ∈ Icc ‖Θ t v‖ ‖Θ 0 v‖ from ⟨hlt.le, by rw [hΘ.2.1]; exact hle⟩)
    exact hne s hs

/-- **Scaling.**  A supported family fixing the origin ends in a scaling of a closed ball. -/
theorem exists_supportedFamily_scale {r c : ℝ} (hc : 0 < c) {O : Set ℂ} (hO : IsOpen O)
    (hball : closedBall (0 : ℂ) r ⊆ O) (hball' : closedBall (0 : ℂ) (c * r) ⊆ O) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily O Θ ∧ (∀ t, Θ t 0 = 0) ∧
      ∀ᶠ v in 𝓝ˢ (closedBall (0 : ℂ) r), Θ 1 v = c • v := by
  rcases lt_or_ge r 0 with hr | hr
  · exact ⟨fun _ x => x, IsSupportedFamily.refl O, fun _ => rfl, by
      simp [closedBall_eq_empty.2 hr]⟩
  set f : ℝ → ℂ → ℂ := fun s v => (1 + s * (c - 1)) • v with hf
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + s * (c - 1) := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h
    · norm_num
    · nlinarith [hs.2, mul_pos h hc]
  obtain ⟨Θ, τ, hΘ, -, -, -, -, hτ1, -, hnear⟩ :=
    (exists_supportedFamily_extending_keeping (isCompact_closedBall (0 : ℂ) r) isOpen_univ
      (subset_univ _) (f := f) (((contDiff_const.add (contDiff_fst.mul contDiff_const)).smul
        contDiff_snd).contDiffOn) (fun y _ => by simp [hf]) hO isOpen_empty (by simp)
      (fun s hs => fun a _ b _ h => smul_right_injective ℂ (hpos s hs).ne' h)
      (fun s hs y _ => by
        have hs' : HasFDerivAt (f s) ((1 + s * (c - 1)) • ContinuousLinearMap.id ℝ ℂ) y :=
          (hasFDerivAt_id y).const_smul (1 + s * (c - 1))
        rw [hs'.fderiv]
        exact ⟨fun a b h => smul_right_injective ℂ (hpos s hs).ne' (by simpa using h),
          fun b => ⟨(1 + s * (c - 1))⁻¹ • b,
            (smul_inv_smul₀ (hpos s hs).ne' b : (1 + s * (c - 1)) • _ = b)⟩⟩)
      fun s hs y hy => Or.inl <| by
        rw [mem_closedBall_zero_iff] at hy
        rcases le_total c 1 with h | h
        · refine hball (mem_closedBall_zero_iff.2 ?_)
          rw [norm_smul, Real.norm_of_nonneg (hpos s hs).le]
          nlinarith [norm_nonneg y, hpos s hs, mul_nonneg hs.1 (sub_nonneg.2 h)]
        · refine hball' (mem_closedBall_zero_iff.2 ?_)
          rw [norm_smul, Real.norm_of_nonneg (hpos s hs).le]
          nlinarith [norm_nonneg y, hpos s hs,
            mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h)])
  refine ⟨Θ, hΘ, fun t => (hnear.self_of_nhdsSet 0 (mem_closedBall_self hr) t).trans
    (smul_zero _), ?_⟩
  filter_upwards [hnear] with v hv
  simp [hv 1, hτ1, hf]

end FiniteTypeFoundations.MoritaCore
