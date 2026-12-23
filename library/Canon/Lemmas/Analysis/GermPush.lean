/-
Isotopies with small support that carry points and germs to others.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.GermMotion
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Pushing points and germs

Ends of isotopies of a finite-dimensional space with compact support carry a point to any other
one without moving finitely many given points, carry the germ of a map with invertible
differential to that of its affine approximation and so to any germ with a differential of the
same orientation, and realise the germs of the maps `x ↦ x + γ (ℓ x)` without moving the
hyperplane `ℓ = 0`.

## Main results

* `CompactFamily.exists_isIsotopy_carry`: carrying a point.
* `CompactFamily.exists_isIsotopy_straighten`: straightening a germ.
* `CompactFamily.exists_isIsotopy_germ`: carrying a germ to another one.
* `CompactFamily.exists_isIsotopy_shear`: germs that fix a hyperplane.
-/

open Set Filter Metric Function
open scoped ContDiff Topology

noncomputable section

namespace CompactFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C C' : Set E} {φ : ℝ → E → E}

/-- Near a point outside the support the members of an isotopy are the identity. -/
theorem IsIsotopy.eventually_eq_self (h : IsIsotopy C φ) (s : ℝ) {y : E} (hy : y ∉ C) :
    ∀ᶠ z in 𝓝 y, φ s z = z :=
  (h.isCompact.isClosed.isOpen_compl.eventually_mem hy).mono fun z hz => h.eq_self s z hz

/-- The support may be made larger. -/
theorem IsIsotopy.mono (h : IsIsotopy C φ) (hC : IsCompact C') (hsub : C ⊆ C') :
    IsIsotopy C' φ where
  contDiff := h.contDiff
  zero := h.zero
  isCompact := hC
  eq_self s p hp := h.eq_self s p fun hm => hp (hsub hm)
  bijective := h.bijective
  det_pos := h.det_pos

/-- An isotopy read from another origin. -/
theorem IsIsotopy.translate (h : IsIsotopy C φ) (N : E) :
    IsIsotopy ((N + ·) '' C) fun s p => N + φ s (p - N) where
  contDiff := contDiff_const.add
    (h.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)))
  zero p := by rw [h.zero, add_sub_cancel]
  isCompact := h.isCompact.image (continuous_const.add continuous_id)
  eq_self s p hp := by
    rw [h.eq_self s _ fun hm => hp ⟨_, hm, add_sub_cancel N p⟩, add_sub_cancel]
  bijective s :=
    (AddGroup.addLeft_bijective N).comp ((h.bijective s).comp ⟨sub_left_injective,
      fun p => ⟨p + N, add_sub_cancel_right p N⟩⟩)
  det_pos s p := by
    have hd : HasFDerivAt (fun p => N + φ s (p - N)) (fderiv ℝ (φ s) (p - N)) p := by
      simpa using ((((h.contDiff_apply s).differentiable (by simp) (p - N)).hasFDerivAt).comp p
        ((hasFDerivAt_id p).sub_const N)).const_add N
    rw [hd.fderiv]
    exact h.det_pos s _

variable [FiniteDimensional ℝ E]

/-- **Carrying a point.**  In a space of dimension at least two an isotopy that fixes a finite set
carries any point outside it to any other one. -/
theorem exists_isIsotopy_carry (hE : 1 < Module.rank ℝ E) {D : Set E} (hD : D.Finite) {a b : E}
    (ha : a ∉ D) (hb : b ∉ D) :
    ∃ (C : Set E) (φ : ℝ → E → E), IsIsotopy C φ ∧ C ⊆ Dᶜ ∧ φ 1 a = b := by
  refine
    (hD.countable.isPathConnected_compl_of_one_lt_rank hE).isConnected.isPreconnected.induction₂
    (fun x y => ∃ (C : Set E) (φ : ℝ → E → E), IsIsotopy C φ ∧ C ⊆ Dᶜ ∧ φ 1 x = y)
    (fun x hx => ?_) ?_ ?_ ha hb
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD.isClosed.isOpen_compl x hx
    let χ : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
    have hχ : ContDiff ℝ ∞ (χ : E → ℝ) := χ.contDiff
    obtain ⟨B, hB⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      (hχ.continuous_fderiv (by simp))
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (closedBall_mem_nhds x (show 0 < 1 / (2 * (1 + B)) by positivity))] with y hy
    rw [mem_closedBall_iff_norm, le_div_iff₀ (by positivity)] at hy
    obtain ⟨φ, hφ, hφ1⟩ := RibbonGraphB.exists_isIsotopy_id_add (hχ.smul contDiff_const)
      (C := closedBall x (r / 2)) (isCompact_closedBall _ _)
      (g := fun z => χ z • (y - x)) (fun z hz => by
        rw [mem_closedBall, not_le] at hz
        simp [χ.zero_of_le_dist hz.le]) fun z => by
        rw [((hχ.differentiable (by simp) z).hasFDerivAt.smul_const (y - x)).fderiv,
          ContinuousLinearMap.norm_smulRight_apply]
        nlinarith [mul_le_mul_of_nonneg_right (hB z) (norm_nonneg (y - x)), norm_nonneg (y - x)]
    refine ⟨_, φ, hφ, (closedBall_subset_ball (by linarith)).trans hball, ?_⟩
    rw [hφ1, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le), one_smul, add_sub_cancel]
  · rintro x y z - - - ⟨C, φ, hφ, hC, rfl⟩ ⟨C', ψ, hψ, hC', rfl⟩
    exact ⟨_, _, hψ.comp hφ, union_subset hC' hC, rfl⟩
  · rintro x y - - ⟨C, φ, hφ, hC, rfl⟩
    exact ⟨C, _, hφ.inverse, hC, leftInverse_invFun (hφ.bijective 1).1 x⟩

/-- **Straightening a germ.**  A map with invertible differential at a point is near it its affine
approximation followed by the end of an isotopy supported in a given neighbourhood of the
value. -/
theorem exists_isIsotopy_straighten {f : E → E} {x₀ : E} (hf : ContDiff ℝ ∞ f)
    (hdet : (fderiv ℝ f x₀).det ≠ 0) {O : Set E} (hO : O ∈ 𝓝 (f x₀)) :
    ∃ (C : Set E) (φ : ℝ → E → E), IsIsotopy C φ ∧ C ⊆ O ∧
      ∀ᶠ x in 𝓝 x₀, φ 1 (f x₀ + fderiv ℝ f x₀ (x - x₀)) = f x := by
  set p := f x₀ with hp
  let A := (fderiv ℝ f x₀).toContinuousLinearEquivOfDetNeZero hdet
  let Ω : E → E := fun y => f (x₀ + A.symm (y - p))
  have hΩ : ContDiff ℝ ∞ Ω :=
    hf.comp (contDiff_const.add (A.symm.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hΩd : fderiv ℝ Ω p = ContinuousLinearMap.id ℝ E := by
    have h0 : HasFDerivAt (fun y => x₀ + A.symm (y - p)) (A.symm : E →L[ℝ] E) p :=
      (A.symm.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)).const_add x₀
    have h1 : HasFDerivAt Ω ((fderiv ℝ f x₀).comp (A.symm : E →L[ℝ] E)) p := by
      refine HasFDerivAt.comp p ?_ h0
      simpa using (hf.differentiable (by simp) x₀).hasFDerivAt
    rw [h1.fderiv]
    exact ContinuousLinearMap.ext fun y => A.apply_symm_apply y
  obtain ⟨ε, hε, hsmall⟩ := RibbonGraphB.exists_isIsotopy_of_small E
  have hnear : ∀ᶠ y in 𝓝 p, ‖fderiv ℝ Ω y - ContinuousLinearMap.id ℝ E‖ ≤ ε ∧ y ∈ O := by
    refine Filter.Eventually.and ?_ hO
    have hc : ContinuousAt (fun y => ‖fderiv ℝ Ω y - ContinuousLinearMap.id ℝ E‖) p :=
      ((hΩ.continuous_fderiv (by simp)).sub continuous_const).norm.continuousAt
    exact hc.eventually (Iic_mem_nhds (by simpa [hΩd] using hε))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hnear
  obtain ⟨φ, hφ, hφe⟩ := hsmall p r hr (fun y => Ω y - y) (hΩ.sub contDiff_id) (by simp [Ω, hp])
    fun y hy => by
      have h : HasFDerivAt (fun y => Ω y - y) (fderiv ℝ Ω y - ContinuousLinearMap.id ℝ E) y :=
        (hΩ.differentiable (by simp) y).hasFDerivAt.sub (hasFDerivAt_id y)
      rw [h.fderiv]
      exact (hball hy).1
  refine ⟨_, φ, hφ, fun y hy => (hball hy).2, ?_⟩
  have ht : Tendsto (fun x => p + A (x - x₀)) (𝓝 x₀) (𝓝 p) := by
    have h : Continuous fun x => p + A (x - x₀) := by fun_prop
    simpa using h.tendsto x₀
  filter_upwards [ht.eventually hφe] with x hx
  show φ 1 (p + A (x - x₀)) = f x
  rw [hx]
  simp [Ω]

/-- **Carrying a germ.**  Two maps with one value at a point and differentials of one orientation
there differ near it by the end of an isotopy supported in a given neighbourhood of the value. -/
theorem exists_isIsotopy_germ {f g : E → E} {x₀ : E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : f x₀ = g x₀) (hdet : 0 < (fderiv ℝ f x₀).det * (fderiv ℝ g x₀).det) {O : Set E}
    (hO : O ∈ 𝓝 (f x₀)) :
    ∃ (C : Set E) (φ : ℝ → E → E), IsIsotopy C φ ∧ C ⊆ O ∧ ∀ᶠ x in 𝓝 x₀, φ 1 (f x) = g x := by
  obtain ⟨hf0, hg0⟩ := mul_ne_zero_iff.1 hdet.ne'
  obtain ⟨C₁, ξ, hξ, hC₁, hξe⟩ := exists_isIsotopy_straighten hf hf0 hO
  obtain ⟨C₂, ζ, hζ, hC₂, hζe⟩ := exists_isIsotopy_straighten hg hg0 (he ▸ hO)
  let A := (fderiv ℝ f x₀).toContinuousLinearEquivOfDetNeZero hf0
  let B : E →L[ℝ] E := (fderiv ℝ g x₀).comp (A.symm : E →L[ℝ] E)
  have hB : 0 < B.det := by
    have e : (fderiv ℝ g x₀).det = B.det * (fderiv ℝ f x₀).det := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det,
        ← LinearMap.det_comp]
      exact congrArg _ (LinearMap.ext fun y => by
        show fderiv ℝ g x₀ y = fderiv ℝ g x₀ (A.symm (A y))
        rw [A.symm_apply_apply])
    rw [e] at hdet
    nlinarith [sq_nonneg (fderiv ℝ f x₀).det]
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hO
  obtain ⟨ψ, hψ, hψe⟩ := RibbonGraphB.exists_isIsotopy_linear B hB (f x₀) hr
  refine ⟨_, _, hζ.comp (hψ.comp hξ.inverse),
    union_subset hC₂ (union_subset hball hC₁), ?_⟩
  have ht : Tendsto (fun x => f x₀ + A (x - x₀)) (𝓝 x₀) (𝓝 (f x₀)) := by
    have h : Continuous fun x => f x₀ + A (x - x₀) := by fun_prop
    simpa using h.tendsto x₀
  filter_upwards [hξe, hζe, ht.eventually hψe] with x h1 h2 h3
  show ζ 1 (ψ 1 (invFun (ξ 1) (f x))) = g x
  rw [← h1, leftInverse_invFun (hξ.bijective 1).1,
    show fderiv ℝ f x₀ (x - x₀) = A (x - x₀) from rfl, h3, ← h2, ← he]
  simp [B]

/-- **Germs fixing a hyperplane.**  Near the origin the map `x ↦ x + γ (ℓ x)`, of positive
Jacobian there, is the end of an isotopy with small support that moves no zero of `ℓ`. -/
theorem exists_isIsotopy_shear (ℓ : E →L[ℝ] ℝ) {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (h0 : γ 0 = 0)
    (hpos : 0 < 1 + ℓ (deriv γ 0)) {r : ℝ} (hr : 0 < r) :
    ∃ φ : ℝ → E → E, IsIsotopy (closedBall 0 r) φ ∧ (∀ x, ℓ x = 0 → φ 1 x = x) ∧
      ∀ᶠ x in 𝓝 (0 : E), φ 1 x = x + γ (ℓ x) := by
  obtain ⟨ε, hε, hsmall⟩ := RibbonGraphB.exists_isIsotopy_of_small_fixing E
  let P : (E → E) → Prop := fun f => ∃ φ : ℝ → E → E, IsIsotopy (closedBall 0 r) φ ∧
    (∀ x, ℓ x = 0 → φ 1 x = x) ∧ ∀ᶠ x in 𝓝 (0 : E), φ 1 x = f x
  have hcomp : ∀ {f g : E → E}, Continuous f → f 0 = 0 → P f → P g → P fun x => g (f x) := by
    rintro f g hf hf0 ⟨φ, hφ, hφℓ, hφe⟩ ⟨ψ, hψ, hψℓ, hψe⟩
    refine ⟨fun s x => ψ s (φ s x), by simpa using hψ.comp hφ,
      fun x hx => by show ψ 1 (φ 1 x) = x; rw [hφℓ x hx, hψℓ x hx], ?_⟩
    filter_upwards [hφe, (hf.tendsto' 0 0 hf0).eventually hψe] with x hx hx'
    rw [hx, hx']
  have hstep : ∀ (h : E → E) (r' : ℝ), 0 < r' → r' ≤ r → ContDiff ℝ ∞ h →
      (∀ x, ℓ x = 0 → h x = 0) → (∀ x ∈ closedBall (0 : E) r', ‖fderiv ℝ h x‖ ≤ ε) →
      P fun x => x + h x := fun h r' hr' hle hh hℓ hb => by
    obtain ⟨φ, hφ, hφe, hφ0⟩ := hsmall 0 r' hr' h hh (hℓ 0 (map_zero ℓ)) hb
    exact ⟨φ, hφ.mono (isCompact_closedBall _ _) (closedBall_subset_closedBall hle),
      fun x hx => hφ0 x (hℓ x hx), hφe⟩
  set w := deriv γ 0 with hw
  set κ := ℓ w with hκ
  obtain ⟨n, hn⟩ := exists_nat_gt (‖ℓ‖ * ‖w‖ / (ε * min 1 (1 + κ)))
  have hμ : 0 < min 1 (1 + κ) := lt_min one_pos hpos
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hlin : ∀ j ≤ n, P fun x => x + ((j : ℝ) / n * ℓ x) • w := by
    intro j
    induction j with
    | zero =>
      intro _
      have h := hstep (fun _ => 0) r hr le_rfl contDiff_const (fun _ _ => rfl) fun x _ => by
        simp [hε.le]
      simpa using h
    | succ j ih =>
      intro hj
      have hj0 : 0 ≤ (j : ℝ) / n := by positivity
      have hj1 : (j : ℝ) / n ≤ 1 := by
        rw [div_le_one hn0]
        exact_mod_cast Nat.le_of_succ_le hj
      have hd : min 1 (1 + κ) ≤ 1 + (j : ℝ) / n * κ := by
        rcases le_total 0 κ with h | h
        · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg hj0 h))
        · exact (min_le_right _ _).trans (by nlinarith)
      set c : ℝ := 1 / n / (1 + (j : ℝ) / n * κ) with hc
      have hd0 : 0 < 1 + (j : ℝ) / n * κ := hμ.trans_le hd
      let L : E →L[ℝ] E := c • ℓ.smulRight w
      have hQ : P fun x => x + L x := by
        refine hstep L r hr le_rfl L.contDiff (fun x hx => by simp [L, hx]) fun x _ => ?_
        rw [L.fderiv, norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs,
          abs_of_pos (show 0 < c by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hn
        rw [hc, div_div, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        calc ‖ℓ‖ * ‖w‖ ≤ n * (ε * min 1 (1 + κ)) := hn.le
          _ ≤ n * (ε * (1 + (j : ℝ) / n * κ)) := by gcongr
          _ = _ := by ring
      have h := hcomp (by fun_prop) (by simp) (ih (Nat.le_of_succ_le hj)) hQ
      convert h using 2 with x
      simp only [L, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply, map_add,
        map_smul, ← hκ, smul_smul, add_assoc, ← add_smul]
      congr 2
      rw [hc]
      have hd1 : (n : ℝ) + j * κ ≠ 0 := by
        have h : (n : ℝ) + j * κ = n * (1 + (j : ℝ) / n * κ) := by field_simp
        rw [h]
        positivity
      push_cast
      field_simp
  -- what is left vanishes to second order
  let k : ℝ → E := fun t => γ t - ((t + ℓ (γ t)) / (1 + κ)) • w
  have hk : ContDiff ℝ ∞ k :=
    hγ.sub (((contDiff_id.add (ℓ.contDiff.comp hγ)).div_const _).smul contDiff_const)
  have hk0 : deriv k 0 = 0 := by
    have h1 : HasDerivAt γ w 0 := (hγ.differentiable (by simp) 0).hasDerivAt
    have h2 : HasDerivAt k (w - ((1 + κ) / (1 + κ)) • w) 0 :=
      h1.sub ((((hasDerivAt_id (0 : ℝ)).add (ℓ.hasFDerivAt.comp_hasDerivAt 0 h1)).div_const
        (1 + κ)).smul_const w)
    rw [h2.deriv, div_self hpos.ne', one_smul, sub_self]
  have hkℓ : Continuous fun x => ‖ℓ‖ * ‖deriv k (ℓ x)‖ :=
    continuous_const.mul ((hk.continuous_deriv (by simp)).comp ℓ.continuous).norm
  obtain ⟨d, hd, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((hkℓ.tendsto' 0 0 (by simp [hk0])).eventually (Iic_mem_nhds hε))
  have hrest : P fun x => x + k (ℓ x) := by
    refine hstep (fun x => k (ℓ x)) (min d r) (lt_min hd hr) (min_le_right _ _)
      (hk.comp ℓ.contDiff) (fun x hx => by simp [k, hx, h0]) fun x hx => ?_
    have h : HasFDerivAt (fun x => k (ℓ x)) (ℓ.smulRight (deriv k (ℓ x))) x :=
      ((hk.differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp x ℓ.hasFDerivAt).congr_fderiv
        (by ext y; simp)
    rw [h.fderiv, ContinuousLinearMap.norm_smulRight_apply]
    exact hball (closedBall_subset_closedBall (min_le_left _ _) hx)
  obtain ⟨φ, hφ, hφℓ, hφe⟩ := hcomp (continuous_id.add (hk.continuous.comp ℓ.continuous))
    (by simp [k, h0]) hrest (hlin n le_rfl)
  refine ⟨φ, hφ, hφℓ, hφe.mono fun x hx => ?_⟩
  rw [hx]
  simp only [div_self hn0.ne', one_mul, Pi.add_apply, id, comp_apply]
  simp only [k, map_add, map_sub, map_smul, smul_eq_mul, ← hκ]
  have e : ℓ x + (ℓ (γ (ℓ x)) - (ℓ x + ℓ (γ (ℓ x))) / (1 + κ) * κ)
      = (ℓ x + ℓ (γ (ℓ x))) / (1 + κ) := by
    field_simp
    ring
  rw [e]
  abel

end CompactFamily
