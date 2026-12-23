/-
The character of the representation compactly induced from a cuspidal type at an element whose
conjugates leave every compact set.
-/
import Canon.Lemmas.ComplementaryLemmas.DepthZero.FormalDegree
import Canon.Lemmas.ComplementaryLemmas.DepthZero.InnerProduct

/-!
# The character of a compactly induced representation

Let `(J, χ)` be a cuspidal type and `h` an element of `J` such that `g⁻¹ h g` lies in `J` only for
`g` in `J`, and leaves every set that is compact modulo the centre when `g` does. Then the character
of the compactly induced representation at `h`, as a limit of integrals of matrix coefficients, is
`χ h`.

## Main results

* `ComplementaryLemmas.IsCharacterLimit.characterLimit_eq`
* `ComplementaryLemmas.CuspidalType.isCharacterLimit`
-/

noncomputable section

open MeasureTheory Representation ComplementaryLemmas.CentralIntegral Filter Topology

namespace ComplementaryLemmas

/-- The character is the only number that satisfies its condition. -/
theorem IsCharacterLimit.characterLimit_eq {G V : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [MeasurableSpace G] [AddCommGroup V] [Module ℂ V]
    {μ : Measure (G ⧸ Subgroup.center G)} {ρ : Representation ℂ G V}
    {S : ℕ → Set (G ⧸ Subgroup.center G)} {h : G} {c : ℂ} (hc : IsCharacterLimit μ ρ S h c) :
    ρ.characterLimit μ S h = c := by
  have h' : ∃ c, IsCharacterLimit μ ρ S h c := ⟨c, hc⟩
  obtain ⟨B, u, hB, hu⟩ := hc.1
  rw [characterLimit, dif_pos h']
  exact tendsto_nhds_unique (h'.choose_spec.2 B u hB hu) (hc.2 B u hB hu)

namespace CuspidalType

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (T : CuspidalType G)
  [MeasurableSpace G] [BorelSpace G] (μ : Measure (G ⧸ Subgroup.center G))
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

/-- The value at the identity is a smooth linear form. -/
def evaluationOne : T.rep.dual.smoothVectors := by
  refine ⟨T.evaluation 1, ?_⟩
  obtain ⟨U, hU, hχ⟩ := T.smooth
  refine ⟨U, hU, fun u hu => LinearMap.ext fun f => ?_⟩
  obtain ⟨h, h'⟩ := hχ _ (inv_mem hu)
  change f.1 (1 * u⁻¹) = f.1 1
  have := T.apply_mul f ⟨_, h⟩ 1
  rw [h', Units.val_one, one_mul, mul_one] at this
  rwa [one_mul]

theorem formalDegree_eq (hG : Subgroup.CompactOpenBasis G) (h0 : μ T.coset ≠ 0)
    (hμ : μ T.coset ≠ ⊤) : T.rep.formalDegree μ = (μ.real T.coset)⁻¹ := by
  have h := T.hasFormalDegree μ hG h0 hμ
  have h' : ∃ d, T.rep.HasFormalDegree μ d := ⟨_, h⟩
  rw [formalDegree, dif_pos h']
  have h₁ := (h'.choose_spec.2.2 (T.point 1) (T.point 1) T.evaluationOne T.evaluationOne).symm.trans
    (h.2.2 (T.point 1) (T.point 1) T.evaluationOne T.evaluationOne)
  have h₂ : (T.evaluationOne : Module.Dual ℂ T.Space) (T.point 1) = 1 := by
    change T.ext (1 * 1⁻¹) = 1
    rw [mul_inv_cancel, T.ext_one]
  rw [h₂, mul_one, mul_one, mul_one, inv_inj] at h₁
  exact Complex.ofReal_injective h₁

variable {h : G}

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem isCentral_conj (a b : G) : IsCentral fun g => T.ext (a * (g⁻¹ * h * g) * b) := by
  intro z hz g
  have e : (g * z)⁻¹ * h * (g * z) = g⁻¹ * h * g := by
    have : (g * z)⁻¹ * h * (g * z) = z⁻¹ * (g⁻¹ * h * g * z) := by group
    rw [this, Subgroup.mem_center_iff.1 hz, inv_mul_cancel_left]
  simp only [e]

theorem integral_conj (hJ : ∀ g, g⁻¹ * h * g ∈ T.J → g ∈ T.J) (x : G) :
    ∫ y, T.ext ((Quotient.out y)⁻¹ * h * Quotient.out y * x) ∂μ =
      μ.real T.coset * (T.ext h * T.ext x) := by
  have hc : IsCentral fun g => T.ext (g⁻¹ * h * g * x) := by
    simpa only [one_mul] using T.isCentral_conj 1 x
  by_cases hx : x ∈ T.J
  · have h : (fun y : G ⧸ Subgroup.center G =>
        T.ext ((Quotient.out y)⁻¹ * h * Quotient.out y * x)) =
          T.coset.indicator fun _ => T.ext h * T.ext x := by
      funext y
      by_cases hy : Quotient.out y ∈ T.J
      · have hy' : y ∈ T.coset := by
          rw [← QuotientGroup.out_eq' y]
          exact T.mem_coset.2 hy
        have e : (Quotient.out y)⁻¹ * h * Quotient.out y * x = ((⟨_, hy⟩⁻¹ : T.J) : G) *
          (h * (⟨_, hy⟩ : T.J)) * (⟨x, hx⟩ : T.J) := by simp only [InvMemClass.coe_inv, mul_assoc]
        rw [Set.indicator_of_mem hy', e, ext_mul_right, ext_mul_left, ext_mul_right,
          T.ext_of_mem hx, map_inv, Units.val_inv_eq_inv_val]
        field_simp
      · have hy' : y ∉ T.coset := by
          rw [← QuotientGroup.out_eq' y]
          exact fun h => hy (T.mem_coset.1 h)
        rw [Set.indicator_of_notMem hy', T.ext_of_notMem]
        exact fun h' => hy (hJ _ ((Subgroup.mul_mem_cancel_right _ hx).1 h'))
    rw [h, integral_indicator_const _ T.measurableSet_coset, Complex.real_smul]
  · rw [T.ext_of_notMem hx, mul_zero, mul_zero]
    obtain ⟨k, -, h', hne⟩ := T.intertwine x⁻¹ fun h => hx (inv_mem_iff.1 h)
    rw [inv_inv] at h'
    have h₁ := integral_translate μ hc 1 (k : G)
    have h₂ (g : G) : T.ext ((1 * g * k)⁻¹ * h * (1 * g * k) * x) =
        (((T.χ k)⁻¹ * T.χ ⟨_, h'⟩ : ℂˣ) : ℂ) * T.ext (g⁻¹ * h * g * x) := by
      have e : (1 * g * k)⁻¹ * h * (1 * g * k) * x =
          ((k⁻¹ : T.J) : G) * (g⁻¹ * h * g * x) * (⟨_, h'⟩ : T.J) := by
        simp only [InvMemClass.coe_inv]
        group
      rw [e, ext_mul_right, ext_mul_left, map_inv, Units.val_mul]
      ring
    simp only [h₂] at h₁
    rw [integral_const_mul] at h₁
    by_contra h0
    have h₃ := mul_right_cancel₀ h0 (h₁.trans (one_mul _).symm)
    have h₄ : (T.χ k)⁻¹ * T.χ ⟨_, h'⟩ = 1 := Units.ext h₃
    refine hne ?_
    simp only [inv_inv]
    exact (inv_mul_eq_one.1 h₄).symm

/-- The truncated integrals of the matrix coefficients of `g⁻¹ h g`. -/
theorem eventually_hasIntegral {S : ℕ → Set (G ⧸ Subgroup.center G)} (hμ : ∀ r, μ (S r) ≠ ⊤)
    (hJ : ∀ g, g⁻¹ * h * g ∈ T.J → g ∈ T.J)
    (hS : ∀ a b, ∀ᶠ r in atTop, ∀ g, a * (g⁻¹ * h * g) * b ∈ T.J →
      (g : G ⧸ Subgroup.center G) ∈ S r)
    {B : T.Space →ₗ⋆[ℂ] T.Space →ₗ[ℂ] ℂ} (hB : ∀ g v w, B (T.rep g v) (T.rep g w) = B v w)
    (u v : T.Space) :
    ∀ᶠ r in atTop, HasIntegral (μ.restrict (S r))
      (fun x => B u (T.rep ((Quotient.out x)⁻¹ * h * Quotient.out x) v))
      (μ.real T.coset * T.ext h * B u v) := by
  have hu : u ∈ Submodule.span ℂ (Set.range T.point) := T.span_point ▸ trivial
  have hv : v ∈ Submodule.span ℂ (Set.range T.point) := T.span_point ▸ trivial
  induction hu using Submodule.span_induction with
  | zero => exact .of_forall fun r => by simpa using hasIntegral_zero (μ := μ.restrict (S r))
  | add u u' _ _ h h' =>
    filter_upwards [h, h'] with r h h'
    simpa only [map_add, LinearMap.add_apply, mul_add] using h.add h'
  | smul c u _ h =>
    filter_upwards [h] with r h
    simpa only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, mul_left_comm] using
      h.const_mul (starRingEnd ℂ c)
  | mem u hu =>
  obtain ⟨a, rfl⟩ := hu
  induction hv using Submodule.span_induction with
  | zero => exact .of_forall fun r => by simpa using hasIntegral_zero (μ := μ.restrict (S r))
  | add u u' _ _ h h' =>
    filter_upwards [h, h'] with r h h'
    simpa only [map_add, mul_add] using h.add h'
  | smul c u _ h =>
    filter_upwards [h] with r h
    simpa only [map_smul, smul_eq_mul, mul_left_comm c] using h.const_mul c
  | mem v hv =>
  obtain ⟨b, rfl⟩ := hv
  filter_upwards [hS a b⁻¹] with r hr
  have hc := T.isCentral_conj (h := h) a b⁻¹
  have h₁ : HasIntegral (μ.restrict (S r))
      (fun x => T.ext (a * ((Quotient.out x)⁻¹ * h * Quotient.out x) * b⁻¹))
      (μ.real T.coset * (T.ext h * T.ext (a * b⁻¹))) := by
    refine ⟨(integrable μ hc (T.continuous_ext.comp (by fun_prop)) (fun g => T.norm_ext_le _) (hμ r)
      fun g hg => hr g (T.ext_ne_zero.1 hg)).restrict,
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).trans ?_⟩
    · refine T.ext_of_notMem fun h' => hx ?_
      have := hr _ h'
      rwa [QuotientGroup.out_eq'] at this
    · rw [← integral_translate μ hc 1 a, ← T.integral_conj μ hJ]
      refine integral_congr_ae (.of_forall fun x => congrArg T.ext ?_)
      group
  have h₂ := T.form_point hB a b 1
  rw [map_one, Module.End.one_apply, mul_one] at h₂
  simp only [T.form_point hB, h₂]
  convert h₁.const_mul (B (T.point 1) (T.point 1)) using 1
  ring

/-- **The character of the representation compactly induced from a cuspidal type.** -/
theorem isCharacterLimit (hG : Subgroup.CompactOpenBasis G) (h0 : μ T.coset ≠ 0)
    (hT : μ T.coset ≠ ⊤) {S : ℕ → Set (G ⧸ Subgroup.center G)} (hμ : ∀ r, μ (S r) ≠ ⊤)
    (hJ : ∀ g, g⁻¹ * h * g ∈ T.J → g ∈ T.J)
    (hS : ∀ a b, ∀ᶠ r in atTop, ∀ g, a * (g⁻¹ * h * g) * b ∈ T.J →
      (g : G ⧸ Subgroup.center G) ∈ S r) :
    IsCharacterLimit μ T.rep S h (T.ext h) := by
  refine ⟨⟨T.form, T.point 1, T.isInvariantInnerProduct_form, T.form_point_one⟩,
    fun B u hB hu => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [T.eventually_hasIntegral μ hμ hJ hS hB.2.2 u u] with r hr
  rw [truncatedCoefficientIntegral, hr.2, hu, mul_one, T.formalDegree_eq μ hG h0 hT,
    Complex.ofReal_inv, inv_mul_cancel_left₀]
  exact Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos h0 hT).ne'

end CuspidalType

end ComplementaryLemmas
