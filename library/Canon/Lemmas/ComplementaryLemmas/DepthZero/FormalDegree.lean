/-
The formal degree of the representation compactly induced from a cuspidal type.
-/
import Canon.Lemmas.ComplementaryLemmas.DepthZero.CentralIntegral
import Canon.Lemmas.ComplementaryLemmas.DepthZero.Irreducible
import Canon.RepresentationTheory.Smooth.DiscreteSeries

/-!
# The formal degree of a compactly induced representation

For a bi-invariant measure on the quotient of the group by its centre, the formal degree of the
representation compactly induced from a cuspidal type `(J, χ)` is the inverse of the measure of `J`.

## Main results

* `ComplementaryLemmas.CuspidalType.hasFormalDegree`
-/

noncomputable section

open MeasureTheory Representation ComplementaryLemmas.CentralIntegral

namespace ComplementaryLemmas.CuspidalType

variable {G : Type*} [Group G] [TopologicalSpace G] (T : CuspidalType G)

theorem norm_ext_le (g : G) : ‖T.ext g‖ ≤ 1 := by
  by_cases h : g ∈ T.J
  · rw [T.ext_of_mem h, T.unitary]
  · rw [T.ext_of_notMem h, norm_zero]
    exact zero_le_one

/-- The image of `J` in the quotient by the centre. -/
def coset : Set (G ⧸ Subgroup.center G) := (fun g : G => (g : G ⧸ Subgroup.center G)) '' T.J

theorem mem_coset {g : G} : (g : G ⧸ Subgroup.center G) ∈ T.coset ↔ g ∈ T.J := by
  refine ⟨fun ⟨x, hx, h⟩ => ?_, fun h => ⟨g, h, rfl⟩⟩
  have := mul_mem hx (T.center_le (QuotientGroup.eq.1 h))
  rwa [mul_inv_cancel_left] at this

theorem isCentral_ext (a b c d : G) :
    IsCentral fun g => T.ext (a * g * b) * T.ext (c * g⁻¹ * d) := fun z hz g => by
  have h (x : G) : x * z = z * x := Subgroup.mem_center_iff.1 hz x
  have h' (x : G) : x * z⁻¹ = z⁻¹ * x := Subgroup.mem_center_iff.1 (inv_mem hz) x
  have e₁ : a * (g * z) * b = a * g * b * (⟨z, T.center_le hz⟩ : T.J) := by
    simp only [mul_assoc, h b]
  have e₂ : c * (g * z)⁻¹ * d = c * g⁻¹ * d * ((⟨z, T.center_le hz⟩⁻¹ : T.J) : G) := by
    rw [InvMemClass.coe_inv, Subtype.coe_mk, mul_assoc c g⁻¹ d, mul_assoc c _ z⁻¹, h' (g⁻¹ * d)]
    simp only [mul_assoc, mul_inv_rev]
  change T.ext (a * (g * z) * b) * T.ext (c * (g * z)⁻¹ * d) = _
  rw [e₁, e₂, ext_mul_right, ext_mul_right, map_inv, Units.val_inv_eq_inv_val, mul_mul_mul_comm,
    mul_inv_cancel₀ (Units.ne_zero _), mul_one]

variable [IsTopologicalGroup G]

theorem continuous_ext : Continuous T.ext := by
  obtain ⟨U, hU, hχ⟩ := T.smooth
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨{x | g⁻¹ * x ∈ U}, hU.preimage (continuous_const_mul _), by simp [one_mem], fun x hx => ?_⟩)
  obtain ⟨h, h'⟩ := hχ _ hx
  have := T.ext_mul_right g ⟨_, h⟩
  rwa [Subtype.coe_mk, mul_inv_cancel_left, h', Units.val_one, mul_one] at this

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure (G ⧸ Subgroup.center G))
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

omit [IsTopologicalGroup G] in
theorem measurableSet_coset : MeasurableSet T.coset :=
  measurableSet_quotient.2 (by
    convert T.isOpen_J.measurableSet
    ext g
    exact T.mem_coset)

theorem integral_ext (p q : G) :
    ∫ x, T.ext (Quotient.out x) * T.ext (p * (Quotient.out x)⁻¹ * q) ∂μ =
      μ.real T.coset * (T.ext p * T.ext q) := by
  have hc : IsCentral fun g => T.ext g * T.ext (p * g⁻¹ * q) := by
    simpa only [one_mul, mul_one] using T.isCentral_ext 1 1 p q
  by_cases hq : q ∈ T.J
  · have h : (fun x : G ⧸ Subgroup.center G => T.ext (Quotient.out x) *
        T.ext (p * (Quotient.out x)⁻¹ * q)) = T.coset.indicator fun _ => T.ext p * T.ext q := by
      funext x
      by_cases hx : Quotient.out x ∈ T.J
      · have hx' : x ∈ T.coset := by
          rw [← QuotientGroup.out_eq' x]
          exact T.mem_coset.2 hx
        have e : p * (Quotient.out x)⁻¹ * q = p * ((⟨_, hx⟩⁻¹ : T.J) : G) * (⟨q, hq⟩ : T.J) := rfl
        rw [Set.indicator_of_mem hx', e, ext_mul_right, ext_mul_right, T.ext_of_mem hx,
          T.ext_of_mem hq, map_inv, Units.val_inv_eq_inv_val]
        field_simp
      · have hx' : x ∉ T.coset := by
          rw [← QuotientGroup.out_eq' x]
          exact fun h => hx (T.mem_coset.1 h)
        rw [Set.indicator_of_notMem hx', T.ext_of_notMem hx, zero_mul]
    rw [h, integral_indicator_const _ T.measurableSet_coset, Complex.real_smul]
  · rw [T.ext_of_notMem hq, mul_zero, mul_zero]
    obtain ⟨k, -, h, hne⟩ := T.intertwine q⁻¹ fun h => hq (inv_mem_iff.1 h)
    rw [inv_inv] at h
    have h₁ := integral_translate μ hc ((k⁻¹ : T.J) : G) 1
    have h₂ (g : G) : T.ext ((k⁻¹ : T.J) * g * 1) * T.ext (p * ((k⁻¹ : T.J) * g * 1)⁻¹ * q) =
        (((T.χ k)⁻¹ * T.χ ⟨_, h⟩ : ℂˣ) : ℂ) * (T.ext g * T.ext (p * g⁻¹ * q)) := by
      have e : p * ((k⁻¹ : T.J) * g)⁻¹ * q = p * g⁻¹ * q * (⟨_, h⟩ : T.J) := by
        simp only [InvMemClass.coe_inv]
        group
      rw [mul_one, e, ext_mul_left, ext_mul_right, map_inv, Units.val_mul]
      ring
    simp only [h₂] at h₁
    rw [integral_const_mul] at h₁
    by_contra h0
    have h₃ := mul_right_cancel₀ h0 (h₁.trans (one_mul _).symm)
    refine hne ?_
    have h₄ : (T.χ k)⁻¹ * T.χ ⟨_, h⟩ = 1 := Units.ext h₃
    simp only [inv_inv]
    exact (inv_mul_eq_one.1 h₄).symm

theorem integrable_ext (hμ : μ T.coset ≠ ⊤) (a b c d : G) :
    Integrable
      (fun x => T.ext (a * Quotient.out x * b) * T.ext (c * (Quotient.out x)⁻¹ * d)) μ := by
  refine integrable μ (T.isCentral_ext a b c d)
    ((T.continuous_ext.comp (by fun_prop)).mul (T.continuous_ext.comp (by fun_prop))) (M := 1)
    (S := (a * ·) ⁻¹' ((· * (b : G ⧸ Subgroup.center G)) ⁻¹' T.coset)) (fun g => ?_) ?_
    fun g hg => T.mem_coset.2 (T.ext_ne_zero.1 (left_ne_zero_of_mul hg))
  · rw [norm_mul]
    exact mul_le_one₀ (T.norm_ext_le _) (norm_nonneg _) (T.norm_ext_le _)
  · rwa [measure_preimage_mul, measure_preimage_mul_right]

theorem integral_ext_mul (a b c d : G) :
    ∫ x, T.ext (a * Quotient.out x * b) * T.ext (c * (Quotient.out x)⁻¹ * d) ∂μ =
      μ.real T.coset * (T.ext (c * b) * T.ext (a * d)) := by
  rw [← integral_translate μ (T.isCentral_ext a b c d) a⁻¹ b⁻¹, ← T.integral_ext μ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel, mul_one]

/-- The Schur relations, for all linear forms that are combinations of evaluations. -/
theorem schur (hμ : μ T.coset ≠ ⊤) (u v : T.Space) {α β : Module.Dual ℂ T.Space}
    (hα : α ∈ Submodule.span ℂ (Set.range T.evaluation))
    (hβ : β ∈ Submodule.span ℂ (Set.range T.evaluation)) :
    HasIntegral μ (fun x => α (T.rep (Quotient.out x) u) * β (T.rep (Quotient.out x)⁻¹ v))
      (μ.real T.coset * (α v * β u)) := by
  have hu : u ∈ Submodule.span ℂ (Set.range T.point) := T.span_point ▸ trivial
  have hv : v ∈ Submodule.span ℂ (Set.range T.point) := T.span_point ▸ trivial
  induction hα using Submodule.span_induction with
  | zero => simpa using hasIntegral_zero
  | add α α' _ _ h h' => simpa only [LinearMap.add_apply, add_mul, mul_add] using h.add h'
  | smul r α _ h =>
    simpa only [LinearMap.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm r] using h.const_mul r
  | mem α hα =>
  obtain ⟨a, rfl⟩ := hα
  induction hβ using Submodule.span_induction with
  | zero => simpa using hasIntegral_zero
  | add β β' _ _ h h' => simpa only [LinearMap.add_apply, mul_add] using h.add h'
  | smul r β _ h =>
    simpa only [LinearMap.smul_apply, smul_eq_mul, mul_left_comm r] using h.const_mul r
  | mem β hβ =>
  obtain ⟨b, rfl⟩ := hβ
  induction hu using Submodule.span_induction with
  | zero => simpa using hasIntegral_zero
  | add u u' _ _ h h' => simpa only [map_add, add_mul, mul_add] using h.add h'
  | smul r u _ h =>
    simpa only [map_smul, smul_eq_mul, mul_assoc, mul_left_comm r] using h.const_mul r
  | mem u hu =>
  obtain ⟨c, rfl⟩ := hu
  induction hv using Submodule.span_induction with
  | zero => simpa using hasIntegral_zero
  | add v v' _ _ h h' => simpa only [map_add, add_mul, mul_add] using h.add h'
  | smul r v _ h =>
    simpa only [map_smul, smul_eq_mul, mul_assoc, mul_left_comm r] using h.const_mul r
  | mem v hv =>
  obtain ⟨d, rfl⟩ := hv
  exact ⟨T.integrable_ext μ hμ a c⁻¹ b d⁻¹, (T.integral_ext_mul μ a c⁻¹ b d⁻¹).trans (by
    rw [evaluation_apply, evaluation_apply, point_apply, point_apply, mul_comm (T.ext (b * c⁻¹))])⟩

/-- **The formal degree of the representation compactly induced from a cuspidal type** is the
inverse of the measure of `J`. -/
theorem hasFormalDegree (hG : Subgroup.CompactOpenBasis G) (h0 : μ T.coset ≠ 0)
    (hμ : μ T.coset ≠ ⊤) : T.rep.HasFormalDegree μ (μ.real T.coset)⁻¹ := by
  have h (u v : T.Space) (α β : T.rep.dual.smoothVectors) :=
    T.schur μ hμ u v (T.mem_span_evaluation α) (T.mem_span_evaluation β)
  refine ⟨⟨T.isAdmissible hG, T.isIrreducible, fun u v α β => (h u v α β).1⟩,
    inv_pos.2 (ENNReal.toReal_pos h0 hμ), fun u v α β => ?_⟩
  rw [Complex.ofReal_inv, inv_inv]
  exact (h u v α β).2

end ComplementaryLemmas.CuspidalType
