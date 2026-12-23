/-
The currents from the hyperbolic circle to itself.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Classification

/-!
# The currents from the hyperbolic circle to itself

For the adapted structure a curve with a negative end lies over the circle: there `ξ exp a` is
constant and tends to zero, so `ξ = 0`.  A current from the circle to itself therefore lies in the
cylinder over it, where the radial field has no zero and pushes it off itself: it has index zero.

## Main results

* `EmbeddedContact.Hyperboloid.mem_range_circle_of_negative_end`.
* `EmbeddedContact.Hyperboloid.hasECHIndex_zero_circle_circle`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm

noncomputable section

namespace EmbeddedContact.Hyperboloid

variable {u : Parametrisation Space3}

/-- A curve with a negative end lies over the circle. -/
theorem mem_range_circle_of_negative_end (hu : u.IsCurve form adaptedStructure)
    {p : u.Domain} (hp : p ∈ u.punctures) {C : Set Space3} {m : ℕ}
    (he : u.IsEnd form p (-1) C m) {z : u.Domain} (hz : z ∈ u.interior) :
    (u.map z).2 ∈ range circle := by
  have hall : ∀ q ∈ u.punctures, ∃ σ k, u.IsEnd form q σ (range circle) k := fun q hq => by
    obtain ⟨σ, D, k, h⟩ := hu.2.2.2.2.2.2.1 q hq
    exact ⟨σ, k, eq_circle_of_isEnd h ▸ h⟩
  have h0 : ∀ y ∈ u.interior, (u.map y).2 2 = 0 := fun y hy => two_eq_zero hu hall hy
  set K := level₃ (u.map z).2 * Real.exp (u.map z).1 with hKdef
  have hK : K = 0 := by
    by_contra hne
    have := hu.2.1
    have hfin : {y | y ∉ (u.punctures : Set u.Domain) \ {p}} ∈ 𝓝 p :=
      ((u.punctures.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds
        fun h => h.2 rfl
    obtain ⟨y, ⟨hy, hy'⟩, hyp⟩ :=
      exists_mem_ne (inter_mem (he.eventually_height (-Real.log |K|)) hfin)
    have hyi : y ∈ u.interior := fun h => hy' ⟨h, hyp⟩
    have hlow := hy hyp
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      neg_lt_neg_iff] at hlow
    have hexp : Real.exp (u.map y).1 < |K| := by
      rw [← Real.exp_log (abs_pos.2 hne)]
      exact Real.exp_lt_exp.2 hlow
    have hle : |level₃ (u.map y).2| ≤ 1 := by
      have h := level₃_sq_le (u.map y).2
      rw [h0 y hyi] at h
      exact (sq_le_one_iff_abs_le_one _).1 (by simpa using h)
    have e : level₃ (u.map y).2 * Real.exp (u.map y).1 = K := level_mul_exp_eq hu h0 hyi hz
    rw [← e, abs_mul, abs_of_pos (Real.exp_pos _)] at hexp
    nlinarith [Real.exp_pos (u.map y).1]
  have hl : level₃ (u.map z).2 = 0 := (mul_eq_zero.1 hK).resolve_right (Real.exp_pos _).ne'
  rw [level₃, h0 z hz, root_zero, one_mul, div_eq_zero_iff] at hl
  have hr : radiusSq (u.map z).2 = 1 := by
    rcases hl with h | h
    · linarith
    · exact absurd h (one_add_radiusSq_pos _).ne'
  obtain ⟨a, ha⟩ := exists_circle_eq hr (h0 z hz)
  exact ⟨a, ha⟩

/-- The radial field frames a curve. -/
theorem isFramedSurface_radialField_of_isCurve (hu : u.IsCurve form adaptedStructure) :
    IsFramedSurface form radialField u := by
  obtain ⟨hc, hT, -, hM, hs, -, hend, -⟩ := hu
  refine ⟨hM, hc, hT, hs, fun p hp => ?_⟩
  obtain ⟨σ, C, m, he⟩ := hend p hp
  refine ⟨σ, C, m, he, fun y hy => ?_, fun y _ =>
    (DiscPlane.contMDiff_section contDiff_radialField).continuous.continuousAt⟩
  rw [eq_circle_of_isEnd he] at hy
  obtain ⟨t, rfl⟩ := hy
  exact ⟨form_radialField _, radialField_ne_zero (radiusSq_circle t) (by simp [circle])⟩

/-- Over the circle the relative Chern number in the radial frame is zero. -/
theorem hasRelativeChernNumber_zero_of_mem_circle (hu : u.IsCurve form adaptedStructure)
    (him : ∀ z ∈ u.interior, (u.map z).2 ∈ range circle) :
    HasRelativeChernNumber form radialField u 0 := by
  refine ⟨isFramedSurface_radialField_of_isCurve hu, fun z => radialField (u.map z).2, ∅,
    isCompact_empty, empty_subset _, (DiscPlane.contMDiff_section
      contDiff_radialField).comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hu.2.2.2.2.1),
    fun z _ => form_radialField _, fun z _ => rfl, ∅, ?_, by simp, by simp⟩
  rw [Finset.coe_empty]
  refine (eq_empty_iff_forall_notMem.2 fun z hz => ?_).symm
  obtain ⟨t, ht⟩ := him z hz.1
  refine radialField_ne_zero (radiusSq_circle t) (by simp [circle]) ?_
  rw [ht]
  exact hz.2

/-- The radial field pushes the cylinder over the circle off itself. -/
theorem hasRelativeIntersection_zero_of_mem_circle {v : Parametrisation Space3}
    (hu : u.IsCurve form adaptedStructure) (hv : v.IsCurve form adaptedStructure)
    (himu : ∀ z ∈ u.interior, (u.map z).2 ∈ range circle)
    (himv : ∀ z ∈ v.interior, (v.map z).2 ∈ range circle) :
    HasRelativeIntersection form radialField u v 0 := by
  refine ⟨isFramedSurface_radialField_of_isCurve hu, isFramedSurface_radialField_of_isCurve hv,
    push, push_spec.1, push_spec.2.1, push_spec.2.2, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  set g : v.Domain → ℝ × Space3 := fun z => ((v.map z).1, push ε (v.map z).2)
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior := hv.2.2.2.2.1
  have hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g v.interior :=
    (contMDiff_fst.comp_contMDiffOn hsm).prodMk
      ((push_spec.1.comp (contMDiff_const.prodMk contMDiff_id)).comp_contMDiffOn
        (contMDiff_snd.comp_contMDiffOn hsm))
  refine ⟨g, ∅, ⟨hg, ∅, fun _ => g, isCompact_empty, empty_subset _,
    hg.continuousOn.comp continuousOn_snd fun _ hq => hq.2, fun z _ => ⟨rfl, rfl⟩,
    fun t _ z _ => rfl⟩, ?_, by simp, by simp⟩
  rw [Finset.coe_empty]
  refine (eq_empty_iff_forall_notMem.2 fun r hr' => ?_).symm
  obtain ⟨⟨h₁, h₂⟩, e⟩ := hr'
  obtain ⟨a, ha⟩ := himu r.1 h₁
  obtain ⟨b, hb⟩ := himv r.2 h₂
  have e2 : circle a = push ε (circle b) := by
    rw [ha, hb]
    exact congrArg Prod.snd e
  have hr : radiusSq (push ε (circle b)) = (1 + ε) ^ 2 := by
    rw [push, radialField_of_two (by simp [circle])]
    simp [radiusSq, circle]
    linear_combination (1 + ε) ^ 2 * Real.cos_sq_add_sin_sq b
  rw [← e2, radiusSq_circle] at hr
  nlinarith

/-- **A current from the circle to itself has index zero.** -/
theorem hasECHIndex_zero_circle_circle {𝒞 : Set (ℝ × Space3) →₀ ℕ}
    (h : IsCurrent form adaptedStructure (Finsupp.single (range circle) 1)
      (Finsupp.single (range circle) 1) 𝒞) :
    HasECHIndex form adaptedStructure (Finsupp.single (range circle) 1)
      (Finsupp.single (range circle) 1) 𝒞 0 := by
  classical
  have hsum := sum_apply_circle h
  rw [Finsupp.single_eq_same] at hsum
  obtain ⟨v, hv, him, P, N, hends, hp, hN⟩ := h
  have hover : ∀ k : ↥𝒞.support, ∀ z ∈ (v k).interior, ((v k).map z).2 ∈ range circle := by
    intro k z hz
    obtain ⟨j, -, hj⟩ : ∃ j ∈ (Finset.univ : Finset ↥𝒞.support),
        𝒞 (j : Set (ℝ × Space3)) • N j ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (hN ▸ Finsupp.single_ne_zero.2 one_ne_zero)
    have hjk : j = k := by
      by_contra hne
      have h2 := Finset.sum_le_sum_of_subset (f := 𝒞)
        (show ({(j : Set (ℝ × Space3)), (k : Set (ℝ × Space3))} : Finset (Set (ℝ × Space3))) ⊆
          𝒞.support from Finset.insert_subset j.2 (Finset.singleton_subset_iff.2 k.2))
      rw [Finset.sum_pair fun e => hne (Subtype.ext e)] at h2
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 j.2)
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 k.2)
      omega
    subst hjk
    obtain ⟨σ, C, m, hend, -, hm⟩ := hends j
    have hne : N j ≠ 0 := fun e => hj (by rw [e, smul_zero])
    obtain ⟨q, hq, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hm ▸ hne)
    obtain ⟨hq, hσ⟩ := Finset.mem_filter.1 hq
    exact mem_range_circle_of_negative_end (hv j) hq (hσ ▸ hend q hq) hz
  refine ⟨isCompatibleStructure_adaptedStructure, radialField,
    DiscPlane.contMDiff_section contDiff_radialField, form_radialField, v,
    ⟨hv, him, P, N, hends, hp, hN⟩, fun _ => 0, fun _ _ => 0, fun _ _ => 0,
    fun k => hasRelativeChernNumber_zero_of_mem_circle (hv k) (hover k),
    fun k l => hasRelativeIntersection_zero_of_mem_circle (hv k) (hv l) (hover k) (hover l),
    fun C hC k hk => ?_, by simp [indexValue, coverSum]⟩
  obtain rfl : C = range circle := by
    rw [Finset.union_self] at hC
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hC)
  refine ((hasOrbitIndex_circle_iff contDiff_radialField form_radialField
    (fun _ hu h => radialField_ne_zero hu h) isWinding_radialField
    (Finset.mem_Icc.1 hk).1 0).2 (by ring)).congr_structure (fun y hy => ?_)
    fun φ hφ y hy t => ?_
  · obtain ⟨t, rfl⟩ := hy
    exact (adaptedStructure_eq (by simp [circle])).symm
  · obtain ⟨a, rfl⟩ := hy
    exact ⟨t + a, by rw [eq_flow hφ, flow_circle]⟩

end EmbeddedContact.Hyperboloid

end
