/-
Contractible sets that close off the end of a cylinder over a plane curve.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Models
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PlanarCut

/-!
# Lids

A lid closes off, between the levels `-δ` and `0`, the cylinder over a plane circle: it is a
contractible set which is the cylinder near the level `-δ`.  The lower one of the two caps into
which a neck is cut is a lid, and a lid stays one if the cylinder is made longer.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.IsLid K δ D`: the set `D` is a lid over `K`.

## Main results

* `ComparisonTheorems.WehrliEmbedded.contractibleSpace_of_homotopic`: a criterion for contractibility.
* `ComparisonTheorems.WehrliEmbedded.IsLid.extend`: longer lids.
* `ComparisonTheorems.WehrliEmbedded.isLid_lowerCap`: the lower cap in the window around a disc.
-/

open Set Function Topology

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open FurtherNotions.AnnularCobordism

/-- If the identity of a space is homotopic to a map through a contractible space, then the space
is contractible. -/
theorem contractibleSpace_of_homotopic {X D : Type*} [TopologicalSpace X] [TopologicalSpace D]
    [ContractibleSpace D] (r : C(X, D)) (i : C(D, X))
    (h : (ContinuousMap.id X).Homotopic (i.comp r)) : ContractibleSpace X := by
  obtain ⟨x, hx⟩ := ((id_nullhomotopic D).comp_left r).comp_right i
  exact (contractible_iff_id_nullhomotopic X).2 ⟨x, h.trans hx⟩

/-- The set `D` closes off the cylinder over the plane set `K` between the levels `-δ` and `0`: it
is contractible, and near the level `-δ` it is the cylinder. -/
structure IsLid (K : Set ℂ) (δ : ℝ) (D : Set (ℂ × ℝ)) : Prop where
  subset : D ⊆ {q | -δ < q.2 ∧ q.2 < 0}
  exists_cylinder : ∃ a, -δ < a ∧ ∀ x s, -δ < s → s ≤ a → ((x, s) ∈ D ↔ x ∈ K)
  isClosed : IsClosed ({q : ℂ × ℝ | q.2 ≤ -δ} ∪ D)
  contractibleSpace : ContractibleSpace D

/-- **Longer lids.** -/
theorem IsLid.extend {K : Set ℂ} {η δ : ℝ} {D : Set (ℂ × ℝ)} (h : IsLid K η D) (hK : IsClosed K)
    (hη : 0 < η) (hηδ : η < δ) : IsLid K δ (K ×ˢ Ioc (-δ) (-η) ∪ D) := by
  obtain ⟨a, ha, haD⟩ := h.exists_cylinder
  have hmem : ∀ x s, s ≤ a → ((x, s) ∈ K ×ˢ Ioc (-δ) (-η) ∪ D ↔ x ∈ K ∧ -δ < s) := fun x s hs => by
    rcases le_or_gt s (-η) with h1 | h1
    · have h2 : (x, s) ∉ D := fun h2 => (h.subset h2).1.not_ge h1
      simp [h1, h2]
    · have h2 : -δ < s := by linarith
      simp [h1.not_ge, h2, haD x s h1 hs]
  refine ⟨?_, ⟨a, by linarith, fun x s hs hsa => by rw [hmem x s hsa, and_iff_left hs]⟩, ?_, ?_⟩
  · rintro q (hq | hq)
    · exact ⟨hq.2.1, by have := hq.2.2; linarith⟩
    · exact ⟨by have := (h.subset hq).1; linarith, (h.subset hq).2⟩
  · have h1 : {q : ℂ × ℝ | q.2 ≤ -δ} ∪ (K ×ˢ Ioc (-δ) (-η) ∪ D) =
        {q : ℂ × ℝ | q.2 ≤ -δ} ∪ K ×ˢ Iic a ∪
          ({q : ℂ × ℝ | q.2 ≤ -η} ∪ D) ∩ {q | a ≤ q.2} := by
      ext ⟨x, s⟩
      have h2 := hmem x s
      simp only [mem_union, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Iic, mem_Ioc] at h2 ⊢
      rcases le_or_gt s a with h3 | h3
      · rw [h2 h3]
        rcases le_or_gt s (-δ) with h4 | h4
        · simp [h4]
        · rcases h3.eq_or_lt with rfl | h5
          · simp [h4, h4.not_ge, ha.not_ge, haD x s ha le_rfl]
          · simp [h3, h4, h4.not_ge, h5.not_ge]
      · have h4 : -η < s := by linarith
        have h5 : -δ < s := by linarith
        simp [h3.le, h3.not_ge, h4.not_ge, h5.not_ge]
    rw [h1]
    exact ((isClosed_le continuous_snd continuous_const).union (hK.prod isClosed_Iic)).union
      (h.isClosed.inter (isClosed_le continuous_const continuous_snd))
  · have := h.contractibleSpace
    set X := K ×ˢ Ioc (-δ) (-η) ∪ D
    have hmax : ∀ q ∈ X, (q.1, max q.2 a) ∈ D := fun q hq => by
      rcases le_total q.2 a with h1 | h1
      · rw [max_eq_right h1, haD _ _ ha le_rfl]
        exact ((hmem q.1 q.2 h1).1 hq).1
      · rw [max_eq_left h1]
        exact hq.resolve_left fun h2 => (h2.2.2.trans_lt (ha.trans_le h1)).false
    have hline : ∀ (t : unitInterval) (q : X),
        (q.1.1, (1 - t.1) * q.1.2 + t.1 * max q.1.2 a) ∈ X := by
      rintro ⟨t, ht0, ht1⟩ ⟨⟨x, s⟩, hq⟩
      dsimp only
      rcases le_total s a with h1 | h1
      · have h2 := (hmem x s h1).1 hq
        rw [max_eq_right h1, hmem x _ (by nlinarith)]
        exact ⟨h2.1, by nlinarith⟩
      · rw [max_eq_left h1, ← add_mul, sub_add_cancel, one_mul]
        exact hq
    exact contractibleSpace_of_homotopic (D := D)
      ⟨fun q : X => ⟨(q.1.1, max q.1.2 a), hmax q.1 q.2⟩, by fun_prop⟩
      ⟨fun q => ⟨q.1, Or.inr q.2⟩, by fun_prop⟩
      ⟨⟨⟨fun x => ⟨_, hline x.1 x.2⟩, by fun_prop⟩, fun q => by simp, fun q => by simp⟩⟩

/-- **The lower cap is a lid.** -/
theorem isLid_lowerCap {φ : ℂ → ℂ} (hφ : IsEmbedding φ) {K : Set ℂ} (hKφ : K ⊆ range φ)
    (hφK : ∀ z, φ z ∈ K ↔ ‖z‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    IsLid K (δ / 2 * (Real.pi / 2))
      ((fun q : ℂ × ℝ => (φ q.1, δ / 2 * Real.arctan q.2)) '' (caps ∩ {q | q.2 < 0})) := by
  set m : ℂ × ℝ → ℂ × ℝ := fun q => (φ q.1, δ / 2 * Real.arctan q.2)
  have hδ2 := half_pos hδ
  have hm : IsEmbedding m := hφ.prodMap ((Homeomorph.mulLeft₀ (δ / 2) hδ2.ne').isEmbedding.comp
    (Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl).isEmbedding)
  have hcyl : ∀ x s, -(δ / 2 * (Real.pi / 2)) < s → s ≤ δ / 2 * Real.arctan (-1 / 2) →
      ((x, s) ∈ m '' (caps ∩ {q | q.2 < 0}) ↔ x ∈ K) := fun x s hs hs' => by
    have h1 : ∀ t, δ / 2 * Real.arctan t = s → t ≤ -1 / 2 := fun t ht => by
      rw [← ht, mul_le_mul_iff_right₀ hδ2, Real.arctan_strictMono.le_iff_le] at hs'
      exact hs'
    have h2 : ∀ t : ℝ, t ≤ -1 / 2 → capProfile t = 1 := fun t ht =>
      capProfile_of_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith)
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hz, -⟩, hzt⟩
      obtain ⟨rfl, ht⟩ := Prod.mk.inj hzt
      have hz : ‖z‖ ^ 2 = capProfile t := hz
      rwa [h2 t (h1 t ht), pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← hφK] at hz
    · intro hx
      obtain ⟨z, rfl⟩ := hKφ hx
      have h3 : |s / (δ / 2)| < Real.pi / 2 := by
        rw [abs_div, abs_of_pos hδ2, div_lt_iff₀ hδ2, mul_comm]
        have h4 : Real.arctan (-1 / 2) < 0 := Real.arctan_lt_zero.2 (by norm_num)
        exact abs_lt.2 ⟨hs, by nlinarith [Real.pi_pos]⟩
      have h4 : δ / 2 * Real.arctan (Real.tan (s / (δ / 2))) = s := by
        rw [Real.arctan_tan (abs_lt.1 h3).1 (abs_lt.1 h3).2, mul_div_cancel₀ s hδ2.ne']
      refine ⟨(z, Real.tan (s / (δ / 2))), ⟨?_, (h1 _ h4).trans_lt (by norm_num)⟩,
        Prod.ext rfl h4⟩
      show ‖z‖ ^ 2 = capProfile _
      rw [h2 _ (h1 _ h4), (hφK z).1 hx, one_pow]
  refine ⟨?_, ⟨δ / 2 * Real.arctan (-1 / 2), ?_, hcyl⟩, ?_, ?_⟩
  · rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    have ht : t < 0 := ht
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_zero.2 ht
    constructor <;> simp only [m] <;> nlinarith
  · have h1 := Real.neg_pi_div_two_lt_arctan (-1 / 2)
    nlinarith
  · have hK : IsClosed K := by
      have h1 : φ '' Metric.sphere 0 1 = K := by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact (hφK z).2 (mem_sphere_zero_iff_norm.1 hz)
        · intro hx
          obtain ⟨z, rfl⟩ := hKφ hx
          exact ⟨z, mem_sphere_zero_iff_norm.2 ((hφK z).1 hx), rfl⟩
      rw [← h1]
      exact ((isCompact_sphere 0 1).image hφ.continuous).isClosed
    have h1 : IsClosed (m '' (caps ∩ Metric.closedBall 0 2 ×ˢ Icc (-1 / 2) 0)) :=
      ((((isCompact_closedBall _ _).prod isCompact_Icc).inter_left isClosed_caps).image
        hm.continuous).isClosed
    have h2 : {q : ℂ × ℝ | q.2 ≤ -(δ / 2 * (Real.pi / 2))} ∪ m '' (caps ∩ {q | q.2 < 0}) =
        {q : ℂ × ℝ | q.2 ≤ -(δ / 2 * (Real.pi / 2))} ∪
          K ×ˢ Iic (δ / 2 * Real.arctan (-1 / 2)) ∪
            m '' (caps ∩ Metric.closedBall 0 2 ×ˢ Icc (-1 / 2) 0) := by
      have hsub : caps ∩ Metric.closedBall 0 2 ×ˢ Icc (-1 / 2) 0 ⊆ caps ∩ {q | q.2 < 0} :=
        fun q hq => ⟨hq.1, lt_of_le_of_ne hq.2.2.2 fun h0 => by
          have h3 : ‖q.1‖ ^ 2 = capProfile q.2 := hq.1
          rw [h0, capProfile_of_le (by norm_num)] at h3
          nlinarith [sq_nonneg ‖q.1‖]⟩
      ext ⟨x, s⟩
      rcases le_or_gt s (-(δ / 2 * (Real.pi / 2))) with h3 | h3
      · simp [h3]
      · simp only [mem_union, mem_ofPred_eq, h3.not_ge, false_or, mem_prod, mem_Iic]
        constructor
        · intro h4
          rcases le_or_gt s (δ / 2 * Real.arctan (-1 / 2)) with h5 | h5
          · exact Or.inl ⟨(hcyl x s h3 h5).1 h4, h5⟩
          · obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, hzt⟩ := h4
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzt
            rw [mul_lt_mul_iff_right₀ hδ2, Real.arctan_strictMono.lt_iff_lt] at h5
            refine Or.inr ⟨(z, t), ⟨hz, mem_closedBall_zero_iff.2 ?_, h5.le, le_of_lt ht⟩, rfl⟩
            have h6 : ‖z‖ ^ 2 = capProfile t := hz
            nlinarith [capProfile_le_three t, norm_nonneg z]
        · rintro (h4 | h4)
          exacts [(hcyl x s h3 h4.2).2 h4.1, image_mono hsub h4]
    rw [h2]
    exact ((isClosed_le continuous_snd continuous_const).union (hK.prod isClosed_Iic)).union h1
  · have := (hm.homeomorphImage (caps ∩ {q | q.2 < 0})).symm.trans lowerCapHomeomorph
    exact this.contractibleSpace

end ComparisonTheorems.WehrliEmbedded
