/-
A slot in the facet of a thin tube.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.SlotMap
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.FacetRay

/-!
# A slot in the facet of a tube

In affine coordinates centred at the middle of a facet, small in the plane of the facet and with
the height along a direction whose neighbours lead away from the tube, the open tube meets a slot
as the half space below height one and avoids the way out.

## Main results

* `LowDimensionalTopology.Tower.Tube.exists_facet_nhds`: near its middle the tube is a half space.
* `LowDimensionalTopology.Tower.Tube.exists_slotChart`, `LowDimensionalTopology.Tower.Tube.eventually_isSlotted`.
-/

open Set Filter Reidemeister
open scoped Topology
open LowDimensionalTopology.Tower.Exteriors

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {ι : Type*} [Finite ι] {next : ι → ι} {v : ι → EuclideanSpace ℝ (Fin 3)}
  {o : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)} {ε : ℝ} {a : ι}

/-- Near the middle of the facet the tube is the side of the facet's plane with the edge. -/
theorem exists_facet_nhds (htube : IsEmbeddedTube next v o ε) (hε : 0 < ε)
    (hinj : Function.Injective (facetFrame next v o ε a)) :
    ∃ δ > 0, ∀ q : ℝ × ℝ × ℝ, ‖q - (1 / 4, ε / 2, ε / 2)‖ < δ →
      (q.2.1 + q.2.2 ≤ ε → 0 ≤ q.1 ∧ q.1 ≤ q.2.2 / ε ∧ 0 ≤ q.2.1) ∧
      (v a + facetFrame next v o ε a q ∈ openTube next v o ε ↔ q.2.1 + q.2.2 < ε) ∧
      (v a + facetFrame next v o ε a q ∈ tubeSet next v o ε → q.2.1 + q.2.2 ≤ ε) := by
  classical
  set V : Set (ℝ × (Fin 3 → ℝ)) :=
    {p | |p.1 - 1 / 4| < 1 / 8 ∧ |p.2 0 - 1 / 2| < 1 / 8 ∧ |p.2 1 - 1 / 2| < 1 / 8}
  have hV : IsOpen V := by
    have h : ∀ f : ℝ × (Fin 3 → ℝ) → ℝ, Continuous f → IsOpen {p | |f p| < 1 / 8} :=
      fun f hf => isOpen_lt hf.abs continuous_const
    exact (h _ (continuous_fst.sub continuous_const)).inter ((h _ (((continuous_apply 0).comp
      continuous_snd).sub continuous_const)).inter (h _ (((continuous_apply 1).comp
      continuous_snd).sub continuous_const)))
  set K := ⋃ b, tubePoint next v o ε b '' (PrismParam ∩ if b = a then Vᶜ else univ) with hKdef
  have hK : IsClosed K := by
    refine (isCompact_iUnion fun b => ?_).isClosed
    refine (isCompact_prismParam.inter_right ?_).image (continuous_tubePoint next v o ε b)
    split_ifs
    · exact hV.isClosed_compl
    · exact isClosed_univ
  set p₀ : ℝ × (Fin 3 → ℝ) := (1 / 4, ![1 / 2, 1 / 2, 0]) with hp₀
  have hp₀P : p₀ ∈ PrismParam :=
    ⟨⟨by norm_num [hp₀], by norm_num [hp₀]⟩, fun i => by fin_cases i <;> norm_num [hp₀],
      by simp only [hp₀, Matrix.cons_val]; norm_num, 2, rfl⟩
  have hy : v a + facetFrame next v o ε a (1 / 4, ε / 2, ε / 2) ∉ K := by
    intro hmem
    obtain ⟨b, p, ⟨hp, hpb⟩, he⟩ := mem_iUnion.1 hmem
    have he' : tubePoint next v o ε b p = tubePoint next v o ε a p₀ := by
      rw [he, hp₀, tubePoint_facet (by norm_num) (by norm_num) (by norm_num), mul_one_div]
    rcases hp.1.2.lt_or_eq with h | h
    · obtain ⟨rfl, rfl⟩ := htube b a p hp p₀ hp₀P h (by norm_num [hp₀]) he'
      rw [if_pos rfl] at hpb
      exact hpb (by norm_num [V, hp₀])
    · have h' := tubePoint_one next v o ε b hp.2
      rw [← h] at h'
      have := (htube (next b) a (0, p.2) ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩ p₀ hp₀P zero_lt_one
        (by norm_num [hp₀]) (h'.symm.trans he')).2
      simp [hp₀, Prod.ext_iff] at this
  have hcont : Continuous fun q : ℝ × ℝ × ℝ => v a + facetFrame next v o ε a q :=
    continuous_const.add (facetFrame next v o ε a).continuous_of_finiteDimensional
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hcont.tendsto _).eventually (hK.isOpen_compl.mem_nhds hy))
  refine ⟨min δ (min (1 / 8) (ε / 8)), lt_min hδ (lt_min (by norm_num) (by linarith)),
    fun q hq => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hq
  obtain ⟨hqδ, hq8, hqε⟩ := hq
  have hqK := hball (y := q) (by rwa [dist_eq_norm])
  obtain ⟨h1, -, -⟩ : |q.1 - 1 / 4| < 1 / 8 ∧ |q.2.1 - ε / 2| < 1 / 8 ∧
      |q.2.2 - ε / 2| < 1 / 8 := by
    simpa [Prod.norm_def] using hq8
  obtain ⟨-, h2, h3⟩ : |q.1 - 1 / 4| < ε / 8 ∧ |q.2.1 - ε / 2| < ε / 8 ∧
      |q.2.2 - ε / 2| < ε / 8 := by
    simpa [Prod.norm_def] using hqε
  rw [abs_lt] at h1 h2 h3
  have hpiece : 0 ≤ q.1 ∧ q.1 ≤ q.2.2 / ε ∧ 0 ≤ q.2.1 :=
    ⟨by linarith, by rw [le_div_iff₀ hε]; nlinarith, by linarith⟩
  have hpt : q.2.1 + q.2.2 ≤ ε → ∃ p ∈ PrismParam, tubePoint next v o ε a p =
      v a + facetFrame next v o ε a q ∧ p.2 0 + p.2 1 + p.2 2 = (q.2.1 + q.2.2) / ε := fun hle => by
    refine ⟨(q.1, ![q.2.1 / ε, q.2.2 / ε, 0]), ⟨⟨hpiece.1, by linarith⟩, fun i => ?_, ?_, 2, rfl⟩,
      ?_, ?_⟩
    · fin_cases i <;> simp <;> exact div_nonneg (by linarith) hε.le
    · simp only [Matrix.cons_val, add_zero]
      rwa [← add_div, div_le_one hε]
    · rw [tubePoint_facet hpiece.1 hpiece.2.1 (div_nonneg hpiece.2.2 hε.le),
        mul_div_cancel₀ _ hε.ne', mul_div_cancel₀ _ hε.ne']
    · simp [add_div]
  have hset : v a + facetFrame next v o ε a q ∈ tubeSet next v o ε → q.2.1 + q.2.2 ≤ ε := by
    intro hmem
    obtain ⟨b, p, hp, he⟩ := mem_iUnion.1 hmem
    by_cases hb : b = a
    swap
    · exact absurd ((mem_iUnion.2 ⟨b, p, ⟨hp, by rw [if_neg hb]; trivial⟩, he⟩ : _ ∈ K)) hqK
    subst hb
    have hpV : p ∈ V := by
      by_contra hpV
      exact hqK (mem_iUnion.2 ⟨b, p, ⟨hp, by rw [if_pos rfl]; exact hpV⟩, he⟩)
    obtain ⟨g1, g2, g3⟩ := hpV
    rw [abs_lt] at g1 g2 g3
    obtain ⟨⟨hs, -⟩, hw, hsum, i, hi⟩ := hp
    have hw2 : p.2 2 = 0 := by
      fin_cases i
      · exact absurd hi (ne_of_gt (by simp only [Fin.zero_eta]; linarith))
      · exact absurd hi (ne_of_gt (by simp only [Fin.mk_one]; linarith))
      · exact hi
    have hp' : p = (p.1, ![p.2 0, p.2 1, 0]) := Prod.ext rfl (funext fun j => by
      fin_cases j <;> simp [hw2])
    rw [hp', tubePoint_facet hs (by linarith) (hw 0), add_left_cancel_iff] at he
    obtain ⟨-, e2, e3⟩ : p.1 = q.1 ∧ ε * p.2 0 = q.2.1 ∧ ε * p.2 1 = q.2.2 := by
      simpa [Prod.ext_iff] using hinj he
    have : ε * (p.2 0 + p.2 1) ≤ ε * 1 := mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  refine ⟨fun _ => hpiece, ⟨fun h => ?_, fun h => ?_⟩, hset⟩
  · obtain ⟨p, hp, he, hsum⟩ := hpt (hset (openTube_subset_tubeSet h))
    rw [← he, mem_openTube_iff htube hp, hsum, div_lt_one hε] at h
    exact h
  · obtain ⟨p, hp, he, hsum⟩ := hpt h.le
    rw [← he, mem_openTube_iff htube hp, hsum, div_lt_one hε]
    exact h

omit [Finite ι] in
/-- Slot coordinates at the facet of size `η`, of width `κ`, with the height along `c`. -/
theorem exists_slotChart (hinj : Function.Injective (facetFrame next v o ε a)) {c : ℝ × ℝ × ℝ}
    (hc : c.2.1 + c.2.2 ≠ 0) {η κ : ℝ} (hη : η ≠ 0) (hκ : κ ≠ 0) :
    ∃ Z : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] (ℝ × ℝ) × ℝ, ∀ x, Z.symm x =
      facetPoint next v o ε a +
        facetFrame next v o ε a (η • ((x.2 - 1) • c + κ • (x.1.1, x.1.2, -x.1.2))) := by
  let S : (ℝ × ℝ) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := facetFrame next v o ε a ∘ₗ
    (η • ((LinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight c +
      κ • ((LinearMap.fst ℝ ℝ ℝ).prod ((LinearMap.snd ℝ ℝ ℝ).prod (-LinearMap.snd ℝ ℝ ℝ)) ∘ₗ
        LinearMap.fst ℝ (ℝ × ℝ) ℝ)))
  have hS : ∀ x, S x = facetFrame next v o ε a (η • (x.2 • c + κ • (x.1.1, x.1.2, -x.1.2))) :=
    fun x => by simp [S]
  have hSi : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hS, map_eq_zero_iff _ hinj, smul_eq_zero] at hx
    obtain ⟨e1, e2, e3⟩ : x.2 * c.1 + κ * x.1.1 = 0 ∧ x.2 * c.2.1 + κ * x.1.2 = 0 ∧
        x.2 * c.2.2 + -(κ * x.1.2) = 0 := by
      simpa [Prod.ext_iff] using hx.resolve_left hη
    have hz : x.2 = 0 := (mul_eq_zero.1
      (show x.2 * (c.2.1 + c.2.2) = 0 by linarith)).resolve_right hc
    rw [hz] at e1 e2
    simp [hκ] at e1 e2
    exact Prod.ext (Prod.ext e1 e2) hz
  have hrank : Module.finrank ℝ ((ℝ × ℝ) × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  let T := LinearEquiv.ofBijective S ⟨hSi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hSi⟩
  let W : (ℝ × ℝ) × ℝ ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (AffineEquiv.constVAdd ℝ ((ℝ × ℝ) × ℝ) (-((0, 0), 1))).trans
      (T.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ _ (facetPoint next v o ε a)))
  have hW : ∀ x, W x = facetPoint next v o ε a + S (-((0, 0), 1) + x) := fun x => by
    simp only [W, T, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, vadd_eq_add,
      LinearEquiv.coe_toAffineEquiv]
    rfl
  refine ⟨W.symm, fun x => ?_⟩
  have hs : W.symm.symm = W := AffineEquiv.ext fun _ => rfl
  rw [hs]
  simp [hW, hS, ← sub_eq_neg_add]

/-- **A small slot at the middle of the facet.** -/
theorem eventually_isSlotted (hnext : Function.Injective next) (hfix : ∀ a, next a ≠ a)
    (htube : IsEmbeddedTube next v o ε) (hε : 0 < ε)
    (hinj : Function.Injective (facetFrame next v o ε a)) {c : ℝ × ℝ × ℝ}
    (hc : 0 < c.2.1 + c.2.2) {κ : ℝ} (hκ : 0 < κ)
    (hray : ∀ c', ‖c' - c‖ ≤ 3 * κ → ∀ t : ℝ, 0 < t →
      facetPoint next v o ε a + t • facetFrame next v o ε a c' ∉ tubeSet next v o ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ Z : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] (ℝ × ℝ) × ℝ,
      (∀ x, Z.symm x = facetPoint next v o ε a +
        facetFrame next v o ε a (η • ((x.2 - 1) • c + κ • (x.1.1, x.1.2, -x.1.2)))) →
      (∀ x, ‖Z x‖ ≤ 2 → (Z x).2 ≤ 1 → ∃ q : ℝ × ℝ × ℝ, 0 ≤ q.1 ∧ q.1 ≤ q.2.2 / ε ∧
        0 ≤ q.2.1 ∧ q.2.1 + q.2.2 ≤ ε ∧ x = v a + facetFrame next v o ε a q) ∧
      ∀ᶠ R in atTop, IsSlotted R (Z '' openTube next v o ε) := by
  obtain ⟨δ, hδ, hloc⟩ := exists_facet_nhds htube hε hinj
  filter_upwards [eventually_mul_lt (K := 7 * ‖c‖ + 6 * κ) hδ, self_mem_nhdsWithin]
    with η hηδ hη0 Z hZ
  have hη : 0 < η := hη0
  rw [abs_of_pos hη] at hηδ
  have hnorm : ∀ x : (ℝ × ℝ) × ℝ, ‖(x.1.1, x.1.2, -x.1.2)‖ = ‖x.1‖ := fun x => by
    simp [Prod.norm_def]
  -- the slot seen in the first piece
  have hchart : ∀ x : (ℝ × ℝ) × ℝ, ‖x‖ ≤ 6 → ∃ q : ℝ × ℝ × ℝ,
      ‖q - (1 / 4, ε / 2, ε / 2)‖ < δ ∧ Z.symm x = v a + facetFrame next v o ε a q ∧
      q.2.1 + q.2.2 - ε = (x.2 - 1) * (η * (c.2.1 + c.2.2)) := by
    intro x hx
    refine ⟨(1 / 4, ε / 2, ε / 2) + η • ((x.2 - 1) • c + κ • (x.1.1, x.1.2, -x.1.2)), ?_, ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη.le]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        hη.le) hηδ
      · rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg c)
        have := abs_le.1 ((norm_snd_le x).trans hx)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [norm_smul, Real.norm_of_nonneg hκ.le, hnorm, mul_comm (6 : ℝ)]
        exact mul_le_mul_of_nonneg_left ((norm_fst_le x).trans hx) hκ.le
    · rw [hZ, facetPoint, map_add, add_assoc]
    · simp
      ring
  have hclosed : IsClosed (tubeSet next v o ε) := isCompact_tubeSet.isClosed
  have hclos : ∀ x ∈ closure (Z '' openTube next v o ε), Z.symm x ∈ tubeSet next v o ε :=
    fun x hx => by
    have h := image_closure_subset_closure_image Z.symm.continuous_of_finiteDimensional
      (mem_image_of_mem Z.symm hx)
    rw [image_image] at h
    simp only [Z.symm_apply_apply, image_id'] at h
    exact closure_minimal openTube_subset_tubeSet hclosed h
  have hmem : ∀ x, x ∈ Z '' openTube next v o ε ↔ Z.symm x ∈ openTube next v o ε := fun x =>
    ⟨fun ⟨y, hy, e⟩ => by rwa [← e, Z.symm_apply_apply],
      fun h => ⟨_, h, Z.apply_symm_apply x⟩⟩
  have hpos : 0 < η * (c.2.1 + c.2.2) := mul_pos hη hc
  refine ⟨fun x hx hx1 => ?_, ?_⟩
  · obtain ⟨q, hq, he, hsum⟩ := hchart (Z x) (by linarith)
    have hle : q.2.1 + q.2.2 ≤ ε := by nlinarith
    obtain ⟨g1, g2, g3⟩ := (hloc q hq).1 hle
    exact ⟨q, g1, g2, g3, hle, by rwa [Z.symm_apply_apply] at he⟩
  obtain ⟨C, hC⟩ := ((isCompact_tubeSet (next := next) (v := v) (o := o) (ε := ε)).image
    Z.continuous_of_finiteDimensional).isBounded.exists_norm_le
  filter_upwards [eventually_ge_atTop 12, eventually_gt_atTop (8 * C)] with R hR hRC
  refine ⟨hR, Z.toContinuousAffineEquiv.toHomeomorph.isOpenMap _
    (isOpen_openTube hnext hfix htube), fun x hx => ?_, fun x hx hs hxc => ?_, fun x hx => ?_⟩
  · obtain ⟨q, hq, he, hsum⟩ := hchart x (by linarith)
    rw [hmem, he, (hloc q hq).2.1]
    constructor <;> intro h <;> nlinarith
  · have hz : 1 < x.2 := by
      by_contra! hz
      have h2 : ‖x.1‖ < 2 := by linarith
      have h3 : |x.2| < 2 := abs_lt.2 ⟨by linarith [norm_nonneg x.1], by linarith⟩
      exact hx.not_gt (by rw [Prod.norm_def, Real.norm_eq_abs]; exact max_lt h2 h3)
    have hmemT := hclos x hxc
    rcases le_or_gt ‖x‖ 6 with h6 | h6
    · obtain ⟨q, hq, he, hsum⟩ := hchart x h6
      rw [he] at hmemT
      have := (hloc q hq).2.2 hmemT
      nlinarith
    · have hz3 : 3 < x.2 := by
        rw [Prod.norm_def, Real.norm_eq_abs, lt_max_iff, lt_abs] at h6
        rcases h6 with h | h | h <;> linarith [norm_nonneg x.1]
      refine hray (c + (κ / (x.2 - 1)) • (x.1.1, x.1.2, -x.1.2)) ?_ (η * (x.2 - 1))
        (mul_pos hη (by linarith)) ?_
      · rw [add_sub_cancel_left, norm_smul, hnorm, Real.norm_of_nonneg (div_nonneg hκ.le
          (by linarith)), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      · convert hmemT using 1
        rw [hZ, ← map_smul, mul_smul, smul_add, smul_smul (x.2 - 1),
          mul_div_cancel₀ _ (by linarith : x.2 - 1 ≠ 0)]
  · obtain ⟨y, hy, rfl⟩ := hx
    have := hC _ (mem_image_of_mem Z (openTube_subset_tubeSet hy))
    linarith

end LowDimensionalTopology.Tower.Tube
