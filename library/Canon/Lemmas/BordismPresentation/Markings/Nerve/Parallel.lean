/-
Curves which cobound an annulus in an open set of a surface.
-/
import Canon.Lemmas.Jordan.NestedIsotopy
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Topology.CylinderPlane
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Parallel curves

Two curves are parallel in an open set `U` when a cylinder in `U` has them as two of its levels.
A homeomorphism supported near the band between them carries one onto the other, or pushes off
the band any compact set which misses one of them.  A simple closed curve inside the band bounds a
disc there or is parallel to either of them.

## Main definitions and results

* `BordismPresentation.Markings.IsParallelIn`: the relation.
* `BordismPresentation.Markings.exists_push`, `exists_carry`: the homeomorphisms.
* `BordismPresentation.Markings.boundsDisk_or_isParallelIn`: the curves inside the band.
* `BordismPresentation.Markings.isOfType_band`: the open band is an annulus.
-/

open Set Topology Metric Surface

noncomputable section

namespace BordismPresentation.Markings

variable {S : Type*} [TopologicalSpace S] {U c d : Set S} {φ : Circle × ℝ → S}

/-- The cylinder `φ` of `U` has `c` and `d` as its levels `0` and `1`. -/
structure IsParallelChart (U c d : Set S) (φ : Circle × ℝ → S) : Prop where
  /-- The cylinder is embedded as an open set. -/
  isOpenEmbedding : IsOpenEmbedding φ
  /-- The cylinder lies in `U`. -/
  range_subset : range φ ⊆ U
  /-- The level zero is the first curve. -/
  image_zero : φ '' (univ ×ˢ {0}) = c
  /-- The level one is the second curve. -/
  image_one : φ '' (univ ×ˢ {1}) = d

/-- The curves `c` and `d` cobound an annulus in `U`, both of them with a collar. -/
def IsParallelIn (U c d : Set S) : Prop :=
  ∃ φ, IsParallelChart U c d φ

/-- The closed band between the levels `0` and `1`. -/
def closedStrip (φ : Circle × ℝ → S) : Set S :=
  φ '' (univ ×ˢ Icc 0 1)

/-- The open band between the levels `0` and `1`. -/
def openStrip (φ : Circle × ℝ → S) : Set S :=
  φ '' (univ ×ˢ Ioo 0 1)

/-- The map of the cylinder on the levels. -/
def levelMap (τ : ℝ ≃ₜ ℝ) : Circle × ℝ ≃ₜ Circle × ℝ :=
  (Homeomorph.refl Circle).prodCongr τ

/-- An increasing change of the levels which moves one level to another and is the identity
outside an interval. -/
theorem exists_levelChange {a b p q : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) :
    ∃ τ : ℝ ≃ₜ ℝ, StrictMono τ ∧ τ p = q ∧ ∀ t, t ∉ Ioo a b → τ t = t := by
  obtain ⟨hap, hpb⟩ := hp
  obtain ⟨haq, hqb⟩ := hq
  set m := fun t => max 0 (min ((t - a) / (p - a)) ((b - t) / (b - p))) with hm
  set f := fun t => t + (q - p) * m t with hf
  have h1 : (0 : ℝ) < p - a := sub_pos.2 hap
  have h2 : (0 : ℝ) < b - p := sub_pos.2 hpb
  have hout : ∀ t, t ∉ Ioo a b → f t = t := fun t ht => by
    have : m t = 0 := max_eq_left <| by
      rcases le_or_gt t a with k | k
      · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le)
      · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
          (by linarith [not_lt.1 fun k' => ht ⟨k, k'⟩]) h2.le)
    simp [hf, this]
  have hL : ∀ t ∈ Icc a p, f t = a + (t - a) * ((q - a) / (p - a)) := fun t ht => by
    have e : m t = (t - a) / (p - a) := by
      rw [hm]
      simp only
      rw [min_eq_left, max_eq_right (div_nonneg (by linarith [ht.1]) h1.le)]
      exact ((div_le_one h1).2 (by linarith [ht.2])).trans ((one_le_div h2).2 (by linarith [ht.2]))
    simp only [hf, e]
    field_simp
    ring
  have hR : ∀ t ∈ Icc p b, f t = q + (t - p) * ((b - q) / (b - p)) := fun t ht => by
    have e : m t = (b - t) / (b - p) := by
      rw [hm]
      simp only
      rw [min_eq_right, max_eq_right (div_nonneg (by linarith [ht.2]) h2.le)]
      exact ((div_le_one h2).2 (by linarith [ht.1])).trans ((one_le_div h1).2 (by linarith [ht.1]))
    simp only [hf, e]
    field_simp
    ring
  have mA : StrictMonoOn f (Iic a) := fun x hx y hy hxy => by
    rw [hout x fun k => k.1.not_ge hx, hout y fun k => k.1.not_ge hy]; exact hxy
  have mB : StrictMonoOn f (Ici b) := fun x hx y hy hxy => by
    rw [hout x fun k => k.2.not_ge hx, hout y fun k => k.2.not_ge hy]; exact hxy
  have mL : StrictMonoOn f (Icc a p) := fun x hx y hy hxy => by
    rw [hL x hx, hL y hy, add_lt_add_iff_left]
    exact mul_lt_mul_of_pos_right (by linarith) (div_pos (sub_pos.2 haq) h1)
  have mR : StrictMonoOn f (Icc p b) := fun x hx y hy hxy => by
    rw [hR x hx, hR y hy, add_lt_add_iff_left]
    exact mul_lt_mul_of_pos_right (by linarith) (div_pos (sub_pos.2 hqb) h2)
  have m1 : StrictMonoOn f (Iic p) := by
    rw [← Iic_union_Icc_eq_Iic hap.le]
    exact mA.union mL isGreatest_Iic (isLeast_Icc hap.le)
  have m2 : StrictMonoOn f (Ici p) := by
    rw [← Icc_union_Ici_eq_Ici hpb.le]
    exact mR.union mB (isGreatest_Icc hpb.le) isLeast_Ici
  have hmono : StrictMono f := m1.Iic_union_Ici m2
  have hcont : Continuous f := by fun_prop
  have hsurj : Function.Surjective f := hcont.surjective
    (Filter.tendsto_id.congr' <| (Filter.eventually_ge_atTop b).mono fun t ht =>
      (hout t fun k => k.2.not_ge ht).symm)
    (Filter.tendsto_id.congr' <| (Filter.eventually_le_atBot a).mono fun t ht =>
      (hout t fun k => k.1.not_ge ht).symm)
  exact ⟨(hmono.orderIsoOfSurjective f hsurj).toHomeomorph, hmono,
    (hL p ⟨hap.le, le_rfl⟩).trans (by field_simp; ring), hout⟩

/-- A change of levels of the chart. -/
theorem IsParallelChart.symm (h : IsParallelChart U c d φ) :
    IsParallelChart U d c (φ ∘ levelMap ((Homeomorph.neg ℝ).trans (Homeomorph.addRight 1))) := by
  set τ := (Homeomorph.neg ℝ).trans (Homeomorph.addRight (1 : ℝ))
  have hτ : ∀ t, τ t = -t + 1 := fun _ => rfl
  refine ⟨h.isOpenEmbedding.comp (levelMap τ).isOpenEmbedding, ?_, ?_, ?_⟩
  · rw [range_comp, (levelMap τ).range_coe, image_univ]
    exact h.range_subset
  all_goals
    rw [image_comp, show (levelMap τ : Circle × ℝ → _) = Prod.map id τ from rfl, prodMap_image_prod]
  · simpa [hτ] using h.image_one
  · simpa [hτ] using h.image_zero

/-- Parallelism is symmetric. -/
theorem IsParallelIn.symm (h : IsParallelIn U c d) : IsParallelIn U d c :=
  h.elim fun _ hφ => ⟨_, hφ.symm⟩

/-- A homeomorphism keeping `U` carries parallel curves to parallel curves. -/
theorem IsParallelIn.image (h : IsParallelIn U c d) (e : S ≃ₜ S) (he : e '' U = U) :
    IsParallelIn U (e '' c) (e '' d) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨e ∘ φ, e.isOpenEmbedding.comp hφ.isOpenEmbedding,
    by rw [range_comp]; exact (image_mono hφ.range_subset).trans he.subset,
    by rw [image_comp, hφ.image_zero], by rw [image_comp, hφ.image_one]⟩

/-- A homeomorphism keeping `U` reflects parallelism. -/
theorem isParallelIn_image_iff (e : S ≃ₜ S) (he : e '' U = U) :
    IsParallelIn U (e '' c) (e '' d) ↔ IsParallelIn U c d := by
  refine ⟨fun h => ?_, fun h => h.image e he⟩
  have he' : e.symm '' U = U := by
    conv_lhs => rw [← he]
    rw [← image_comp, e.symm_comp_self, image_id]
  simpa [← image_comp] using h.image e.symm he'

namespace IsParallelChart

variable (h : IsParallelChart U c d φ)
include h

/-- The levels zero and one are in the closed band. -/
theorem subset_closedStrip : c ⊆ closedStrip φ ∧ d ⊆ closedStrip φ := by
  rw [← h.image_zero, ← h.image_one]
  exact ⟨image_mono (prod_mono Subset.rfl (by simp)), image_mono (prod_mono Subset.rfl (by simp))⟩

/-- The closed band consists of the open band and the two curves. -/
theorem closedStrip_eq : closedStrip φ = openStrip φ ∪ (c ∪ d) := by
  rw [← h.image_zero, ← h.image_one, openStrip, closedStrip, ← image_union, ← image_union,
    ← prod_union, ← prod_union]
  congr 2
  ext t
  simp only [mem_union, mem_Icc, mem_Ioo, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1.eq_or_lt with rfl | h1
    · simp
    rcases h2.eq_or_lt with rfl | h2 <;> simp [*]
  · rintro (⟨h1, h2⟩ | rfl | rfl)
    exacts [⟨h1.le, h2.le⟩, by simp, by simp]

/-- The open band is open. -/
theorem isOpen_openStrip : IsOpen (openStrip φ) :=
  h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)

/-- The open band misses both curves. -/
theorem disjoint_openStrip : Disjoint (openStrip φ) (c ∪ d) := by
  rw [← h.image_zero, ← h.image_one, ← image_union, openStrip,
    disjoint_image_iff h.isOpenEmbedding.injective]
  refine disjoint_left.2 fun p hp hp' => ?_
  simp only [mem_prod, mem_univ, true_and, mem_Ioo, mem_union, mem_singleton_iff] at hp hp'
  rcases hp' with e | e <;> rw [e] at hp
  exacts [lt_irrefl _ hp.1, lt_irrefl _ hp.2]

/-- The open band is of type `(0, 0, 2)`. -/
theorem isOfType_band : IsOfType (openStrip φ) 0 0 2 := by
  let f : Circle × ℝ → S := φ ∘ Prod.map id Real.sigmoid
  have hs : IsEmbedding Real.sigmoid :=
    Real.sigmoid_strictMono.isEmbedding_of_ordConnected
      (by rw [Real.range_sigmoid]; exact ordConnected_Ioo)
  have hf : IsEmbedding f := h.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap hs)
  have hr : range f = openStrip φ := by
    rw [range_comp, range_prodMap, range_id, Real.range_sigmoid]
    rfl
  exact isOfType_circle_prod_real.of_homeomorph
    ((hf.toHomeomorph.trans (Homeomorph.setCongr hr)))

variable [T2Space S]

omit [T2Space S] in
/-- The closed band is compact. -/
theorem isCompact_closedStrip : IsCompact (closedStrip φ) :=
  (isCompact_univ.prod isCompact_Icc).image h.isOpenEmbedding.continuous

/-- A connected set missing both curves is in the open band or misses the closed one. -/
theorem subset_or_disjoint {z : Set S} (hz : IsPreconnected z) (hc : Disjoint z c)
    (hd : Disjoint z d) : z ⊆ openStrip φ ∨ Disjoint z (closedStrip φ) := by
  have hne : ∀ x ∈ z, x ∉ closedStrip φ ∨ x ∈ openStrip φ := fun x hx => by
    by_cases hb : x ∈ closedStrip φ
    · rw [h.closedStrip_eq] at hb
      exact .inr (hb.resolve_right (by
        rintro (k | k)
        exacts [disjoint_left.1 hc hx k, disjoint_left.1 hd hx k]))
    · exact .inl hb
  rcases hz.subset_or_subset h.isCompact_closedStrip.isClosed.isOpen_compl h.isOpen_openStrip
      (disjoint_left.2 fun x hx hx' =>
        hx (h.closedStrip_eq.symm.subset (.inl hx'))) hne with k | k
  · exact .inr (disjoint_left.2 fun x hx hb => k hx hb)
  · exact .inl k

/-- A homeomorphism of the levels which is the identity outside a bounded interval extends to the
surface by the identity off the chart. -/
theorem exists_extend (τ : ℝ ≃ₜ ℝ) {a b : ℝ} (hτ : ∀ t, t ∉ Ioo a b → τ t = t) :
    ∃ e : S ≃ₜ S, (∀ p, e (φ p) = φ (levelMap τ p)) ∧
      (∀ x, x ∉ φ '' (univ ×ˢ Icc a b) → e x = x) ∧ e '' U = U := by
  classical
  set K := φ '' (univ ×ˢ Icc a b)
  have hK : IsClosed K :=
    ((isCompact_univ.prod isCompact_Icc).image h.isOpenEmbedding.continuous).isClosed
  have mk : ∀ σ : ℝ ≃ₜ ℝ, (∀ t, t ∉ Ioo a b → σ t = t) → ∃ f : S → S, Continuous f ∧
      (∀ p, f (φ p) = φ (levelMap σ p)) ∧ ∀ x, x ∉ K → f x = x := by
    intro σ hσ
    refine ⟨Function.extend φ (φ ∘ levelMap σ) id, ?_,
      fun p => h.isOpenEmbedding.injective.extend_apply _ _ _, fun x hx => ?_⟩
    swap
    · by_cases hr : x ∈ range φ
      · obtain ⟨p, rfl⟩ := hr
        rw [h.isOpenEmbedding.injective.extend_apply]
        exact congrArg φ (Prod.ext rfl (hσ _ fun k =>
          hx ⟨p, ⟨mem_univ _, Ioo_subset_Icc_self k⟩, rfl⟩))
      · exact Function.extend_apply' _ _ _ hr
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hr : x ∈ range φ
    · obtain ⟨p, rfl⟩ := hr
      rw [← h.isOpenEmbedding.continuousAt_iff,
        Function.extend_comp h.isOpenEmbedding.injective]
      exact (h.isOpenEmbedding.continuous.comp (levelMap σ).continuous).continuousAt
    · have hx : x ∉ K := fun k => hr (image_subset_range _ _ k)
      refine continuousAt_id.congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      symm
      by_cases hy' : y ∈ range φ
      · obtain ⟨p, rfl⟩ := hy'
        rw [h.isOpenEmbedding.injective.extend_apply]
        exact congrArg φ (Prod.ext rfl (hσ _ fun k =>
          hy ⟨p, ⟨mem_univ _, Ioo_subset_Icc_self k⟩, rfl⟩))
      · exact Function.extend_apply' _ _ _ hy'
  have hτ' : ∀ t, t ∉ Ioo a b → τ.symm t = t := fun t ht =>
    τ.injective (by rw [τ.apply_symm_apply, hτ t ht])
  obtain ⟨f, hf, hfφ, hfK⟩ := mk τ hτ
  obtain ⟨f', hf', hfφ', hfK'⟩ := mk τ.symm hτ'
  have inv : ∀ (σ : ℝ ≃ₜ ℝ) {f f' : S → S}, (∀ p, f (φ p) = φ (levelMap σ p)) →
      (∀ p, f' (φ p) = φ (levelMap σ.symm p)) → (∀ x, x ∉ K → f x = x) →
      (∀ x, x ∉ K → f' x = x) → ∀ x, f' (f x) = x := by
    intro σ f f' hfφ hfφ' hfK hfK' x
    by_cases hx : x ∈ K
    · obtain ⟨p, -, rfl⟩ := hx
      rw [hfφ, hfφ']
      exact congrArg φ (Prod.ext rfl (σ.symm_apply_apply _))
    · rw [hfK x hx, hfK' x hx]
  let e : S ≃ₜ S :=
    { toFun := f
      invFun := f'
      left_inv := inv τ hfφ hfφ' hfK hfK'
      right_inv := inv τ.symm hfφ' (by simpa using hfφ) hfK' hfK
      continuous_toFun := hf
      continuous_invFun := hf' }
  refine ⟨e, hfφ, hfK, ?_⟩
  have hU : ∀ x, x ∈ U ↔ f x ∈ U := fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨p, -, rfl⟩ := hx
      rw [hfφ]
      exact iff_of_true (h.range_subset ⟨p, rfl⟩) (h.range_subset ⟨_, rfl⟩)
    · rw [hfK x hx]
  refine Subset.antisymm (image_subset_iff.2 fun x hx => (hU x).1 hx) fun x hx => ⟨f' x, ?_, ?_⟩
  · rw [hU, show f (f' x) = x from e.right_inv x]
    exact hx
  · exact e.right_inv x

omit [T2Space S] in
/-- A closed set off the closed band misses a thicker band. -/
theorem exists_thickening {Z : Set S} (hZ : IsClosed Z) (hd : Disjoint Z (closedStrip φ)) :
    ∃ ε > 0, Disjoint Z (φ '' (univ ×ˢ Icc (-ε) (1 + ε))) := by
  obtain ⟨u, v, -, hv, hu, hIv, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (hZ.isOpen_compl.preimage h.isOpenEmbedding.continuous)
    fun p hp => disjoint_right.1 hd ⟨p, hp, rfl⟩
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_cthickening_subset_open
    hv hIv
  refine ⟨δ, hδ, disjoint_right.2 ?_⟩
  rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
  refine huv ⟨hu (mem_univ x), hsub ?_⟩
  rcases le_or_gt t 0 with h0 | h0
  · exact mem_cthickening_of_dist_le t 0 δ _ (by simp) (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [ht.1], by linarith⟩)
  rcases le_or_gt t 1 with h1 | h1
  · exact self_subset_cthickening _ ⟨h0.le, h1⟩
  · exact mem_cthickening_of_dist_le t 1 δ _ (by simp) (by
      rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith [ht.2]⟩)

/-- **Carrying one curve onto the other.** -/
theorem exists_carry {Z : Set S} (hZ : IsClosed Z) (hd : Disjoint Z (closedStrip φ)) :
    ∃ e : S ≃ₜ S, e '' U = U ∧ e '' c = d ∧ ∀ x ∈ Z, e x = x := by
  obtain ⟨ε, hε, hdis⟩ := h.exists_thickening hZ hd
  obtain ⟨τ, -, hτ0, hτ⟩ := exists_levelChange (a := -ε) (b := 1 + ε) (p := 0) (q := 1)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  obtain ⟨e, heφ, heK, heU⟩ := h.exists_extend τ hτ
  refine ⟨e, heU, ?_, fun x hx => heK x (disjoint_left.1 hdis hx)⟩
  rw [← h.image_zero, ← h.image_one, ← image_comp,
    show (e : S → S) ∘ φ = φ ∘ levelMap τ from funext heφ, image_comp]
  rw [show (levelMap τ : Circle × ℝ → _) = Prod.map id τ from rfl, prodMap_image_prod]
  simp [hτ0]

/-- **Pushing off the band.**  A homeomorphism which fixes the first curve carries a compact set
missing it off the closed band. -/
theorem exists_push {Z z : Set S} (hZ : IsClosed Z) (hd : Disjoint Z (closedStrip φ))
    (hz : IsCompact z) (hzc : Disjoint z c) :
    ∃ e : S ≃ₜ S, e '' U = U ∧ (∀ x ∈ c, e x = x) ∧ (∀ x ∈ Z, e x = x) ∧
      Disjoint (e '' z) (closedStrip φ) := by
  obtain ⟨ε, hε, hdis⟩ := h.exists_thickening hZ hd
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ))) (hz.isClosed.isOpen_compl.preimage
      h.isOpenEmbedding.continuous)
    fun p hp => disjoint_right.1 hzc (h.image_zero ▸ ⟨p, hp, rfl⟩)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  obtain ⟨τ, hτmono, hτδ, hτ⟩ := exists_levelChange (a := (0 : ℝ)) (b := 1 + ε)
    (p := min (δ / 2) 1) (q := 1 + ε / 2) ⟨by positivity, by linarith [min_le_right (δ / 2) 1]⟩
    ⟨by linarith, by linarith⟩
  obtain ⟨e, heφ, heK, heU⟩ := h.exists_extend τ hτ
  refine ⟨e, heU, ?_, fun x hx => heK x fun k => disjoint_left.1 hdis hx
    (image_mono (prod_mono Subset.rfl (Icc_subset_Icc (by linarith) le_rfl)) k), ?_⟩
  · intro x hx
    rw [← h.image_zero] at hx
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
    rw [heφ]
    exact congrArg φ (Prod.ext rfl (hτ _ fun k => (show (0 : ℝ) < p.2 from k.1).ne' hp))
  rw [disjoint_right]
  rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ ⟨x, hx, hex⟩
  obtain ⟨q, rfl⟩ : ∃ q, levelMap τ q = p := (levelMap τ).surjective p
  rw [← heφ] at hex
  obtain rfl := e.injective hex
  refine huv ⟨hu (mem_univ q.1), hsub ?_⟩ hx
  change τ q.2 ∈ Icc 0 1 at hp
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
  constructor
  · by_contra hlt
    have : τ q.2 < τ 0 := hτmono (by linarith)
    rw [hτ 0 (by simp)] at this
    linarith [hp.1]
  · by_contra hge
    have : τ (min (δ / 2) 1) < τ q.2 := hτmono (by linarith [min_le_left (δ / 2) 1])
    rw [hτδ] at this
    linarith [hp.2]

/-- **Curves inside the band.**  They bound a disc in `U` or are parallel to the first curve. -/
theorem boundsDisk_or_isParallelIn {z : Set S} (hz : IsSimpleClosedCurve z)
    (hzb : z ⊆ openStrip φ) :
    BoundsDisk (Subtype.val ⁻¹' z : Set U) ∨ IsParallelIn U c z := by
  obtain ⟨γ, hγ, rfl⟩ := hz
  choose p hp hpγ using fun θ => hzb (mem_range_self θ)
  have hpc : Continuous p := h.isOpenEmbedding.isEmbedding.continuous_iff.2 (by
    rw [show φ ∘ p = γ from funext hpγ]; exact hγ.continuous)
  set g : Circle → ℂ := Homeomorph.toPlane ∘ p with hg
  have hgc : Continuous g := Homeomorph.continuous_toPlane.comp hpc
  have hgi : Function.Injective g := fun a b e => hγ.injective (by
    rw [← hpγ a, ← hpγ b,
      (Function.LeftInverse.injective Homeomorph.toCylinder_toPlane) e])
  set J := range g with hJdef
  have hJ : Jordan.IsJordanCurve J := ⟨g, hgc, hgi, rfl⟩
  have h1 : ∀ w ∈ J, 1 < ‖w‖ := by
    rintro _ ⟨θ, rfl⟩
    rw [hg, Function.comp_apply, Homeomorph.norm_toPlane]
    exact Real.one_lt_exp_iff.2 (hp θ).2.1
  have hballJ : Disjoint (closedBall (0 : ℂ) 1) J := disjoint_left.2 fun w hw hwJ =>
    (mem_closedBall_zero_iff.1 hw).not_gt (h1 w hwJ)
  have himg : (φ ∘ Homeomorph.toCylinder) '' J = range γ := by
    rw [hJdef, ← range_comp]
    exact congrArg range (funext fun θ => by
      simp [hg, Homeomorph.toCylinder_toPlane, hpγ θ])
  rcases Jordan.subset_inside_or_subset_outside
      (convex_closedBall (0 : ℂ) 1).isPreconnected hballJ with hin | hout
  · refine .inr ?_
    obtain ⟨r, hr1, hrJ⟩ : ∃ r, 1 < r ∧ ∀ w ∈ J, r < ‖w‖ := by
      obtain ⟨w, hw, hmin⟩ := (isCompact_range hgc).exists_isMinOn (range_nonempty g)
        continuous_norm.continuousOn
      exact ⟨(1 + ‖w‖) / 2, by linarith [h1 w hw], fun v hv => by
        linarith [h1 w hw, show ‖w‖ ≤ ‖v‖ from hmin hv]⟩
    have hr : 0 < r := one_pos.trans hr1
    have hsub : closedBall (0 : ℂ) r ⊆ Jordan.inside J := by
      rcases Jordan.subset_inside_or_subset_outside (convex_closedBall (0 : ℂ) r).isPreconnected
        (disjoint_left.2 fun w hw hwJ => (mem_closedBall_zero_iff.1 hw).not_gt (hrJ w hwJ))
        with k | k
      · exact k
      · exact absurd (hin (mem_closedBall_self zero_le_one)) (disjoint_right.1
          (Jordan.disjoint_inside_outside J) (k (mem_closedBall_self hr.le)))
    obtain ⟨K, -, -, hK1, A, -, hAE, hfix⟩ := Jordan.isotopicIn_of_subset_inside
      (Jordan.isJordanCurve_sphere hr) hJ (sphere_subset_closedBall.trans hsub)
      (E := (closedBall (0 : ℂ) 1)ᶜ) isClosed_closedBall.isOpen_compl fun w hw hw1 => hw.2 (by
        rw [Jordan.inside_sphere hr, mem_ball_zero_iff]
        exact (mem_closedBall_zero_iff.1 hw1).trans_lt hr1)
    have hfix1 : ∀ w, ‖w‖ ≤ 1 → (K 1).symm w = w := fun w hw =>
      (K 1).injective (by
        rw [Homeomorph.apply_symm_apply,
          hfix 1 w fun k => hAE k (mem_closedBall_zero_iff.2 hw)])
    have hne : ∀ {w : ℂ}, w ≠ 0 → (K 1).symm w ≠ 0 := fun {w} hw e =>
      hw ((K 1).symm.injective (e.trans (hfix1 0 (by simp)).symm))
    have hne' : ∀ {w : ℂ}, w ≠ 0 → K 1 w ≠ 0 := fun {w} hw e => hw (by
      rw [← (K 1).symm_apply_apply w, e, hfix1 0 (by simp)])
    let Ψ : Circle × ℝ ≃ₜ Circle × ℝ :=
      { toFun := fun q => Homeomorph.toCylinder ((K 1).symm (Homeomorph.toPlane q))
        invFun := fun q => Homeomorph.toCylinder (K 1 (Homeomorph.toPlane q))
        left_inv := fun q => by
          simp only
          rw [Homeomorph.toPlane_toCylinder (hne (Homeomorph.toPlane_ne_zero q)),
            Homeomorph.apply_symm_apply, Homeomorph.toCylinder_toPlane]
        right_inv := fun q => by
          simp only
          rw [Homeomorph.toPlane_toCylinder (hne' (Homeomorph.toPlane_ne_zero q)),
            Homeomorph.symm_apply_apply, Homeomorph.toCylinder_toPlane]
        continuous_toFun := continuous_iff_continuousAt.2 fun q =>
          ContinuousAt.comp (f := fun q => (K 1).symm (Homeomorph.toPlane q))
            (Homeomorph.continuousAt_toCylinder (hne (Homeomorph.toPlane_ne_zero q)))
            ((K 1).symm.continuous.comp Homeomorph.continuous_toPlane).continuousAt
        continuous_invFun := continuous_iff_continuousAt.2 fun q =>
          ContinuousAt.comp (f := fun q => K 1 (Homeomorph.toPlane q))
            (Homeomorph.continuousAt_toCylinder (hne' (Homeomorph.toPlane_ne_zero q)))
            ((K 1).continuous.comp Homeomorph.continuous_toPlane).continuousAt }
    let L : Circle × ℝ ≃ₜ Circle × ℝ :=
      levelMap (Homeomorph.mulRight₀ (Real.log r) (Real.log_pos hr1).ne')
    refine ⟨φ ∘ Ψ ∘ L, h.isOpenEmbedding.comp (Ψ.isOpenEmbedding.comp L.isOpenEmbedding),
      (range_comp_subset_range _ _).trans h.range_subset, ?_, ?_⟩
    · refine Eq.trans ?_ h.image_zero
      rw [image_comp, image_comp]
      refine congrArg (φ '' ·) ?_
      have hL : L '' (univ ×ˢ {0}) = univ ×ˢ {0} := by
        rw [show (L : Circle × ℝ → _) = Prod.map id (· * Real.log r) from rfl, prodMap_image_prod]
        simp
      rw [hL]
      refine (image_congr fun q hq => ?_).trans (image_id _)
      show Homeomorph.toCylinder ((K 1).symm (Homeomorph.toPlane q)) = q
      rw [hfix1 _ (by rw [Homeomorph.norm_toPlane, (show q.2 = 0 from hq.2)]; simp),
        Homeomorph.toCylinder_toPlane]
    · rw [← himg, image_comp, image_comp, image_comp φ]
      refine congrArg (φ '' ·) ?_
      have hL : L '' (univ ×ˢ {1}) = univ ×ˢ {Real.log r} := by
        rw [show (L : Circle × ℝ → _) = Prod.map id (· * Real.log r) from rfl, prodMap_image_prod]
        simp
      have hs : Homeomorph.toPlane '' (univ ×ˢ {Real.log r}) = sphere 0 r := by
        ext w
        refine ⟨?_, fun hw => ⟨Homeomorph.toCylinder w, ⟨mem_univ _, ?_⟩, ?_⟩⟩
        · rintro ⟨q, ⟨-, hq⟩, rfl⟩
          rw [mem_sphere_zero_iff_norm, Homeomorph.norm_toPlane, show q.2 = Real.log r from hq,
            Real.exp_log hr]
        · rw [mem_singleton_iff, Homeomorph.toCylinder, mem_sphere_zero_iff_norm.1 hw]
        · exact Homeomorph.toPlane_toCylinder (ne_of_mem_sphere hw hr.ne')
      rw [hL, show (Ψ : Circle × ℝ → _) =
        Homeomorph.toCylinder ∘ (K 1).symm ∘ Homeomorph.toPlane from rfl, image_comp, image_comp,
        hs, ← hK1, ← image_comp (K 1).symm, (K 1).symm_comp_self, image_id]
  · refine .inl ?_
    obtain ⟨f, hf, hfS, hfr⟩ := Jordan.exists_isEmbedding_closedBall hgc hgi
    have hne : ∀ x, f x ≠ 0 := fun x e => by
      have hx : f x ∈ Jordan.cell J := hfr.subset (mem_range_self x)
      rw [e] at hx
      have h0 := hout (mem_closedBall_self (zero_le_one (α := ℝ)))
      rcases hx with k | k
      · exact disjoint_left.1 (Jordan.disjoint_inside_outside J) k h0
      · exact Jordan.outside_subset_compl h0 k
    let F : closedBall (0 : ℂ) 1 → U := fun x =>
      ⟨φ (Homeomorph.toCylinder (f x)), h.range_subset ⟨_, rfl⟩⟩
    have hFc : Continuous F := (h.isOpenEmbedding.continuous.comp (continuous_iff_continuousAt.2
      fun x => (Homeomorph.continuousAt_toCylinder (hne x)).comp hf.continuous.continuousAt)
      ).subtype_mk _
    have hFi : Function.Injective F := fun x y e => hf.injective (by
      rw [← Homeomorph.toPlane_toCylinder (hne x), ← Homeomorph.toPlane_toCylinder (hne y),
        h.isOpenEmbedding.injective (congrArg Subtype.val e)])
    refine ⟨F, (hFc.isClosedEmbedding hFi).isEmbedding, ?_⟩
    ext u
    rw [mem_preimage, ← himg, hJdef, ← hfS, ← image_comp]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, e⟩
      exact ⟨x, hx, Subtype.ext e⟩

end IsParallelChart

end BordismPresentation.Markings
