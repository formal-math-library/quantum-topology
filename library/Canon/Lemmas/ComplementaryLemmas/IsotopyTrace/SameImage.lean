import Canon.Lemmas.ComplementaryLemmas.IsotopyTrace.FlatCurve

/-!
# Changes of the heights with the same image of a flat tangle

Two increasing changes of the heights may carry a flat tangle onto the same set and still differ on
it: then the tangle contains the vertical segments along which they differ. So every change of the
heights between the two carries the tangle onto this set as well.

## Main results

* `ComplementaryLemmas.IsotopyTrace.mem_carrier_of_mem_Icc`: the vertical segments.
* `ComplementaryLemmas.IsotopyTrace.image_eq_of_mem_uIcc`: the changes of the heights in between.
-/

open Set Filter Topology
open scoped ContDiff

namespace ComplementaryLemmas.IsotopyTrace

open FlatTangle

variable {m n : ℕ}

/-- **The vertical segments.** If an increasing change of the heights carries a flat tangle onto
itself and lifts a point of it, then the tangle contains the vertical segment between the point and
its image. -/
theorem mem_carrier_of_mem_Icc (T : FlatTangle m n) {ψ : ℝ ≃o ℝ}
    (hψ : ∀ x y, (x, ψ y) ∈ T.carrier ↔ (x, y) ∈ T.carrier) {x y z : ℝ} (hy : (x, y) ∈ T.carrier)
    (hz : z ∈ Icc y (ψ y)) : (x, z) ∈ T.carrier := by
  obtain ⟨hTc, hTs⟩ := isCompact_carrier T
  have hit (j : ℕ) (x y : ℝ) : (x, ψ^[j] y) ∈ T.carrier ↔ (x, y) ∈ T.carrier := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', hψ, ih]
  rcases (hz.1.trans hz.2).eq_or_lt with h | h
  · rwa [le_antisymm (hz.2.trans_eq h.symm) hz.1]
  -- the heights of the images of the point increase to a fixed height
  have hu : StrictMono fun j => ψ^[j] y := ψ.strictMono.strictMono_iterate_of_lt_map h
  have hb : BddAbove (range fun j => ψ^[j] y) :=
    ⟨1, by rintro _ ⟨j, rfl⟩; exact (hTs _ ((hit j x y).2 hy)).2⟩
  set q := ⨆ j, ψ^[j] y
  have hq : Tendsto (fun j => ψ^[j] y) atTop (𝓝 q) := tendsto_atTop_ciSup hu.monotone hb
  have hlt (j : ℕ) : ψ^[j] y < q := (hu j.lt_succ_self).trans_le (le_ciSup hb (j + 1))
  have hfix : ψ q = q := by
    refine tendsto_nhds_unique ((ψ.continuous.tendsto q).comp hq) ?_
    refine ((tendsto_add_atTop_iff_nat 1).2 hq).congr fun j => ?_
    exact Function.iterate_succ_apply' ψ j y
  have hto {y' : ℝ} (h₁ : y ≤ y') (h₂ : y' < q) : Tendsto (fun j => ψ^[j] y') atTop (𝓝 q) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hq tendsto_const_nhds
      (fun j => ψ.monotone.iterate j h₁) fun j => ?_
    exact (ψ.monotone.iterate j h₂.le).trans_eq (Function.iterate_fixed hfix j)
  have hxq : (x, q) ∈ T.carrier := hTc.isClosed.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hq)
    (.of_forall fun j => (hit j x y).2 hy)
  have key : ∀ᶠ y' in 𝓝 q, y ≤ y' → y' < q → (x, y') ∈ T.carrier := by
    rcases (hTs _ hxq).2.eq_or_lt with h₁ | h₁
    · have hq₁ : q = 1 := h₁
      obtain ⟨δ, hδ, h₂⟩ := exists_forall_mem_carrier_iff T
      have h₃ := (h₂ x q).2 (by rw [hq₁]; exact ⟨by linarith, le_rfl⟩) |>.1 hxq
      filter_upwards [lt_mem_nhds (show 1 - δ < q by linarith)] with y' h₄ _ h₅
      exact ((h₂ x y').2 ⟨h₄.le, h₅.le.trans_eq hq₁⟩).2 h₃
    have h₀ : 0 < q := (hTs _ hy).1.trans_lt (hlt 0)
    obtain ⟨T, P, rfl⟩ := T
    obtain ⟨c, t₀, hc, hct, hv, hc₁, hc₂⟩ := exists_curve_of_mem_image P hxq ⟨h₀, h₁⟩
    have hd := hc.contDiffAt.hasStrictDerivAt (x := t₀) (by simp)
    have hd₁ : HasDerivAt (fun t => (c t).1) (deriv c t₀).1 t₀ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hd.hasDerivAt
    have hd₂ : HasStrictDerivAt (fun t => (c t).2) (deriv c t₀).2 t₀ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.comp_hasStrictDerivAt t₀ hd
    -- the curve is not horizontal, because it meets the vertical line near the point
    have hne : (deriv c t₀).2 ≠ 0 := fun h₂ => by
      have h₃ : (deriv c t₀).1 ≠ 0 := fun h₃ => hv (Prod.ext h₃ h₂)
      have h₄ := eventually_nhdsWithin_iff.1 (hd₁.eventually_ne (c := x) h₃)
      obtain ⟨j, hj⟩ := ((tendsto_const_nhds.prodMk_nhds hq).eventually (hc₂ _ h₄)).exists
      obtain ⟨t, ht, h₅⟩ := hj ((hit j x y).2 hy)
      by_cases h₆ : t = t₀
      · exact (hlt j).ne ((Prod.ext_iff.1 h₅).2.symm.trans (by rw [h₆, hct]))
      · exact ht h₆ (by rw [h₅])
    -- so at every height near the point there is a point of the curve
    obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1
      (hc₂ _ (eventually_nhdsWithin_iff.1 (hd₂.hasDerivAt.eventually_ne (c := q) hne)))
    have h₂ : ∀ᶠ t in 𝓝 t₀, (c t).1 ∈ W₁ :=
      (hc.fst.continuous.tendsto t₀).eventually (by rwa [hct])
    have h₃ := image_mem_map (m := fun t => (c t).2) (hc₁.and h₂)
    rw [hd₂.map_nhds_eq hne, hct] at h₃
    filter_upwards [h₃] with y' h₄ h₅ h₆
    obtain ⟨t, ⟨ht₁, ht₂⟩, rfl⟩ := h₄
    -- its images tend to the point itself
    have h₇ : ((c t).1, q) ∈ P.image := hTc.isClosed.mem_of_tendsto
      (tendsto_const_nhds.prodMk_nhds (hto h₅ h₆)) (.of_forall fun j => (hit j _ _).2 ht₁)
    obtain ⟨t', ht', h₈⟩ := hW (mk_mem_prod ht₂ (mem_of_mem_nhds hW₂)) h₇
    have h₉ : t' = t₀ := by
      by_contra h₉
      exact ht' h₉ (by rw [h₈])
    rw [h₉, hct] at h₈
    rw [show x = (c t).1 from (Prod.ext_iff.1 h₈).1]
    exact ht₁
  have hz' : z < q := hz.2.trans_lt (hlt 1)
  obtain ⟨j, hj⟩ := ((hto hz.1 hz').eventually key).exists
  refine (hit j x z).1 (hj ?_ ?_)
  · exact (hu.monotone j.zero_le).trans (ψ.monotone.iterate j hz.1)
  · exact (ψ.strictMono.iterate j hz').trans_eq (Function.iterate_fixed hfix j)

/-- The same for a point that may be lifted or lowered. -/
theorem mem_carrier_of_mem_uIcc (T : FlatTangle m n) {ψ : ℝ ≃o ℝ}
    (hψ : ∀ x y, (x, ψ y) ∈ T.carrier ↔ (x, y) ∈ T.carrier) {x y z : ℝ} (hy : (x, y) ∈ T.carrier)
    (hz : z ∈ uIcc y (ψ y)) : (x, z) ∈ T.carrier := by
  rcases le_total y (ψ y) with h | h
  · exact mem_carrier_of_mem_Icc T hψ hy (uIcc_of_le h ▸ hz)
  · refine mem_carrier_of_mem_Icc T (ψ := ψ.symm) (fun x y => ?_) ((hψ x y).2 hy) ?_
    · rw [← hψ, ψ.apply_symm_apply]
    · rwa [ψ.symm_apply_apply, ← uIcc_of_ge h]

/-- An increasing map that fixes `0` and `1` agrees between them with an order isomorphism of the
line. -/
theorem exists_orderIso {f : ℝ → ℝ} (hf : Continuous f) (hf' : StrictMono f) (h₀ : f 0 = 0)
    (h₁ : f 1 = 1) : ∃ e : ℝ ≃o ℝ, ∀ y ∈ Icc (0 : ℝ) 1, e y = f y := by
  let g : ℝ → ℝ := fun y => f (max 0 (min 1 y)) + (y - max 0 (min 1 y))
  have hg₀ {y : ℝ} (hy : y ≤ 0) : g y = y := by
    simp [g, min_eq_right (hy.trans zero_le_one), max_eq_left hy, h₀]
  have hg₁ {y : ℝ} (hy : 1 ≤ y) : g y = y := by simp [g, min_eq_left hy, h₁]
  have hg {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : g y = f y := by
    simp [g, min_eq_right hy.2, max_eq_right hy.1]
  have hmono : StrictMono g := fun y y' h => by
    have h₂ : max 0 (min 1 y') ≤ max 0 (min 1 y) + (y' - y) := by
      have h₃ := le_max_right 0 (min 1 y)
      refine max_le (by linarith [le_max_left 0 (min 1 y)]) ?_
      rcases le_total 1 y with h₄ | h₄
      · linarith [min_le_left 1 y', min_eq_left h₄]
      · linarith [min_le_right 1 y', min_eq_right h₄]
    change f _ + _ < f _ + _
    rcases (max_le_max le_rfl (min_le_min le_rfl h.le) :
      max 0 (min 1 y) ≤ max 0 (min 1 y')).eq_or_lt with h₃ | h₃
    · rw [h₃]
      linarith
    · linarith [hf' h₃]
  have hsurj : Function.Surjective g := by
    refine (by fun_prop : Continuous g).surjective ?_ ?_
    · exact tendsto_id.congr' ((eventually_ge_atTop 1).mono fun y hy => (hg₁ hy).symm)
    · exact tendsto_id.congr' ((eventually_le_atBot 0).mono fun y hy => (hg₀ hy).symm)
  exact ⟨hmono.orderIsoOfSurjective g hsurj, fun y hy => hg hy⟩

/-- **The changes of the heights in between.** If two increasing changes `f` and `g` of the heights
carry a flat tangle onto the same set, then so does every change of the heights between them. -/
theorem image_eq_of_mem_uIcc (T : FlatTangle m n) {f g k : ℝ → ℝ} (hf : Continuous f)
    (hf' : StrictMono f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) (hg : Continuous g) (hg' : StrictMono g)
    (hg₀ : g 0 = 0) (hg₁ : g 1 = 1)
    (hfg : (fun x => (x.1, f x.2)) '' T.carrier = (fun x => (x.1, g x.2)) '' T.carrier)
    (hk : Continuous k) (hk' : ∀ y ∈ Icc (0 : ℝ) 1, k y ∈ uIcc (f y) (g y)) :
    (fun x => (x.1, k x.2)) '' T.carrier = (fun x => (x.1, f x.2)) '' T.carrier := by
  obtain ⟨d, hd⟩ := exists_orderIso hf hf' hf₀ hf₁
  obtain ⟨e, he⟩ := exists_orderIso hg hg' hg₀ hg₁
  have hT {x y : ℝ} (h : (x, y) ∈ T.carrier) : y ∈ Icc (0 : ℝ) 1 := (isCompact_carrier T).2 _ h
  let ψ : ℝ ≃o ℝ := e.trans d.symm
  have hψ (x y : ℝ) : (x, ψ y) ∈ T.carrier ↔ (x, y) ∈ T.carrier := by
    constructor <;> intro h
    · obtain ⟨⟨x', y'⟩, h₁, h₂⟩ := hfg.subset ⟨_, h, rfl⟩
      obtain ⟨rfl, h₃ : g y' = f (ψ y)⟩ := Prod.ext_iff.1 h₂
      rw [← hd _ (hT h), ← he _ (hT h₁), OrderIso.trans_apply, d.apply_symm_apply] at h₃
      rwa [← e.injective h₃]
    · obtain ⟨⟨x', y'⟩, h₁, h₂⟩ := hfg.superset ⟨_, h, rfl⟩
      obtain ⟨rfl, h₃ : f y' = g y⟩ := Prod.ext_iff.1 h₂
      rw [← he _ (hT h), ← hd _ (hT h₁)] at h₃
      rwa [OrderIso.trans_apply, ← h₃, d.symm_apply_apply]
  apply Subset.antisymm
  · rintro _ ⟨⟨x, y⟩, h, rfl⟩
    have h₁ : (x, d.symm (k y)) ∈ T.carrier := by
      refine mem_carrier_of_mem_uIcc T hψ h ?_
      have h₂ := d.symm.monotone.mapsTo_uIcc (hk' y (hT h))
      rwa [← hd y (hT h), ← he y (hT h), d.symm_apply_apply] at h₂
    exact ⟨_, h₁, Prod.ext rfl ((hd _ (hT h₁)).symm.trans (d.apply_symm_apply _))⟩
  · rintro _ ⟨⟨x, y⟩, h, rfl⟩
    have h₁ : (x, ψ.symm y) ∈ T.carrier := by rwa [← hψ, ψ.apply_symm_apply]
    obtain ⟨z, hz, h₂⟩ : f y ∈ k '' uIcc (ψ.symm y) y := by
      refine intermediate_value_uIcc hk.continuousOn ?_
      have h₂ : g (ψ.symm y) = f y := by
        rw [← he _ (hT h₁), ← hd _ (hT h)]
        exact e.apply_symm_apply _
      have h₃ := hk' _ (hT h)
      have h₄ := hk' _ (hT h₁)
      rw [h₂] at h₄
      rcases le_total (ψ.symm y) y with h₅ | h₅
      · rw [uIcc_of_le (h₂ ▸ hg'.monotone h₅)] at h₃
        rw [uIcc_of_le (hf'.monotone h₅)] at h₄
        exact mem_uIcc.2 (.inl ⟨h₄.2, h₃.1⟩)
      · rw [uIcc_of_ge (h₂ ▸ hg'.monotone h₅)] at h₃
        rw [uIcc_of_ge (hf'.monotone h₅)] at h₄
        exact mem_uIcc.2 (.inr ⟨h₃.2, h₄.1⟩)
    refine ⟨(x, z), mem_carrier_of_mem_uIcc T hψ h₁ ?_, Prod.ext rfl h₂⟩
    rwa [ψ.apply_symm_apply]

end ComplementaryLemmas.IsotopyTrace
