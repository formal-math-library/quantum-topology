import Mathlib.Analysis.Calculus.MeanValue

/-!
# Solutions that follow a product structure where they are far away

Let the points of a set `M` over the part of a base where a function `b` is positive form a product,
and let a vector field on `M` lie over a field of the base.  If it follows the product structure
where a proper function on `M` is large in comparison with `1 / b`, then no solution runs to
infinity while the base point stays in a compact set.

## Main results

* `ProductDrift.exists_isCompact`: all solutions with a given start stay in one compact part of `M`.
-/

open Set Filter Topology

namespace ProductDrift

variable {A D V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup D]
  [NormedSpace ℝ D]

/-- A function that rests outside a closed set has at the end of an interval the value at its start
or one that it takes in the set. -/
theorem exists_eq_of_hasDerivWithinAt_zero {f : ℝ → D} {S : Set ℝ} {a t : ℝ} (hat : a ≤ t)
    (hf : ContinuousOn f (Icc a t)) (hS : IsClosed (S ∩ Icc a t))
    (h : ∀ s ∈ Ico a t, s ∉ S → HasDerivWithinAt f 0 (Ici s) s) :
    f t = f a ∨ ∃ s ∈ S ∩ Icc a t, f t = f s := by
  have hS' : IsCompact (insert a (S ∩ Icc a t)) :=
    (isCompact_Icc.of_isClosed_subset hS inter_subset_right).insert a
  obtain ⟨r, hr, hmax⟩ := hS'.exists_isMaxOn (insert_nonempty _ _) continuousOn_id
  have har : a ≤ r ∧ r ≤ t := by
    rcases hr with rfl | hr
    exacts [⟨le_rfl, hat⟩, hr.2]
  have key : f t = f r := by
    rcases har.2.eq_or_lt with rfl | hrt
    · rfl
    have hc : ∀ s ∈ Ioo r t, f s = f t := fun s hs =>
      (constant_of_has_deriv_right_zero (hf.mono (Icc_subset_Icc_left (har.1.trans hs.1.le)))
        (fun x hx => h x ⟨har.1.trans (hs.1.le.trans hx.1), hx.2⟩ fun hxS => not_lt.2
          (hmax (mem_insert_of_mem a ⟨hxS, har.1.trans (hs.1.le.trans hx.1), hx.2.le⟩))
            (hs.1.trans_le hx.1)) t ⟨hs.2.le, le_rfl⟩).symm
    have hr' : Tendsto f (𝓝[>] r) (𝓝 (f r)) := ((hf r har).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsGT hrt) fun s hs => ⟨har.1.trans hs.1.le, hs.2.le⟩)).tendsto
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hr'
    filter_upwards [Ioo_mem_nhdsGT hrt] with s hs using (hc s hs).symm
  rcases hr with rfl | hr
  exacts [Or.inl key, Or.inr ⟨r, hr, key⟩]

/-- A solution leaves a ball around its start only after a time that does not depend on it. -/
theorem norm_sub_le_of_hasDerivWithinAt {M : Set A} {X : A → A} {x : A} {r L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ y ∈ M, ‖y - x‖ ≤ r → ‖X y‖ < L) {γ : ℝ → A} {t : ℝ} (ht : 0 ≤ t) (htr : L * t ≤ r)
    (h0 : γ 0 = x) (hγ : ContinuousOn γ (Icc 0 t))
    (h : ∀ s ∈ Ico 0 t, γ s ∈ M ∧ HasDerivWithinAt γ (X (γ s)) (Ici s) s) : ‖γ t - x‖ ≤ L * t :=
  image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := fun s => γ s - x)
    (B := fun s => L * s) (B' := fun _ => L) (hγ.sub continuousOn_const)
      (fun s hs => (h s hs).2.sub_const x) (by simp [h0]) (by fun_prop)
        (fun s _ => by simpa using (hasDerivWithinAt_id s (Ici s)).const_mul L)
          (fun s hs hn => hL _ (h s hs).1
            (hn.trans_le ((mul_le_mul_of_nonneg_left hs.2.le hL0).trans htr))) ⟨ht, le_rfl⟩

/-- A function that is constant along a curve has derivative zero in its direction. -/
theorem apply_eq_zero_of_eventually_eq {M : Set A} {θ : A → D} {θ' : A →L[ℝ] D} {c : ℝ → A} {v : A}
    (hθ : HasFDerivWithinAt θ θ' M (c 0)) (hc : HasDerivWithinAt c v (Ici 0) 0)
    (h : ∀ᶠ t in 𝓝[≥] 0, c t ∈ M ∧ θ (c t) = θ (c 0)) : θ' v = 0 := by
  obtain ⟨ε, hε, hεh⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h
  have h0 : UniqueDiffWithinAt ℝ (Ico 0 ε) (0 : ℝ) := uniqueDiffOn_Ico 0 ε 0 ⟨le_rfl, hε⟩
  exact h0.eq_deriv _ (hθ.comp_hasDerivWithinAt 0 (hc.mono Ico_subset_Ici_self)
    fun t ht => (hεh ht).1) ((hasDerivWithinAt_const (0 : ℝ) (Ico 0 ε) (θ (c 0))).congr
      (fun t ht => (hεh ht).2) rfl)

variable [TopologicalSpace V] [T2Space V]

/-- **All solutions with a given start stay in one compact part of `M`.** -/
theorem exists_isCompact {M : Set A} {X : A → A} {β : A → V} {B : Set V} {b : V → ℝ} {E : A → ℝ}
    {θ : A → D} {σ : D → V → A} {q : ℝ → V} {x : A} {T : ℝ} (hx : x ∈ M) (hX : ContinuousOn X M)
    (hβ : ContinuousOn β M) (hb : Continuous b) (hbB : ∀ v ∈ B, 0 < b v) (hE : ContinuousOn E M)
    (hEc : ∀ c, IsCompact {y ∈ M | E y ≤ c}) (hq : Continuous q) (hqB : ∀ t ∈ Ioc 0 T, q t ∈ B)
    (hθ : ContinuousOn θ {y ∈ M | β y ∈ B})
    (hσ : ContinuousOn (fun z : D × V => σ z.1 z.2) ((θ '' {y ∈ M | β y ∈ B}) ×ˢ B))
    (hσM : ∀ y ∈ M, β y ∈ B → ∀ v ∈ B, σ (θ y) v ∈ M)
    (hσθ : ∀ y ∈ M, β y ∈ B → σ (θ y) (β y) = y)
    (h0 : ∀ y ∈ M, β y ∈ B → 1 ≤ b (β y) * (1 + E y) →
      ∃ θ' : A →L[ℝ] D, HasFDerivWithinAt θ θ' M y ∧ θ' (X y) = 0) :
    ∃ K ⊆ M, IsCompact K ∧ ∀ τ ≤ T, ∀ γ : ℝ → A, γ 0 = x → ContinuousOn γ (Ico 0 τ) →
      (∀ t ∈ Ico 0 τ, γ t ∈ M ∧ β (γ t) = q t ∧ HasDerivWithinAt γ (X (γ t)) (Ici t) t) →
        ∀ t ∈ Ico 0 τ, γ t ∈ K := by
  obtain ⟨ε, hε, hεE⟩ := Metric.mem_nhdsWithin_iff.1
    ((hE x hx).eventually (gt_mem_nhds (lt_add_one (E x))))
  let N := {y ∈ M | E y ≤ E x + 1} ∩ Metric.closedBall x (ε / 2)
  have hN : IsCompact N := (hEc _).inter_right Metric.isClosed_closedBall
  have hNM : N ⊆ M := fun y hy => hy.1.1
  have hMN : ∀ y ∈ M, ‖y - x‖ ≤ ε / 2 → y ∈ N := fun y hy h => by
    have h := mem_closedBall_iff_norm.2 h
    exact ⟨⟨hy, le_of_lt (hεE ⟨Metric.closedBall_subset_ball (half_lt_self hε) h, hy⟩)⟩, h⟩
  obtain ⟨L, hL⟩ := hN.exists_bound_of_continuousOn (hX.mono hNM)
  let L' := max L 0 + 1
  have hL' : 0 < L' := by positivity
  let δ := ε / 2 / L'
  have hδ : 0 < δ := by positivity
  have hfirst : ∀ τ : ℝ, ∀ γ : ℝ → A, γ 0 = x → ContinuousOn γ (Ico 0 τ) →
      (∀ t ∈ Ico 0 τ, γ t ∈ M ∧ β (γ t) = q t ∧ HasDerivWithinAt γ (X (γ t)) (Ici t) t) →
        ∀ t ∈ Ico 0 τ, t ≤ δ → γ t ∈ N := by
    intro τ γ hγ0 hγ h t ht htδ
    have htr : L' * t ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left htδ hL'.le).trans_eq (mul_div_cancel₀ _ hL'.ne')
    refine hMN _ (h t ht).1 ((norm_sub_le_of_hasDerivWithinAt (M := M) (X := X) hL'.le
      (fun y hy hyr => (hL y (hMN y hy hyr)).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _)))
        ht.1 htr hγ0 (hγ.mono (Icc_subset_Ico_right ht.2)) fun s hs => ?_).trans htr)
    exact ⟨(h s ⟨hs.1, hs.2.trans ht.2⟩).1, (h s ⟨hs.1, hs.2.trans ht.2⟩).2.2⟩
  rcases le_or_gt T δ with hT | hT
  · exact ⟨N, hNM, hN, fun τ hτ γ hγ0 hγ h t ht =>
      hfirst τ γ hγ0 hγ h t ht (ht.2.le.trans (hτ.trans hT))⟩
  have hB₀ : IsCompact (q '' Icc δ T) := isCompact_Icc.image hq
  have hB₀B : q '' Icc δ T ⊆ B := image_subset_iff.2 fun t ht => hqB t ⟨hδ.trans_le ht.1, ht.2⟩
  obtain ⟨v₀, hv₀, hmin⟩ := hB₀.exists_isMinOn ((nonempty_Icc.2 hT.le).image q) hb.continuousOn
  have hb₀ := hbB v₀ (hB₀B hv₀)
  let C := {y ∈ M | E y ≤ 1 / b v₀} ∩ β ⁻¹' (q '' Icc δ T)
  have hC : IsCompact C := (hEc _).of_isClosed_subset
    ((hβ.mono fun y hy => hy.1).preimage_isClosed_of_isClosed (hEc _).isClosed hB₀.isClosed)
      inter_subset_left
  have hN' : IsCompact (N ∩ β ⁻¹' {q δ}) := hN.of_isClosed_subset
    ((hβ.mono hNM).preimage_isClosed_of_isClosed hN.isClosed isClosed_singleton) inter_subset_left
  have hCM : C ⊆ {y ∈ M | β y ∈ B} := fun y hy => ⟨hy.1.1, hB₀B hy.2⟩
  have hNM' : N ∩ β ⁻¹' {q δ} ⊆ {y ∈ M | β y ∈ B} := fun y hy =>
    ⟨hNM hy.1, (show β y = q δ from hy.2) ▸ hqB δ ⟨hδ, hT.le⟩⟩
  let Z := θ '' (C ∪ N ∩ β ⁻¹' {q δ})
  have hZM := union_subset hCM hNM'
  have hZ : IsCompact Z := (hC.union hN').image_of_continuousOn (hθ.mono hZM)
  refine ⟨N ∪ (fun z : D × V => σ z.1 z.2) '' (Z ×ˢ (q '' Icc δ T)), union_subset hNM ?_,
    hN.union ((hZ.prod hB₀).image_of_continuousOn (hσ.mono (prod_mono (image_mono hZM) hB₀B))),
    fun τ hτ γ hγ0 hγ h t ht => ?_⟩
  · rintro _ ⟨⟨_, v⟩, ⟨⟨y, hy, rfl⟩, hv⟩, rfl⟩
    exact hσM y (hZM hy).1 (hZM hy).2 v (hB₀B hv)
  rcases le_or_gt t δ with htδ | htδ
  · exact Or.inl (hfirst τ γ hγ0 hγ h t ht htδ)
  have hsub : Icc δ t ⊆ Ico 0 τ := fun s hs => ⟨hδ.le.trans hs.1, hs.2.trans_lt ht.2⟩
  have hbase : ∀ s ∈ Icc δ t, β (γ s) ∈ q '' Icc δ T := fun s hs =>
    ⟨s, ⟨hs.1, (hs.2.trans ht.2.le).trans hτ⟩, (h s (hsub hs)).2.1.symm⟩
  have hzero : ∀ s ∈ Ico δ t, s ∉ γ ⁻¹' C → HasDerivWithinAt (fun s => θ (γ s)) 0 (Ici s) s := by
    intro s hs hsC
    have hs' : s ∈ Icc δ t := ⟨hs.1, hs.2.le⟩
    have hy := h s (hsub hs')
    have hsE : 1 / b v₀ < E (γ s) := not_le.1 fun hle => hsC ⟨⟨hy.1, hle⟩, hbase s hs'⟩
    have hbs : b v₀ ≤ b (β (γ s)) := hmin (hbase s hs')
    have h1 : 1 ≤ b (β (γ s)) * (1 + E (γ s)) := by
      have h2 : b v₀ * (1 / b v₀) = 1 := mul_one_div_cancel hb₀.ne'
      have h3 : 0 < 1 / b v₀ := one_div_pos.2 hb₀
      nlinarith
    obtain ⟨θ', hθ', hθ0⟩ := h0 _ hy.1 (hB₀B (hbase s hs')) h1
    have hd := hθ'.comp_hasDerivWithinAt s (hy.2.2.mono (Ico_subset_Ici_self : Ico s τ ⊆ Ici s))
      fun r hr => (h r ⟨(hsub hs').1.trans hr.1, hr.2⟩).1
    rw [hθ0] at hd
    exact hd.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE (hsub hs').2)
  have hrest : θ (γ t) ∈ Z := by
    rcases exists_eq_of_hasDerivWithinAt_zero (f := fun s => θ (γ s)) (S := γ ⁻¹' C) htδ.le
      (hθ.comp (hγ.mono hsub) fun s hs => ⟨(h s (hsub hs)).1, hB₀B (hbase s hs)⟩)
      (inter_comm (Icc δ t) _ ▸
        (hγ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc hC.isClosed) hzero
      with he | ⟨s, hs, he⟩
    · exact he ▸ mem_image_of_mem θ (Or.inr ⟨hfirst τ γ hγ0 hγ h δ (hsub ⟨le_rfl, htδ.le⟩) le_rfl,
        (h δ (hsub ⟨le_rfl, htδ.le⟩)).2.1⟩)
    · exact he ▸ mem_image_of_mem θ (Or.inl hs.1)
  exact Or.inr ⟨(θ (γ t), β (γ t)), ⟨hrest, hbase t ⟨htδ.le, le_rfl⟩⟩,
    hσθ _ (h t ht).1 (hB₀B (hbase t ⟨htδ.le, le_rfl⟩))⟩

end ProductDrift
