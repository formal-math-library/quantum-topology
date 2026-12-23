/-
Pushing a surface along a vector field, and the separation of curves from their pushes.
-/
import Canon.Lemmas.FloerAnalysis.IND.Field

/-!
# Pushes of a surface

A push of a surface along a continuous vector field is a family of maps of the surface, equal to
the identity at time zero, whose difference quotient in every chart extends continuously to time
zero by the component of the field.  Every continuous field on a closed surface has one: cut the
field into pieces with supports in charts, move linearly in each chart, and compose.  If the field
is transverse to a family of curves, pushes to opposite sides of the curves are disjoint for small
times.

## Main results

* `FloerAnalysis.TransverseField.exists_push`: every continuous field has a push.
* `FloerAnalysis.TransverseField.IsPush.exists_separation`: pushes to opposite sides are
  disjoint.
-/

noncomputable section

namespace FloerAnalysis

namespace TransverseField

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The family `Φ` of maps pushes the surface along the field `V`. -/
structure IsPush (Φ : ℝ → S → S) (V : S → ℂ) : Prop where
  /-- The family is continuous. -/
  continuous : Continuous fun x : ℝ × S => Φ x.1 x.2
  /-- At time zero it is the identity. -/
  apply_zero : ∀ p, Φ 0 p = p
  /-- In every chart the difference quotient extends continuously by the component of the
  field. -/
  exists_quotient : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∃ (W : Set (ℝ × S)) (H : ℝ × S → ℂ),
    IsOpen W ∧ (∀ p ∈ φ.source, ((0 : ℝ), p) ∈ W) ∧
      (∀ x ∈ W, x.2 ∈ φ.source ∧ Φ x.1 x.2 ∈ φ.source) ∧ ContinuousOn H W ∧
      (∀ x ∈ W, φ (Φ x.1 x.2) - φ x.2 = x.1 • H x) ∧
      ∀ p ∈ φ.source, H (0, p) = component V φ p

/-- The identity pushes along the zero field. -/
theorem isPush_id : IsPush (fun _ p => p) (0 : S → ℂ) where
  continuous := continuous_snd
  apply_zero _ := rfl
  exists_quotient φ _ := ⟨univ ×ˢ φ.source, 0, isOpen_univ.prod φ.open_source,
    fun _ hp => ⟨trivial, hp⟩, fun _ hx => ⟨hx.2, hx.2⟩, continuousOn_const,
    fun _ _ => by simp, fun _ _ => by simp [component]⟩

/-- Composing pushes adds the fields. -/
theorem IsPush.comp {Φ₁ Φ₂ : ℝ → S → S} {V₁ V₂ : S → ℂ} (h₁ : IsPush Φ₁ V₁) (h₂ : IsPush Φ₂ V₂) :
    IsPush (fun s p => Φ₂ s (Φ₁ s p)) (V₁ + V₂) := by
  have hc : Continuous fun x : ℝ × S => (x.1, Φ₁ x.1 x.2) := continuous_fst.prodMk h₁.continuous
  refine ⟨h₂.continuous.comp hc, fun p => by simp [h₁.apply_zero, h₂.apply_zero],
    fun φ hφ => ?_⟩
  obtain ⟨W₁, H₁, hW₁, h0₁, hm₁, hH₁, he₁, hv₁⟩ := h₁.exists_quotient φ hφ
  obtain ⟨W₂, H₂, hW₂, h0₂, hm₂, hH₂, he₂, hv₂⟩ := h₂.exists_quotient φ hφ
  refine ⟨W₁ ∩ (fun x : ℝ × S => (x.1, Φ₁ x.1 x.2)) ⁻¹' W₂,
    fun x => H₁ x + H₂ (x.1, Φ₁ x.1 x.2), hW₁.inter (hW₂.preimage hc),
    fun p hp => ⟨h0₁ p hp, by simpa [h₁.apply_zero] using h0₂ p hp⟩,
    fun x hx => ⟨(hm₁ x hx.1).1, (hm₂ _ hx.2).2⟩,
    (hH₁.mono inter_subset_left).add (hH₂.comp hc.continuousOn fun x hx => hx.2),
    fun x hx => ?_, fun p hp => ?_⟩
  · have e2 := he₂ _ hx.2
    simp only at e2
    rw [smul_add, ← he₁ x hx.1, ← e2]
    ring
  · simp only [h₁.apply_zero]
    rw [hv₁ p hp, hv₂ p hp, component_add]

variable [RiemannSurface S]

/-- A field with support in the domain of a chart has a push that moves linearly in that chart. -/
theorem exists_push_local {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {g : S → ℂ} (hg : Continuous g)
    (hK : HasCompactSupport g) (hsupp : tsupport g ⊆ φ.source) :
    ∃ Φ, IsPush Φ (localField φ g) := by
  classical
  obtain ⟨δ, hδ, hδt⟩ := (hK.image_of_continuousOn (φ.continuousOn.mono hsupp)
    ).exists_cthickening_subset_open φ.open_target
    (by rintro _ ⟨p, hp, rfl⟩; exact φ.map_source (hsupp hp))
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hK
  set s₀ : ℝ := δ / (max M 0 + 1) with hs₀
  have hM0 : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
  have hs₀0 : 0 < s₀ := div_pos hδ hM0
  set σ : ℝ → ℝ := fun s => max (-s₀) (min s₀ s) with hσdef
  have hσc : Continuous σ := continuous_const.max (continuous_const.min continuous_id)
  have hσb : ∀ s, |σ s| ≤ s₀ := fun s => abs_le.2
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hσid : ∀ s, |s| < s₀ → σ s = s := fun s hs => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hs
    simp [hσdef, min_eq_right h2.le, max_eq_right h1.le]
  have hg0 : ∀ p, p ∉ tsupport g → g p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport hp
  have htarget : ∀ s p, p ∈ φ.source → φ p + σ s • g p ∈ φ.target := by
    intro s p hp
    by_cases hpK : p ∈ tsupport g
    · refine hδt (Metric.mem_cthickening_of_dist_le _ (φ p) δ _ (mem_image_of_mem _ hpK) ?_)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc |σ s| * ‖g p‖ ≤ s₀ * (max M 0 + 1) :=
            mul_le_mul (hσb s) (((hM p).trans (le_max_left M 0)).trans
              (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _) hs₀0.le
        _ = δ := by rw [hs₀]; field_simp
    · rw [hg0 p hpK, smul_zero, add_zero]
      exact φ.map_source hp
  set Φ : ℝ → S → S := fun s p =>
    if p ∈ φ.source then φ.symm (φ p + σ s • g p) else p with hΦ
  have hfix : ∀ s p, g p = 0 → Φ s p = p := fun s p hp => by
    simp only [hΦ]
    split_ifs with h
    · simp [hp, φ.left_inv h]
    · rfl
  have hnhds : ∀ {x : ℝ × S}, x.2 ∉ tsupport g → ∀ᶠ y in 𝓝 x, g y.2 = 0 := fun hx => by
    filter_upwards [((isClosed_tsupport g).isOpen_compl.preimage continuous_snd).mem_nhds hx]
      with y hy
    exact hg0 _ hy
  have hcont : Continuous fun x : ℝ × S => Φ x.1 x.2 := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x.2 ∈ φ.source
    · have h1 : ContinuousAt (fun y : ℝ × S => φ y.2 + σ y.1 • g y.2) x :=
        ((φ.continuousAt hx).comp_of_eq continuous_snd.continuousAt rfl).add
          ((hσc.comp continuous_fst).smul (hg.comp continuous_snd)).continuousAt
      refine (ContinuousAt.comp_of_eq (g := φ.symm) (φ.continuousAt_symm (htarget x.1 x.2 hx)) h1
        rfl).congr ?_
      filter_upwards [(φ.open_source.preimage continuous_snd).mem_nhds hx] with y hy
      simp [hΦ, show y.2 ∈ φ.source from hy]
    · refine continuous_snd.continuousAt.congr ?_
      filter_upwards [hnhds fun h => hx (hsupp h)] with y hy
      exact (hfix _ _ hy).symm
  refine ⟨Φ, hcont, fun p => ?_, fun ψ hψ => ?_⟩
  · have h0 : σ 0 = 0 := hσid 0 (by simpa using hs₀0)
    simp only [hΦ]
    split_ifs with h
    · simp [h0, φ.left_inv h]
    · rfl
  set W : Set (ℝ × S) := ({x | |x.1| < s₀} ∩ {x | x.2 ∈ ψ.source}) ∩
    (fun x : ℝ × S => Φ x.1 x.2) ⁻¹' ψ.source with hW
  refine ⟨W, fun x => if x.2 ∈ φ.source then
      dslope (ψ ∘ φ.symm) (φ x.2) (φ x.2 + x.1 • g x.2) * g x.2 else 0,
    ((isOpen_lt continuous_fst.abs continuous_const).inter
      (ψ.open_source.preimage continuous_snd)).inter (ψ.open_source.preimage hcont), ?_, ?_, ?_,
    ?_, ?_⟩
  · intro p hp
    have h0 : σ 0 = 0 := hσid 0 (by simpa using hs₀0)
    refine ⟨⟨by simpa using hs₀0, hp⟩, ?_⟩
    simp only [mem_preimage, hΦ]
    split_ifs with h
    · simpa [h0, φ.left_inv h] using hp
    · exact hp
  · exact fun x hx => ⟨hx.1.2, hx.2⟩
  · intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hp : x.2 ∈ φ.source
    · have hval : Φ x.1 x.2 = φ.symm (φ x.2 + x.1 • g x.2) := by
        simp [hΦ, hp, hσid _ hx.1.1]
      have hb : φ x.2 + x.1 • g x.2 ∈ (φ.symm ≫ₕ ψ).source := by
        refine ⟨by simpa [hσid _ hx.1.1] using htarget x.1 x.2 hp, ?_⟩
        show φ.symm (φ x.2 + x.1 • g x.2) ∈ ψ.source
        rw [← hval]
        exact hx.2
      have h1 : ContinuousAt (fun y : ℝ × S => (φ y.2, φ y.2 + y.1 • g y.2)) x := by
        have hφc : ContinuousAt (fun y : ℝ × S => φ y.2) x :=
          (φ.continuousAt hp).comp_of_eq continuous_snd.continuousAt rfl
        exact hφc.prodMk (hφc.add (continuous_fst.smul (hg.comp continuous_snd)).continuousAt)
      refine ((ContinuousAt.comp_of_eq
        (g := fun z : ℂ × ℂ => dslope (ψ ∘ φ.symm) z.1 z.2)
        (ChartChange.continuousAt_slope hφ hψ (ChartChange.apply_mem_source hp hx.1.2) hb) h1
        rfl).mul (hg.comp continuous_snd).continuousAt).congr ?_
      filter_upwards [(φ.open_source.preimage continuous_snd).mem_nhds hp] with y hy
      simp [show y.2 ∈ φ.source from hy]
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hnhds fun h => hp (hsupp h)] with y hy
      simp [hy]
  · intro x hx
    by_cases hp : x.2 ∈ φ.source
    · have hval : Φ x.1 x.2 = φ.symm (φ x.2 + x.1 • g x.2) := by
        simp [hΦ, hp, hσid _ hx.1.1]
      have h := sub_smul_dslope (ψ ∘ φ.symm) (φ x.2) (φ x.2 + x.1 • g x.2)
      simp only [Function.comp_apply, φ.left_inv hp, add_sub_cancel_left] at h
      simp only [if_pos hp, hval, ← h]
      rw [smul_eq_mul, Complex.real_smul, Complex.real_smul]
      ring
    · simp [hp, hfix x.1 x.2 (hg0 _ fun h => hp (hsupp h))]
  · intro p hp
    by_cases hpφ : p ∈ φ.source
    · simp only [if_pos hpφ, zero_smul, add_zero, dslope_same]
      rw [component, localField, if_pos hpφ, ← mul_assoc,
        ChartChange.deriv_mul_deriv hφ (IsManifold.chart_mem_maximalAtlas p) hψ hpφ
          (mem_chart_source ℂ p) hp]
    · simp [hpφ, component, localField]

/-- Every continuous field with compact support has a push. -/
theorem exists_push_of_hasCompactSupport {V : S → ℂ} (hV : IsContinuousField V)
    (hVc : HasCompactSupport V) : ∃ Φ, IsPush Φ V := by
  classical
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨t, ht⟩ := hVc.isCompact.elim_finite_subcover (fun x : S => (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source ℂ x⟩
  obtain ⟨ρ, hρ, hρc⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space
    hVc.isCompact (fun i : t => (chartAt ℂ (i : S)).source)
    (fun i => (chartAt ℂ (i : S)).open_source) (locallyFinite_of_finite _)
    fun x hx => by
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
  set g : t → S → ℂ := fun i p => (ρ i p : ℂ) * component V (chartAt ℂ (i : S)) p with hg
  have hgs : ∀ i, tsupport (g i) ⊆ (chartAt ℂ (i : S)).source := fun i =>
    (closure_mono fun p hp => by
      simp only [Function.mem_support, hg] at hp ⊢
      exact fun h => hp (by simp [h])).trans (hρ i)
  have hgc : ∀ i, Continuous (g i) := fun i => by
    refine continuous_of_tsupport fun p hp => ?_
    exact ((Complex.continuous_ofReal.comp (ρ i).continuous).continuousAt).mul
      ((hV _ (IsManifold.chart_mem_maximalAtlas _)).continuousAt
        ((chartAt ℂ (i : S)).open_source.mem_nhds (hgs i hp)))
  have hsum : ∀ u : Finset t, ∃ Φ,
      IsPush Φ (fun p => ∑ i ∈ u, localField (chartAt ℂ (i : S)) (g i) p) := by
    intro u
    induction u using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨_, isPush_id⟩
    | insert i u hi ih =>
      obtain ⟨Φ, hΦ⟩ := ih
      obtain ⟨Ψ, hΨ⟩ := exists_push_local (IsManifold.chart_mem_maximalAtlas (i : S)) (hgc i)
        ((hρc i).mono fun p hp h0 => hp (by simp [hg, h0])) (hgs i)
      refine ⟨_, (show (localField (chartAt ℂ (i : S)) (g i) + fun p => ∑ j ∈ u,
          localField (chartAt ℂ (j : S)) (g j) p) = (fun p => ∑ j ∈ insert i u,
          localField (chartAt ℂ (j : S)) (g j) p) from ?_) ▸ hΨ.comp hΦ⟩
      funext p
      simp [Finset.sum_insert hi]
  obtain ⟨Φ, hΦ⟩ := hsum Finset.univ
  refine ⟨Φ, (show (fun p => ∑ i : t, localField (chartAt ℂ (i : S)) (g i) p) = V from ?_) ▸ hΦ⟩
  funext p
  have hterm : ∀ i : t, localField (chartAt ℂ (i : S)) (g i) p = (ρ i p : ℂ) * V p := by
    intro i
    by_cases hp : p ∈ (chartAt ℂ (i : S)).source
    · rw [localField, if_pos hp, hg]
      simp only
      rw [mul_left_comm, component, ← mul_assoc (deriv _ _) (deriv _ _),
        ChartChange.deriv_mul_deriv (IsManifold.chart_mem_maximalAtlas p)
          (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas p)
          (mem_chart_source ℂ p) hp (mem_chart_source ℂ p),
        ChartChange.deriv_self (mem_chart_source ℂ p), one_mul]
    · have : ρ i p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hρ i h)
      simp [localField, hp, this]
  simp only [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
  by_cases hp : p ∈ tsupport V
  · have h1 := ρ.sum_eq_one hp
    rw [finsum_eq_sum_of_fintype] at h1
    rw [h1, Complex.ofReal_one, one_mul]
  · simp [image_eq_zero_of_notMem_tsupport hp]

/-- Every continuous field on a closed surface has a push. -/
theorem exists_push [CompactSpace S] {V : S → ℂ} (hV : IsContinuousField V) :
    ∃ Φ, IsPush Φ V :=
  exists_push_of_hasCompactSupport hV (.of_compactSpace V)

/-- Pushes of a family of curves to opposite sides of it are disjoint for small times. -/
theorem IsPush.exists_separation {Φ : ℝ → S → S} {V : S → ℂ} (hΦ : IsPush Φ V)
    {c : Fin d → Circle → S} (hc : IsCurveFamily c) {sgn : Fin d → ℝ}
    (hV : PointsTo c sgn V) :
    ∃ ε > 0, ∀ s s' : ℝ, |s| < ε → |s'| < ε → s * s' ≤ 0 → ¬ (s = 0 ∧ s' = 0) →
      ∀ k l t u, Φ s (c k t) ≠ Φ s' (c l u) := by
  suffices h : ∀ k l, ∀ᶠ x : ℝ × ℝ in 𝓝 0, ∀ y ∈ (univ : Set (Circle × Circle)),
      x.1 * x.2 ≤ 0 → ¬ (x.1 = 0 ∧ x.2 = 0) → Φ x.1 (c k y.1) ≠ Φ x.2 (c l y.2) by
    obtain ⟨ε, hε, hεx⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun k =>
      eventually_all.2 fun l => h k l)
    exact ⟨ε, hε, fun s s' hs hs' h1 h2 k l t u => hεx (y := (s, s')) (by
      simpa [Prod.dist_eq] using max_lt hs hs') k l (t, u) trivial h1 h2⟩
  intro k l
  refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
  obtain ⟨t, u⟩ := y
  have hcc := fun j => hc.continuous j
  by_cases hne : c k t = c l u
  swap
  · have h1 : Continuous fun z : (ℝ × ℝ) × Circle × Circle => Φ z.1.1 (c k z.2.1) :=
      hΦ.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        ((hcc k).comp (continuous_fst.comp continuous_snd)))
    have h2 : Continuous fun z : (ℝ × ℝ) × Circle × Circle => Φ z.1.2 (c l z.2.2) :=
      hΦ.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
        ((hcc l).comp (continuous_snd.comp continuous_snd)))
    filter_upwards [(isOpen_ne_fun h1 h2).mem_nhds
      (x := (((0 : ℝ), (0 : ℝ)), t, u)) (by simpa [hΦ.apply_zero] using hne)] with z hz _ _
    exact hz
  have hkl : k = l := by
    by_contra hkl
    exact Set.disjoint_left.1 (hc.disjoint hkl) ⟨t, rfl⟩ ⟨u, hne.symm⟩
  subst hkl
  obtain rfl := hc.injective k hne
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective t
  -- lift the parameters to the line
  have ho : IsOpenMap Circle.exp := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
  have hmap : 𝓝 (((0 : ℝ), (0 : ℝ)), Circle.exp θ₀, Circle.exp θ₀) =
      (𝓝 (((0 : ℝ), (0 : ℝ)), θ₀, θ₀)).map (Prod.map id (Prod.map Circle.exp Circle.exp)) :=
    ((IsOpenMap.id.prodMap (ho.prodMap ho)).map_nhds_eq (x := (((0 : ℝ), (0 : ℝ)), θ₀, θ₀))
      (continuous_id.prodMap
      (Circle.exp.continuous.prodMap Circle.exp.continuous)).continuousAt).symm
  show ∀ᶠ z : (ℝ × ℝ) × Circle × Circle in 𝓝 (((0 : ℝ), (0 : ℝ)), Circle.exp θ₀, Circle.exp θ₀),
    z.1.1 * z.1.2 ≤ 0 → ¬ (z.1.1 = 0 ∧ z.1.2 = 0) →
      Φ z.1.1 (c k z.2.1) ≠ Φ z.1.2 (c k z.2.2)
  rw [hmap, eventually_map]
  set p := c k (Circle.exp θ₀)
  set φ := chartAt ℂ p
  obtain ⟨W, H, hW, h0, -, hH, he, hv⟩ := hΦ.exists_quotient φ (IsManifold.chart_mem_maximalAtlas p)
  set v := velocity (c k) (Circle.exp θ₀)
  set A := V p
  set F : ℝ → ℂ := fun θ => φ (c k (Circle.exp θ)) with hF
  have hFd : HasStrictDerivAt F v θ₀ :=
    (contDiffAt_chart (hc.contMDiff k) (mem_chart_source ℂ p)).hasStrictDerivAt'
      (hasDerivAt_velocity (hc.contMDiff k) θ₀) one_ne_zero
  set κ := |(conj v * A).im| with hκ
  have hκ0 : 0 < κ := abs_pos.2 fun e => by
    have := hV k (Circle.exp θ₀)
    simp [v, A, p] at e this
    simp [e] at this
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (hc.velocity_ne_zero k _)
  set C := 2 * (‖A‖ + 1) / ‖v‖ with hC
  have hC0 : 0 ≤ C := by positivity
  set η := min (min 1 (‖v‖ / 2)) (κ / (2 * ‖v‖ * (C + 1))) with hη
  have hη0 : 0 < η := by positivity
  have hc0 : Continuous fun θ : ℝ => c k (Circle.exp θ) := (hcc k).comp Circle.exp.continuous
  -- the quotients are close to the field, the curve to its tangent
  have hq : ∀ {f : (ℝ × ℝ) × ℝ × ℝ → ℝ × S},
      Continuous f → f (((0 : ℝ), (0 : ℝ)), θ₀, θ₀) = (0, p) →
      ∀ᶠ z in 𝓝 (((0 : ℝ), (0 : ℝ)), θ₀, θ₀), f z ∈ W ∧ ‖H (f z) - A‖ ≤ η := by
    intro f hf hf0
    have hmem : ((0 : ℝ), p) ∈ W := h0 p (mem_chart_source ℂ p)
    have ht : Tendsto f (𝓝 (((0 : ℝ), (0 : ℝ)), θ₀, θ₀)) (𝓝 (0, p)) := hf0 ▸ hf.tendsto _
    have hA : H (0, p) = A := (hv p (mem_chart_source ℂ p)).trans (component_chartAt V p)
    have h := ((hH.continuousAt (hW.mem_nhds hmem)).tendsto.sub_const A).norm
    rw [hA, sub_self, norm_zero] at h
    have h' : ∀ᶠ x in 𝓝 ((0 : ℝ), p), x ∈ W ∧ ‖H x - A‖ ≤ η := by
      filter_upwards [hW.mem_nhds hmem, h.eventually (eventually_lt_nhds hη0)] with x h1 h2
      exact ⟨h1, h2.le⟩
    exact ht.eventually h'
  have e1 := hq (f := fun z => (z.1.1, c k (Circle.exp z.2.1)))
    ((continuous_fst.comp continuous_fst).prodMk
      (hc0.comp (continuous_fst.comp continuous_snd))) rfl
  have e2 := hq (f := fun z => (z.1.2, c k (Circle.exp z.2.2)))
    ((continuous_snd.comp continuous_fst).prodMk
      (hc0.comp (continuous_snd.comp continuous_snd))) rfl
  have e3 : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in 𝓝 (((0 : ℝ), (0 : ℝ)), θ₀, θ₀),
      ‖F z.2.1 - F z.2.2 - (z.2.1 - z.2.2) • v‖ ≤ η * ‖z.2.1 - z.2.2‖ := by
    have h := Asymptotics.isLittleO_iff.1 hFd.hasStrictFDerivAt.isLittleO hη0
    simp only [ContinuousLinearMap.toSpanSingleton_apply] at h
    exact ((continuous_snd (X := ℝ × ℝ) (Y := ℝ × ℝ)).tendsto
      ((((0 : ℝ), (0 : ℝ))), θ₀, θ₀)).eventually h
  filter_upwards [e1, e2, e3] with z ⟨hz1, hH1⟩ ⟨hz2, hH2⟩ hF1 hsign hz0 heq
  simp only [Prod.map_fst, Prod.map_snd, id_eq] at hsign hz0 heq
  set s := z.1.1
  set s' := z.1.2
  set H1 := H (s, c k (Circle.exp z.2.1))
  set H2 := H (s', c k (Circle.exp z.2.2))
  have q1 := he _ hz1
  have q2 := he _ hz2
  simp only at q1 q2
  rw [heq] at q1
  have hd : F z.2.1 - F z.2.2 = s' • H2 - s • H1 := by
    simp only [hF]
    rw [← q1, ← q2]
    ring
  set δ := s' - s
  set Δ := z.2.1 - z.2.2
  have hsum : |s| + |s'| = |δ| := by
    rcases le_total 0 s with hs | hs <;> rcases le_total 0 s' with hs' | hs'
    · rcases mul_eq_zero.1 (le_antisymm hsign (mul_nonneg hs hs')) with h | h <;>
        simp [δ, h]
    · rw [abs_of_nonneg hs, abs_of_nonpos hs', abs_of_nonpos (show δ ≤ 0 by linarith)]
      ring
    · rw [abs_of_nonpos hs, abs_of_nonneg hs', abs_of_nonneg (show 0 ≤ δ by linarith)]
      ring
    · rcases mul_eq_zero.1 (le_antisymm hsign (mul_nonneg_of_nonpos_of_nonpos hs hs')) with h | h
        <;> simp [δ, h]
  have hmain : ‖Δ • v - δ • A‖ ≤ η * |Δ| + η * |δ| := by
    have : Δ • v - δ • A = -(F z.2.1 - F z.2.2 - Δ • v) +
        (s' • (H2 - A) - s • (H1 - A)) := by
      rw [hd]
      simp only [smul_sub, δ, sub_smul]
      abel
    rw [this, ← hsum, mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans ?_))
    · rw [norm_neg]
      exact hF1
    · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_comm, mul_comm η,
        mul_comm η]
      gcongr
  have hΔ : |Δ| ≤ C * |δ| := by
    have h1 : ‖v‖ * |Δ| ≤ ‖A‖ * |δ| + (η * |Δ| + η * |δ|) := by
      have := norm_le_norm_add_norm_sub' (Δ • v) (δ • A)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_sub_rev] at this
      linarith [norm_sub_rev (Δ • v) (δ • A)]
    have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hη2 : η ≤ ‖v‖ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    rw [hC, div_mul_eq_mul_div, le_div_iff₀ hv0]
    nlinarith [abs_nonneg Δ, abs_nonneg δ]
  have him : κ * |δ| ≤ ‖v‖ * (η * |Δ| + η * |δ|) := by
    have h1 : (conj v * (Δ • v - δ • A)).im = -(δ * (conj v * A).im) := by
      simp [Complex.mul_im]
      ring
    have h2 := (Complex.abs_im_le_norm (conj v * (Δ • v - δ • A))).trans_eq (norm_mul _ _)
    rw [h1, abs_neg, abs_mul, Complex.norm_conj, ← hκ] at h2
    rw [mul_comm κ]
    exact h2.trans (mul_le_mul_of_nonneg_left hmain (norm_nonneg _))
  have hη3 : η * (2 * ‖v‖ * (C + 1)) ≤ κ :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hδ0 : |δ| = 0 := by
    have : ‖v‖ * (η * |Δ| + η * |δ|) ≤ ‖v‖ * η * (C + 1) * |δ| := by
      have := mul_le_mul_of_nonneg_left hΔ (mul_nonneg hv0.le hη0.le)
      nlinarith
    nlinarith [abs_nonneg δ]
  rw [← hsum] at hδ0
  exact hz0 ⟨abs_eq_zero.1 (by linarith [abs_nonneg s, abs_nonneg s']),
    abs_eq_zero.1 (by linarith [abs_nonneg s, abs_nonneg s'])⟩

end TransverseField

end FloerAnalysis
