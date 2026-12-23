import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition

/-!
# Extending functions of a chart to the ambient space

A chart of the members of a fibrewise submanifold over a compact space of parameters, covering a
neighbourhood of its centres, has a radius such that every map of its coordinates vanishing
outside that radius extends to the ambient space over the parameters: smoothly along the fibres,
bounded, and by zero on the members outside the chart.

## Main results

* `CobordismLow.Generic.exists_chartExtension`.
* `CobordismLow.Generic.exists_isLocalInverse`, `IsLocalInverse.exists_extension`: its steps.
-/

open Set Filter Metric Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.Generic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Type}
  [MetricSpace P] {d : ℕ} {S : Set (E × P)} {ρ : ℝ} {φ : (Fin d → ℝ) × P → E}

/-- An inverse `inv` of the chart `φ`, smooth along fibres on an open set `U` which contains the
balls of radius `R` about the centres over the closure of `V`; there the members meet those balls
in points of the chart, and coordinates up to `r` give points within half the radius. -/
structure IsLocalInverse (S : Set (E × P)) (ρ : ℝ) (φ : (Fin d → ℝ) × P → E) (V : Set P)
    (U : Set (E × P)) (inv : E × P → Fin d → ℝ) (R r : ℝ) : Prop where
  /-- The parameters form an open set. -/
  isOpen_params : IsOpen V
  /-- The inverse is defined on an open set. -/
  isOpen_domain : IsOpen U
  /-- The inverse is smooth along fibres. -/
  smooth : IsSmoothAlongFibres inv U
  /-- The radius in the ambient space is positive. -/
  pos : 0 < R
  /-- The radius in the coordinates is positive. -/
  pos_coord : 0 < r
  /-- The radius in the coordinates lies within the chart. -/
  coord_lt : r < ρ
  /-- The balls about the centres lie in the domain. -/
  mem_domain : ∀ p ∈ closure V, ∀ e, ‖e - φ (0, p)‖ ≤ R → (e, p) ∈ U
  /-- Small coordinates give points near the centres. -/
  near : ∀ p ∈ closure V, ∀ y, ‖y‖ ≤ r → ‖φ (y, p) - φ (0, p)‖ < R / 2
  /-- It inverts the chart near the centres. -/
  left_inv : ∀ p ∈ closure V, ∀ y ∈ ball (0 : Fin d → ℝ) ρ, ‖φ (y, p) - φ (0, p)‖ ≤ R →
    inv (φ (y, p), p) = y
  /-- Near the centres the members consist of points of the chart. -/
  cover : ∀ p ∈ closure V, ∀ e, ‖e - φ (0, p)‖ ≤ R → (e, p) ∈ S →
    ∃ y ∈ ball (0 : Fin d → ℝ) ρ, φ (y, p) = e

/-- Near each parameter a chart has an inverse on an open set of the ambient space. -/
theorem exists_isLocalInverse (hρ : 0 < ρ) (hφ : IsSmoothAlongFibres φ (ball 0 ρ ×ˢ univ))
    (hmem : ∀ q ∈ ball 0 ρ ×ˢ univ, (φ q, q.2) ∈ S)
    (hinj : InjOn (fun q ↦ (φ q, q.2)) (ball 0 ρ ×ˢ univ))
    (hcov : ∀ ε > 0, ∃ W : Set (E × P), IsOpen W ∧ (∀ p, (φ (0, p), p) ∈ W) ∧
      ∀ x ∈ W, x ∈ S → ∃ y ∈ ball (0 : Fin d → ℝ) ε, φ (y, x.2) = x.1)
    {p₀ : P} (himm : Function.Injective (fibreDeriv φ (0, p₀))) :
    ∃ (V : Set P) (U : Set (E × P)) (inv : E × P → Fin d → ℝ) (R r : ℝ),
      p₀ ∈ V ∧ IsLocalInverse S ρ φ V U inv R r := by
  have hB : IsOpen (ball (0 : Fin d → ℝ) ρ ×ˢ (univ : Set P)) := isOpen_ball.prod isOpen_univ
  have h0 : ∀ p : P, ((0 : Fin d → ℝ), p) ∈ ball 0 ρ ×ˢ (univ : Set P) :=
    fun p ↦ ⟨mem_ball_self hρ, trivial⟩
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective
    (fibreDeriv φ (0, p₀) : (Fin d → ℝ) →ₗ[ℝ] E) (LinearMap.ker_eq_bot.2 himm)
  let π : E →L[ℝ] (Fin d → ℝ) := π₀.toContinuousLinearMap
  obtain ⟨G, hG0, hGU, hGapp, hG'⟩ := (hφ.comp_left π).exists_openPartialHomeomorph hB (h0 p₀)
    (ContinuousLinearEquiv.refl ℝ _) (by
      have hd : fibreDeriv (fun q ↦ π (φ q)) (0, p₀) = π.comp (fibreDeriv φ (0, p₀)) :=
        (π.hasFDerivAt.comp (0 : Fin d → ℝ) (hφ.hasFDerivAt (h0 p₀))).fderiv
      rw [hd]
      exact ContinuousLinearMap.ext fun y ↦ (DFunLike.congr_fun hπ₀ y).symm)
  obtain ⟨δ, hδ, hδG⟩ := Metric.mem_nhds_iff.1 (G.open_source.mem_nhds hG0)
  have hδ' : ∀ y : Fin d → ℝ, ∀ p, ‖y‖ < δ → dist p p₀ < δ → (y, p) ∈ G.source := fun y p hy hp ↦
    hδG (by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (by simpa using hy) hp)
  obtain ⟨W, hW, hcW, hWS⟩ := hcov (min δ ρ) (lt_min hδ hρ)
  let U := {x : E × P | (π x.1, x.2) ∈ G.target}
  have hUo : IsOpen U := G.open_target.preimage (by fun_prop)
  have hU0 : (φ (0, p₀), p₀) ∈ U ∩ W ∩ {x | dist x.2 p₀ < δ} := by
    refine ⟨⟨?_, hcW p₀⟩, by simpa using hδ⟩
    have h := G.map_source hG0
    rwa [hGapp _ hG0] at h
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 (((hUo.inter hW).inter
    (isOpen_lt (by fun_prop) continuous_const)).mem_nhds hU0)
  have hc0 : ContinuousAt (fun p ↦ φ (0, p)) p₀ :=
    (hφ.continuousOn.continuousAt (hB.mem_nhds (h0 p₀))).comp (f := fun p ↦ ((0 : Fin d → ℝ), p))
      (by fun_prop)
  obtain ⟨α, hα, hαc⟩ := Metric.continuousAt_iff.1 hc0 (η / 3) (by positivity)
  -- the radius in the coordinates
  obtain ⟨β, hβ, hβc⟩ := Metric.continuousAt_iff.1 (hφ.continuousOn.continuousAt
    (hB.mem_nhds (h0 p₀))) (η / 16) (by positivity)
  have hsmall : ∀ p, dist p p₀ ≤ min (min (α / 2) (η / 2)) (β / 2) → ∀ e,
      ‖e - φ (0, p)‖ ≤ η / 3 → (e, p) ∈ U ∩ W ∩ {x : E × P | dist x.2 p₀ < δ} := by
    intro p hp e he
    refine hηU ?_
    have h₁ : dist p p₀ ≤ α / 2 := hp.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h₂ : dist p p₀ ≤ η / 2 := hp.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [mem_ball, Prod.dist_eq]
    refine max_lt ?_ (by dsimp only; linarith)
    have h₃ : dist (φ (0, p)) (φ (0, p₀)) < η / 3 := hαc (by linarith)
    have h₄ := dist_triangle e (φ (0, p)) (φ (0, p₀))
    rw [dist_eq_norm e (φ (0, p))] at h₄
    dsimp only
    linarith
  refine ⟨ball p₀ (min (min (α / 2) (η / 2)) (β / 2)), U, fun x ↦ (G.symm (π x.1, x.2)).1, η / 3,
    min (β / 2) (ρ / 2), mem_ball_self (by positivity), isOpen_ball, hUo, ?_, by positivity,
    by positivity, (min_le_right _ _).trans_lt (half_lt_self hρ),
    fun p hp e he ↦ (hsmall p (closure_ball_subset_closedBall hp) e he).1.1, fun p hp y hy ↦ ?_,
    fun p hp y hy he ↦ ?_, fun p hp e he heS ↦ ?_⟩
  · exact hG'.comp_right G.open_target π
  · have hp' : dist p p₀ ≤ β / 2 :=
      (mem_closedBall.1 (closure_ball_subset_closedBall hp)).trans (min_le_right _ _)
    have h₁ : dist (φ (y, p)) (φ (0, p₀)) < η / 16 := hβc (by
      rw [Prod.dist_eq]
      refine max_lt ?_ (by dsimp only; linarith)
      dsimp only
      rw [dist_zero_right]
      linarith [hy.trans (min_le_left _ _)])
    have h₂ : dist (φ (0, p)) (φ (0, p₀)) < η / 16 := hβc (by
      rw [Prod.dist_eq]
      exact max_lt (by simpa using hβ) (by dsimp only; linarith))
    have h₃ := dist_triangle_right (φ (y, p)) (φ (0, p)) (φ (0, p₀))
    rw [dist_eq_norm] at h₃
    linarith
  · obtain ⟨⟨-, heW⟩, hpδ⟩ := hsmall p (closure_ball_subset_closedBall hp) _ he
    -- a point of the chart near the centre has small coordinates
    obtain ⟨y', hy', hye⟩ := hWS _ heW (hmem (y, p) ⟨hy, trivial⟩)
    have hy'ρ : y' ∈ ball (0 : Fin d → ℝ) ρ := ball_subset_ball (min_le_right _ _) hy'
    obtain rfl : y' = y :=
      congrArg Prod.fst (hinj (x₁ := (y', p)) ⟨hy'ρ, trivial⟩ (x₂ := (y, p)) ⟨hy, trivial⟩
        (Prod.ext hye rfl))
    have hsrc : (y', p) ∈ G.source :=
      hδ' y' p (by simpa using (mem_ball.1 hy').trans_le (min_le_left _ _)) hpδ
    have h := G.left_inv hsrc
    rw [hGapp _ hsrc] at h
    exact congrArg Prod.fst h
  · obtain ⟨⟨-, heW⟩, -⟩ := hsmall p (closure_ball_subset_closedBall hp) e he
    obtain ⟨y, hy, hye⟩ := hWS _ heW heS
    exact ⟨y, ball_subset_ball (min_le_right _ _) hy, hye⟩

/-- A local inverse extends the maps of small support of the coordinates, weighted by a function
of the parameter supported in its set of parameters: smoothly along fibres, bounded, and by zero
on the members outside the chart. -/
theorem IsLocalInverse.exists_extension [CompactSpace P] {V : Set P} {U : Set (E × P)}
    {inv : E × P → Fin d → ℝ} {R r : ℝ} (hI : IsLocalInverse S ρ φ V U inv R r)
    (hc : Continuous fun p ↦ φ (0, p)) (ψ : C(P, ℝ)) (hψ : tsupport ψ ⊆ V)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : (Fin d → ℝ) × P → F}
    (hh : IsSmoothAlongFibres h univ) (hsupp : ∀ q, r < ‖q.1‖ → h q = 0) :
    ∃ g : E × P → F, IsSmoothAlongFibres g univ ∧ (∃ C, ∀ q, ‖g q‖ ≤ C) ∧
      (∀ y ∈ ball (0 : Fin d → ℝ) ρ, ∀ p, g (φ (y, p), p) = ψ p • h (y, p)) ∧
      ∀ x ∈ S, (∀ y ∈ ball 0 ρ, φ (y, x.2) ≠ x.1) → g x = 0 := by
  let b : ContDiffBump (0 : E) := ⟨R / 2, R, half_pos hI.pos, half_lt_self hI.pos⟩
  let κ : E × P → ℝ := fun x ↦ b (x.1 - φ (0, x.2)) * ψ x.2
  have hκ : IsSmoothAlongFibres κ univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun z : E × E × ℝ ↦ b (z.1 - z.2.1) * z.2.2)
      ((b.contDiff.comp (contDiff_fst.sub (contDiff_fst.comp contDiff_snd))).mul
        (contDiff_snd.comp contDiff_snd)) (hc.prodMk ψ.continuous) univ
  have hκ0 : ∀ x, κ x ≠ 0 → x.2 ∈ closure V ∧ ‖x.1 - φ (0, x.2)‖ ≤ R := fun x hx ↦ by
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hx
    refine ⟨subset_closure (hψ (subset_tsupport _ h₂)), not_lt.1 fun hlt ↦ h₁ ?_⟩
    exact b.zero_of_le_dist (by simpa using hlt.le)
  let g : E × P → F := fun x ↦ κ x • h (inv x, x.2)
  let K : Set (E × P) := {x | x.2 ∈ tsupport ψ ∧ ‖x.1 - φ (0, x.2)‖ ≤ R}
  have hK : IsCompact K := by
    refine (((isCompact_range hc).add (isCompact_closedBall (0 : E) R)).prod
      isCompact_univ).of_isClosed_subset ?_ fun x hx ↦ ⟨⟨φ (0, x.2), ⟨x.2, rfl⟩,
        x.1 - φ (0, x.2), mem_closedBall_zero_iff.2 hx.2, add_sub_cancel _ _⟩, trivial⟩
    exact ((isClosed_tsupport _).preimage continuous_snd).inter
      (isClosed_le (continuous_fst.sub (hc.comp continuous_snd)).norm continuous_const)
  have hKg : ∀ x, x ∉ K → g x = 0 := fun x hx ↦ by
    have h0 : κ x = 0 := by
      by_contra hne
      exact hx ⟨subset_tsupport _ (mul_ne_zero_iff.1 hne).2, (hκ0 x hne).2⟩
    simp [g, h0]
  have hg : IsSmoothAlongFibres g univ := IsSmoothAlongFibres.of_local fun x _ ↦ by
    by_cases hx : x ∈ K
    · exact ⟨U, hI.isOpen_domain, hI.mem_domain x.2 (subset_closure (hψ hx.1)) x.1 hx.2,
        HigherBord.isSmoothAlongFibres_smul hI.isOpen_domain (hκ.mono (subset_univ _))
          (hh.comp hI.smooth hI.isOpen_domain isOpen_univ fun _ _ ↦ trivial)⟩
    · exact ⟨Kᶜ, hK.isClosed.isOpen_compl, hx,
        (HigherBord.isSmoothAlongFibres_const (0 : F)).congr hK.isClosed.isOpen_compl
          fun y hy ↦ hKg y hy⟩
  refine ⟨g, hg, ?_, fun y hy p ↦ ?_, fun x hxS hx ↦ ?_⟩
  · obtain ⟨C, hC⟩ := (hK.image (continuousOn_univ.1 hg.continuousOn)).isBounded.exists_norm_le
    refine ⟨max C 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ K
    · exact (hC _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · rw [hKg x hx, norm_zero]; exact le_max_right _ _
  · rcases eq_or_ne (ψ p) 0 with hp | hp
    · simp [g, κ, hp]
    have hpV : p ∈ closure V := subset_closure (hψ (subset_tsupport _ hp))
    by_cases hn : ‖φ (y, p) - φ (0, p)‖ ≤ R
    · change κ _ • h (inv (φ (y, p), p), p) = _
      rw [hI.left_inv p hpV y hy hn]
      rcases le_or_gt ‖y‖ r with hy' | hy'
      · have h1 : b (φ (y, p) - φ (0, p)) = 1 :=
          b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hI.near p hpV y hy').le)
        simp [κ, h1]
      · simp [hsupp (y, p) hy']
    · have hy' : r < ‖y‖ := not_le.1 fun h' ↦ hn ((hI.near p hpV y h').le.trans
        (half_le_self hI.pos.le))
      have h0 : κ (φ (y, p), p) = 0 := by
        by_contra hne
        exact hn (hκ0 _ hne).2
      simp [g, h0, hsupp (y, p) hy']
  · by_contra hne
    have hxK : x ∈ K := by_contra fun h' ↦ hne (hKg x h')
    obtain ⟨y, hy, hye⟩ := hI.cover x.2 (subset_closure (hψ hxK.1)) x.1 hxK.2 hxS
    exact hx y hy hye

/-- **Extension from a chart.** -/
theorem exists_chartExtension [CompactSpace P] (hρ : 0 < ρ)
    (hφ : IsSmoothAlongFibres φ (ball 0 ρ ×ˢ univ))
    (hmem : ∀ q ∈ ball 0 ρ ×ˢ univ, (φ q, q.2) ∈ S)
    (hinj : InjOn (fun q ↦ (φ q, q.2)) (ball 0 ρ ×ˢ univ))
    (himm : ∀ p, Function.Injective (fibreDeriv φ (0, p)))
    (hcov : ∀ ε > 0, ∃ W : Set (E × P), IsOpen W ∧ (∀ p, (φ (0, p), p) ∈ W) ∧
      ∀ x ∈ W, x ∈ S → ∃ y ∈ ball (0 : Fin d → ℝ) ε, φ (y, x.2) = x.1) :
    ∃ r, 0 < r ∧ r < ρ ∧ ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (h : (Fin d → ℝ) × P → F), IsSmoothAlongFibres h univ → (∀ q, r < ‖q.1‖ → h q = 0) →
        ∃ g : E × P → F, IsSmoothAlongFibres g univ ∧ (∃ C, ∀ q, ‖g q‖ ≤ C) ∧
          (∀ q ∈ ball 0 ρ ×ˢ univ, g (φ q, q.2) = h q) ∧
          ∀ x ∈ S, (∀ y ∈ ball 0 ρ, φ (y, x.2) ≠ x.1) → g x = 0 := by
  choose V U inv R r hpV hI using fun p₀ ↦
    exists_isLocalInverse hρ hφ hmem hinj hcov (himm p₀)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V (fun p ↦ (hI p).isOpen_params)
    fun p _ ↦ mem_iUnion.2 ⟨p, hpV p⟩
  obtain ⟨ψ, hψ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ
    (fun i : t ↦ V i) (fun i ↦ (hI i).isOpen_params) (locallyFinite_of_finite _) fun p hp ↦ by
      obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (ht hp)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hpi⟩
  refine ⟨if h : t.Nonempty then t.inf' h r else ρ / 2, ?_, ?_, fun {F} _ _ h hh hsupp ↦ ?_⟩
  · split_ifs with h
    · exact (Finset.lt_inf'_iff h).2 fun i _ ↦ (hI i).pos_coord
    · positivity
  · split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact (Finset.inf'_le _ hi).trans_lt (hI i).coord_lt
    · linarith
  have hc : Continuous fun p ↦ φ (0, p) :=
    continuousOn_univ.1 (hφ.continuousOn.comp (by fun_prop)
      fun p _ ↦ ⟨mem_ball_self hρ, trivial⟩)
  choose g hg hbdd hval hzero using fun i : t ↦ (hI i).exists_extension hc (ψ i) (hψ i) hh
    fun q hq ↦ hsupp q (by rw [dif_pos ⟨i.1, i.2⟩]; exact (Finset.inf'_le _ i.2).trans_lt hq)
  choose C hC using hbdd
  refine ⟨fun x ↦ ∑ i, g i x, HigherBord.isSmoothAlongFibres_sum _ fun i _ ↦ hg i,
    ⟨∑ i, C i, fun x ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i x)⟩,
    fun q hq ↦ ?_, fun x hxS hx ↦ Finset.sum_eq_zero fun i _ ↦ hzero i x hxS hx⟩
  change ∑ i, g i (φ q, q.2) = h q
  rw [Finset.sum_congr rfl fun i _ ↦ hval i q.1 hq.1 q.2, ← Finset.sum_smul]
  have h1 := ψ.sum_eq_one (mem_univ q.2)
  rw [finsum_eq_sum_of_fintype] at h1
  rw [h1, one_smul]

end CobordismLow.Generic
