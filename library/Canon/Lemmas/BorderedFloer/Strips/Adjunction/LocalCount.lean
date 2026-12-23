/-
The order of the self-incidence of the tautological map at a point inside.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.CycleOrders
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.FieldOrder
import Canon.Lemmas.FloerAnalysis.IND.Split

/-!
# The local count

At a point inside, the self-incidence of the tautological map of a simple curve along a field has
for order the number of missing preimages, plus twice the excess of the discriminant, plus the
degrees of the field at its zeros times the orders of the resultants with them.

## Main results

* `BorderedFloer.Strips.Adjunction.exists_order_of_pullback`: orders seen through a power.
* `BorderedFloer.Strips.Adjunction.IsCycleSystem.exists_local_count`: the count.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer SymmetricProductSpace FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.TransverseField CauchyTransform BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- The map of the strip to the disc has a non-zero derivative inside. -/
theorem hasOrder_stripMap_sub {c : ℂ} (hc : c.re ∈ Ioo (0 : ℝ) 1) :
    HasOrder (fun z => stripMap z - stripMap c) c 1 := by
  have hE : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → Complex.exp (Real.pi * Complex.I * z) + Complex.I ≠ 0 :=
    fun z hz => exp_pi_I_mul_add_I_ne_zero hz.1.le hz.2.le
  refine hasOrder_of_hasFDerivAt
    ((hasDerivAt_stripMap (hE c hc)).complexToReal_fderiv.sub_const (stripMap c)) (sub_self _) ?_ ?_
  · rw [HeegaardFloer.ModelDisk.clm_det_smul]
    refine mul_pos (Complex.normSq_pos.2 (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.exp_ne_zero _)) (pow_ne_zero _ (hE c hc)))) (by simp [ContinuousLinearMap.det])
  · filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hc)]
      with z hz using (hasDerivAt_stripMap (hE z hz)).continuousAt.sub continuousAt_const

/-- **Orders through a power.**  An order along `c + η ^ M` is `M` times one at the point. -/
theorem exists_order_of_pullback {G : ℂ → ℂ} {c : ℂ} (hc : c.re ∈ Ioo (0 : ℝ) 1)
    (hG : ContinuousOn G (closedBall 0 1)) {M : ℕ} (hM : 0 < M) {m : ℤ}
    (h : HasOrder (fun η => G (stripMap (c + η ^ M))) 0 m) :
    ∃ P : ℤ, HasOrder G (stripMap c) P ∧ m = M * P := by
  have hin : ‖stripMap c‖ < 1 := norm_stripMap_lt hc.1 hc.2
  obtain ⟨ε, hε, hne⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 h.eventually_ne_zero)
  have hinv : stripInv (stripMap c) = c := stripInv_stripMap (Ioo_subset_Icc_self hc)
  have hsc : ContinuousAt stripInv (stripMap c) :=
    (differentiableOn_stripInv.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hin))).continuousAt
  have hnz : ∀ᶠ z in 𝓝[≠] stripMap c, ContinuousAt G z ∧ G z ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hin)),
      nhdsWithin_le_nhds (hsc.preimage_mem_nhds
        (show ball c (ε ^ M) ∈ 𝓝 (stripInv (stripMap c)) by
          rw [hinv]; exact ball_mem_nhds c (pow_pos hε M))), self_mem_nhdsWithin] with z hz hzc hzne
    refine ⟨hG.continuousAt (closedBall_mem_nhds_of_mem hz), ?_⟩
    have hzs : stripMap (stripInv z) = z :=
      FloerAnalysis.StripDisc.stripMap_stripInv (fun e => by simp [e] at hz)
        fun e => by simp [e] at hz
    set η := (stripInv z - c) ^ ((M : ℂ)⁻¹)
    have hη : η ^ M = stripInv z - c := Complex.cpow_nat_inv_pow _ hM.ne'
    have hη0 : η ≠ 0 := fun e => hzne (by
      rw [e, zero_pow hM.ne', eq_comm, sub_eq_zero] at hη
      rw [mem_singleton_iff, ← hzs, hη])
    have hηε : dist η 0 < ε := by
      rw [dist_zero_right]
      refine lt_of_pow_lt_pow_left₀ M hε.le ?_
      rw [← norm_pow, hη, ← dist_eq_norm]
      exact hzc
    have := hne hηε hη0
    rwa [hη, add_sub_cancel, hzs] at this
  obtain ⟨P, hP⟩ := exists_hasOrder hnz
  have hpow : HasOrder (fun η : ℂ => c + η ^ M - c) 0 M :=
    (hasOrder_sub_pow 0 M).congr (Eventually.of_forall fun η => by simp)
  have ht0 : Tendsto (fun η : ℂ => c + η ^ M) (𝓝[≠] 0) (𝓝 c) := by
    have : Continuous fun η : ℂ => c + η ^ M := by fun_prop
    simpa [zero_pow hM.ne'] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinner := (hasOrder_stripMap_sub hc).comp hpow ht0
  rw [one_mul] at hinner
  have hmap : Tendsto (fun η : ℂ => stripMap (c + η ^ M)) (𝓝[≠] 0) (𝓝 (stripMap c)) :=
    (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hc.1.le hc.2.le)).continuousAt.tendsto.comp
      ht0
  exact ⟨P, hP, by rw [(h.unique (hP.comp hinner hmap)), mul_comm]⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {N : Set H.Surface} {V : H.Surface → ℂ} {c : ℂ} {r : ℝ} {K : ℕ} {q : Fin K → X}
  {n : Fin K → ℕ} {Φ : Fin K → OpenPartialHomeomorph X ℂ}

/-- The preimages of the point are the centres. -/
theorem IsCycleSystem.fibre_eq (hs : IsCycleSystem H J Pm Pp E u v c r q n Φ) :
    Function.Injective q ∧ {p | p ∉ Pm ∪ Pp ∧ v p = c} = range q := by
  refine ⟨fun i j e => by_contra fun hne => disjoint_left.1 (hs.disjoint hne) (hs.centre i).1
    (e ▸ (hs.centre j).1), Subset.antisymm (fun p hp => ?_) ?_⟩
  · obtain ⟨j, hj⟩ := hs.fibre.self_of_nhds p hp.1 hp.2
    have h0 := (hs.value j p hj).2
    rw [hp.2, left_eq_add, pow_eq_zero_iff (hs.pos j).ne'] at h0
    exact ⟨j, (Φ j).injOn (hs.centre j).1 hj ((hs.centre j).2.trans h0.symm)⟩
  · rintro _ ⟨j, rfl⟩
    obtain ⟨h1, h2⟩ := hs.value j _ (hs.centre j).1
    exact ⟨fun hh => h1 (Or.inl hh), by rw [h2, (hs.centre j).2, zero_pow (hs.pos j).ne', add_zero]⟩

/-- The missing preimages over the point. -/
theorem IsCycleSystem.sum_pred (hs : IsCycleSystem H J Pm Pp E u v c r q n Φ) :
    ∑ j, (n j - 1) = H.genus - {p | p ∉ Pm ∪ Pp ∧ v p = c}.ncard := by
  rw [hs.fibre_eq.2, ncard_range_of_injective hs.fibre_eq.1, Nat.card_eq_fintype_card,
    Fintype.card_fin, ← hs.sum_eq]
  have : ∑ j, n j = ∑ j, (n j - 1) + K := by
    rw [Finset.sum_congr rfl fun j _ => (Nat.sub_add_cancel (hs.pos j)).symm,
      Finset.sum_add_distrib]
    simp
  omega

/-- **The local count.** -/
theorem IsCycleSystem.exists_local_count (hs : IsCycleSystem H J Pm Pp E u v c r q n Φ)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hw : IsTautological H Pm Pp u v w)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hV : IsAngularField H V) (hc : c.re ∈ Ioo (0 : ℝ) 1) {FR : ℂ → ℂ}
    (hFRc : ContinuousOn FR (closedBall 0 1))
    (hFR : IsGlued (closedBall 0 1) (diskExtension w) (diskExtension w)
      (fun φ z => selfIncidence V φ.1 (diskExtension w z)) FR)
    {Zs : Finset H.Surface} (hZs : ∀ b, b ∈ Zs ↔ V b = 0 ∧ b ≠ H.puncture)
    {Fb : H.Surface → ℂ → ℂ} (hFbc : ∀ b ∈ Zs, ContinuousOn (Fb b) (closedBall 0 1))
    (hFb : ∀ b ∈ Zs, IsGlued (closedBall 0 1) (diskExtension w)
      (fun _ => SymmetricProductSpace.mk fun _ : Fin 1 => b)
      (fun φ z => resultant φ.1 (diskExtension w z) (SymmetricProductSpace.mk fun _ : Fin 1 => b))
      (Fb b)) :
    ∃ (δ : ℕ) (P : H.Surface → ℤ), (∀ b ∈ Zs, HasOrder (Fb b) (stripMap c) (P b)) ∧
      HasOrder FR (stripMap c) (((H.genus - {p | p ∉ Pm ∪ Pp ∧ v p = c}.ncard + 2 * δ : ℕ) : ℤ) +
        ∑ b ∈ Zs, fieldDegree V b * P b) ∧
      (δ = 0 ↔ Function.Injective (u ∘ q) ∧ IsImmersedCycles u q n Φ) := by
  classical
  have := h.source.1
  have := h.source.2
  set M := commonPower n
  have hM : 0 < M := Finset.prod_pos fun i _ => hs.pos i
  obtain ⟨e⟩ : Nonempty (Fin H.genus ≃ Σ j, Fin (n j)) :=
    ⟨(Fintype.equivFinOfCardEq (by simp [hs.sum_eq])).symm⟩
  obtain ⟨φ, hφ, hφs⟩ := IsManifold.exists_mem_maximalAtlas_subset_source (𝕜 := ℂ) (E := ℂ)
    (n := ω) (M := H.Surface) (F := ↑Zs ∪ range (fun j => u (q j)))
    (Zs.finite_toSet.union (finite_range _))
  have hsrc : ∀ j, u (q j) ∈ φ.source := fun j => hφs (Or.inr ⟨j, rfl⟩)
  obtain ⟨δ, hD, hδ⟩ := hs.exists_discr_order h hφ hsrc e
  set T : (Σ j, Fin (n j)) → ℂ → H.Surface := fun a η => u (sheet n Φ a η)
  have hiso : ∀ b, V b = 0 → ∀ᶠ p in 𝓝[≠] b, V p ≠ 0 := fun b hb => by
    filter_upwards [nhdsWithin_le_nhds
      ((hV.finite_zeros.subset (sdiff_subset (t := {b}))).isClosed.isOpen_compl.mem_nhds
        fun hh => hh.2 rfl), self_mem_nhdsWithin] with p hp hne h0
    exact hp ⟨h0, hne⟩
  -- one sheet and one zero
  have hl : ∀ a, ∀ b ∈ Zs, ∃ l : ℤ, HasOrder (fun η => φ b - φ (T a η)) 0 l ∧
      (u (q a.1) ≠ b → l = 0) := by
    intro a b hb
    by_cases he : u (q a.1) = b
    · have hcur := hs.isSurfaceCurveOn_sheet a
      have hb' : b ∉ H.alphaSet ∪ H.betaSet := fun hmem =>
        hV.ne_zero hmem ((hZs b).1 hb).2 ((hZs b).1 hb).1
      have hne : ¬ (fun η => T a η) =ᶠ[𝓝 0] fun _ => b := by
        intro heq
        obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (heq.and
          ((continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually
            (eventually_lt_nhds (lt_min hs.r_pos one_pos))))
        have hmem : ∀ t ∈ Ioo (0 : ℝ) ε, T a t = b ∧ ‖(t : ℂ)‖ < min r 1 := fun t ht =>
          hε' (by simpa [abs_of_pos ht.1] using ht.2)
        refine ((Ioo_infinite hε).image (f := fun t : ℝ => sheet n Φ a t) ?_)
          ((h.finite_fibre hJ hb').subset ?_)
        · intro t ht t' ht' e'
          obtain ⟨-, -, hv⟩ := hs.sheet_spec a (hmem t ht).2
          obtain ⟨-, -, hv'⟩ := hs.sheet_spec a (hmem t' ht').2
          rw [show sheet n Φ a t = sheet n Φ a t' from e', hv'] at hv
          have h1 : t' ^ M = t ^ M := by exact_mod_cast add_left_cancel hv
          exact ((pow_left_inj₀ ht'.1.le ht.1.le hM.ne').1 h1).symm
        · rintro _ ⟨t, ht, rfl⟩
          exact (hmem t ht).1
      obtain ⟨m, -, hord, -⟩ := exists_hasOrder_difference hcur (isSurfaceCurveOn_const hcur b)
        (mem_ball_self (lt_min hs.r_pos one_pos)) (by simp only [hs.sheet_zero, he]) hne
      exact ⟨m, hord φ hφ (by simp only [hs.sheet_zero]; exact hsrc _), fun hne' => absurd he hne'⟩
    · refine ⟨0, hasOrder_zero_of_ne ?_ ?_, fun _ => rfl⟩
      · filter_upwards [hs.eventually_chart hsrc a] with η hη
        exact continuousAt_const.sub
          ((φ.continuousAt hη.2).comp (f := fun η => u (sheet n Φ a η)) hη.1)
      · simp only [T, hs.sheet_zero]
        exact fun e' => he (φ.injOn (hsrc _) (hφs (Or.inl hb)) (sub_eq_zero.1 e').symm)
  choose! l hl hl0 using hl
  -- the field at one sheet
  have hfield : ∀ a, HasOrder (fun η => component V φ (T a η)) 0
      (∑ b ∈ Zs, fieldDegree V b * l a b) := by
    intro a
    have hcont : ContinuousAt (fun η => T a η) 0 :=
      (hs.eventually_chart hsrc a).self_of_nhds.1
    by_cases hz : V (u (q a.1)) = 0
    · have hp : u (q a.1) ≠ H.puncture := fun e' =>
        (hs.value a.1 _ (hs.centre a.1).1).1 (Or.inr ((h.eq_puncture_iff _).1 e'))
      have hb := (hZs _).2 ⟨hz, hp⟩
      rw [Finset.sum_eq_single (u (q a.1))
        (fun b hb' hne => by rw [hl0 a b hb' hne.symm, mul_zero]) fun hn => absurd hb hn]
      refine hasOrder_component_comp hV.continuous (hiso _ hz) hφ (hsrc _) hcont
        (by simp only [T, hs.sheet_zero]) ?_
      exact ((hl a _ hb).const_mul (neg_ne_zero.2 one_ne_zero)).congr
        (Eventually.of_forall fun η => by ring)
    · rw [Finset.sum_eq_zero fun b hb => by
        rw [hl0 a b hb fun e' => hz (e' ▸ ((hZs b).1 hb).1), mul_zero]]
      refine hasOrder_zero_of_ne ?_ ?_
      · filter_upwards [hs.eventually_chart hsrc a] with η hη
        exact ((hV.continuous φ hφ).continuousAt (φ.open_source.mem_nhds hη.2)).comp
          (f := fun η => u (sheet n Φ a η)) hη.1
      · simp only [T, hs.sheet_zero]
        exact component_ne_zero hφ (hsrc _) hz
  -- the local functions near the point
  set z : ℂ → ℂ := fun η => stripMap (c + η ^ M)
  have hz0 : z 0 = stripMap c := by simp [z, zero_pow hM.ne']
  have hzc : ∀ᶠ η in 𝓝 (0 : ℂ), ContinuousAt z η ∧ z η ∈ ball (0 : ℂ) 1 := by
    have ht : Tendsto (fun η : ℂ => c + η ^ M) (𝓝 0) (𝓝 c) := by
      have : Continuous fun η : ℂ => c + η ^ M := by fun_prop
      simpa [zero_pow hM.ne'] using this.tendsto 0
    filter_upwards [ht.eventually (eventually_mem_set.2
      ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hc))] with η hη
    exact ⟨(hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hη.1.le hη.2.le)).continuousAt.comp
      (f := fun η : ℂ => c + η ^ M) (by fun_prop), mem_ball_zero_iff.2 (norm_stripMap_lt hη.1 hη.2)⟩
  have hev : ∀ᶠ η in 𝓝 (0 : ℂ), diskExtension w (z η) =
      SymmetricProductSpace.mk (fun i => T (e i) η) ∧ (ContinuousAt z η ∧ z η ∈ ball (0 : ℂ) 1) ∧
        ∀ a, T a η ∈ φ.source :=
    (hs.eventually_points hw hc e).and (hzc.and
      (eventually_all.2 fun a => (hs.eventually_chart hsrc a).mono fun η hη => hη.2))
  have hunit : ∀ {e' : ℕ} {g' : ℂ → SymmetricProductSpace H.Surface e'} {sf : ℂ → ℂ},
      (∀ η, diskExtension w (z η) = SymmetricProductSpace.mk (fun i => T (e i) η) →
        (∀ a, T a η ∈ φ.source) →
        z η ∈ chartDomain (diskExtension w) g' ⟨φ, hφ⟩) →
      (∀ a ∈ closedBall (0 : ℂ) 1, a ∈ chartDomain (diskExtension w) g' ⟨φ, hφ⟩ →
        ContinuousWithinAt sf (closedBall 0 1) a ∧ sf a ≠ 0) →
      HasOrder (fun η => sf (z η)) 0 0 := by
    intro e' g' sf hdom hsf
    refine hasOrder_zero_of_ne ?_ ?_
    · filter_upwards [hev] with η ⟨h1, ⟨h2, h3⟩, h4⟩
      exact ((hsf _ (ball_subset_closedBall h3) (hdom η h1 h4)).1.continuousAt
        (closedBall_mem_nhds_of_mem h3)).comp h2
    · obtain ⟨h1, ⟨-, h3⟩, h4⟩ := hev.self_of_nhds
      exact (hsf _ (ball_subset_closedBall h3) (hdom 0 h1 h4)).2
  have hpts : ∀ η, diskExtension w (z η) = SymmetricProductSpace.mk (fun i => T (e i) η) →
      (∀ a, T a η ∈ φ.source) → ∀ p ∈ points (diskExtension w (z η)), p ∈ φ.source := by
    intro η h1 h2 p hp
    rw [h1] at hp
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    exact h2 _
  -- the resultants
  have hres : ∀ b ∈ Zs, ∃ P : ℤ, HasOrder (Fb b) (stripMap c) P ∧ ∑ a, l a b = M * P := by
    intro b hb
    obtain ⟨sb, hsb, -, hFbs⟩ := hFb b hb
    have hdom : ∀ η, diskExtension w (z η) = SymmetricProductSpace.mk (fun i => T (e i) η) →
        (∀ a, T a η ∈ φ.source) →
        z η ∈ chartDomain (diskExtension w)
          (fun _ => SymmetricProductSpace.mk fun _ : Fin 1 => b) ⟨φ, hφ⟩ := fun η h1 h2 =>
      ⟨hpts η h1 h2, fun p hp => by obtain ⟨i, rfl⟩ := mem_points_mk.1 hp; exact hφs (Or.inl hb)⟩
    have hprod := hasOrder_prod Finset.univ (a := (0 : ℂ))
      (G := fun i η => φ b - φ (T (e i) η)) (m := fun i => l (e i) b) fun i _ => hl (e i) b hb
    rw [Equiv.sum_comp e (fun a => l a b)] at hprod
    have hall := (hunit hdom (hsb ⟨φ, hφ⟩)).mul hprod
    rw [zero_add] at hall
    refine exists_order_of_pullback hc (hFbc b hb) hM (hall.congr ?_)
    filter_upwards [nhdsWithin_le_nhds hev] with η ⟨h1, ⟨_, h3⟩, h4⟩
    show Fb b (z η) = _
    rw [hFbs _ _ (ball_subset_closedBall h3) (hdom η h1 h4)]
    simp only [h1, resultant, pairProd_mk, Fin.prod_univ_one]
  choose! P hP hPl using hres
  -- the self-incidence
  obtain ⟨sR, hsR, -, hFRs⟩ := hFR
  have hdom : ∀ η, diskExtension w (z η) = SymmetricProductSpace.mk (fun i => T (e i) η) →
      (∀ a, T a η ∈ φ.source) →
      z η ∈ chartDomain (diskExtension w) (diskExtension w) ⟨φ, hφ⟩ := fun η h1 h2 =>
    ⟨hpts η h1 h2, hpts η h1 h2⟩
  have hfp := hasOrder_prod Finset.univ (a := (0 : ℂ))
    (G := fun i η => component V φ (T (e i) η))
    (m := fun i => ∑ b ∈ Zs, fieldDegree V b * l (e i) b) fun i _ => hfield (e i)
  rw [Equiv.sum_comp e (fun a => ∑ b ∈ Zs, fieldDegree V b * l a b), Finset.sum_comm] at hfp
  have hall := (hunit hdom (hsR ⟨φ, hφ⟩)).mul (hD.mul hfp)
  rw [zero_add] at hall
  obtain ⟨Q, hQ, hQm⟩ := exists_order_of_pullback hc hFRc hM (hall.congr (by
    filter_upwards [nhdsWithin_le_nhds hev] with η ⟨h1, ⟨_, h3⟩, h4⟩
    show FR (z η) = _
    rw [hFRs _ _ (ball_subset_closedBall h3) (hdom η h1 h4)]
    simp only [h1, selfIncidence, fieldProd, pointsProd_mk]
    rfl))
  refine ⟨δ, P, hP, ?_, hδ⟩
  have hsum : ∑ b ∈ Zs, ∑ a, fieldDegree V b * l a b = M * ∑ b ∈ Zs, fieldDegree V b * P b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← Finset.mul_sum, hPl b hb]
    ring
  rw [hsum, hs.sum_pred, Nat.cast_mul, ← mul_add] at hQm
  rwa [← mul_left_cancel₀ (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0) hQm] at hQ

end BorderedFloer.Strips.Adjunction
