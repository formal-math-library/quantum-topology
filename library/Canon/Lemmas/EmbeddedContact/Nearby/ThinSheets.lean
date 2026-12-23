/-
Cylinders in the limit of holomorphic curves give an inequality for winding numbers.
-/
import Canon.Lemmas.EmbeddedContact.Ends.ReversedLoops
import Canon.Lemmas.EmbeddedContact.Ends.WindingFamilies
import Canon.Lemmas.EmbeddedContact.Nearby.NearSheets
import Canon.Lemmas.EmbeddedContact.Nearby.Strips
import Canon.Lemmas.EmbeddedContact.Nearby.TurnedCharts
import Canon.Lemmas.EmbeddedContact.SheetedEnd.CommonHeights
import Canon.Lemmas.EmbeddedContact.SheetedEnd.RotationBound
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentPoints
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderEnds

/-!
# Cylinders in the limit of holomorphic curves

Holomorphic curves of nearby structures tend to a curve and some cylinders. Near the closed orbit of
a cylinder they have long thin sheets, which turn round the orbit more often as the height grows.
With the values of the limit they turn round it at most as often as the rotation number allows, for
large heights and for large negative ones.

## Main results

* `EmbeddedContact.TendstoCurrent.add_le_floor_add_floor`
-/

open Filter Function Manifold3 Metric Set Topology FarFloer.Taubes EmbeddedContact.Ends
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

section Windings

variable {f b q : ℝ → ℂ} {W κ : ℤ}

/-- The winding number of a product of a loop near `f` and the loop `b`. -/
theorem Ends.HasWinding.add_of_norm_div_sub_lt (hf : HasWinding f 1 W) (hfc : Continuous f)
    (hfp : Periodic f 1) (hb : HasWinding b 1 κ) (hbc : Continuous b) (hbp : Periodic b 1)
    (hq : Continuous q) (hqp : Periodic q 1) (h : ∀ t, ‖q t / b t - f t‖ < ‖f t‖) :
    HasWinding q 1 (W + κ) := by
  have h1 : HasWinding (fun t => q t / b t) 1 W :=
    hf.of_norm_sub_lt hfc hfp.eq (hq.div hbc hb.1)
      (by rw [show q 1 = q 0 from hqp.eq, show b 1 = b 0 from hbp.eq]) (r := 1) (by simpa using h)
  have h2 := HasWinding.prod (f := ![fun t => q t / b t, b]) (k := ![W, κ])
    (Fin.forall_fin_two.2 ⟨h1, hb⟩)
  simpa [div_mul_cancel₀ _ (hb.1 _)] using h2

end Windings

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N : Set M →₀ ℕ} {𝒟 : Set (ℝ × M) →₀ ℕ}
  {v : ℕ → Parametrisation M} {u : Parametrisation M} {C U : Set M} {σ : ℤˣ} {θ : ℝ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {K' : ℕ → ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ' : ℕ → ℝ × ℝ × ℂ → ℝ × M}
  {s₀ s₀' : ℝ} {n n' k : ℕ} {y : ℝ × ℝ → Fin n → ℂ} {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}
  {w : ℝ × ℝ → Fin n' → ℂ} {w' : ℝ × ℝ → Fin n' → ℝ × ℝ →L[ℝ] ℂ} {W W' : ℤ}

/-- **At large heights** the values of the limit and the thin sheets turn round the orbit at most as
often as the rotation number allows. -/
theorem TendstoCurrent.eventually_add_le_floor (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hJ : IsCompatibleStructure α J) (hs : IsNearSequence o α J L α' X')
    (h : TendstoCurrent α J α' X' v P N 𝒟) (hΦ : TendstoChart α J σ C θ U K Φ α' X' K' Φ')
    (hU : ∀ C' ∈ (P + N).support, C' ≠ C → Disjoint (closure U) C') (hy : IsSheeted K s₀ y y')
    (hμ : HasValues (fun p => currentWeight 𝒟 (Φ p)) (Ioi s₀) 1 y k)
    (hW : ∀ᶠ s in atTop, HasWinding (fun t => ∏ i, y (s, t) i) 1 W) :
    ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ m in atTop, ∃ E : Set ℝ, E.Countable ∧
      ∀ s ∈ Ioo S (S + 1), s ∉ E → ∀ (j : ℕ) (x : ℝ → Fin j → ℂ) (κ : ℤ),
        (∀ t, Injective (x t) ∧ {z | ‖z‖ < r ∧ Φ' m (s, t, z) ∈ (v m).image} = range (x t)) →
        Continuous (fun t => ∏ i, x t i) → Periodic (fun t => ∏ i, x t i) 1 →
        HasWinding (fun t => ∏ i, x t i) 1 κ → W + κ ≤ ⌊(n + k : ℕ) * θ⌋ := by
  obtain ⟨S₁, hS₁⟩ := hy.exists_forall_injective hΦ.toIsFibredTube (hΦ.isNondegenerateTube n)
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.1 hW
  obtain ⟨S₃, hS₃⟩ := h.exists_forall_isSheeted he hs hΦ hU
  have h1 := hy.tendsto_zero.norm
  rw [norm_zero] at h1
  obtain ⟨S₄, hS₄⟩ := eventually_comap_fst.1 (h1.eventually_lt_const one_half_pos)
  filter_upwards [eventually_gt_atTop S₁, eventually_ge_atTop S₂, eventually_gt_atTop S₃,
    eventually_gt_atTop S₄, eventually_gt_atTop s₀] with S h1 h2 h3 h4 h5
  have hT : Icc S (S + 1) ⊆ Ioi s₀ := fun s hs => h5.trans_le hs.1
  have hyc {x : ℝ × ℝ} (hx : S ≤ x.1) : ContinuousAt (fun x => ∏ i, y x i) x :=
    hy.toIsSheetedOn.continuousAt_comp (h5.trans_le hx) (hS₁ x (h1.trans_le hx))
      (F := fun v => ∏ i, v i) (by fun_prop) fun σ v => Equiv.prod_comp σ v
  have hy1 {x : ℝ × ℝ} (hx : S ≤ x.1) (i : Fin n) : ‖y x i‖ < 1 / 2 :=
    (norm_le_pi_norm (y x) i).trans_lt (hS₄ x (h4.trans_le hx))
  -- the values keep a distance from the orbit
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, ∀ x : ℝ × ℝ, x.1 ∈ Icc S (S + 1) → ∀ i, c ≤ ‖y x i‖ := by
    obtain ⟨c, hc0, hc⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le' (a := 0)
      (s := Icc S (S + 1) ×ˢ Icc (0 : ℝ) 1) (f := fun x => ‖∏ i, y x i‖)
      (fun x hx => (hyc hx.1.1).norm.continuousWithinAt)
      fun x hx => norm_pos_iff.2 ((hS₂ x.1 (h2.trans hx.1.1)).1 x.2)
    refine ⟨c, hc0, fun x hx i => ?_⟩
    obtain ⟨t, ht, h6⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => y (x.1, t))
      (fun t => (hy.map_add_one x.1 t).1) one_pos x.2
    refine (hc (x.1, t) ⟨hx, Ico_subset_Icc_self ht⟩).trans ?_
    simp only [← h6, Prod.mk.eta, norm_prod]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
      fun j _ => (hy1 hx.1 j).le.trans (by norm_num))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hc0 one_half_pos)] with r hr
  have hr1 := hr.2.trans_le (min_le_left _ _)
  have hr2 := hr.2.trans_le (min_le_right _ _)
  have hF := h.eventually_exists_equiv hα he hJ hs hΦ isOpen_Ioi hy.toIsSheetedOn hμ isCompact_Icc
    hT (r₀ := r) (r := 1 / 2) (fun _ => hr.1) (by norm_num) (by norm_num)
    (fun x hx => ⟨hS₁ x (h1.trans_le hx.1), fun i => ⟨hr1.trans_le (hc x hx i), hy1 hx.1 i⟩⟩)
    (F := fun v => ∏ i, v i) (by fun_prop) (fun σ v => Equiv.prod_comp σ v)
    fun x hx => (hS₂ x.1 (h2.trans hx.1)).1 x.2
  filter_upwards [hS₃, hF] with m ⟨l, Y, Y', hY, hYv⟩ hF
  have hF := hF l Y Y' (Ioi S₃) isOpen_Ioi hY.toIsSheetedOn
    fun x hx => hasValues_of_eq_range hYv x hx
  refine ⟨_, hY.countable_singular.image Prod.fst, fun s hs hsE j x κ hx hxc hxp hκ => ?_⟩
  have hsT := Ioo_subset_Icc_self hs
  have hs3 : S₃ < s := h3.trans hs.1
  have hYi (t : ℝ) : Injective (Y (s, t)) := by
    by_contra hi
    exact hsE ⟨(s, t), ⟨hs3, hi⟩, rfl⟩
  obtain rfl : l = n + k := by
    obtain ⟨e, -⟩ := hF (s, 0) hsT hs3 (hYi 0)
    simpa using (Fintype.card_congr e).symm
  have hline (t : ℝ) : ContinuousAt (fun t : ℝ => (s, t)) t := by fun_prop
  refine hY.winding_prod_le_floor (hΦ.forall_isFibredChart m).toIsFibredTube
    (hΦ.forall_isNondegenerateTube m _) (hΦ.forall_hasRotation m) hs3
    ((hS₂ s (h2.trans hs.1.le)).add_of_norm_div_sub_lt
      (continuous_iff_continuousAt.2 fun t => (hyc hs.1.le).comp (f := fun t => (s, t)) (hline t))
      (fun t => by simp only [(hy.map_add_one s t).1]) hκ hxc hxp
      (continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (f := fun t => (s, t))
        (hY.toIsSheetedOn.continuousAt_comp (x := (s, t)) hs3 (hYi t) (F := fun v => ∏ i, v i)
          (by fun_prop) fun σ v => Equiv.prod_comp σ v) (hline t))
      (fun t => by simp only [(hY.map_add_one s t).1]) fun t => ?_)
  obtain ⟨e, he1, he2, he3⟩ := hF (s, t) hsT hs3 (hYi t)
  -- the small values
  have h6 : range (fun i => Y (s, t) (e (.inr i))) = range (x t) := by
    rw [← (hx t).2]
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨he2 i, ((hYv (s, t) hs3).superset (mem_range_self _)).2⟩
    · rintro ⟨hz, hzv⟩
      obtain ⟨i, rfl⟩ := (hYv (s, t) hs3).subset ⟨hz.trans hr2, hzv⟩
      obtain ⟨i | i, rfl⟩ := e.surjective i
      · exact absurd hz (he1 i).not_gt
      · exact mem_range_self i
  have h7 : ∏ i, Y (s, t) (e (.inr i)) = ∏ i, x t i := by
    rw [← finprod_eq_prod_of_fintype, ← finprod_eq_prod_of_fintype,
      ← finprod_mem_range (g := x t) (hx t).1 (f := fun z => z), ← h6,
      finprod_mem_range (f := fun z => z)]
    exact (hYi t).comp (e.injective.comp Sum.inr_injective)
  have h8 : ∏ i, Y (s, t) i = (∏ i, Y (s, t) (e (.inl i))) * ∏ i, x t i := by
    rw [← e.prod_comp, Fintype.prod_sum_type, h7]
  rw [h8, mul_div_cancel_right₀ _ (hκ.1 t)]
  exact he3

/-- The closed orbits of the cylinders in a current are among its ends. -/
theorem IsTamedCurrent.mem_support {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hα : IsContactForm o α) (hX : IsTamedStructure α X) (h : IsTamedCurrent α X P N 𝒟)
    (hC : C ∈ reebOrbits α) (hC𝒟 : 𝒟 (univ ×ˢ C) ≠ 0) : C ∈ P.support := by
  obtain ⟨u, P', N', hu, rfl, -⟩ := h
  let i : ↥𝒟.support := ⟨_, Finsupp.mem_support_iff.2 hC𝒟⟩
  have h1 := ((hu i).2.2.unique ((hu i).1.hasEnds_of_image_eq hα hX hC (hu i).2.1)).1
  rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
  refine (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, ?_⟩).ne'
  rw [h1, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  exact hC𝒟.bot_lt

section Limit

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  (h : TendstoCurrent α J α' X' v P N 𝒟) (hu𝒟 : 𝒟 u.image = 1)
  (hd : ∀ S ∈ 𝒟.support, S = u.image ∨ ∃ C ∈ reebOrbits α, S = univ ×ˢ C ∧ Disjoint S u.image)
  (hΦ : TendstoChart α J σ C θ U K Φ α' X' K' Φ')
  (hU : ∀ C' ∈ (P + N).support, C' ≠ C → Disjoint (closure U) C')
  (hCu : Disjoint (univ ×ˢ C) u.image)
include hα hJ h hu𝒟 hd hΦ hU hCu

/-- **The limit near the orbit of a cylinder** consists of the curve and the cylinder. -/
theorem TendstoCurrent.currentWeight_eq {p : ℝ × ℝ × ℂ} (hp : ‖p.2.2‖ < 1) :
    currentWeight 𝒟 (Φ p) =
      currentWeight (.single u.image 1) (Φ p) + if p.2.2 = 0 then 𝒟 (univ ×ˢ C) else 0 := by
  classical
  obtain ⟨γ, T, hγ, hC, hΦγ, -⟩ := hΦ.exists_isReebOrbit
  have hCo : C ∈ reebOrbits α := ⟨γ, T, hγ, hC⟩
  have hσT : ((σ : ℤ) : ℝ) * T ≠ 0 := mul_ne_zero (by exact_mod_cast σ.ne_zero) hγ.1.ne'
  have hpC : (Φ p).2 ∈ C ↔ p.2.2 = 0 := by
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · obtain ⟨t, ht⟩ := hC.superset h1
      obtain ⟨k, hk⟩ := hΦ.exists_eq_add ((Φ p).1 / ((σ : ℤ) * T), t / ((σ : ℤ) * T), 0) p (by simp)
        hp (by rw [hΦγ, mul_div_cancel₀ _ hσT, mul_div_cancel₀ _ hσT, ht])
      simpa using congrArg (fun q => q.2.2) hk
    · rw [show p = (p.1, p.2.1, 0) from Prod.ext rfl (Prod.ext rfl h1), hΦγ, ← hC]
      exact mem_range_self _
  have h1 : currentWeight (.single u.image 1) (Φ p) = if Φ p ∈ u.image then 1 else 0 := by
    rw [currentWeight_eq_ite (S := u.image) fun S hS _ => ?_, Finsupp.single_eq_same]
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hS)
  by_cases hp0 : p.2.2 = 0
  · have hpu : Φ p ∉ u.image := disjoint_left.1 hCu ⟨mem_univ _, hpC.2 hp0⟩
    rw [h1, if_neg hpu, zero_add, if_pos hp0, currentWeight_eq_ite (S := univ ×ˢ C)
      fun S hS hpS => ?_, if_pos ⟨mem_univ _, hpC.2 hp0⟩]
    obtain rfl | ⟨C', hC', rfl, -⟩ := hd S hS
    · exact absurd hpS hpu
    · rw [eq_of_mem_reebOrbits hα hC' hCo hpS.2 (hpC.2 hp0)]
  · rw [h1, if_neg hp0, add_zero, currentWeight_eq_ite (S := u.image) fun S hS hpS => ?_, hu𝒟]
    obtain rfl | ⟨C', hC', rfl, -⟩ := hd S hS
    · rfl
    · obtain ⟨c, -, hc⟩ := h.exists_isBrokenLimit
      refine absurd hpS.2 (disjoint_left.1 (hU C' (Finsupp.support_mono le_self_add
        ((hc.isTamedCurrent 0).mem_support hα (isTamedStructure_complexStructure hα hJ) hC'
          (Finsupp.mem_support_iff.1 hS))) fun h2 => hp0 (hpC.1 (h2 ▸ hpS.2)))
        (subset_closure (hΦ.mem p hp).1))

/-- **The values of the limit** near the orbit of a cylinder. -/
theorem TendstoCurrent.hasValues
    (hyu : ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ Φ (x.1, x.2, z) ∈ u.image} = range (y x)) :
    HasValues (fun p => currentWeight 𝒟 (Φ p)) (Ioi s₀) 1 y (𝒟 (univ ×ˢ C)) := by
  refine fun x hx hi => ⟨(hasValues_of_eq_range hyu x hx hi).1, fun z hz => ?_⟩
  have h1 := (hasValues_of_eq_range hyu x hx hi).2 z hz
  rw [ite_self, add_zero] at h1
  exact (h.currentWeight_eq hα hJ hu𝒟 hd hΦ hU hCu hz).trans (by rw [← h1])

/-- At bounded heights the curves are near the orbit of a cylinder or keep a distance from it. -/
theorem TendstoCurrent.eventually_forall_norm_le (hu : IsClosed u.image) (a : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ m in atTop, ∀ s ∈ Icc (-a) a, ∀ (t : ℝ) (z : ℂ), ‖z‖ < r →
      Φ' m (s, t, z) ∈ (v m).image → ‖z‖ ≤ r / 2 := by
  obtain ⟨γ, T, hγ, hC, hΦγ, -⟩ := hΦ.exists_isReebOrbit
  have h1 : ∀ᶠ z : ℂ in 𝓝 0, ∀ x ∈ Icc (-a) a ×ˢ Icc (0 : ℝ) 1, Φ (x.1, x.2, z) ∉ u.image := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun z x => Φ (x.1, x.2, z) ∉ u.image) fun x _ => ?_
    have h2 : ContinuousAt (fun q : ℂ × ℝ × ℝ => Φ (q.2.1, q.2.2, q.1)) (0, x) :=
      (hΦ.contMDiff.continuous.comp (by fun_prop)).continuousAt
    refine h2.eventually_mem (hu.isOpen_compl.mem_nhds (disjoint_left.1 hCu ⟨mem_univ _, ?_⟩))
    rw [hΦγ, ← hC]
    exact mem_range_self _
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos)] with r hr
  have hrε := hr.2.trans_le (min_le_left _ _)
  have hr1 := hr.2.trans_le (min_le_right _ _)
  have hA : IsCompact (closedBall (0 : ℂ) r ∩ {z | r / 2 ≤ ‖z‖}) :=
    (isCompact_closedBall 0 r).inter_right (isClosed_le continuous_const continuous_norm)
  have h2 := eventually_forall_of_isCompact (l := atTop)
    ((isCompact_Icc (a := -a) (b := a)).prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hA))
    (P := fun q : ℕ × ℝ × ℝ × ℂ => Φ' q.1 q.2 ∉ (v q.1).image) fun p hp => by
      have hp2 : ‖p.2.2‖ ≤ r := mem_closedBall_zero_iff.1 hp.2.2.1
      have hp0 : p.2.2 ≠ 0 := norm_pos_iff.1 ((half_pos hr.1).trans_le hp.2.2.2)
      refine h.eventually_notMem_image hα hΦ (hp2.trans_lt hr1) ?_
      rw [h.currentWeight_eq hα hJ hu𝒟 hd hΦ hU hCu (hp2.trans_lt hr1), if_neg hp0, add_zero]
      by_contra h3
      obtain ⟨S, hS, hpS⟩ := currentWeight_ne_zero_iff.1 h3
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hS)] at hpS
      exact h1 _ (mem_ball_zero_iff.2 (hp2.trans_lt hrε)) (p.1, p.2.1) ⟨hp.1, hp.2.1⟩ hpS
  filter_upwards [h2] with m hm s hs t z hz hzv
  by_contra! hz'
  obtain ⟨t', ht', h3⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => Φ' m (s, t, z))
    (fun t => by simpa using (hΦ.forall_isFibredChart m).map_add_one (s, t, z)) one_pos t
  exact hm (s, t', z) ⟨hs, Ico_subset_Icc_self ht', mem_closedBall_zero_iff.2 hz.le, hz'.le⟩
    (h3 ▸ hzv)

end Limit

/-- **Cylinders in the limit** of curves give an inequality for the windings of the other
component. -/
theorem TendstoCurrent.add_le_floor_add_floor (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hJ : IsCompatibleStructure α J) (hs : IsNearSequence o α J L α' X')
    (h : TendstoCurrent α J α' X' v P N 𝒟) (hu : u.IsCurve α J) (hu𝒟 : 𝒟 u.image = 1)
    (hd : ∀ S ∈ 𝒟.support, S = u.image ∨ ∃ C ∈ reebOrbits α, S = univ ×ˢ C ∧ Disjoint S u.image)
    (hΦ : TendstoChart α J 1 C θ U K Φ α' X' K' Φ')
    (hU : ∀ C' ∈ (P + N).support, C' ≠ C → Disjoint (closure U) C') (hC : 𝒟 (univ ×ˢ C) ≠ 0)
    (hy : IsSheeted K s₀ y y')
    (hyu : ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ Φ (x.1, x.2, z) ∈ u.image} = range (y x))
    (hw : IsSheeted (pulledBack (-1) K) s₀' w w')
    (hwu : ∀ x : ℝ × ℝ, s₀' < x.1 → {z | ‖z‖ < 1 ∧ Φ (-x.1, -x.2, z) ∈ u.image} = range (w x))
    (hW : ∀ᶠ s in atTop, HasWinding (fun t => ∏ i, y (s, t) i) 1 W)
    (hW' : ∀ᶠ s in atTop, HasWinding (fun t => ∏ i, w (s, t) i) 1 W') :
    W + W' ≤ ⌊(n + 𝒟 (univ ×ˢ C) : ℕ) * θ⌋ + ⌊(n' + 𝒟 (univ ×ˢ C) : ℕ) * -θ⌋ := by
  have hut := hu.isTamedCurve hα hJ
  have hcl := hut.isClosed_image hα
  obtain ⟨γ, T, hγ, hCγ, hΦγ, -⟩ := hΦ.exists_isReebOrbit
  have hCo : C ∈ reebOrbits α := ⟨γ, T, hγ, hCγ⟩
  have hCu : Disjoint (univ ×ˢ C) u.image := by
    obtain h1 | ⟨-, -, -, h1⟩ := hd _ (Finsupp.mem_support_iff.2 hC)
    swap
    · exact h1
    obtain ⟨s, h2, h3⟩ := (hW.and (eventually_gt_atTop s₀)).exists
    have h4 : Φ (s, 0, 0) ∈ u.image := by
      rw [← h1, hΦγ, ← hCγ]
      exact ⟨mem_univ _, mem_range_self _⟩
    obtain ⟨i, hi⟩ := (hyu (s, 0) h3).subset ⟨by simp, h4⟩
    exact absurd (Finset.prod_eq_zero (Finset.mem_univ i) hi) (h2.1 0)
  have h1 := h.eventually_add_le_floor hα he hJ hs hΦ hU hy
    (h.hasValues hα hJ hu𝒟 hd hΦ hU hCu hyu) hW
  have h2 := h.eventually_add_le_floor hα he hJ hs hΦ.turn hU hw
    (h.hasValues hα hJ hu𝒟 hd hΦ.turn hU hCu hwu) hW'
  obtain ⟨S, h1, h2, hS⟩ := (h1.and (h2.and (eventually_gt_atTop 0))).exists
  obtain ⟨r, ⟨h1, h2, h3⟩, hr0, hr1⟩ := ((h1.and (h2.and (h.eventually_forall_norm_le hα hJ hu𝒟 hd
    hΦ hU hCu hcl (S + 1)))).and (Ioo_mem_nhdsGT one_pos)).exists
  -- the curves are not the cylinder
  have h4 : ∀ᶠ m in atTop, (v m).image ≠ univ ×ˢ C := by
    obtain ⟨c, hc, hc𝒟⟩ := h.exists_isBrokenLimit
    obtain ⟨z, hz, -⟩ := hut.2.2.2.2.2.2.2
    have hzu : u.map z ∈ u.image := mem_image_of_mem _ hz
    have h5 := (hc𝒟.isTamedCurrent 0).eventually_exists_mem hα
      (isTamedStructure_complexStructure hα hJ) he (fun n => (hc n).2) (hc𝒟.tendstoCurve 0)
      (currentWeight_ne_zero_iff.2 ⟨_, Finsupp.mem_support_iff.2 (hu𝒟.trans_ne one_ne_zero), hzu⟩)
      ((isClosed_univ.prod (isCompact_of_mem_reebOrbits hα hCo).isClosed).isOpen_compl.mem_nhds
        (disjoint_right.1 hCu hzu))
    refine h5.mono fun m ⟨p, hp, hpv⟩ h6 => hp ?_
    simpa [raise, h6] using hpv
  obtain ⟨m, ⟨E, hE, h1⟩, ⟨E', hE', h2⟩, h3, h4⟩ := (h1.and (h2.and (h3.and h4))).exists
  -- the thin sheets
  obtain ⟨μ, hμ, hμv⟩ := (h.isTamedCurve m).exists_isWeightedCurve (hs.isContactForm m) he
    (hs.isTamedStructure m)
  have hμv' (p : ℝ × M) : μ p ≠ 0 ↔ p ∈ (v m).image := Set.ext_iff.1 hμv p
  have hΦm := hΦ.forall_isFibredChart m
  obtain ⟨j, x, x', hx, hxv, -⟩ := hμ.exists_isSheetedOn hΦm isOpen_Ioo
    (S := Ioo (-(S + 1)) (S + 1)) isPreconnected_Ioo hr1.le fun s hs t z hz =>
      ⟨trivial, fun h5 => h3 s (Ioo_subset_Icc_self hs) t z hz ((hμv' _).1 h5)⟩
  simp only [hμv'] at hxv
  -- heights at which they are different and not zero
  let B : Set ℝ := Prod.fst '' {q : ℝ × ℝ | q.1 ∈ Ioo (-(S + 1)) (S + 1) ∧ ¬Injective (x q)} ∪
    {s | ∃ t, Φ' m (s, t, 0) ∈ (v m).image}
  have hB : B.Countable := (hx.countable_singular.image _).union
    (hΦm.countable_heights (hs.isContactForm m) (hs.isTamedStructure m) (h.isTamedCurve m) h4)
  have h5 (s : ℝ) (hs : s ∈ Ioo (-(S + 1)) (S + 1)) (hsB : s ∉ B) : (∀ t, Injective (x (s, t))) ∧
      Continuous (fun t => ∏ i, x (s, t) i) ∧ Periodic (fun t => ∏ i, x (s, t) i) 1 ∧
        ∃ κ, HasWinding (fun t => ∏ i, x (s, t) i) 1 κ := by
    have hi (t : ℝ) : Injective (x (s, t)) := by
      by_contra hi
      exact hsB (.inl ⟨(s, t), ⟨hs, hi⟩, rfl⟩)
    have hc : Continuous fun t => ∏ i, x (s, t) i :=
      continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (f := fun t => (s, t))
        (hx.continuousAt_comp (x := (s, t)) hs (hi t) (F := fun v => ∏ i, v i) (by fun_prop)
          fun σ v => Equiv.prod_comp σ v) (by fun_prop)
    have hp : Periodic (fun t => ∏ i, x (s, t) i) 1 := fun t => by
      simp only [(hx.map_add_one s t).1]
    refine ⟨hi, hc, hp, exists_hasWinding hc (fun t h0 => ?_) (by simpa using hp 0)⟩
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
    exact hsB (.inr ⟨t, hi ▸ ((hxv (s, t) hs).superset (mem_range_self i)).2⟩)
  obtain ⟨s₁, hs₁, h6⟩ := ((hE.union hB).dense_compl ℝ).exists_between (lt_add_one S)
  obtain ⟨s₂, hs₂, h7⟩ := ((hE'.union (hB.preimage neg_injective)).dense_compl ℝ).exists_between
    (lt_add_one S)
  have h6' : s₁ ∈ Ioo (-(S + 1)) (S + 1) := ⟨by linarith [h6.1], h6.2⟩
  have h7' : -s₂ ∈ Ioo (-(S + 1)) (S + 1) := ⟨by linarith [h7.2], by linarith [h7.1]⟩
  obtain ⟨hi₁, hc₁, hp₁, κ₁, hκ₁⟩ := h5 s₁ h6' fun h => hs₁ (.inr h)
  obtain ⟨hi₂, hc₂, hp₂, κ₂, hκ₂⟩ := h5 (-s₂) h7' fun h => hs₂ (.inr h)
  have h8 := h1 s₁ h6 (fun h => hs₁ (.inl h)) j (fun t => x (s₁, t)) κ₁
    (fun t => ⟨hi₁ t, hxv (s₁, t) h6'⟩) hc₁ hp₁ hκ₁
  have h9 := h2 s₂ h7 (fun h => hs₂ (.inl h)) j (fun t => x (-s₂, -t)) (-κ₂)
    (fun t => ⟨hi₂ (-t), hxv (-s₂, -t) h7'⟩) (hc₂.comp continuous_neg)
    (fun t => by simpa [sub_eq_add_neg, add_comm] using (hp₂ (-t - 1)).symm) (hκ₂.comp_neg hp₂)
  have h10 := hx.winding_prod_le hΦm.toIsFibredTube isOpen_Ioo (s₁ := -s₂) (s₂ := s₁)
    (fun s hs => ⟨h7'.1.trans_le hs.1, hs.2.trans_lt h6'.2⟩) (by linarith [h6.1, h7.1]) hκ₂ hκ₁
  omega

end EmbeddedContact
