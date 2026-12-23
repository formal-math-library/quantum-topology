/-
The turns of the sheet map along the connections of a slab flow.
-/
import Canon.KnotFloer.Proofs.Fibred.CoverSheet
import Canon.KnotFloer.Proofs.Fibred.JumpRelation
import Canon.KnotFloer.Proofs.Fibred.MiddleCount

/-!
# The turns of a slab flow

Let a side flow read as a slab over a sheet `ψ = 1`, with middle copies at the angles `± c`.  Each
zero has an angle outside the open middle band, a middle zero of index one that of the lower copy
and one of index two that of the upper.  An orbit off the middle fibres lifts to the complement of
the band, so joins these angles without a turn, and a middle fibre crosses the band, so turns
once: the turns are the middle weights.

## Main results

* `FarFloer.FibredDetection.cos_lt_cos_two_pi_iff`
* `FarFloer.FibredDetection.exists_isTurn_middleWeight`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FarFloer.FibredDetection

/-- The cosine exceeds that of `c ≤ π` exactly at the angles nearer than `c` to a full turn. -/
theorem cos_lt_cos_two_pi_iff {c : ℝ} (hc : c ∈ Ioo 0 π) {t : ℝ} :
    Real.cos c < Real.cos (2 * π * t) ↔ ∃ k : ℤ, |t - k| < c / (2 * π) := by
  have hπ := Real.pi_pos
  have hd : c / (2 * π) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith [hc.2]
  have key : ∀ k : ℤ, |t - k| ≤ 1 / 2 →
      (Real.cos c < Real.cos (2 * π * t) ↔ |t - k| < c / (2 * π)) := fun k hk => by
    rw [show Real.cos (2 * π * t) = Real.cos (2 * π * |t - k|) by
      rw [show 2 * π * |t - k| = |2 * π * (t - k)| by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)],
        Real.cos_abs, mul_sub, mul_comm (2 * π) (k : ℝ), Real.cos_sub_int_mul_two_pi],
      Real.strictAntiOn_cos.lt_iff_gt ⟨hc.1.le, hc.2.le⟩
        ⟨by positivity, by nlinarith [abs_nonneg (t - k)]⟩,
      lt_div_iff₀ (by positivity), mul_comm]
  refine ⟨fun h => ⟨round t, (key _ (abs_sub_round t)).1 h⟩, fun ⟨k, hk⟩ => ?_⟩
  exact (key k (hk.le.trans hd.le)).2 hk

/-- A continuous function that takes no value in a coset of the integers stays between two
neighbouring ones. -/
theorem exists_int_forall_mem_Ioo {θ : ℝ → ℝ} (hθ : Continuous θ) {r : ℝ}
    (h : ∀ u, ∀ k : ℤ, θ u ≠ k + r) : ∃ k : ℤ, ∀ u, θ u ∈ Ioo (k + r) (k + 1 + r) := by
  refine ⟨⌊θ 0 - r⌋, fun u => ?_⟩
  have h1 := Int.floor_le (θ 0 - r)
  have h2 := Int.lt_floor_add_one (θ 0 - r)
  set k := ⌊θ 0 - r⌋
  have hlo : (k : ℝ) + r < θ 0 := lt_of_le_of_ne (by linarith) (h 0 k).symm
  constructor
  · by_contra hle
    push Not at hle
    obtain ⟨v, hv⟩ := (isPreconnected_range hθ).Icc_subset (mem_range_self u) (mem_range_self 0)
      ⟨hle, hlo.le⟩
    exact h v k hv
  · by_contra hle
    push Not at hle
    obtain ⟨v, hv⟩ := (isPreconnected_range hθ).Icc_subset (mem_range_self 0) (mem_range_self u)
      (show (k : ℝ) + 1 + r ∈ Icc (θ 0) (θ u) from ⟨by linarith, hle⟩)
    exact h v (k + 1) (by push_cast; linarith [show θ v = k + 1 + r from hv])

/-- Two angles in an interval shorter than a turn with one value are equal. -/
theorem eq_of_exp_eq {l r t t' : ℝ} (hlr : r - l < 1) (ht : t ∈ Icc l r) (ht' : t' ∈ Icc l r)
    (h : Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * π * t' : ℝ) : ℂ) * Complex.I)) : t = t' :=
  eq_of_exp_turns_eq h (abs_lt.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩)

/-- Angles in an interval shorter than a turn whose values converge converge to an angle of the
interval with the limit as its value. -/
theorem exists_tendsto_of_exp {α : Type*} {F : Filter α} [F.NeBot] {g : α → ℝ} {l r : ℝ}
    (hlr : r - l < 1) (hg : ∀ x, g x ∈ Icc l r) {z : ℂ}
    (hz : Tendsto (fun x => Complex.exp (((2 * π * g x : ℝ) : ℂ) * Complex.I)) F (𝓝 z)) :
    ∃ t ∈ Icc l r, Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) = z ∧ Tendsto g F (𝓝 t) := by
  have hc : Continuous fun t : ℝ => Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hval : ∀ t, MapClusterPt t F g →
      Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) = z := fun t ht =>
    eq_of_nhds_neBot (NeBot.mono (ht.continuousAt_comp hc.continuousAt) (inf_le_inf_left _ hz))
  have hev : ∀ᶠ x in F, g x ∈ Icc l r := Eventually.of_forall hg
  obtain ⟨t, htI, ht⟩ := isCompact_Icc (f := F.map g) (le_principal_iff.2 hev)
  exact ⟨t, htI, hval t ht, isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hev
    fun t' ht'I ht' => eq_of_exp_eq hlr ht'I htI ((hval t' ht').trans (hval t ht).symm)⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}
  {Q : Piece N} {ψ : N → ℂ} {s : N → ℝ} {G : SheetFlow o Q.height s ψ}
  {F : SideFlow o Q.height s} {φ : ℝ → N → N}

omit [CompactSpace N] in
/-- A connection has a lifted orbit, on which the real part of the sheet map is the cosine of
the turns and to whose ends the values of the map converge. -/
theorem exists_lift_connection (hψ : Q.IsSheet ψ) (hφ : IsFlowOf φ F.field) {i j : Fin F.size}
    {p : N} (hp : p ∈ F.connection i j) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ u, (φ u p, θ u) ∈ sideCover Q.height ψ) ∧
      (∀ u, (ψ (φ u p)).re = Real.cos (2 * π * θ u)) ∧
      Tendsto (fun u => Complex.exp (((2 * π * θ u : ℝ) : ℂ) * Complex.I)) atBot
        (𝓝 (ψ (F.low i))) ∧
      Tendsto (fun u => Complex.exp (((2 * π * θ u : ℝ) : ℂ) * Complex.I)) atTop
        (𝓝 (ψ (F.high j))) := by
  have hn : ∀ x, 0 < Q.height x → ‖ψ x‖ = 1 := fun x hx => hψ.norm_eq_one x hx.le
  have hψc : Continuous ψ := hψ.contMDiff.continuous
  obtain ⟨hu, hul⟩ := (mem_unstableIn_iff F.contMDiff_field hφ).1 hp.1
  obtain ⟨hs, hsl⟩ := (mem_stableIn_iff F.contMDiff_field hφ).1 hp.2
  have hpos : ∀ u, 0 < Q.height (φ u p) := fun u => (le_total u 0).elim (hu u) (hs u)
  obtain ⟨t₀, ht₀⟩ := exists_mem_sideCover hn (hpos 0)
  obtain ⟨g, -, hg⟩ := exists_sideCover_lift hψc.continuousOn hn
    (⟨fun u => φ u p, hφ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
      C(ℝ, N)) hpos 0 ht₀
  have hmem : ∀ u, (φ u p, (g u).2) ∈ sideCover Q.height ψ := fun u => by
    rw [show (φ u p, (g u).2) = g u from Prod.ext (hg u).2.symm rfl]
    exact (hg u).1
  refine ⟨fun u => (g u).2, continuous_snd.comp g.continuous, hmem, fun u => ?_, ?_, ?_⟩
  · rw [(hmem u).2, Complex.exp_ofReal_mul_I_re]
  · exact ((hψc.tendsto _).comp hul).congr fun u => (hmem u).2
  · exact ((hψc.tendsto _).comp hsl).congr fun u => (hmem u).2

omit [CompactSpace N] in
/-- **The turns of a slab flow are the middle weights.** -/
theorem exists_isTurn_middleWeight {h₀ s₀ : N → ℝ} {F₀ : SideFlow o h₀ s₀} {S : Set N}
    {lo hi : SideFlow.SlabIndex F₀.size G.size ≃ Fin F.size} {c : ℝ} (hψ : Q.IsSheet ψ)
    (hE : F.IsSlabExtension F₀ S lo hi) (hR : F.IsSlabReading G lo hi c)
    (hφ : IsFlowOf φ F.field) :
    ∃ a b : Fin F.size → ℝ, IsTurn F φ ψ a b (middleWeight lo hi) := by
  classical
  have hc := hR.angle_mem
  set d : ℝ := c / (2 * π)
  have hd0 : 0 < d := div_pos hc.1 Real.two_pi_pos
  have hd : d < 1 / 2 := by
    simp only [d]
    rw [div_lt_iff₀ Real.two_pi_pos]
    linarith [hc.2]
  let M : Fin F.size → Fin F.size → Prop := fun i j =>
    ∃ z, i = lo (SideFlow.mid z) ∧ j = hi (SideFlow.mid z)
  -- the lifts off the middle fibres
  have houter : ∀ i j, ∀ p ∈ F.connection i j, ¬ M i j → ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ u, (φ u p, θ u) ∈ sideCover Q.height ψ) ∧
      (∃ t ∈ Icc d (1 - d), Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) = ψ (F.low i) ∧
        Tendsto θ atBot (𝓝 t)) ∧
      ∃ t ∈ Icc d (1 - d), Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) = ψ (F.high j) ∧
        Tendsto θ atTop (𝓝 t) := by
    intro i j p hp hM
    obtain ⟨θ, hθ, hmem, hre, hb, ht⟩ := exists_lift_connection hψ hφ hp
    have hfar : ∀ u, ∀ k : ℤ, d ≤ |θ u - k| := fun u k => not_lt.1 fun hlt => hM
      ((hR.middle_iff i j _ (range_flow_subset_connection F hφ hp ⟨u, rfl⟩)).1
        (hre u ▸ (cos_lt_cos_two_pi_iff hc).2 ⟨k, hlt⟩))
    obtain ⟨k, hk⟩ := exists_int_forall_mem_Ioo hθ (r := 0) fun u k e => by
      have := hfar u k
      rw [e] at this
      simp at this
      linarith
    have hI : ∀ u, θ u - k ∈ Icc d (1 - d) := fun u => by
      have h1 := hfar u k
      have h2 := hfar u (k + 1)
      push_cast at h2
      rw [abs_of_nonneg (by linarith [(hk u).1])] at h1
      rw [abs_of_nonpos (by linarith [(hk u).2])] at h2
      exact ⟨h1, by linarith⟩
    have hmem' : ∀ u, (φ u p, θ u - k) ∈ sideCover Q.height ψ := fun u => by
      simpa [sub_eq_add_neg] using add_int_mem_sideCover (hmem u) (-k)
    have hexp : ∀ u, Complex.exp (((2 * π * (θ u - k) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * π * θ u : ℝ) : ℂ) * Complex.I) := fun u =>
      (hmem' u).2.symm.trans (hmem u).2
    refine ⟨fun u => θ u - k, hθ.sub continuous_const, hmem', ?_, ?_⟩
    · exact exists_tendsto_of_exp (by linarith) hI (hb.congr fun u => (hexp u).symm)
    · exact exists_tendsto_of_exp (by linarith) hI (ht.congr fun u => (hexp u).symm)
  -- the lifts of the middle fibres
  have hinner : ∀ z, ∀ p ∈ F.connection (lo (SideFlow.mid z)) (hi (SideFlow.mid z)),
      ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ u, (φ u p, θ u) ∈ sideCover Q.height ψ) ∧
      (∃ t ∈ Icc (-d) d, Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) =
        ψ (F.low (lo (SideFlow.mid z))) ∧ Tendsto θ atBot (𝓝 t)) ∧
      ∃ t ∈ Icc (-d) d, Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) =
        ψ (F.high (hi (SideFlow.mid z))) ∧ Tendsto θ atTop (𝓝 t) := by
    intro z p hp
    obtain ⟨θ, hθ, hmem, hre, hb, ht⟩ := exists_lift_connection hψ hφ hp
    have hnear : ∀ u, ∃ k : ℤ, |θ u - k| < d := fun u => (cos_lt_cos_two_pi_iff hc).1
      (hre u ▸ (hR.middle_iff _ _ _ (range_flow_subset_connection F hφ hp ⟨u, rfl⟩)).2
        ⟨z, rfl, rfl⟩)
    obtain ⟨k, hk⟩ := exists_int_forall_mem_Ioo hθ (r := 1 / 2) fun u k e => by
      obtain ⟨l, hl⟩ := hnear u
      rw [e] at hl
      have h1 : |((2 * (k - l) + 1 : ℤ) : ℝ)| < ((1 : ℤ) : ℝ) := by
        rw [abs_lt] at hl ⊢
        push_cast
        exact ⟨by linarith [hl.1], by linarith [hl.2]⟩
      have : 2 * (k - l) + 1 = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      omega
    have hI : ∀ u, θ u - (k + 1 : ℤ) ∈ Icc (-d) d := fun u => by
      obtain ⟨l, hl⟩ := hnear u
      rw [abs_lt] at hl
      have h1 : ((k : ℤ) : ℝ) < l := by linarith [(hk u).1]
      have h2 : (l : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith [(hk u).2]
      obtain rfl : l = k + 1 := by
        have h1' : k < l := by exact_mod_cast h1
        have h2' : l < k + 2 := by exact_mod_cast h2
        omega
      exact ⟨hl.1.le, hl.2.le⟩
    have hmem' : ∀ u, (φ u p, θ u - (k + 1 : ℤ)) ∈ sideCover Q.height ψ := fun u => by
      simpa [sub_eq_add_neg, add_comm] using add_int_mem_sideCover (hmem u) (-(k + 1))
    have hexp : ∀ u, Complex.exp (((2 * π * (θ u - (k + 1 : ℤ)) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * π * θ u : ℝ) : ℂ) * Complex.I) := fun u =>
      (hmem' u).2.symm.trans (hmem u).2
    refine ⟨fun u => θ u - (k + 1 : ℤ), hθ.sub continuous_const, hmem', ?_, ?_⟩
    · exact exists_tendsto_of_exp (by linarith) hI (hb.congr fun u => (hexp u).symm)
    · exact exists_tendsto_of_exp (by linarith) hI (ht.congr fun u => (hexp u).symm)
  -- the angles of the zeros
  let ang : N → ℝ := fun x =>
    if h : ∃ t ∈ Icc d (1 - d), Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) = ψ x
    then h.choose else 0
  have hang : ∀ {x t}, t ∈ Icc d (1 - d) →
      Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) = ψ x → ang x = t := by
    intro x t ht he
    have h : ∃ t ∈ Icc d (1 - d), Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) = ψ x :=
      ⟨t, ht, he⟩
    simp only [ang, dif_pos h]
    exact eq_of_exp_eq (by linarith) h.choose_spec.1 ht (h.choose_spec.2.trans he.symm)
  refine ⟨fun i => ang (F.low i), fun j => ang (F.high j), fun i j p hp => ?_⟩
  by_cases hM : M i j
  swap
  · obtain ⟨θ, hθ, hmem, ⟨t, ht, hte, htb⟩, t', ht', ht'e, ht't⟩ := houter i j p hp hM
    refine ⟨θ, hθ, hmem, ?_, ?_⟩ <;> beta_reduce
    · rwa [hang ht hte]
    · rw [hang ht' ht'e, middleWeight, if_neg hM]
      simpa using ht't
  obtain ⟨z, rfl, rfl⟩ := id hM
  obtain ⟨θ, hθ, hmem, ⟨t, ht, hte, htb⟩, t', ht', ht'e, ht't⟩ := hinner z p hp
  have hd' : 2 * π * d = c := by simp only [d]; field_simp
  have hpos : ∀ {x τ}, Complex.exp (((2 * π * τ : ℝ) : ℂ) * Complex.I) = ψ x → τ = d →
      ψ x = Complex.exp (c * Complex.I) := fun {x τ} h e => by rw [← h, e, hd']
  have hneg : ∀ {x τ}, Complex.exp (((2 * π * τ : ℝ) : ℂ) * Complex.I) = ψ x → τ = -d →
      ψ x = Complex.exp (-c * Complex.I) := fun {x τ} h e => by
    rw [← h, e, mul_neg, hd', Complex.ofReal_neg]
  have hshift : ∀ τ : ℝ, Complex.exp (((2 * π * (τ + 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * π * τ : ℝ) : ℂ) * Complex.I) := fun τ => by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  -- the middle zero of index one is at the lower copy
  have hlow : t = -d ∧ ang (F.low (lo (SideFlow.mid z))) = 1 - d := by
    obtain ⟨q, hq⟩ := (hE.below z).nonempty
    obtain ⟨-, -, -, ⟨s, hs, hse, -⟩, -⟩ := houter _ _ q hq fun ⟨w, h1, h2⟩ => by
      simpa using hi.injective h2
    have hsc : ψ (F.low (lo (SideFlow.mid z))) ≠ Complex.exp (c * Complex.I) := fun e =>
      hR.notMem_upper _ (F.low_zero _).1 e (lo (SideFlow.mid z))
        ((mem_unstableIn_iff F.contMDiff_field hφ).2 (by
          obtain ⟨χ, hχ⟩ := (F.low_zero (lo (SideFlow.mid z))).2.1.exists_chart
          have h0 := fun u => hχ.flow_center hφ F.contMDiff_field u
          exact ⟨fun u _ => by rw [h0]; exact (F.low_zero _).1, by simp [h0]⟩))
    have htd : t = -d := by
      by_contra hne
      have := eq_of_exp_eq (l := t) (r := 1 - d)
        (by linarith [lt_of_le_of_ne ht.1 (Ne.symm hne)]) ⟨le_rfl, by linarith [ht.2]⟩
        ⟨by linarith [hs.1, ht.2], hs.2⟩ (hte.trans hse.symm)
      exact hsc (hpos hte (le_antisymm ht.2 (this ▸ hs.1)))
    refine ⟨htd, hang ⟨by linarith, le_rfl⟩ ?_⟩
    rw [show 1 - d = t + 1 by rw [htd]; ring, hshift, hte]
  -- the middle zero of index two is at the upper copy
  have hhigh : t' = d ∧ ang (F.high (hi (SideFlow.mid z))) = d := by
    have hsc : ψ (F.high (hi (SideFlow.mid z))) ≠ Complex.exp (-c * Complex.I) := fun e =>
      hR.notMem_lower _ (F.high_zero _).1 e (hi (SideFlow.mid z))
        ((mem_stableIn_iff F.contMDiff_field hφ).2 (by
          obtain ⟨χ, hχ⟩ := (F.high_zero (hi (SideFlow.mid z))).2.1.exists_chart
          have h0 := fun u => hχ.flow_center hφ F.contMDiff_field u
          exact ⟨fun u _ => by rw [h0]; exact (F.high_zero _).1, by simp [h0]⟩))
    obtain ⟨q, hq⟩ := (hE.above z).nonempty
    obtain ⟨-, -, -, -, s, hs, hse, -⟩ := houter _ _ q hq fun ⟨w, h1, h2⟩ => by
      simpa using lo.injective h1
    have htd : t' = d := by
      by_contra hne
      have htn : t' ≠ -d := fun e => hsc (hneg ht'e e)
      have := eq_of_exp_eq (l := t') (r := 1 - d)
        (by linarith [lt_of_le_of_ne ht'.1 (Ne.symm htn)]) ⟨le_rfl, by linarith [ht'.2]⟩
        ⟨by linarith [hs.1, ht'.2], hs.2⟩ (ht'e.trans hse.symm)
      exact hne (le_antisymm ht'.2 (this ▸ hs.1))
    exact ⟨htd, hang ⟨le_rfl, by linarith⟩ (htd ▸ ht'e)⟩
  refine ⟨fun u => θ u + 1, hθ.add continuous_const,
    fun u => by simpa using add_int_mem_sideCover (hmem u) 1, ?_, ?_⟩ <;> beta_reduce
  · rw [hlow.2, show 1 - d = t + 1 by rw [hlow.1]; ring]
    exact htb.add_const 1
  · rw [hhigh.2, middleWeight, if_pos hM, ← hhigh.1]
    simpa using ht't.add_const 1

end FarFloer.FibredDetection
