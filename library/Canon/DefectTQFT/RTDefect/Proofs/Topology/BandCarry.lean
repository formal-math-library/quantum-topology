/-
Motions that carry one bicollar of a wall to another.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Topology.BicollarMotion
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Carrying a band to a band

A homeomorphism that carries the middle of one band to the middle of another, the positive side
to the positive side at one point, is composed with a motion inside the first band after which
it carries a thin part of the first band to the second along the segments.  The motion rests
where the two bands agree already.

## Main results

* `FieldTheoryResults.RTDefect.eventually_upper_of_point`: sides are constant along a connected middle.
* `FieldTheoryResults.RTDefect.exists_carry_band`: the motion.
-/

open Set Function Filter Topology
open DefectTQFT.RTDefect
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {F F' M M' : Type*} [TopologicalSpace F] [TopologicalSpace F'] [TopologicalSpace M]
  [TopologicalSpace M'] {c : F × ℝ → M} {c' : F' × ℝ → M'}

/-- A map that carries the middle of a band to the middle of a band, and the positive side to
the positive side over one point of a connected compact middle, does so over every point. -/
theorem eventually_upper_of_point [CompactSpace F] [PreconnectedSpace F] (hc : Continuous c)
    (hci : Injective c) (hc' : IsOpenEmbedding c') {g : M → M'} (hgc : Continuous g)
    (hgi : Injective g) {ψ : F → F'} (hψ : Surjective ψ)
    (h0 : ∀ x, g (c (x, 0)) = c' (ψ x, 0)) {x₀ : F}
    (hx₀ : ∀ᶠ r in 𝓝[>] (0 : ℝ), g (c (x₀, r)) ∈ c' '' {q | 0 < q.2}) (x : F) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), g (c (x, r)) ∈ c' '' {q | 0 < q.2} := by
  have hcont : Continuous fun z : ℝ × F => g (c (z.2, z.1)) :=
    hgc.comp (hc.comp (continuous_snd.prodMk continuous_fst))
  have hrange : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set F), g (c (x, r)) ∈ range c' :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
      hcont.continuousAt.eventually_mem
        (hc'.isOpen_range.mem_nhds ⟨(ψ x, 0), (h0 x).symm⟩)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hrange
  have hS : IsPreconnected ((fun p => g (c p)) '' ((univ : Set F) ×ˢ Ioo (0 : ℝ) ρ)) :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image _ (hgc.comp hc).continuousOn
  have hsub : (fun p => g (c p)) '' ((univ : Set F) ×ˢ Ioo (0 : ℝ) ρ) ⊆
      c' '' {q | 0 < q.2} ∪ c' '' {q | q.2 < 0} := by
    rintro _ ⟨⟨x, r⟩, ⟨-, hr0, hr⟩, rfl⟩
    obtain ⟨⟨w, s⟩, hq⟩ :=
      hball (y := r) (by simpa [Real.dist_eq, abs_of_pos hr0] using hr) x (mem_univ _)
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · exact .inr ⟨_, hs, hq⟩
    · obtain ⟨x', rfl⟩ := hψ w
      exact absurd (congrArg Prod.snd (hci (hgi (hq.symm.trans (h0 x').symm)))) hr0.ne'
    · exact .inl ⟨_, hs, hq⟩
  obtain ⟨r₀, hr₀, hr₀'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hρ) hx₀).exists
  have hall := hS.subset_left_of_subset_union
    (hc'.isOpenMap _ (isOpen_lt continuous_const continuous_snd))
    (hc'.isOpenMap _ (isOpen_lt continuous_snd continuous_const))
    (disjoint_image_of_injective hc'.injective
      (Set.disjoint_left.2 fun q (h : 0 < q.2) (h' : q.2 < 0) => lt_asymm h h'))
    hsub ⟨_, ⟨(x₀, r₀), ⟨mem_univ _, hr₀⟩, rfl⟩, hr₀'⟩
  exact eventually_of_mem (Ioo_mem_nhdsGT hρ) fun r hr =>
    hall ⟨(x, r), ⟨mem_univ _, hr⟩, rfl⟩

/-- Over a point where the two bicollars agree, the move keeps the whole segment. -/
theorem move_eq_of_agree {W X : Type*} {d d' : W × ℝ → X} {u : W → ℝ} (hd : Injective d)
    (hd' : Injective d') (hu : ∀ w, u w ∈ Icc 0 (1 / 2)) {w : W}
    (h : ∀ r, d (w, r) = d' (w, r)) (r : ℝ) :
    Bicollar.move d d' u (d (w, r)) = d (w, r) := by
  rcases le_or_gt |r| (u w) with hr | hr
  · rw [Bicollar.move_band hd hr, h]
  · rw [Bicollar.move_of_notMem_band hd fun p hp => by rw [hd hp]; exact hr,
      Bicollar.collapse_apply hd, h, Bicollar.reopen_apply hd',
      Bicollar.unramp_ramp (hu w).1 (by linarith [(hu w).2]) hr, h]

/-- **A band carried to a band.**  Let `g` carry the middle of the band `c` to that of `c'` by
`ψ` and the positive side to the positive side, and be exactly `ψ` on the segments over the open
set `U`.  If the middle meets the closed set `A` only over `U`, then a motion supported in the
band which fixes `A` makes `g` carry a thin part of `c` to `c'` along the segments. -/
theorem exists_carry_band [CompactSpace M] [T2Space M] [T2Space M'] [CompactSpace F]
    [CompactSpace F'] (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c') (g : M ≃ₜ M')
    (ψ : F ≃ₜ F') (h0 : ∀ x, g (c (x, 0)) = c' (ψ x, 0))
    (hside : ∀ x, ∀ᶠ r in 𝓝[>] (0 : ℝ), g (c (x, r)) ∈ c' '' {q | 0 < q.2})
    {A : Set M} (hA : IsClosed A) {U : Set F} (hU : IsOpen U)
    (hA0 : ∀ x, c (x, 0) ∈ A → x ∈ U)
    (hagree : ∀ x ∈ U, ∀ r, g (c (x, r)) = c' (ψ x, r)) :
    ∃ ρ > (0 : ℝ), ∃ T : M ≃ₜ M, Canon.IsIsotopicToIdRel ((range c)ᶜ ∪ A) T ∧
      (∀ x r, |r| ≤ ρ → g (T (c (x, r))) = c' (ψ x, r)) ∧
      ∀ x r, |r| ≤ ρ → c (x, r) ∈ A → x ∈ U := by
  have hcz : Continuous fun z : ℝ × F => c (z.2, z.1) :=
    hc.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hcz' : Continuous fun z : ℝ × F => g.symm (c' (ψ z.2, z.1)) :=
    g.symm.continuous.comp
      (hc'.continuous.comp ((ψ.continuous.comp continuous_snd).prodMk continuous_fst))
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set F), g.symm (c' (ψ x, r)) ∈ range c ∧
      (c (x, r) ∈ A → x ∈ U) ∧ (g.symm (c' (ψ x, r)) ∈ A → x ∈ U) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have hb : g.symm (c' (ψ x, 0)) = c (x, 0) := by rw [← h0, g.symm_apply_apply]
    refine (hcz'.continuousAt.eventually_mem (hc.isOpen_range.mem_nhds ⟨(x, 0), hb.symm⟩)).and ?_
    by_cases hx : x ∈ U
    · exact (continuous_snd.continuousAt.eventually_mem (hU.mem_nhds hx)).mono
        fun z hz => ⟨fun _ => hz, fun _ => hz⟩
    · refine ((hcz.continuousAt.eventually_mem (hA.isOpen_compl.mem_nhds
        fun h => hx (hA0 x h))).and (hcz'.continuousAt.eventually_mem (hA.isOpen_compl.mem_nhds
          fun h => hx (hA0 x (hb ▸ h))))).mono fun z hz => ⟨fun h => absurd h hz.1,
            fun h => absurd h hz.2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  -- the two bands with their segments shortened, over the second middle
  set a : ℝ := ε / 3
  have ha : 0 < a := by positivity
  let u : ℝ → ℝ := fun r => a * Real.arctan r
  have hu : IsOpenEmbedding u := (Homeomorph.mulLeft₀ a ha.ne').isOpenEmbedding.comp
    (Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl)
  have hub : ∀ r, dist (u r) 0 < ε := fun r => by
    have h2 : |Real.arctan r| < 2 := abs_lt.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan r, Real.pi_le_four],
        by linarith [Real.arctan_lt_pi_div_two r, Real.pi_le_four]⟩
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos ha]
    exact (mul_lt_mul_of_pos_left h2 ha).trans_le (by linarith [show a * 2 ≤ ε by simp [a]; linarith])
  have hu0 : u 0 = 0 := by simp [u]
  let d : F' × ℝ → M' := g ∘ c ∘ Prod.map ψ.symm u
  let d' : F' × ℝ → M' := c' ∘ Prod.map id u
  have hd : IsOpenEmbedding d :=
    g.isOpenEmbedding.comp (hc.comp (ψ.symm.isOpenEmbedding.prodMap hu))
  have hd' : IsOpenEmbedding d' := hc'.comp (IsOpenEmbedding.id.prodMap hu)
  have hd0 : ∀ w, d' (w, 0) = d (w, 0) := fun w => by
    simp only [d, d', comp_apply, Prod.map_apply, hu0, h0, ψ.apply_symm_apply, id_eq]
  have hupos : ∀ {r : ℝ}, 0 < u r → 0 < r := fun {r} h => by
    by_contra hr
    have : Real.arctan r ≤ 0 := (Real.arctan_mono (not_lt.1 hr)).trans_eq Real.arctan_zero
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos ha.le this)
  have hutend : Tendsto u (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_of_mem self_mem_nhdsWithin fun r hr => ?_⟩
    · have h := hu.continuous.tendsto 0
      rw [hu0] at h
      exact h.mono_left nhdsWithin_le_nhds
    · exact mul_pos ha (Real.arctan_zero ▸ Real.arctan_strictMono (mem_Ioi.1 hr))
  have hside' : ∀ w, ∀ᶠ r in 𝓝[>] (0 : ℝ), d (w, r) ∈ d' '' {q | 0 < q.2} := fun w => by
    have h1 : Tendsto (fun r => d (w, r)) (𝓝[>] 0) (𝓝 (d' (w, 0))) := hd0 w ▸
      ((hd.continuous.comp (Continuous.prodMk_right w)).tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hutend.eventually (hside (ψ.symm w)),
      h1.eventually_mem (hd'.isOpen_range.mem_nhds (mem_range_self _))] with r ⟨q, hq, hqe⟩ ⟨p, hp⟩
    refine ⟨p, hupos ?_, hp⟩
    have hqp : q = (p.1, u p.2) := hc'.injective (hqe.trans hp.symm)
    rw [hqp] at hq
    exact hq
  have hss : Bicollar.SameSide d d' :=
    (Bicollar.sameSide_of_eventually hd' hd (fun w => (hd0 w).symm) hside').symm
      fun w => (hd0 w).symm
  let v : I → F' → ℝ := fun s _ => (s : ℝ) / 2
  have hv : ∀ s w, v s w ∈ Icc 0 (1 / 2 : ℝ) := fun s _ => by
    refine ⟨by simp only [v]; linarith [s.2.1], ?_⟩
    simp only [v]
    linarith [s.2.2]
  have hvc : Continuous fun q : I × F' => v q.1 q.2 :=
    (continuous_subtype_val.comp continuous_fst).div_const 2
  have hL0 : ∀ s, ∀ w ∉ (univ : Set F'), v s w = 0 := fun _ w hw => absurd (mem_univ w) hw
  have hmc := Bicollar.continuous_move hd hd' hd0 hss hv isCompact_univ hL0 hvc
  let Φ : I → M → M := fun s y => g.symm (Bicollar.move d d' (v s) (g y))
  have hΦc : Continuous fun p : I × M => Φ p.1 p.2 :=
    g.symm.continuous.comp (hmc.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd)))
  have hΦb : ∀ s, Bijective (Φ s) := fun s =>
    g.symm.bijective.comp ((bijective_iff_has_inverse.2 ⟨Bicollar.move d' d (v s),
      Bicollar.move_move hd.injective hd'.injective hd0 (hv s),
      Bicollar.move_move hd'.injective hd.injective (fun w => (hd0 w).symm) (hv s)⟩).comp
        g.bijective)
  have hΦ0 : ∀ y, Φ 0 y = y := fun y => by
    refine g.symm_apply_eq.2 ?_
    by_cases hy : ∃ w, d (w, 0) = g y
    · obtain ⟨w, hw⟩ := hy
      rw [← hw, Bicollar.move_band hd.injective (by simp [v]), hd0]
    · rw [Bicollar.move_of_forall hd.injective hd'.injective hd0 (hv 0) fun p _ => .inr (by simp [v]),
        Bicollar.reopen_of_forall hd'.injective (hv 0) fun p _ => .inr (by simp [v])]
  -- where the bands agree nothing moves
  have hfib : ∀ w, ψ.symm w ∈ U → ∀ r, d (w, r) = d' (w, r) := fun w hw r => by
    simp only [d, d', comp_apply, Prod.map_apply, id_eq, hagree _ hw, ψ.apply_symm_apply]
  have hfix : ∀ s, ∀ y ∈ (range c)ᶜ ∪ A, Φ s y = y := fun s y hy => by
    refine g.symm_apply_eq.2 ?_
    by_cases h1 : ∃ p, d p = g y
    · obtain ⟨⟨w, r⟩, hp⟩ := h1
      have hyc : c (ψ.symm w, u r) = y := g.injective hp
      have hyA : y ∈ A := hy.resolve_left fun h => h ⟨_, hyc⟩
      have hw : ψ.symm w ∈ U := (hball (hub r) _ (mem_univ _)).2.1 (hyc ▸ hyA)
      rw [← hp, move_eq_of_agree hd.injective hd'.injective (hv s) (hfib w hw)]
    by_cases h2 : ∃ p, d' p = g y
    · obtain ⟨⟨w, r⟩, hp⟩ := h2
      have hyc : g.symm (c' (w, u r)) = y := g.symm_apply_eq.2 hp
      obtain ⟨hr, -, hA'⟩ := hball (hub r) (ψ.symm w) (mem_univ _)
      rw [ψ.apply_symm_apply, hyc] at hr hA'
      have hw : ψ.symm w ∈ U := hA' (hy.resolve_left fun h => h hr)
      exact absurd ⟨_, (hfib w hw r).trans hp⟩ h1
    rw [Bicollar.move_of_forall hd.injective hd'.injective hd0 (hv s)
        fun p hp => absurd ⟨p, hp⟩ h1,
      Bicollar.reopen_of_forall hd'.injective (hv s) fun p hp => absurd ⟨p, hp⟩ h2]
  let T : M ≃ₜ M := (hΦc.comp (Continuous.prodMk_right (1 : I))).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (hΦb 1))
  have hat : 0 < Real.arctan (1 / 2) :=
    Real.arctan_zero ▸ Real.arctan_strictMono (by norm_num)
  refine ⟨a * Real.arctan (1 / 2), mul_pos ha hat, T,
    Canon.IsIsotopicToIdRel.of_bijective Φ hΦc hΦb hΦ0 (fun _ => rfl) hfix,
    fun x r hr => ?_, fun x r hr => ?_⟩ <;>
  · obtain ⟨h1, h2⟩ : -Real.arctan (1 / 2) ≤ r / a ∧ r / a ≤ Real.arctan (1 / 2) := by
      rw [le_div_iff₀ ha, div_le_iff₀ ha]
      exact ⟨by linarith [(abs_le.1 hr).1], by linarith [(abs_le.1 hr).2]⟩
    obtain ⟨t, ht⟩ : ∃ t, Real.arctan t = r / a := ⟨_, Real.arctan_tan
      (by linarith [Real.arctan_lt_pi_div_two (1 / 2)])
      (by linarith [Real.arctan_lt_pi_div_two (1 / 2)])⟩
    rw [← ht, ← Real.arctan_neg] at h1
    rw [← ht] at h2
    have hut : u t = r := by simp only [u, ht]; field_simp
    rw [← hut]
    first
    | exact (hball (hub t) x (mem_univ _)).2.1
    | change g (g.symm (Bicollar.move d d' (v 1) (g (c (x, u t))))) = _
      rw [g.apply_symm_apply, show g (c (x, u t)) = d (ψ x, t) by simp [d],
        Bicollar.move_band hd.injective (abs_le.2 ⟨by
          simpa [v] using Real.arctan_le_arctan_iff.1 h1, by
          simpa [v] using Real.arctan_le_arctan_iff.1 h2⟩)]
      rfl

end FieldTheoryResults.RTDefect

end
