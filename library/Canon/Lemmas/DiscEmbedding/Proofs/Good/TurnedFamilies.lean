/-
Families of caps turned as their trimmed union is.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.FinSqueeze
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Scaled
import Canon.Lemmas.DiscEmbedding.Grope.Storey
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerCircles.Exact

/-!
# Turned families

Let a plumbed family be the union of several families with all discs trimmed by the factor `c`.  A
plan of rows for the union gives each family, its fibres turned as often as wished over the rows,
a plan with the same filled corners, on which the thin gathered circles are the turned circles of
the union.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_turnedFamilies`: the families and plans.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

open PairTube

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {α : Type*} {ι : α → Type*}

/-- The turn over the row does not change when all lengths are scaled. -/
theorem rowTurn_eq_of_scaled {κ μ : Type*} {C : PlumbedDiscs J M κ} {D : PlumbedDiscs J M μ}
    (P : C.CornerPlan) (Q : D.CornerPlan) {c : ℝ} (hc : 0 < c) (hs : Q.scale = c * P.scale)
    (hl : Q.len = c * P.len) (s : ℝ) : Q.rowTurn s = P.rowTurn s := by
  have hst : stripPos (c * P.scale) (c * P.len) (Int.fract s) =
      c * stripPos P.scale P.len (Int.fract s) := by
    simp only [stripPos]
    ring
  simp only [rowTurn, rowStep, hs, hl, hst]
  rw [show (c * stripPos P.scale P.len (Int.fract s) - 8 * (c * P.scale)) /
    (c * P.len - 16 * (c * P.scale)) = (stripPos P.scale P.len (Int.fract s) - 8 * P.scale) /
      (P.len - 16 * P.scale) by
    rw [← mul_div_mul_left _ (P.len - 16 * P.scale) hc.ne']; ring]

variable [Finite α] {F : ∀ a, PlumbedDiscs J M (ι a)} {E : PlumbedDiscs J M (Σ a, ι a)}

/-- **Turned families.**  For all small widths and all turns there are rethickened families with
plans: their filled corners are those of the union, apart, and their gathered circles are the
turned circles of the union. -/
theorem exists_turnedFamilies (P : E.CornerPlan) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hf : ∀ a i p, E.toFun ⟨a, i⟩ p = (F a).toFun i (c • p))
    (hr : ∀ a, E.radius ≤ (F a).radius / c)
    (hpairs : ∀ z, z ∈ E.pairs ↔ ∃ a, ∃ w ∈ (F a).pairs,
      z = ((⟨a, w.1.1⟩, c⁻¹ • w.1.2), (⟨a, w.2.1⟩, c⁻¹ • w.2.2)))
    (hsign : ∀ a, ∀ w ∈ (F a).pairs,
      E.sign ((⟨a, w.1.1⟩, c⁻¹ • w.1.2), (⟨a, w.2.1⟩, c⁻¹ • w.2.2)) = (F a).sign w)
    (hbal : ∀ a, (F a).IsBalancedSelf)
    (hsep : ∀ a b, a ≠ b → ∀ i x, ‖x‖ < 1 → (F a).toFun i (x, 0) ∉ (F b).support)
    (hout : ∀ a i x, c ≤ ‖x‖ → ‖x‖ ≤ 1 → (F a).toFun i (x, 0) ∉ P.fins) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ j : E.pairs → ℤ,
    ∃ (D' : ∀ a, PlumbedDiscs J M (ι a)) (Q : ∀ a, (D' a).CornerPlan)
      (e : E.pairs ≃ Σ a, {w // w ∈ (D' a).pairs}),
      (∀ a i x, (D' a).toFun i (x, 0) = (F a).toFun i (x, 0)) ∧
      (∀ a i C₀, (F a).HasCollar i C₀ → (D' a).HasCollar i C₀) ∧
      (∀ a, (D' a).IsBalancedSelf) ∧
      (∀ a i, (D' a).toFun i =ᶠ[𝓝 ((1 : ℂ), (0 : ℂ))] (F a).toFun i) ∧
      (⋃ a, (Q a).fins) = P.fins ∧
      (Pairwise fun a b => Disjoint (Q a).fins ((Q b).fins ∪ (D' b).support)) ∧
      (∀ a, c * η ≤ (Q a).scale) ∧
      ∀ k : E.pairs,
        (IsTube J circlePeriods (P.circle η k.1) →
          IsTube J circlePeriods ((Q (e k).1).circle (c * η) (e k).2.1)) ∧
        (Q (e k).1).gatheredCircle (c * η) (e k).2.1 = P.turnedCircle η (j k) k.1 := by
  classical
  set lift : ∀ a, (ι a × ℂ) × (ι a × ℂ) → ((Σ a, ι a) × ℂ) × ((Σ a, ι a) × ℂ) :=
    fun a w => ((⟨a, w.1.1⟩, c⁻¹ • w.1.2), (⟨a, w.2.1⟩, c⁻¹ • w.2.2)) with hlift
  have hmem : ∀ a, ∀ w ∈ (F a).pairs, lift a w ∈ E.pairs := fun a w hw =>
    (hpairs _).2 ⟨a, w, hw, rfl⟩
  choose Q₀ hQs hQl hQw using fun a => P.exists_scaled (D := F a) (e := Sigma.mk a)
    sigma_mk_injective hc hc1 (hr a) (hf a) fun w hw => ⟨hmem a w hw, hsign a w hw⟩
  choose η₀ hη₀ hturn using fun a => (Q₀ a).exists_turned
  filter_upwards [self_mem_nhdsWithin, Filter.eventually_all.2 fun a =>
    (eventually_lt_nhds (div_pos (hη₀ a).1 hc)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))]
    with η (hη : 0 < η) hηle j
  have hηc : ∀ a, c * η ∈ Ioc 0 (η₀ a) := fun a =>
    ⟨mul_pos hc hη, by rw [mul_comm]; exact ((lt_div_iff₀ hc).1 (hηle a)).le⟩
  choose D' Q hD hQ hcore hbox hcol hgerm hfins hline hcirc using fun a =>
    hturn a fun w => if h : lift a w ∈ E.pairs then j ⟨_, h⟩ else 0
  have hcore' : ∀ a i x, (D' a).toFun i (x, 0) = (F a).toFun i (x, 0) := fun a i x => by
    obtain ⟨u, -, hu⟩ := hcore a i x
    rw [hu, mul_zero]
  have hmem' : ∀ a, ∀ w ∈ (D' a).pairs, w ∈ (F a).pairs := fun a w hw => (hD a).1 ▸ hw
  have hliftb : Bijective fun k : Σ a, {w // w ∈ (D' a).pairs} =>
      (⟨lift k.1 k.2.1, hmem _ _ (hmem' _ _ k.2.2)⟩ : E.pairs) := by
    refine ⟨fun k l he => ?_, fun ⟨z, hz⟩ => ?_⟩
    · obtain ⟨a, w, hw⟩ := k
      obtain ⟨b, v, hv⟩ := l
      have he' : lift a w = lift b v := congrArg Subtype.val he
      simp only [hlift, Prod.ext_iff] at he'
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := he'
      obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
      have : w = v := Prod.ext
        (Prod.ext (eq_of_heq h1) (smul_right_injective ℂ (inv_ne_zero hc.ne') h2))
        (Prod.ext (eq_of_heq (Sigma.mk.inj_iff.1 h3).2)
          (smul_right_injective ℂ (inv_ne_zero hc.ne') h4))
      subst this
      rfl
    · obtain ⟨a, w, hw, rfl⟩ := (hpairs z).1 hz
      exact ⟨⟨a, w, (hD a).1.symm ▸ hw⟩, rfl⟩
  have hfin' : ∀ a, (Q a).fins = ⋃ w ∈ (F a).pairs, P.fin (lift a w) := fun a => by
    rw [hfins a]
    exact iUnion₂_congr fun w hw => (hQw a w hw).1
  refine ⟨D', Q, (Equiv.ofBijective _ hliftb).symm, hcore', hcol, fun a => ?_, hgerm, ?_,
    fun a b hne => ?_, fun a => ?_, fun k => ?_⟩
  · obtain ⟨hs, hb⟩ := hbal a
    refine ⟨fun pq h => hs pq (hmem' a pq h), fun i => ?_⟩
    rw [(hD a).1, (hD a).2.1]
    exact hb i
  · refine subset_antisymm (iUnion_subset fun a => (hfin' a).subset.trans
      (iUnion₂_subset fun w hw => subset_biUnion_of_mem (u := P.fin)
        (Finset.mem_coe.2 (hmem a w hw)))) (iUnion₂_subset fun z hz => ?_)
    obtain ⟨a, w, hw, rfl⟩ := (hpairs z).1 hz
    exact (subset_biUnion_of_mem (u := fun w => P.fin (lift a w)) (Finset.mem_coe.2 hw)).trans
      ((hfin' a).superset.trans (subset_iUnion (fun a => (Q a).fins) a))
  · show Disjoint (Q a).fins ((Q b).fins ∪ (D' b).support)
    rw [hfin' a, hfin' b]
    refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨w, hw, hy⟩ := mem_iUnion₂.1 hy
    rcases hy' with hy' | hy'
    · obtain ⟨v, hv, hy'⟩ := mem_iUnion₂.1 hy'
      refine disjoint_left.1 (P.disjoint_fin (hmem a w hw) (hmem b v hv) fun he => hne ?_) hy hy'
      exact (Sigma.mk.inj_iff.1 (congrArg (fun z => z.1.1) he)).1
    rw [show (D' b).support = (F b).support from iUnion_congr fun i =>
      image_congr fun x _ => hcore' b i x] at hy'
    -- such a point would be on the trimmed disc of the other family, too
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy'
    by_cases hxc : ‖x‖ ≤ c
    · obtain ⟨r, hr', he⟩ := P.fin_inter_support_subset (hmem a w hw) ⟨hy, mem_iUnion.2
        ⟨⟨b, i⟩, c⁻¹ • x, mem_closedBall_zero_iff.2 (by
          rwa [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc, mul_one]),
          by simp [hf, hc.ne']⟩⟩
      have hlt := P.norm_lt _ (hmem a w hw) r hr'
      set q := P.move ⟨a, w.1.1⟩ (P.start (lift a w) + (r : ℂ))
      refine hsep a b hne w.1.1 (c • q) ?_ (mem_iUnion.2 ⟨i, x, hx, ?_⟩)
      · rw [norm_smul, Real.norm_of_nonneg hc.le]
        exact (mul_lt_of_lt_one_right hc hlt).trans_le hc1
      · show (F b).toFun i (x, 0) = (F a).toFun w.1.1 (c • q, 0)
        rw [← smul_zero (A := ℂ) c, ← Prod.smul_mk, ← hf, smul_zero]
        exact he.symm
    · exact hout b i x (not_le.1 hxc).le (mem_closedBall_zero_iff.1 hx)
        (mem_iUnion₂.2 ⟨_, hmem a w hw, hy⟩)
  · rw [(hQ a).2.2.2]
    exact (hηc a).2.trans (hη₀ a).2
  · obtain ⟨⟨a, w, hw⟩, rfl⟩ := (Equiv.ofBijective _ hliftb).surjective k
    rw [Equiv.symm_apply_apply]
    have hw' := hmem' a w hw
    have hc' : ∀ z u, (Q a).circle (c * η) w (z, u) = P.circle η (lift a w)
        (z, exp ((2 * Real.pi * j ⟨lift a w, hmem a w hw'⟩ * P.rowTurn z.re : ℝ) * I) * u) :=
      fun z u => by
      rw [((hcirc a) (c * η) (hηc a) w hw').2, (hQw a w hw').2 η hη, dif_pos (hmem a w hw'),
        rowTurn_eq_of_scaled P (Q₀ a) hc (hQs a) (hQl a)]
    refine ⟨fun ht => ?_, funext fun p => ?_⟩
    · rw [show (Q a).circle (c * η) w = fun p => P.circle η (lift a w) (p.1, exp ((2 * Real.pi *
        j ⟨lift a w, hmem a w hw'⟩ * P.rowTurn p.1.re : ℝ) * I) * p.2) from
        funext fun p => hc' p.1 p.2]
      refine ht.phase (e := fun z => exp ((2 * Real.pi * j ⟨lift a w, hmem a w hw'⟩ *
          P.rowTurn z.re : ℝ) * I)) (((ofRealCLM.contDiff.comp (contDiff_const.mul
            (P.contDiff_rowTurn.comp reCLM.contDiff))).mul contDiff_const).cexp)
        (fun _ => exp_ne_zero _) fun z l hl => ?_
      obtain ⟨n, rfl⟩ := mem_circlePeriods.1 hl
      refine exp_eq_exp_iff_exists_int.2 ⟨j ⟨lift a w, hmem a w hw'⟩ * n, ?_⟩
      rw [show (z + (n : ℂ)).re = z.re + n by simp, P.rowTurn_add_int]
      push_cast
      ring
    · simp [gatheredCircle, turnedCircle, gatherAngle, hc']

end DiscEmbedding.PlumbedDiscs.CornerPlan

end
