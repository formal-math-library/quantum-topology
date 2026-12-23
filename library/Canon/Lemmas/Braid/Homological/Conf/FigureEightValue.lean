import Canon.Lemmas.Braid.Homological.Conf.FigureEightLift
import Canon.Lemmas.Braid.Homological.Conf.RaySlots
import Canon.Lemmas.Braid.Homological.Conf.SlotTranslates
import Canon.Lemmas.SingularHomology.TorusPairing

/-!
# The intersection numbers of the rays with the torus of figure eights

The torus of figure eights meets the translates of the lifted product of the rays below the
punctures `p (J k)` in one point when there is one of these punctures in each figure eight, and
nowhere when some figure eight has none.  In the first case every left puncture contributes a sign
and a full turn of the first logarithm, so the pairing is `(-q) ^ L`, `L` the number of left
punctures among them and `q` the first covering transformation.

## Main results

* `Braid.Config.EightData.exists_eq_crossing`: where the torus meets the rays.
* `Braid.Config.EightData.pairing_torus`: the two values.
-/

open Set Metric Function CategoryTheory UnorderedConfigurationSpace AlgebraicTopology Topology
open scoped Real

namespace Braid.Config.EightData

variable {d n : ℕ} (D : EightData (standardPunctures d) n) (J : Fin n → Fin d)

/-- The fraction of the half width at which the ray below the puncture `J k` meets the figure
eight number `k`. -/
noncomputable def frac (k : Fin n) : ℝ :=
  (standardCoord d (J k) - D.node k) / D.width k

/-- The times at which the figure eights meet the rays. -/
noncomputable def crossTimes : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k => Lemniscate.crossing (D.frac J k)

/-- The puncture `j` is one of the two of the figure eight `k`. -/
def InPair (k : Fin n) (j : Fin d) : Prop :=
  standardCoord d j = (D.left k : ℂ).re ∨ standardCoord d j = (D.right k : ℂ).re

/-- A standard puncture inside the strip of a figure eight is one of its two. -/
theorem inPair_of_abs_le {k : Fin n} {j : Fin d} (h : |standardCoord d j - D.node k| ≤ D.width k) :
    D.InPair k j := by
  obtain ⟨p, hp, he⟩ := mem_punctures_standardPunctures.2 ⟨j, rfl⟩
  have hre : (p : ℂ).re = standardCoord d j := by rw [he, Complex.ofReal_re]
  by_cases h1 : p = D.left k
  · exact Or.inl (by rw [← hre, h1])
  by_cases h2 : p = D.right k
  · exact Or.inr (by rw [← hre, h2])
  have h3 := D.outside k p hp h1 h2
  rw [hre] at h3
  linarith

/-- The fraction lies strictly inside and is not zero, and is negative for a left puncture. -/
theorem frac_mem {k : Fin n} (h : D.InPair k (J k)) :
    D.frac J k ∈ Ioo (-1 : ℝ) 1 ∧ D.frac J k ≠ 0 ∧
      (D.frac J k < 0 ↔ standardCoord d (J k) = (D.left k : ℂ).re) := by
  have hl := D.left_re k
  have hr := D.right_re k
  have hw := D.width_pos k
  unfold frac
  rw [mem_Ioo, lt_div_iff₀ hw, div_lt_one hw, div_lt_iff₀ hw, zero_mul]
  rcases h with h | h <;> rw [h]
  · exact ⟨⟨by linarith [hl.1], by linarith [hl.2]⟩,
      div_ne_zero (sub_ne_zero.2 hl.2.ne) hw.ne', iff_of_true (by linarith [hl.2]) rfl⟩
  · exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩,
      div_ne_zero (sub_ne_zero.2 hr.1.ne') hw.ne',
      iff_of_false (by linarith [hr.1]) fun e => by linarith [hr.1, hl.2]⟩

/-- The point of a figure eight at the crossing time is below the puncture. -/
theorem curve_crossTimes {k : Fin n} (h : D.InPair k (J k)) :
    (D.curve k (D.crossTimes J k)).re = standardCoord d (J k) ∧
      (D.curve k (D.crossTimes J k)).im < 0 := by
  have := (Lemniscate.re_eq_and_im_neg_iff (m := D.node k) (D.width_pos k) (D.height_pos k)
    (D.frac_mem J h).1 (D.frac_mem J h).2.1 (Lemniscate.crossing (D.frac J k))).2 ⟨0, by simp⟩
  rw [show D.node k + D.width k * D.frac J k = standardCoord d (J k) by
    rw [frac, mul_div_cancel₀ _ (D.width_pos k).ne', add_sub_cancel]] at this
  exact this

/-- Under the crossing times the torus is in the slots of the rays. -/
theorem tupleAt_mem_slot (hJ : Function.Injective J) (hJD : ∀ k, D.InPair k (J k)) (k : Fin n) :
    (D.tupleAt fun i => D.crossTimes J i).1 k ∈ (raySlots J hJ).slot k := by
  obtain ⟨h1, h2⟩ := D.curve_crossTimes J (hJD k)
  refine ⟨h2, ?_⟩
  show |(D.curve k (D.crossTimes J k)).re - standardCoord d (J k)| * _ < _
  rw [h1, sub_self, abs_zero, zero_mul]
  norm_num

/-- **Where the torus meets the rays.**  A point of the torus over a zero of the coordinates of
the rays has for each figure eight a ray below one of its two punctures; if the ray `k` belongs to
the figure eight `k`, it is the point at the crossing times. -/
theorem exists_eq_crossing (hJ : Function.Injective J) (θ : EuclideanSpace ℝ (Fin n))
    (w : Tuples (standardPunctures d) n) (hw : ∀ k, w.1 k ∈ (raySlots J hJ).slot k)
    (h0 : ∀ k, (point w k).re = standardCoord d (J k))
    (he : mk w = mk (D.tupleAt fun i => θ i)) :
    (∀ i, ∃ k, D.InPair i (J k)) ∧ ((∀ k, D.InPair k (J k)) →
      Manifold.FlatTorus.proj θ = Manifold.FlatTorus.proj (D.crossTimes J)) := by
  obtain ⟨σ, hσ⟩ := mk_eq_mk_iff.1 he
  -- the ray of each figure eight
  have hex : ∀ i, ∃ k, point w k = D.curve i (θ i) := fun i =>
    ⟨σ i, (congrArg (fun z : UnmarkedPoint (standardPunctures d) => (z.1 : ℂ))
      (congrFun hσ i)).symm⟩
  have hin : ∀ i k, point w k = D.curve i (θ i) → D.InPair i (J k) := fun i k h => by
    refine D.inPair_of_abs_le ?_
    rw [← h0 k, h]
    exact Lemniscate.abs_re_curve_sub_le (D.width_pos i).le _
  refine ⟨fun i => (hex i).imp fun k hk => hin i k hk, fun hJD => ?_⟩
  refine Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => ?_
  obtain ⟨k, hk⟩ := hex i
  have hki : k = i := by
    by_contra hne
    have h1 := hin i k hk
    have h2 := hJD k
    have key : ∀ a b : Fin n, a < b → ∀ x : ℝ, |x - D.node a| < D.width a →
        |x - D.node b| < D.width b → False := fun a b hab x ha hb => by
      linarith [D.node_add_lt a b hab, (abs_lt.1 ha).2, (abs_lt.1 hb).1]
    have hlt : ∀ a, D.InPair a (J k) → |standardCoord d (J k) - D.node a| < D.width a := by
      intro a ha
      have hl := D.left_re a
      have hr := D.right_re a
      rcases ha with e | e <;> rw [e, abs_lt] <;>
        exact ⟨by linarith [hl.1, hl.2, hr.1, hr.2], by linarith [hl.1, hl.2, hr.1, hr.2]⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact key _ _ h _ (hlt k h2) (hlt i h1)
    · exact key _ _ h _ (hlt i h1) (hlt k h2)
  subst hki
  have h1 : (D.curve k (θ k)).re = D.node k + D.width k * D.frac J k := by
    rw [← hk, h0 k, frac, mul_div_cancel₀ _ (D.width_pos k).ne', add_sub_cancel]
  obtain ⟨l, hl⟩ := (Lemniscate.re_eq_and_im_neg_iff (D.width_pos k) (D.height_pos k)
    (D.frac_mem J (hJD k)).1 (D.frac_mem J (hJD k)).2.1 (θ k)).1
    ⟨h1, (congrArg Complex.im hk).ge.trans_lt (hw k).1⟩
  exact ⟨-l, by
    show Lemniscate.crossing (D.frac J k) - θ k = _
    rw [hl]
    push_cast
    ring⟩

/-- The number of left punctures among the `J k`. -/
noncomputable def leftCount : ℕ :=
  {k | standardCoord d (J k) = (D.left k : ℂ).re}.ncard

/-- The first logarithm at the crossing exceeds the branch of the rays by a turn for each left
puncture. -/
theorem prodLogAt_crossTimes (hJD : ∀ k, D.InPair k (J k)) :
    D.prodLogAt (D.crossTimes J) =
      ∑ k, rayLog d (D.curve k (D.crossTimes J k)) + D.leftCount J * (2 * π * Complex.I) := by
  classical
  rw [leftCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.natCast_card_filter,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨hmem, hne, hiff⟩ := D.frac_mem J (hJD k)
  have hθ := Lemniscate.crossing_mem hmem hne
  have hval : D.crossTimes J k = Lemniscate.crossing (D.frac J k) := rfl
  have hsub : ∀ p ∈ standardPunctures d, D.curve k (D.crossTimes J k) - ((p : ℂ).re : ℂ) =
      D.curve k (D.crossTimes J k) - (p : ℂ) := fun p hp => by rw [← D.coe_eq hp]
  by_cases hleft : standardCoord d (J k) = (D.left k : ℂ).re
  · rw [if_pos hleft, one_mul]
    rw [if_pos (hiff.2 hleft)] at hθ
    have hr := D.right_re k
    have hind : ∀ p ∈ standardPunctures d,
        (D.node k < (p : ℂ).re ∧ (p : ℂ).re < D.node k + D.width k) ↔ p = D.right k := by
      refine fun p hp => ⟨fun h => ?_, fun h => h ▸ hr⟩
      by_contra h2
      by_cases h1 : p = D.left k
      · rw [h1] at h
        linarith [h.1, (D.left_re k).2]
      · have h3 := D.outside k p hp h1 h2
        rw [abs_of_pos (sub_pos.2 h.1)] at h3
        linarith [h.2]
    show ∑ p ∈ standardPunctures d, D.pointLog k p (D.crossTimes J k) = _
    rw [Finset.sum_congr rfl fun p hp =>
      (Lemniscate.log_eq_lowerLog_of_left (D.width_pos k) (D.height_pos k) (D.pointLog_spec k hp).1
        (D.pointLog_spec k hp).2.1 (D.pointLog_spec k hp).2.2 (D.re_ne k hp).1 (D.re_ne k hp).2
        (θ := D.crossTimes J k) ⟨hθ.1.le, hθ.2.le⟩), Finset.sum_add_distrib, ← Finset.sum_mul]
    have hone : ∑ p ∈ standardPunctures d,
        (if D.node k < (p : ℂ).re ∧ (p : ℂ).re < D.node k + D.width k then (1 : ℂ) else 0) = 1 :=
      (Finset.sum_eq_single (D.right k) (fun p hp hpne => if_neg fun h => hpne ((hind p hp).1 h))
        fun h => absurd (D.right_mem k) h).trans (if_pos ((hind _ (D.right_mem k)).2 rfl))
    rw [hone, one_mul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun p hp =>
      congrArg LKCover.lowerLog (hsub p hp))
  · rw [if_neg hleft, zero_mul, add_zero]
    rw [if_neg (mt hiff.1 hleft)] at hθ
    exact Finset.sum_congr rfl fun p hp =>
      (Lemniscate.log_eq_lowerLog_of_right (D.width_pos k) (D.height_pos k)
        (D.pointLog_spec k hp).1 (D.pointLog_spec k hp).2.1 (D.pointLog_spec k hp).2.2
        (D.re_ne k hp).1 (D.re_ne k hp).2 (θ := D.crossTimes J k) ⟨hθ.1.le, hθ.2.le⟩).trans
      (congrArg LKCover.lowerLog (hsub p hp))

/-- The product of the local signs. -/
theorem prod_sign (hJD : ∀ k, D.InPair k (J k)) :
    ∏ k, (if D.frac J k < 0 then (-1 : ℤˣ) else 1) = (-1) ^ D.leftCount J := by
  classical
  rw [leftCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one]
  exact congrArg _ (congrArg _ (Finset.filter_congr fun k _ => (D.frac_mem J (hJD k)).2.2))

/-- **The pairing of the rays with the torus of figure eights**, on the lift of the torus whose
logarithms at the nodes are those of the curves: for a ray in each figure eight it is `(-q) ^ L`,
`L` the number of rays below left punctures, and it vanishes when a figure eight has no ray. -/
theorem pairing_torus {m : ℕ}
    {ε : relativeHomology ℤ (univ : Set (Fin (m + 1) → ℝ)) ({0}ᶜ : Set (Fin (m + 1) → ℝ))
        (subset_univ _) (m + 1) →ₗ[ℤ] ℤ}
    (hε : ε (((ZeroSetChart.coordChart (Manifold.FlatTorus.param 0)
      (Manifold.FlatTorus.isOpenEmbedding_param 0)).localClass ℤ (m + 1)).hom
        (Manifold.FlatTorus.torusClass (m + 1))) = 1)
    {d : ℕ} (D : EightData (standardPunctures d) (m + 1)) (J : Fin (m + 1) → Fin d)
    (hJ : Function.Injective J)
    (T : C(Manifold.FlatTorus (m + 1),
      LogCover.Total (funs (P := standardPunctures d) (n := m + 1))))
    (hT : ∀ x, LogCover.proj (T x) = D.torus x) (h00 : LogCover.log (T 0) 0 = D.prodLogAt 0)
    (h01 : LogCover.log (T 0) 1 = D.sepLogAt 0) :
    ((∀ k, D.InPair k (J k)) →
      (raySlots J hJ).toSlotData.chart.pairing ℤ ε
          (raySlots J hJ).toSlotData.translatesLocallyFinite
          ((HomologicalComplex.homologyMap (singularChainMap ℤ T) (m + 1)).hom
            (Manifold.FlatTorus.torusClass (m + 1))) =
        MonoidAlgebra.single (Multiplicative.ofAdd ![(D.leftCount J : ℤ), 0])
          ((-1) ^ D.leftCount J)) ∧
    ((∃ i, ∀ k, ¬D.InPair i (J k)) →
      (raySlots J hJ).toSlotData.chart.pairing ℤ ε
          (raySlots J hJ).toSlotData.translatesLocallyFinite
          ((HomologicalComplex.homologyMap (singularChainMap ℤ T) (m + 1)).hom
            (Manifold.FlatTorus.torusClass (m + 1))) = 0) := by
  classical
  let S := (raySlots J hJ).toSlotData
  -- the translates of the zero set at a point of the torus
  have hit : ∀ x (g : Multiplicative (Fin 2 → ℤ)), g⁻¹ • T x ∈ S.chart.zeroSet →
      (∀ i, ∃ k, D.InPair i (J k)) ∧ ((∀ k, D.InPair k (J k)) →
        x = Manifold.FlatTorus.proj (D.crossTimes J)) := by
    intro x g hg
    obtain ⟨w, hw, h0, he⟩ := S.mem_zeroSet_chart.1 hg
    have hp : mk w = mk (D.tupleAt fun i => Manifold.FlatTorus.lift x i) :=
      ((congrArg LogCover.proj he).trans (hT x) : _)
    have h := D.exists_eq_crossing J hJ (Manifold.FlatTorus.lift x) w hw
      (fun k => sub_eq_zero.1 (h0 k)) hp
    exact ⟨h.1, fun hJD => (Manifold.FlatTorus.proj_lift x).symm.trans (h.2 hJD)⟩
  constructor
  · intro hJD
    set θ := D.crossTimes J
    set w₀ : Tuples (standardPunctures d) (m + 1) := D.tupleAt fun i => θ i
    have hw₀ : ∀ k, w₀.1 k ∈ S.slot k := D.tupleAt_mem_slot J hJ hJD
    let c₀ : S.Conf := ⟨mk w₀, mem_image_of_mem _ hw₀⟩
    let g₀ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd ![(D.leftCount J : ℤ), 0]
    obtain ⟨e0, e1⟩ := D.log_lift_eq T hT θ
    rw [h00, sub_self, add_zero] at e0
    rw [h01, sub_self, add_zero] at e1
    -- the point of the torus is in the translate by `g₀`
    have hpoint : T (Manifold.FlatTorus.proj θ) = g₀ • S.sheet c₀ := by
      refine LogCover.ext ((hT _).trans (D.torus_proj θ)) fun i => ?_
      rw [LogCover.smul_eq_deck, LogCover.log_deck]
      fin_cases i
      · refine e0.trans ?_
        rw [D.prodLogAt_crossTimes J hJD]
        show _ = S.branch 0 c₀ + ((D.leftCount J : ℤ) : ℂ) * _
        rw [Int.cast_natCast]
        exact congrArg (· + _) ((raySlots J hJ).branch_zero_mk w₀ hw₀).symm
      · refine e1.trans ?_
        show _ = S.branch 1 c₀ + ((0 : ℤ) : ℂ) * _
        rw [Int.cast_zero, zero_mul, add_zero]
        exact ((raySlots J hJ).branch_one_mk w₀ hw₀).symm
    have hnhd : g₀⁻¹ • T (Manifold.FlatTorus.proj θ) ∈ S.chart.nhd := by
      rw [hpoint, inv_smul_smul]
      exact mem_range_self c₀
    have h := ZeroSetChart.pairing_map_torusClass hε S.chart S.translatesLocallyFinite T (I := Unit)
      (fun _ => Manifold.FlatTorus.proj θ) (fun _ => g₀) (fun _ _ _ => rfl) (fun _ => hnhd)
      (fun x g hg => ⟨(), ((hit x g hg).2 hJD).symm, ?_⟩)
      (fun _ k => if D.frac J k < 0 then -1 else 1) (fun _ => ?_)
    · refine h.trans ?_
      rw [Fintype.sum_unique, D.prod_sign J hJD, Units.val_pow_eq_pow_val, Units.val_neg,
        Units.val_one]
    · -- no other translate
      obtain rfl := (hit x g hg).2 hJD
      obtain ⟨c, hc⟩ : g⁻¹ • T (Manifold.FlatTorus.proj θ) ∈ range S.sheet :=
        S.chart.zeroSet_subset hg
      obtain rfl : c = c₀ := Subtype.ext
        ((congrArg LogCover.proj hc).trans ((hT _).trans (D.torus_proj θ)) : _)
      rw [hpoint, smul_smul, LogCover.smul_eq_deck] at hc
      have h0 := LogCover.eq_zero_of_deck_eq hc.symm
      exact (inv_mul_eq_one.1 (Multiplicative.toAdd.injective (h0.trans toAdd_one.symm))).symm
    · -- the signs of the coordinates
      let v : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) := fun y =>
        WithLp.toLp 2 fun i => Real.arctan (y i) / π
      have hparam : ∀ y, Manifold.FlatTorus.param (Manifold.FlatTorus.proj θ) y =
          Manifold.FlatTorus.proj (θ + v y) := fun y => by
        rw [Manifold.FlatTorus.proj_add]
        rfl
      have hv : ∀ i, Continuous fun y : Fin (m + 1) → ℝ => θ i + Real.arctan (y i) / π := fun i =>
        continuous_const.add
          ((Real.continuous_arctan.comp (continuous_apply i)).div_const _)
      have hev : ∀ k, ∀ᶠ y in 𝓝 (0 : Fin (m + 1) → ℝ),
          (D.tupleAt fun i => θ i + Real.arctan (y i) / π).1 k ∈ S.slot k := fun k => by
        refine ((continuous_entry k).comp (D.continuous_tupleAt.comp
          (continuous_pi hv))).continuousAt.preimage_mem_nhds ((S.isOpen_slot k).mem_nhds ?_)
        simp only [Function.comp_apply, Pi.zero_apply, Real.arctan_zero, zero_div, add_zero]
        exact hw₀ k
      have hsign : ∀ k, ∀ᶠ y in 𝓝 (0 : Fin (m + 1) → ℝ), y k ≠ 0 →
          0 < (if D.frac J k < 0 then -1 else 1) * y k *
            ((D.curve k (θ k + Real.arctan (y k) / π)).re - standardCoord d (J k)) := fun k => by
        obtain ⟨hmem, hne, -⟩ := D.frac_mem J (hJD k)
        have h := Lemniscate.sign_re_curve_sub (m := D.node k) (h := D.height k) (D.width_pos k)
          hmem hne
        have ht : Filter.Tendsto (fun y : Fin (m + 1) → ℝ => Real.arctan (y k) / π) (𝓝 0)
            (𝓝 0) := by
          have := ((Real.continuous_arctan.comp (continuous_apply k)).div_const π).tendsto
            (0 : Fin (m + 1) → ℝ)
          simpa using this
        filter_upwards [ht.eventually h] with y hy hyk
        have hp : D.node k + D.width k * D.frac J k = standardCoord d (J k) := by
          rw [frac, mul_div_cancel₀ _ (D.width_pos k).ne', add_sub_cancel]
        have hy' := hy (div_ne_zero (Real.arctan_eq_zero_iff.not.2 hyk) Real.pi_ne_zero)
        rw [hp] at hy'
        have hpos : 0 < y k * Real.arctan (y k) := by
          rcases lt_or_gt_of_ne hyk with hlt | hgt
          · exact mul_pos_of_neg_of_neg hlt (Real.arctan_zero ▸ Real.arctan_strictMono hlt)
          · exact mul_pos hgt (Real.arctan_zero ▸ Real.arctan_strictMono hgt)
        set r := (D.curve k (θ k + Real.arctan (y k) / π)).re - standardCoord d (J k)
        change 0 < (if D.frac J k < 0 then (-1 : ℝ) else 1) * (Real.arctan (y k) / π) * r at hy'
        have h2 := mul_pos (mul_pos hy' hpos) Real.pi_pos
        rw [show (if D.frac J k < 0 then (-1 : ℝ) else 1) * (Real.arctan (y k) / π) * r *
          (y k * Real.arctan (y k)) * π = Real.arctan (y k) ^ 2 *
            ((if D.frac J k < 0 then (-1 : ℝ) else 1) * y k * r) by field_simp] at h2
        exact pos_of_mul_pos_right h2 (sq_nonneg _)
      filter_upwards [Filter.eventually_all.2 hev, Filter.eventually_all.2 hsign] with y hy hs hyn k
        hk
      have hconf : (⟨LogCover.proj (g₀⁻¹ • T (Manifold.FlatTorus.param
            (Manifold.FlatTorus.proj θ) y)), S.proj_mem hyn⟩ : S.Conf) =
          ⟨mk (D.tupleAt fun i => θ i + Real.arctan (y i) / π), mem_image_of_mem _ hy⟩ :=
        Subtype.ext ((hT _).trans (by rw [hparam, D.torus_proj]; rfl))
      show 0 < _ * _ * S.coordVec _ k
      rw [hconf, S.coordVec_mk _ hy k]
      refine (hs k hk).trans_eq ?_
      show _ * _ * ((D.curve k _).re - _) = _ * _ * ((D.curve k _).re - _)
      split_ifs <;> simp
  · rintro ⟨i, hi⟩
    refine (ZeroSetChart.pairing_map_torusClass hε S.chart S.translatesLocallyFinite T (I := Empty)
      Empty.elim Empty.elim
      (fun e => e.elim) (fun e => e.elim) (fun x g hg => ?_) (fun e => e.elim)
      (fun e => e.elim)).trans (Fintype.sum_empty _)
    obtain ⟨k, hk⟩ := (hit x g hg).1 i
    exact absurd hk (hi k)

end Braid.Config.EightData
