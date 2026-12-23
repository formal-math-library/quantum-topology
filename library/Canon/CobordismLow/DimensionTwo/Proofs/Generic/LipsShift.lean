import Canon.CobordismLow.DimensionTwo.Proofs.Generic.Lips
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.LipsWindows
import Canon.Lemmas.CobordismLow.Weights
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# A small change of times makes the lips right

A family of time functions on the plane with finitely many lips in a compact window is moved by a
small change of times, supported near a smaller window and zero over a closed set of parameters
where nothing is to do, after which the second derivative along the first coordinate is positive
at every critical point in the smaller window at which `∂_v f` and its differential vanish, over
the parameters where a given cut-off is one, and where it already was.  The change is
small with all its derivatives of order at most one in the first and three in the second
coordinate, and creates no lips in the window.

## Main results

* `CobordismLow.DimensionTwo.exists_lipsShift`: the change of times.
* `CobordismLow.DimensionTwo.finite_setOf_lipsJet_eq_zero`: generic members have finitely many
  lips.
* `CobordismLow.DimensionTwo.exists_pos_lt_max_of_isLipsValid`: on a compact set the condition at
  the lips holds with a margin.
-/

open Set Filter Topology Function Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo

/-- If `∂_v f` has no flat jets in a compact window then there are finitely many lips there. -/
theorem finite_setOf_lipsJet_eq_zero {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r : ℕ}
    {W : Set (ℝ × ℝ)} (hW : IsCompact W)
    (h : ∀ z ∈ W, ¬ IsFlatJet r (jetAt (mixedPartial 0 1 f) z)) :
    {z | z ∈ W ∧ lipsJet f z = 0}.Finite := by
  refine (finite_setOf_fderiv_eq_zero_of_not_isFlatJet (contDiff_mixedPartial hf 0 1) hW h).subset
    fun z hz => ⟨hz.1, (fderiv_eq_zero_iff_planePartial _ _).2 fun b => ?_⟩
  have h0 := hz.2
  simp only [lipsJet, Prod.mk_eq_zero] at h0
  cases b
  · rw [planePartial_false_mixedPartial]
    exact h0.2.1
  · rw [planePartial_true_mixedPartial hf]
    exact h0.2.2

/-- On a compact set the condition at the lips holds with a margin: the lips jet, the first
derivative along the first coordinate and the positive part of the second are not all small. -/
theorem exists_pos_lt_max_of_isLipsValid {P : Type*} [TopologicalSpace P]
    {f : (ℝ × ℝ) × P → ℝ} (hf : IsSmoothAlongFibres f univ) {M : Set (P × (ℝ × ℝ))}
    (hM : IsCompact M) (hvalid : ∀ y ∈ M, IsLipsValid (fun e => f (e, y.1)) y.2) :
    ∃ η > 0, ∀ y ∈ M, η < max (max ‖lipsJet (fun e => f (e, y.1)) y.2‖
      |mixedPartial 1 0 (fun e => f (e, y.1)) y.2|)
      (mixedPartial 2 0 (fun e => f (e, y.1)) y.2) := by
  have hD := continuous_mixedPartial_of_isSmoothAlongFibres hf
  have hm : Continuous fun y : P × (ℝ × ℝ) => max (max ‖lipsJet (fun e => f (e, y.1)) y.2‖
      |mixedPartial 1 0 (fun e => f (e, y.1)) y.2|)
      (mixedPartial 2 0 (fun e => f (e, y.1)) y.2) :=
    (((hD 0 1).prodMk ((hD 1 1).prodMk (hD 0 2))).norm.max (hD 1 0).abs).max (hD 2 0)
  obtain ⟨m, hm₀, hmin⟩ := hM.exists_forall_le' hm.continuousOn (a := 0) fun y hy => by
    by_contra hle
    simp only [not_lt, max_le_iff, norm_le_zero_iff, abs_nonpos_iff] at hle
    exact not_lt.2 hle.2 (hvalid y hy hle.1.1 hle.1.2)
  exact ⟨m / 2, half_pos hm₀, fun y hy => (half_lt_self hm₀).trans_le (hmin y hy)⟩

/-- A combination of windows with nonnegative coefficients of sum at most one creates no lips, and
at a lip it does not lower the second derivative along the first coordinate and raises it inside
`W₀` by `2 A` times the sum of the coefficients. -/
theorem lips_sum_windows {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ k, 0 ≤ a k)
    (ha1 : ∑ k, a k ≤ 1) {x : ℝ × ℝ × ℝ} {w : ι → ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    {W₀ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hw : ∀ k, a k ≠ 0 → (lipsJet (w k) z = 0 ∨ ‖lipsJet (w k) z‖ < ‖x‖) ∧
      (x = 0 → mixedPartial 2 0 (w k) z = 2 * A ∨ z ∉ W₀ ∧ mixedPartial 2 0 (w k) z = 0))
    (hsum : x + ∑ k, a k • lipsJet (w k) z = 0) :
    x = 0 ∧ 0 ≤ ∑ k, a k * mixedPartial 2 0 (w k) z ∧
      (z ∈ W₀ → ∑ k, a k * mixedPartial 2 0 (w k) z = (∑ k, a k) * (2 * A)) := by
  have hx : x = 0 := eq_zero_of_add_sum_smul_eq_zero ha ha1 (fun k hk => (hw k hk).1) hsum
  refine ⟨hx, Finset.sum_nonneg fun k _ => ?_, fun hz => ?_⟩
  · rcases eq_or_ne (a k) 0 with h | h
    · simp [h]
    · rcases (hw k h).2 hx with e | ⟨-, e⟩ <;>
        exact mul_nonneg (ha k) (by linarith)
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases eq_or_ne (a k) 0 with h | h
    · simp [h]
    · rw [((hw k h).2 hx).resolve_right fun h' => h'.1 hz]

/-- A combination with nonnegative coefficients of sum at most one keeps a bound. -/
theorem abs_sum_mul_le {ι : Type*} [Fintype ι] {a b : ι → ℝ} (ha : ∀ k, 0 ≤ a k)
    (ha1 : ∑ k, a k ≤ 1) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k, |b k| ≤ C) : |∑ k, a k * b k| ≤ C :=
  calc |∑ k, a k * b k| ≤ ∑ k, a k * C := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_nonneg (ha k)]
          exact mul_le_mul_of_nonneg_left (hb k) (ha k))
    _ ≤ C := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hC ha1

/-- **The change of times at the lips.** -/
theorem exists_lipsShift {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {f : (ℝ × ℝ) × P → ℝ} (hf : IsSmoothAlongFibres f univ) {W W₀ U : Set (ℝ × ℝ)}
    (hW : IsCompact W) (hW₀ : IsClosed W₀) (hU : IsOpen U) (hWU : W₀ ⊆ U) (hW₀W : W₀ ⊆ W)
    {A : Set P} (hA : IsClosed A) {V : Set (P × (ℝ × ℝ))} (hV : IsClosed V) (χ : C(P, ℝ))
    (hχ : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (hfin : ∀ p ∈ closure Aᶜ ∩ tsupport χ, {z | z ∈ W ∧ lipsJet (fun e => f (e, p)) z = 0}.Finite)
    (hvalid : ∀ p z, z ∈ W → (p, z) ∈ V ∨ (p ∈ A ∧ z ∈ W₀) →
      IsLipsValid (fun e => f (e, p)) z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : (ℝ × ℝ) × P → ℝ, IsSmoothAlongFibres h univ ∧
      (∀ p, p ∈ A ∨ χ p = 0 → ∀ z, h (z, p) = 0) ∧
      (∃ S, IsCompact S ∧ S ⊆ U ∧ ∀ z ∉ S, ∀ p, h (z, p) = 0) ∧
      (∀ p z i j, i ≤ 1 → j ≤ 3 → |mixedPartial i j (fun e => h (e, p)) z| ≤ ε) ∧
      ∀ p z, z ∈ W → lipsJet (fun e => f (e, p) + h (e, p)) z = 0 →
        lipsJet (fun e => f (e, p)) z = 0 ∧ ((p, z) ∈ V ∨ (z ∈ W₀ ∧ χ p = 1) →
          mixedPartial 1 0 (fun e => f (e, p) + h (e, p)) z = 0 →
            0 < mixedPartial 2 0 (fun e => f (e, p) + h (e, p)) z) := by
  classical
  have hD := continuous_mixedPartial_of_isSmoothAlongFibres hf
  let J : P × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun y => lipsJet (fun e => f (e, y.1)) y.2
  let T : P × (ℝ × ℝ) → ℝ := fun y => mixedPartial 1 0 (fun e => f (e, y.1)) y.2
  let c : P × (ℝ × ℝ) → ℝ := fun y => mixedPartial 2 0 (fun e => f (e, y.1)) y.2
  have hJ : Continuous J := (hD 0 1).prodMk ((hD 1 1).prodMk (hD 0 2))
  have hT : Continuous T := hD 1 0
  have hc : Continuous c := hD 2 0
  -- the parameters where nothing is to do
  let N : Set P := {p | ∀ z ∈ W₀, IsLipsValid (fun e => f (e, p)) z}
  have hN : IsOpen N := isOpen_setOf_forall_isLipsValid hf (hW.of_isClosed_subset hW₀ hW₀W)
  obtain ⟨N', hN', hAN', hN'N⟩ := normal_exists_closure_subset hA hN
    fun p hp z hz => hvalid p z (hW₀W hz) (.inr ⟨hp, hz⟩)
  obtain ⟨lam, hlamA, hlam1, hlam01⟩ := exists_continuous_zero_one_of_isClosed hA
    hN'.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 hAN')
  obtain ⟨η, hη, hηT⟩ := exists_pos_lt_max_of_isLipsValid hf
    (M := (univ ×ˢ W) ∩ (V ∪ closure N' ×ˢ W₀))
    ((isCompact_univ.prod hW).inter_right (hV.union (isClosed_closure.prod hW₀)))
    fun y hy => hy.2.elim (fun hyV => hvalid y.1 y.2 hy.1.2 (.inl hyV))
      fun hyN => hN'N hyN.1 y.2 hyN.2
  obtain ⟨K, hK⟩ := ((isCompact_univ (X := P)).prod hW).exists_bound_of_continuousOn
    hc.continuousOn
  -- windows near each parameter, weighted
  choose w hw hwc hwU hwb hwev using fun p : ↥(closure Aᶜ ∩ tsupport χ) =>
    exists_windows hf hW hU hW₀ hWU (|K| + 1) (lt_min hε hη) p.1 (hfin p.1 p.2)
  choose O hO hOo hpO using fun p : ↥(closure Aᶜ ∩ tsupport χ) => eventually_nhds_iff.1 (hwev p)
  obtain ⟨t, a, hac, ha0, ha1, haO⟩ := exists_weights hOo
    ⟨fun p => lam p * χ p, by fun_prop⟩ (fun p => mul_nonneg (hlam01 p).1 (hχ p).1)
    fun p hp => mem_iUnion.2 ⟨⟨p, closure_mono (support_subset_iff'.2 fun q hq => by
        simp [hlamA (show q ∈ A by simpa using hq)]) hp,
      closure_mono (support_subset_iff'.2 fun q hq => by
        simp [show χ q = 0 by simpa using hq]) hp⟩, hpO _⟩
  simp only [ContinuousMap.coe_mk] at ha1
  have ha1' : ∀ p, ∑ k, a k p ≤ 1 := fun p =>
    (ha1 p).trans_le (mul_le_one₀ (hlam01 p).2 (hχ p).1 (hχ p).2)
  let h : (ℝ × ℝ) × P → ℝ := fun y => ∑ k : t, a k y.2 * w k y.1
  have hmp : ∀ p i j z, mixedPartial i j (fun e => h (e, p)) z =
      ∑ k : t, a k p * mixedPartial i j (w k) z := fun p =>
    mixedPartial_sum_const_mul Finset.univ (fun k => a k p) fun k => hw k
  have hbound : ∀ p z i j, i ≤ 1 → j ≤ 3 →
      |mixedPartial i j (fun e => h (e, p)) z| ≤ min ε η := fun p z i j hi hj => by
    rw [hmp]
    exact abs_sum_mul_le (fun k => ha0 k p) (ha1' p) (lt_min hε hη).le fun k =>
      hwb k z i j hi hj
  have hsmooth : IsSmoothAlongFibres h univ :=
    isSmoothAlongFibres_sum_mul hac fun k => hw k
  refine ⟨h, hsmooth, fun p hp z => Finset.sum_eq_zero fun k _ => ?_,
    ⟨⋃ k : t, tsupport (w k), isCompact_iUnion fun k => hwc k,
      iUnion_subset fun k => hwU k, fun z hz p => Finset.sum_eq_zero fun k _ => ?_⟩,
    fun p z i j hi hj => (hbound p z i j hi hj).trans (min_le_left _ _), fun p z hz hlips => ?_⟩
  · have h0 : ∑ j, a j p = 0 := by
      rw [ha1]
      rcases hp with hp | hp
      · simp [hlamA hp]
      · simp [hp]
    simp [(Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha0 j p).1 h0 k (Finset.mem_univ k)]
  · simp only [mem_iUnion, not_exists] at hz
    simp [image_eq_zero_of_notMem_tsupport (hz k)]
  have hfp : ContDiff ℝ ∞ fun e => f (e, p) :=
    hf.contDiff_fibre p
  have hhp : ContDiff ℝ ∞ fun e => h (e, p) :=
    hsmooth.contDiff_fibre p
  have hsum : lipsJet (fun e => h (e, p)) z = ∑ k : t, a k p • lipsJet (w k) z := by
    simp [lipsJet, hmp, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  have hlips' : lipsJet (fun e => f (e, p)) z + lipsJet (fun e => h (e, p)) z = 0 := by
    rw [← hlips]
    simp [lipsJet, mixedPartial_add hfp hhp]
  -- no lips are created
  obtain ⟨hJ0, h20, h2⟩ := lips_sum_windows (x := J (p, z)) (A := |K| + 1) (W₀ := W₀)
    (fun k => ha0 k p) (ha1' p) (by positivity) (fun k hk => hO k p (haO k p hk) z hz)
    (by rw [← hsum]; exact hlips')
  rw [← hmp] at h20 h2
  refine ⟨hJ0, fun hmem htx => ?_⟩
  simp only [mixedPartial_add hfp hhp] at htx ⊢
  have hsmall : |T (p, z)| ≤ η := by
    rw [show T (p, z) = -mixedPartial 1 0 (fun e => h (e, p)) z from
      eq_neg_of_add_eq_zero_left htx, abs_neg]
    exact (hbound p z 1 0 le_rfl (by omega)).trans (min_le_right _ _)
  change 0 < c (p, z) + _
  by_cases hp : (p, z) ∈ V ∨ (p ∈ closure N' ∧ z ∈ W₀)
  · have hmem' : (p, z) ∈ (univ ×ˢ W) ∩ (V ∪ closure N' ×ˢ W₀) := ⟨⟨mem_univ p, hz⟩, hp⟩
    rcases lt_max_iff.1 (hηT _ hmem') with h | h
    · rcases lt_max_iff.1 h with h | h
      · simp only [show lipsJet (fun e => f (e, p)) z = 0 from hJ0, norm_zero] at h
        linarith
      · exact absurd hsmall (not_le.2 h)
    · linarith [show η < c (p, z) from h]
  rw [not_or, not_and] at hp
  obtain ⟨hz₀, hχ1⟩ := hmem.resolve_left hp.1
  rw [h2 hz₀, ha1, hχ1, mul_one, show lam p = 1 from hlam1 fun h => hp.2 (subset_closure h) hz₀]
  have := hK (p, z) ⟨mem_univ p, hz⟩
  rw [Real.norm_eq_abs] at this
  linarith [neg_abs_le (c (p, z)), le_abs_self K, abs_nonneg K]

end CobordismLow.DimensionTwo
