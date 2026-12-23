/-
Split multi-periodic domains of a thin slide.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTests
import Canon.Lemmas.FloerAnalysis.ISO.MultiLift

/-!
# Multi-periodic domains of a thin slide

A multi-periodic domain of circles `a`, of the circles before a slide and of the thin family is,
up to a factor, a periodic domain of the first two families plus a combination of the thin domains.
So if it is nowhere negative on a witness of these two in the avoided set, where the thin domains
vanish, a positive multiple of it is such a combination.

## Main results

* `FarFloer.Signs.exists_eq_sum_thinDomain`: the combination.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} {B : SlideFrame S d K} {ν η : ℝ}

/-- **Multi-periodic domains of a thin slide.**  Let no point be on all three families, let them
cross in charts and let `φ` be periodic along each against the others, zero at the basepoints and
non-negative on a witness `T` of the first two families in the avoided set.  Then off the circles
a positive multiple of `φ` is a combination of the thin domains. -/
theorem exists_eq_sum_thinDomain [PreconnectedSpace S] (P : IsThinParam B ν η)
    (hb : IsCurveFamily B.coreCurve) {a : Fin d → Circle → S} {W T : Set S} (hW : W.Nonempty)
    (hWK : W ⊆ K) (hTK : T ⊆ K) (hwit : IsCircleWitness W T a B.coreCurve)
    (hchart : ∀ (i : Fin 3) p, p ∈ (⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r)) ∩
        (⋃ j ∈ {j | j ≠ i}, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] j r)) →
      ∃ ch, IsCrossingChart univ (⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r))
        (⋃ j ∈ {j | j ≠ i}, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] j r)) p ch)
    (h3 : circleSet a ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η) = ∅) {φ : S → ℤ}
    (hφ : ∀ i : Fin 3, IsPeriodicDomain univ (⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r))
      (⋃ j ∈ {j | j ≠ i}, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] j r)) W φ)
    (hpos : ∀ q ∈ T, 0 ≤ φ q) :
    ∃ (μ : ℤ) (n : Fin d → ℤ), 0 < μ ∧
      ∀ p ∉ ⋃ i, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r),
        μ * φ p = ∑ l, n l * thinDomain B ν η l p := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨hd, Fa, G, hFa, hG, hw⟩ := hwit
  have hspec := thinFamilyAt_spec P (s := 1) ⟨zero_le_one, le_rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : CutFamily S (Fin d), ∀ i, H.curve i = range (thinFamily B ν η i) :=
    exists_cutFamily_of_circles (fun l => (hspec.1 l).1) hspec.2
  have hFau := union_eq_circleSet hFa
  have hGu := union_eq_circleSet hG
  have hHu : H.union = circleSet (thinFamily B ν η) :=
    union_eq_circleSet (congrArg range (funext hH))
  set F : Fin 3 → CutFamily S (Fin d) := ![Fa, G, H] with hF
  have hFu : ∀ i, (F i).union = ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r) := by
    intro i
    fin_cases i
    exacts [hFau, hGu, hHu]
  have hall : (⋃ i, (F i).union) = ⋃ i, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r) :=
    iUnion_congr hFu
  have hother : ∀ i, otherCuts F i =
      ⋃ j ∈ {j | j ≠ i}, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] j r) := fun i => by
    simp only [otherCuts, hFu]
  have hX : CrossesSeparately F := by
    intro i j hne x hx
    rw [hFu, hFu] at hx
    refine ⟨?_, fun l hl hl' hxl => ?_⟩
    · rw [hFu, hother]
      exact hchart i x ⟨hx.1, mem_iUnion₂.2 ⟨j, hne.symm, hx.2⟩⟩
    · rw [hFu] at hxl
      have key : ∀ r : Fin 3, x ∈ ⋃ c, range (![a, B.coreCurve, thinFamily B ν η] r c) :=
        fun r => by
        rcases (by omega : r = i ∨ r = j ∨ r = l) with rfl | rfl | rfl
        exacts [hx.1, hx.2, hxl]
      exact h3.le ⟨⟨key 0, key 1⟩, key 2⟩
  have hWT : ∀ y ∈ W ∪ T, ∀ i, y ∉ ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r) := by
    intro y hy i hi
    fin_cases i
    · exact disjoint_left.1 hd hy (Or.inl hi)
    · exact disjoint_left.1 hd hy (Or.inr hi)
    · exact disjoint_left.1 (thinFamily_spec P).2 (union_subset hWK hTK hy) hi
  obtain ⟨N, L, hL⟩ := exists_multiLift hX (b := W) (φ := φ) fun i => by
    rw [hFu, hother]
    exact hφ i
  -- the lifts of the thin domains, and the scaled difference
  choose k m L' hm hL' using fun l => exists_thinLift P hb hG hH l
  set c : Fin d → ℤ := fun l => m l l with hc'
  have hc0 : ∀ l, c l ≠ 0 := fun l h => (hm l l).1 h rfl
  set μ : ℤ := ∏ l, c l * c l with hμ
  have hμ0 : 0 < μ := Finset.prod_pos fun l _ => mul_self_pos.2 (hc0 l)
  set n : Fin d → ℤ :=
    fun l => N 2 l * c l * ∏ u ∈ Finset.univ.erase l, c u * c u with hn
  have hncoeff : ∀ l, n l * c l = μ * N 2 l := fun l => by
    rw [hn, hμ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    ring
  set nA : Fin d → ℤ := fun i => μ * N 0 i with hnA
  set nB : Fin d → ℤ := fun i => μ * N 1 i - ∑ l, n l * k l i with hnB
  set Λ : C(S, ℝ) := ⟨fun x => (μ : ℝ) * L x - ∑ l, (n l : ℝ) * L' l x,
    (continuous_const.mul L.continuous).sub
      (continuous_finsetSum _ fun l _ => continuous_const.mul (L' l).continuous)⟩ with hΛ
  set E : Set S := (⋃ i, (F i).union)ᶜ with hE
  have hmem : ∀ x ∈ E, x ∉ Fa.union ∧ x ∉ G.union ∧ x ∉ H.union := fun x hx =>
    ⟨fun h => hx (mem_iUnion.2 ⟨0, h⟩), fun h => hx (mem_iUnion.2 ⟨1, h⟩),
      fun h => hx (mem_iUnion.2 ⟨2, h⟩)⟩
  have hsub : ∀ l x, x ∈ E → L' l x =
      thinDomain B ν η l x + (G.combo (k l) x + H.combo (m l) x) := fun l x hx =>
    hL' l x fun h => h.elim (hGu ▸ (hmem x hx).2.1) (hHu ▸ (hmem x hx).2.2)
  -- the thin coefficients cancel
  have hval : ∀ x ∈ E, liftValue Fa G nA nB Λ x =
      ((μ * φ x - ∑ l, n l * thinDomain B ν η l x : ℤ) : ℝ) := fun x hx => by
    have hA : Fa.combo nA x = μ * Fa.combo (N 0) x := by
      simp [CutFamily.combo, hnA, Finset.mul_sum, mul_assoc]
    have hB : G.combo nB x = μ * G.combo (N 1) x - ∑ l, (n l : ℝ) * G.combo (k l) x := by
      simp only [CutFamily.combo, hnB, Int.cast_sub, Int.cast_mul, Int.cast_sum, sub_mul,
        Finset.sum_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    have hC : ∑ l, (n l : ℝ) * H.combo (m l) x = μ * H.combo (N 2) x := by
      simp only [CutFamily.combo, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i (fun l _ hl => by rw [(hm l i).2 (Ne.symm hl)]; simp)
        fun h => absurd (Finset.mem_univ i) h, ← mul_assoc, ← mul_assoc, ← Int.cast_mul,
        ← Int.cast_mul]
      congr 2
      exact hncoeff i
    have hLx : L x = φ x + (Fa.combo (N 0) x + G.combo (N 1) x + H.combo (N 2) x) := by
      rw [hL x hx, Fin.sum_univ_three]
      rfl
    simp only [liftValue, hΛ, ContinuousMap.coe_mk]
    rw [hA, hB, hLx, Finset.sum_congr rfl fun l _ => by rw [hsub l x hx]]
    simp only [mul_add, Finset.sum_add_distrib, Int.cast_sub, Int.cast_mul, Int.cast_sum]
    linarith
  have hlift : IsPeriodicLift Fa G W nA nB Λ := by
    refine ⟨fun x => ?_, fun y hy => ?_⟩
    · refine congrFun (Continuous.ext_on
        (f := fun y => ((Fa.combo nA y + G.combo nB y : ℝ) : AddCircle (1 : ℝ)))
        (g := fun y => (Λ y : AddCircle (1 : ℝ))) (dense_compl_iUnion (F := F)) ?_
        ((AddCircle.continuous_mk' 1).comp Λ.continuous) fun x hx => ?_) x
      · simp only [AddCircle.coe_add]
        exact (Fa.continuous_coe_combo nA).add (G.continuous_coe_combo nB)
      · refine sub_eq_zero.1 ?_
        rw [← AddCircle.coe_sub]
        refine (AddCircle.coe_eq_zero_iff 1).2 ⟨-(μ * φ x - ∑ l, n l * thinDomain B ν η l x), ?_⟩
        have h := hval x hx
        simp only [liftValue] at h
        rw [zsmul_one, Int.cast_neg, ← h]
        ring
    · have hyE : y ∈ E := fun h =>
        let ⟨i, hi⟩ := mem_iUnion.1 h
        hWT y (Or.inl hy) i (hFu i ▸ hi)
      rw [hval _ hyE, (hφ 0).2.1 _ hy]
      simp [thinDomain_eq_zero_of_mem _ (hWK hy)]
  obtain ⟨hA0, hB0⟩ := hw nA nB Λ hlift fun q hq => by
    have hqE : q ∈ E := fun h =>
      let ⟨i, hi⟩ := mem_iUnion.1 h
      hWT q (Or.inr hq) i (hFu i ▸ hi)
    rw [hval q hqE]
    simp only [thinDomain_eq_zero_of_mem _ (hTK hq), mul_zero, Finset.sum_const_zero,
      sub_zero]
    exact_mod_cast mul_nonneg hμ0.le (hpos q hq)
  have hzero : ∀ x ∈ E, μ * φ x = ∑ l, n l * thinDomain B ν η l x := fun x hx => by
    have h := hval x hx
    rw [hA0, hB0] at h hlift
    rw [hlift.value_eq_zero hW x] at h
    exact_mod_cast sub_eq_zero.1 (Int.cast_eq_zero.1 h.symm)
  exact ⟨μ, n, hμ0, fun p hp => hzero p (by rw [hE, hall]; exact hp)⟩

end FarFloer.Signs

end
