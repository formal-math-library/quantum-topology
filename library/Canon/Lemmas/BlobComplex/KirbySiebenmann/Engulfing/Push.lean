/-
Pushing a compact set along parallel segments.
-/
import Canon.Lemmas.FurtherProofs.PLTopology.BoxBicollar
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Pushing a compact set along parallel segments

Every point of a compact set has a segment of one direction `u`, whose end lies in an open set `G`.
A piecewise-linear homeomorphism moves the points along their segments into `G`, and fixes a closed
set `B` that contains the ends, if the segments do not leave `G` any more after they have met `B`.

## Main results

* `PLTopology.exists_isPiecewiseAffine_eqOn_one`: piecewise affine functions with compact support
  that are `1` on a given compact set.
* `PLTopology.exists_parallel_push`: the homeomorphism.
-/

open Set Filter Topology
open DefectTQFT (IsPiecewiseAffine)

noncomputable section

namespace PLTopology

variable {n : ℕ}

/-- A compact set in an open set of `ℝⁿ` has a piecewise affine function with compact support in the
open set that is `1` on the compact set. -/
theorem exists_isPiecewiseAffine_eqOn_one {K N : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hN : IsOpen N) (h : K ⊆ N) : ∃ ψ : (Fin n → ℝ) → ℝ, IsPiecewiseAffine ψ ∧
      (∃ C, LipschitzWith C ψ) ∧ (∀ z, ψ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ K, ψ z = 1) ∧
        ∃ K' ⊆ N, IsCompact K' ∧ ∀ z ∉ K', ψ z = 0 := by
  refine hK.induction_on (p := fun K => ∃ ψ : (Fin n → ℝ) → ℝ, IsPiecewiseAffine ψ ∧
    (∃ C, LipschitzWith C ψ) ∧ (∀ z, ψ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ K, ψ z = 1) ∧
      ∃ K' ⊆ N, IsCompact K' ∧ ∀ z ∉ K', ψ z = 0) ?_ ?_ ?_ fun x hx => ?_
  · exact ⟨fun _ => 0, .const 0, ⟨0, .const 0⟩, fun _ => ⟨le_rfl, zero_le_one⟩, by simp, ∅,
      empty_subset _, isCompact_empty, fun _ _ => rfl⟩
  · rintro s t hst ⟨ψ, h1, h2, h3, h4, h5⟩
    exact ⟨ψ, h1, h2, h3, fun z hz => h4 z (hst hz), h5⟩
  · rintro s t ⟨ψ, h1, ⟨C, h2⟩, h3, h4, K', hK'N, hK', h5⟩
      ⟨φ, i1, ⟨D, i2⟩, i3, i4, L', hL'N, hL', i5⟩
    refine ⟨fun z => max (ψ z) (φ z), h1.max i1, ⟨_, h2.max i2⟩,
      fun z => ⟨(h3 z).1.trans (le_max_left _ _), max_le (h3 z).2 (i3 z).2⟩, ?_,
      K' ∪ L', union_subset hK'N hL'N, hK'.union hL', fun z hz => ?_⟩
    · rintro z (hz | hz)
      · exact (congrArg₂ _ (h4 z hz) rfl).trans (max_eq_left (i3 z).2)
      · exact (congrArg₂ _ rfl (i4 z hz)).trans (max_eq_right (h3 z).2)
    · exact (congrArg₂ _ (h5 z fun h => hz (.inl h)) (i5 z fun h => hz (.inr h))).trans (max_self _)
  · obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hN.mem_nhds (h hx))
    refine ⟨Metric.closedBall x (r / 2), mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds x (half_pos hr)), fun z => min 1 (max 0 (2 - (2 / r) • ‖z - x‖)),
      (IsPiecewiseAffine.const 1).min ((IsPiecewiseAffine.const 0).max <|
        (IsPiecewiseAffine.const 2).sub
          ((isPiecewiseAffine_norm.comp (.sub .id (.const x))).const_smul _)), ?_,
      fun z => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, fun z hz => ?_,
      Metric.closedBall x r, hrN, isCompact_closedBall x r, fun z hz => ?_⟩
    · exact ⟨_, .const_min (.const_max ((LipschitzWith.const (2 : ℝ)).sub
        ((lipschitzWith_smul (2 / r)).comp (lipschitzWith_one_norm.comp
          (LipschitzWith.id.sub (.const x))))) 0) 1⟩
    · rw [mem_closedBall_iff_norm] at hz
      have : 2 / r * ‖z - x‖ ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hr]; linarith
      exact min_eq_left (le_max_of_le_right (by rw [smul_eq_mul]; linarith))
    · rw [mem_closedBall_iff_norm, not_le] at hz
      have : 2 ≤ 2 / r * ‖z - x‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
      exact (congrArg _ (max_eq_left (by rw [smul_eq_mul]; linarith))).trans
        (min_eq_right zero_le_one)

/-- A map of `ℝⁿ` that differs from the identity by a contraction is bijective. -/
theorem bijective_of_norm_sub_sub_le {T : (Fin n → ℝ) → Fin n → ℝ} {c : ℝ} (hc : c < 1)
    (h : ∀ y z, ‖T y - T z - (y - z)‖ ≤ c * ‖y - z‖) : Function.Bijective T := by
  have hT : ApproximatesLinearOn T
      (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) univ
        c.toNNReal := fun y _ z _ =>
    (h y z).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal c) (norm_nonneg _))
  have hc' : Subsingleton (Fin n → ℝ) ∨ c.toNNReal <
      ‖((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).symm : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial (Fin n → ℝ) with h | h
    · exact .inl h
    · refine .inr ?_
      rw [show ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).symm : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) =
        ContinuousLinearMap.id ℝ _ from rfl, ContinuousLinearMap.nnnorm_id, inv_one]
      exact Real.toNNReal_lt_one.2 hc
  exact ⟨injOn_univ.1 (hT.injOn hc'), hT.surjective hc'⟩

/-- **Pushing along parallel segments**: every point of the compact set that `g` parametrises has a
segment of direction `u` with end in `B`.  If a segment that has met the closed set `B` stays in the
open set `G`, then a piecewise affine bijection with compact support in `N \ B` moves the compact
set into `G`. -/
theorem exists_parallel_push {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {g : X → Fin n → ℝ} (hg : Continuous g) {τ : X → ℝ} (hτ : Continuous τ) (hτ0 : ∀ x, 0 ≤ τ x)
    {u : Fin n → ℝ} {N G B : Set (Fin n → ℝ)} (hN : IsOpen N) (hG : IsOpen G) (hB : IsClosed B)
    (hgN : ∀ x, 0 < τ x → ∀ t ∈ Icc 0 (τ x), g x + t • u ∈ N) (hgB : ∀ x, g x + τ x • u ∈ B)
    (hgG : ∀ x, ∀ t ∈ Icc 0 (τ x), g x + t • u ∈ B → ∀ t' ∈ Icc t (τ x), g x + t' • u ∈ G) :
    ∃ H : (Fin n → ℝ) → Fin n → ℝ, IsPiecewiseAffine H ∧ Function.Bijective H ∧
      (∃ K ⊆ N \ B, IsCompact K ∧ ∀ z ∉ K, H z = z) ∧ ∀ x, H (g x) ∈ G := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, τ x ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_range hτ).bddAbove
    exact ⟨M, fun x => hM (mem_range_self x)⟩
  let S : Set (X × ℝ × ℝ) :=
    {q | 0 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ τ q.1 ∧ g q.1 + q.2.2 • u ∈ Gᶜ}
  have hS : IsCompact S := by
    refine (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset ?_
      (fun q hq => ⟨mem_univ q.1, ⟨hq.1, (hq.2.1.trans hq.2.2.1).trans (hM q.1)⟩,
        ⟨hq.1.trans hq.2.1, hq.2.2.1.trans (hM q.1)⟩⟩)
    have h1 : IsClosed {q : X × ℝ × ℝ | 0 ≤ q.2.1} := isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed {q : X × ℝ × ℝ | q.2.1 ≤ q.2.2} := isClosed_le (by fun_prop) (by fun_prop)
    have h3 : IsClosed {q : X × ℝ × ℝ | q.2.2 ≤ τ q.1} := isClosed_le (by fun_prop) (by fun_prop)
    have h4 : IsClosed {q : X × ℝ × ℝ | g q.1 + q.2.2 • u ∈ Gᶜ} :=
      hG.isClosed_compl.preimage (by fun_prop)
    exact h1.inter (h2.inter (h3.inter h4))
  have hK : IsCompact ((fun q : X × ℝ × ℝ => g q.1 + q.2.1 • u) '' S) :=
    hS.image (by fun_prop)
  have hKN : (fun q : X × ℝ × ℝ => g q.1 + q.2.1 • u) '' S ⊆ N \ B := by
    rintro _ ⟨⟨x, t, t'⟩, ⟨h0, h1, h2, h3⟩, rfl⟩
    have hB' : g x + t • u ∉ B := fun h => h3 (hgG x t ⟨h0, h1.trans h2⟩ h t' ⟨h1, h2⟩)
    refine ⟨hgN x ((hτ0 x).lt_of_ne fun h => hB' ?_) t ⟨h0, h1.trans h2⟩, hB'⟩
    have : t = τ x := (h1.trans h2).antisymm (h ▸ h0)
    exact this ▸ hgB x
  obtain ⟨ψ, hψ, ⟨C, hC⟩, hψ01, hψ1, K', hK'N, hK', hψ0⟩ :=
    exists_isPiecewiseAffine_eqOn_one hK (hN.sdiff hB) hKN
  have hD : 0 < C * ‖u‖ + 1 := by positivity
  let ε : ℝ := (C * ‖u‖ + 1)⁻¹
  have hε : 0 < ε := inv_pos.2 hD
  have hεC : ε * (C * ‖u‖) < 1 := by
    rw [inv_mul_lt_one₀ hD]; exact lt_add_one _
  let T (z : Fin n → ℝ) : Fin n → ℝ := z + (ε * ψ z) • u
  have hT : IsPiecewiseAffine T := .add .id <|
    (IsPiecewiseAffine.of_clm (ContinuousLinearMap.toSpanSingleton ℝ u)).comp (hψ.const_smul ε)
  have hTb : Function.Bijective T := by
    refine bijective_of_norm_sub_sub_le hεC fun y z => ?_
    have h : T y - T z - (y - z) = (ε * (ψ y - ψ z)) • u := by
      simp only [T, mul_sub, sub_smul]; abel
    rw [h, norm_smul, norm_mul, Real.norm_of_nonneg hε.le]
    calc ε * ‖ψ y - ψ z‖ * ‖u‖ ≤ ε * (C * ‖y - z‖) * ‖u‖ := by
          gcongr
          exact hC.norm_sub_le y z
      _ = _ := by ring
  have hT0 {z : Fin n → ℝ} (hz : z ∉ K') : T z = z := by simp [T, hψ0 z hz]
  obtain ⟨m, hm⟩ := exists_nat_gt (M / ε)
  have key (x : X) (k : ℕ) : ∃ t ∈ Icc 0 (τ x), T^[k] (g x) = g x + t • u ∧
      ((∀ t' ∈ Icc t (τ x), g x + t' • u ∈ G) ∨ k * ε ≤ t) := by
    induction k with
    | zero => exact ⟨0, ⟨le_rfl, hτ0 x⟩, by simp, .inr (by simp)⟩
    | succ k ih =>
      obtain ⟨t, ht, h, h'⟩ := ih
      have hend : ψ (g x + τ x • u) = 0 := hψ0 _ fun h => (hK'N h).2 (hgB x)
      have hle : ψ (g x + t • u) ≤ C * ((τ x - t) * ‖u‖) := by
        have h := hC.norm_sub_le (g x + t • u) (g x + τ x • u)
        rw [hend, sub_zero, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, ← norm_neg (t - τ x),
          neg_sub, Real.norm_of_nonneg (sub_nonneg.2 ht.2)] at h
        exact (le_abs_self _).trans h
      have hstep : t + ε * ψ (g x + t • u) ≤ τ x := by
        have h1 : ε * ψ (g x + t • u) ≤ ε * (C * ((τ x - t) * ‖u‖)) :=
          mul_le_mul_of_nonneg_left hle hε.le
        have h2 : ε * (C * ((τ x - t) * ‖u‖)) ≤ 1 * (τ x - t) := by
          calc _ = ε * (C * ‖u‖) * (τ x - t) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hεC.le (sub_nonneg.2 ht.2)
        linarith
      have hpos : 0 ≤ ε * ψ (g x + t • u) := mul_nonneg hε.le (hψ01 _).1
      refine ⟨t + ε * ψ (g x + t • u), ⟨add_nonneg ht.1 hpos, hstep⟩, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', h]
        simp only [T, add_smul, add_assoc]
      by_cases hgood : ∀ t' ∈ Icc t (τ x), g x + t' • u ∈ G
      · exact .inl fun t' ht' => hgood t' ⟨(le_add_of_nonneg_right hpos).trans ht'.1, ht'.2⟩
      · refine .inr ?_
        have h1 := h'.resolve_left hgood
        push Not at hgood
        obtain ⟨t', ht', hG'⟩ := hgood
        rw [hψ1 _ ⟨(x, t, t'), ⟨ht.1, ht'.1, ht'.2, hG'⟩, rfl⟩]
        push_cast
        linarith
  refine ⟨T^[m], ?_, hTb.iterate m, ⟨K', hK'N, hK', fun z hz => Function.iterate_fixed (hT0 hz) m⟩,
    fun x => ?_⟩
  · clear hm
    induction m with
    | zero => exact .id
    | succ m ih => exact ih.comp hT
  · obtain ⟨t, ht, h, h'⟩ := key x m
    rw [h]
    refine h'.elim (fun h => h t ⟨le_rfl, ht.2⟩) fun h => ?_
    have := (div_lt_iff₀ hε).1 hm
    linarith [ht.2, hM x]

end PLTopology

end
