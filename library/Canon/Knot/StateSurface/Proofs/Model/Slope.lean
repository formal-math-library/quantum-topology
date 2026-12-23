/-
The depth of a disc grows away from its rim at a positive rate along transverse lines.
-/
import Canon.Knot.StateSurface.Proofs.Model.Discs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The slope of the depth at the rims

Near a point of a state circle take coordinates `(t, w)` in which the circle is the graph of a
Lipschitz function of `t`. Then the disc is one side of the graph and its depth grows at a
positive rate along the lines `t = const`: a ball about the lower of two points which misses the
circle, pushed along the line, gives a larger one about the upper point.

## Main results

* `SkeinStructure.StateSurface.exists_infDist_slope`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.exists_side`
-/

open Set Filter Topology Metric

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If near a point a closed set is a Lipschitz graph and an open set is one side of it, then on
this side the distance to the closed set grows along the lines transverse to the graph at a
positive rate. -/
theorem exists_infDist_slope {Γ : ℝ × ℝ → E} {A : (ℝ × ℝ) ≃L[ℝ] E} {t₀ : ℝ} {g : ℝ → ℝ}
    {K : NNReal} {σ : ℝ} {U C : Set E} (hΓ : HasStrictFDerivAt Γ (A : ℝ × ℝ →L[ℝ] E) (t₀, g t₀))
    (hg : LipschitzWith K g) (hσ : σ = 1 ∨ σ = -1)
    (hUC : ∀ᶠ p in 𝓝 (t₀, g t₀),
      (Γ p ∈ U ↔ 0 < σ * (p.2 - g p.1)) ∧ (Γ p ∈ C ↔ p.2 = g p.1))
    (hconn : ∀ T : Set E, IsPreconnected T → Disjoint T C → (T ∩ U).Nonempty → T ⊆ U) :
    ∃ c > 0, ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t₀, g t₀, g t₀), 0 ≤ σ * (p.2.1 - g p.1) →
      σ * p.2.1 < σ * p.2.2 →
        infDist (Γ (p.1, p.2.1)) C + c * |p.2.2 - p.2.1| ≤ infDist (Γ (p.1, p.2.2)) C := by
  have hq : Γ (t₀, g t₀) ∈ C := hUC.self_of_nhds.2.2 rfl
  have hne : C.Nonempty := ⟨_, hq⟩
  set M : ℝ := ‖(A.symm : E →L[ℝ] ℝ × ℝ)‖ + 1
  have hM : 0 < M := by positivity
  have hMle : ∀ d, ‖d‖ ≤ M * ‖A d‖ := fun d => by
    have h := (A.symm : E →L[ℝ] ℝ × ℝ).le_opNorm (A d)
    rw [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply] at h
    nlinarith [norm_nonneg (A d)]
  set θ : ℝ := 1 / (2 * (1 + K))
  have hθ : 0 < θ := by positivity
  have hθK : θ * (1 + K) = 1 / 2 := by
    simp only [θ]
    field_simp
  have hθ1 : θ ≤ 1 / 2 := by nlinarith [K.coe_nonneg]
  set η : ℝ := θ / (8 * M) with hηdef
  have hη : 0 < η := by positivity
  set c : ℝ := θ / (4 * M) with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨s, hs, hap⟩ := hΓ.approximates_deriv_on_nhds (c := ⟨η, hη.le⟩)
    (Or.inr (show (0 : NNReal) < ⟨η, hη.le⟩ from hη))
  refine ⟨c, hc, ?_⟩
  have himage : Γ '' (s ∩ {p | (Γ p ∈ U ↔ 0 < σ * (p.2 - g p.1)) ∧ (Γ p ∈ C ↔ p.2 = g p.1)}) ∈
      𝓝 (Γ (t₀, g t₀)) := by
    rw [← hΓ.map_nhds_eq_of_equiv]
    exact image_mem_map (inter_mem hs hUC)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 himage
  have hc1 : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ) := by fun_prop
  have hc2 : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.2) : ℝ × ℝ) := by fun_prop
  have hgood := inter_mem (inter_mem hs hUC)
    (hΓ.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (show 0 < ρ / 4 by positivity)))
  have hdiff : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t₀, g t₀, g t₀), c * |p.2.2 - p.2.1| < ρ / 4 :=
    (show Continuous fun p : ℝ × ℝ × ℝ => c * |p.2.2 - p.2.1| by fun_prop).continuousAt
      |>.eventually_lt continuousAt_const (by simp only [sub_self, abs_zero, mul_zero]; linarith)
  filter_upwards [hc1.continuousAt.preimage_mem_nhds hgood,
    hc2.continuousAt.preimage_mem_nhds hgood,
    hdiff] with p hp1 hp2 hd h0 hlt
  obtain ⟨⟨hxs, hxiff⟩, hxb⟩ := hp1
  obtain ⟨⟨hys, -⟩, hyb⟩ := hp2
  obtain ⟨t, w, w'⟩ := p
  set x := Γ (t, w)
  set y := Γ (t, w')
  set r := infDist x C
  set h := |w' - w| with hh
  have hhpos : 0 < h := abs_pos.2 fun he => by
    rw [sub_eq_zero] at he
    exact hlt.ne (by rw [he])
  have hr : r < ρ / 4 := lt_of_le_of_lt (infDist_le_dist_of_mem hq) hxb
  have hxU : 0 < r → x ∈ U := fun hpos => by
    refine hxiff.1.2 (lt_of_le_of_ne h0 fun he => ?_)
    have hw : w = g t := sub_eq_zero.1
      ((mul_eq_zero.1 he.symm).resolve_left (by rcases hσ with e | e <;> rw [e] <;> norm_num))
    exact hpos.ne' (infDist_zero_of_mem (hxiff.2.2 hw))
  refine (le_infDist hne).2 fun z hz => ?_
  by_contra hcon
  push Not at hcon
  rw [dist_comm] at hcon
  set e := z - y
  have he : ‖e‖ < r + c * h := by rw [← dist_eq_norm]; exact hcon
  have hsum : 0 < r + c * h := add_pos_of_nonneg_of_pos infDist_nonneg (mul_pos hc hhpos)
  set l := r / (r + c * h) with hl
  have hl0 : 0 ≤ l := div_nonneg infDist_nonneg hsum.le
  have hl1 : 1 - l = c * h / (r + c * h) := by rw [hl]; field_simp; ring
  set z' := x + l • e with hz'
  have hz'x : ‖z' - x‖ ≤ r := by
    rw [hz', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl0, hl, div_mul_eq_mul_div,
      div_le_iff₀ hsum]
    exact mul_le_mul_of_nonneg_left he.le infDist_nonneg
  have hrest : ‖(1 - l) • e‖ ≤ c * h := by
    rw [hl1, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hsum]
    exact mul_le_mul_of_nonneg_left he.le (by positivity)
  have hnear : ∀ v, dist v x ≤ r → v ∈ ball (Γ (t₀, g t₀)) ρ := fun v hv => by
    rw [mem_ball]
    linarith [dist_triangle v x (Γ (t₀, g t₀)), mem_ball.1 hxb]
  have hzball : z ∈ ball (Γ (t₀, g t₀)) ρ := by
    rw [mem_ball]
    linarith [dist_triangle z y (Γ (t₀, g t₀)), mem_ball.1 hyb]
  obtain ⟨P', ⟨hP's, hP'iff⟩, hP'⟩ := hball (hnear z' (by rwa [dist_eq_norm]))
  obtain ⟨P, ⟨hPs, hPiff⟩, hP⟩ := hball hzball
  rw [mem_ofPred_eq] at hP'iff hPiff hxiff
  have hP'side : 0 ≤ σ * (P'.2 - g P'.1) := by
    by_cases hz'e : z' = x
    · rcases eq_or_lt_of_le (infDist_nonneg (x := x) (s := C)) with hr0 | hr0
      · by_contra hneg
        have hxC : x ∈ U ∨ x ∈ C := by
          rcases h0.eq_or_lt with e0 | e0
          · exact Or.inr (hxiff.2.2 (sub_eq_zero.1 ((mul_eq_zero.1 e0.symm).resolve_left
              (by rcases hσ with e | e <;> rw [e] <;> norm_num))))
          · exact Or.inl (hxiff.1.2 e0)
        rw [hP', hz'e] at hP'iff
        rcases hxC with hx | hx
        · exact hneg (hP'iff.1.1 hx).le
        · exact hneg (by rw [hP'iff.2.1 hx]; simp)
      · rw [hP', hz'e] at hP'iff
        exact (hP'iff.1.1 (hxU hr0)).le
    · have hrpos : 0 < r := lt_of_lt_of_le (norm_pos_iff.2 (sub_ne_zero.2 hz'e)) hz'x
      have hseg : segment ℝ x z' ⊆ U := by
        refine hconn _ (convex_segment x z').isPreconnected (disjoint_left.2 fun v hv hvC => ?_)
          ⟨x, left_mem_segment ℝ x z', hxU hrpos⟩
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
        have hv2 : a • x + b • z' - x = (b * l) • e := by
          rw [hz', show a = 1 - b by linarith]
          module
        have hle := infDist_le_dist_of_mem (x := x) hvC
        rw [dist_comm, dist_eq_norm, hv2, norm_smul, Real.norm_of_nonneg (mul_nonneg hb hl0)] at hle
        have hbl : b * l * ‖e‖ ≤ l * ‖e‖ := by
          nlinarith [mul_nonneg hl0 (norm_nonneg e), hab, ha]
        have hlt' : l * ‖e‖ < r := by
          rw [hl, div_mul_eq_mul_div, div_lt_iff₀ hsum]
          exact mul_lt_mul_of_pos_left he hrpos
        linarith
      exact ((hP' ▸ hP'iff).1.1 (hseg (right_mem_segment ℝ x z'))).le
  set Δ := P - P'
  set v : ℝ × ℝ := (0, w' - w) with hv
  have hvn : ‖v‖ = h := by simp [hv, Prod.norm_def, hh]
  have e1 : ‖z - z' - A Δ‖ ≤ η * ‖Δ‖ := by
    rw [← hP, ← hP']
    exact hap P hPs P' hP's
  have e2 : ‖y - x - A v‖ ≤ η * h := by
    have := hap (t, w') hys (t, w) hxs
    rw [show ((t, w') : ℝ × ℝ) - (t, w) = v by simp [hv]] at this
    rwa [hvn] at this
  have e3 : A (Δ - v) = (y - x - A v) - (z - z' - A Δ) + (1 - l) • e := by
    simp only [map_sub, hz', e]
    module
  have hΔ : ‖Δ - v‖ ≤ θ * h := by
    have h1 : ‖Δ - v‖ ≤ M * (η * h + η * ‖Δ‖ + c * h) := by
      refine (hMle _).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
      rw [e3]
      linarith [norm_add_le (y - x - A v - (z - z' - A Δ)) ((1 - l) • e),
        norm_sub_le (y - x - A v) (z - z' - A Δ)]
    have h2 : ‖Δ‖ ≤ ‖Δ - v‖ + h := by linarith [norm_sub_norm_le Δ v, hvn]
    have h3 : M * η = θ / 8 := by rw [hηdef]; field_simp
    have h4 : M * c = θ / 4 := by rw [hcdef]; field_simp
    have h5 : M * (η * h + η * ‖Δ‖ + c * h) = θ / 8 * h + θ / 8 * ‖Δ‖ + θ / 4 * h := by
      linear_combination (h + ‖Δ‖) * h3 + h * h4
    nlinarith [norm_nonneg (Δ - v), mul_le_mul_of_nonneg_left h2
      (show (0 : ℝ) ≤ θ / 8 by positivity)]
  have hd1 : |P.1 - P'.1| ≤ θ * h := by
    have := norm_fst_le (Δ - v)
    simp only [Δ, hv, Prod.fst_sub, sub_zero, Real.norm_eq_abs] at this
    exact this.trans (by simpa [Δ, hv] using hΔ)
  have hd2 : |P.2 - P'.2 - (w' - w)| ≤ θ * h := by
    have := norm_snd_le (Δ - v)
    simp only [Δ, hv, Prod.snd_sub, Real.norm_eq_abs] at this
    exact this.trans (by simpa [Δ, hv] using hΔ)
  have hg1 : |g P.1 - g P'.1| ≤ K * (θ * h) := by
    have := hg.dist_le_mul P.1 P'.1
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_left hd1 K.coe_nonneg)
  have hK' : K * (θ * h) + θ * h = h / 2 := by linear_combination h * hθK
  have hpos : 0 < σ * (P.2 - g P.1) := by
    obtain ⟨a1, a2⟩ := abs_le.1 hd2
    obtain ⟨b1, b2⟩ := abs_le.1 hg1
    rcases hσ with e | e <;> rw [e] at hlt hP'side ⊢
    · have : h = w' - w := abs_of_pos (by linarith)
      linarith
    · have : h = w - w' := by rw [hh, abs_of_neg (by linarith)]; ring
      linarith
  have hzero := hPiff.2.1 (show Γ P ∈ C by rw [hP]; exact hz)
  rw [hzero, sub_self, mul_zero] at hpos
  exact lt_irrefl _ hpos

end

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D}

namespace BoxSystem.StateDiscs

variable (S : X.StateDiscs)

/-- Near a point of a state circle at which it is a Lipschitz graph in some coordinates, the disc
of the circle is one side of the graph and its depth grows away from it at a positive rate. -/
theorem exists_side {j : Fin S.count} {Γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    {A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} {g : ℝ → ℝ} {K : NNReal}
    (hΓ : HasStrictFDerivAt Γ (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (t₀, g t₀))
    (hg : LipschitzWith K g) (hq : Γ (t₀, g t₀) ∈ S.circle j)
    (hS : ∀ᶠ p in 𝓝 (t₀, g t₀), Γ p ∈ X.stateCurves ↔ p.2 = g p.1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ᶠ p in 𝓝 (t₀, g t₀), (Γ p ∈ S.disc j ↔ 0 ≤ σ * (p.2 - g p.1)) ∧
        (Γ p ∈ S.circle j ↔ p.2 = g p.1)) ∧
      ∃ c > 0, ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t₀, g t₀, g t₀), 0 ≤ σ * (p.2.1 - g p.1) →
        σ * p.2.1 < σ * p.2.2 →
          S.depth j (Γ (p.1, p.2.1)) + c * |p.2.2 - p.2.1| ≤ S.depth j (Γ (p.1, p.2.2)) := by
  set p₀ : ℝ × ℝ := (t₀, g t₀)
  -- near the point the state circles are this circle alone
  have honly : ∀ᶠ q in 𝓝 (Γ p₀), q ∈ X.stateCurves ↔ q ∈ S.circle j := by
    have hcl : ∀ k, IsClosed (S.circle k) := fun k =>
      ((isCompact_sphere (0 : ℂ) 1).image (S.param k).continuous).isClosed
    have hev : ∀ᶠ q in 𝓝 (Γ p₀), ∀ k, k ≠ j → q ∉ S.circle k := eventually_all.2 fun k => by
      by_cases hk : k = j
      · exact Eventually.of_forall fun q h => absurd hk h
      · filter_upwards [(hcl k).isOpen_compl.mem_nhds
          (disjoint_left.1 (S.disjoint (Ne.symm hk)) hq)] with q hq' _
        exact hq'
    filter_upwards [hev] with q hqk
    refine ⟨fun h => ?_, fun h => S.circle_subset j h⟩
    rw [← S.iUnion_eq] at h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    by_contra hne
    exact hqk k (fun e => hne (e ▸ hk)) hk
  have hgraph : ∀ᶠ p in 𝓝 p₀, Γ p ∈ S.circle j ↔ p.2 = g p.1 :=
    ((hΓ.continuousAt.eventually honly).and hS).mono fun p h => h.1.symm.trans h.2
  obtain ⟨η, hη, hηsub⟩ := Metric.eventually_nhds_iff.1 hgraph
  -- a rectangle that the graph crosses
  obtain ⟨ν, hν, hνg⟩ := Metric.continuous_iff.1 hg.continuous t₀ η hη
  set α := min ν η
  have hα : 0 < α := lt_min hν hη
  set R : Set (ℝ × ℝ) := Ioo (t₀ - α) (t₀ + α) ×ˢ Ioo (g t₀ - η) (g t₀ + η)
  have hR : R ∈ 𝓝 p₀ := prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    (Ioo_mem_nhds (by linarith) (by linarith))
  have hRgraph : ∀ p ∈ R, (Γ p ∈ S.circle j ↔ p.2 = g p.1) := fun p hp => by
    refine hηsub ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (lt_of_lt_of_le (abs_sub_lt_iff.2 ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩)
      (min_le_right _ _)) (abs_sub_lt_iff.2 ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩)
  have hgR : ∀ t ∈ Ioo (t₀ - α) (t₀ + α), |g t - g t₀| < η := fun t ht => by
    rw [← Real.dist_eq]
    exact hνg t (lt_of_lt_of_le (abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (min_le_left _ _))
  have hΓc : ∀ᶠ p in 𝓝 p₀, ContinuousAt Γ p := by
    obtain ⟨s, hs, hap⟩ := hΓ.approximates_deriv_on_nhds (c := 1) (Or.inr one_pos)
    filter_upwards [interior_mem_nhds.2 hs] with p hp
    exact hap.continuousOn.continuousAt (mem_interior_iff_mem_nhds.1 hp)
  obtain ⟨η', hη', hη'sub⟩ := Metric.eventually_nhds_iff.1 hΓc
  -- a smaller rectangle on which the coordinates are continuous
  set β := min α (η' / 2)
  set γ := min η (η' / 2)
  have hβ : 0 < β := lt_min hα (by linarith)
  have hγ : 0 < γ := lt_min hη (by linarith)
  obtain ⟨ν', hν', hν'g⟩ := Metric.continuous_iff.1 hg.continuous t₀ γ hγ
  set β' := min β ν'
  have hβ' : 0 < β' := lt_min hβ hν'
  set R' : Set (ℝ × ℝ) := Ioo (t₀ - β') (t₀ + β') ×ˢ Ioo (g t₀ - γ) (g t₀ + γ)
  have hR'nhds : R' ∈ 𝓝 p₀ := prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    (Ioo_mem_nhds (by linarith) (by linarith))
  have hR'R : R' ⊆ R := prod_mono
    (Ioo_subset_Ioo (by linarith [min_le_left β ν', min_le_left α (η' / 2)])
      (by linarith [min_le_left β ν', min_le_left α (η' / 2)]))
    (Ioo_subset_Ioo (by linarith [min_le_left η (η' / 2)]) (by linarith [min_le_left η (η' / 2)]))
  have hgR' : ∀ t ∈ Ioo (t₀ - β') (t₀ + β'), g t₀ - γ < g t ∧ g t < g t₀ + γ := fun t ht => by
    have := hν'g t (lt_of_lt_of_le (abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (min_le_right β ν'))
    rw [Real.dist_eq] at this
    obtain ⟨a, b⟩ := abs_sub_lt_iff.1 this
    exact ⟨by linarith, by linarith⟩
  have hR'c : ContinuousOn Γ R' := fun p hp => by
    refine (hη'sub ?_).continuousWithinAt
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have := min_le_left β ν'
    have := min_le_right α (η' / 2)
    have := min_le_right η (η' / 2)
    exact max_lt (abs_sub_lt_iff.2 ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩)
      (abs_sub_lt_iff.2 ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩)
  -- each side lies inside or outside
  have hside : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
      (∀ p ∈ R', 0 < τ * (p.2 - g p.1) → Γ p ∈ S.openDisc j) ∨
        ∀ p ∈ R', 0 < τ * (p.2 - g p.1) → Γ p ∉ S.disc j := by
    intro τ hτ
    set T : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (p.1, g p.1 + p.2 * (g t₀ + τ * γ - g p.1))) ''
      (Ioo (t₀ - β') (t₀ + β') ×ˢ Ioo 0 1) with hT
    have hTR : ∀ q ∈ T, q ∈ R' ∧ 0 < τ * (q.2 - g q.1) := by
      rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      obtain ⟨a, b⟩ := hgR' t ht
      have h1 : 0 < τ * (g t₀ + τ * γ - g t) := by rcases hτ with e | e <;> rw [e] <;> linarith
      refine ⟨⟨ht, ?_⟩, ?_⟩
      · rcases hτ with e | e <;> simp only [e, mem_Ioo] at h1 ⊢ <;>
          constructor <;> nlinarith [hu.1, hu.2]
      · calc (0 : ℝ) < u * (τ * (g t₀ + τ * γ - g t)) := mul_pos hu.1 h1
          _ = _ := by simp only []; ring
    have hmem : ∀ p ∈ R', 0 < τ * (p.2 - g p.1) → p ∈ T := by
      rintro ⟨t, w⟩ ⟨ht, hw⟩ hpos
      obtain ⟨a, b⟩ := hgR' t ht
      have hne : g t₀ + τ * γ - g t ≠ 0 := by
        rcases hτ with e | e <;> rw [e] <;> intro h <;> linarith
      refine ⟨(t, (w - g t) / (g t₀ + τ * γ - g t)), ⟨ht, ?_⟩, by ext <;> simp [hne]⟩
      rcases hτ with e | e <;> simp only [e] at hpos hne ⊢ <;> constructor
      · exact div_pos (by linarith) (by linarith)
      · rw [div_lt_one (by linarith)]; linarith [hw.2]
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · rw [div_lt_one_of_neg (by linarith)]; linarith [hw.1]
    have hTp : IsPreconnected (Γ '' T) := by
      refine IsPreconnected.image ?_ Γ (hR'c.mono fun q hq => (hTR q hq).1)
      refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
      have := hg.continuous
      fun_prop
    have hTd : Disjoint (Γ '' T) (S.circle j) := disjoint_left.2 fun _ ⟨q, hq, he⟩ hc => by
      obtain ⟨h1, h2⟩ := hTR q hq
      rw [(hRgraph q (hR'R h1)).1 (he ▸ hc), sub_self, mul_zero] at h2
      exact lt_irrefl _ h2
    exact (S.subset_openDisc_or j hTp hTd).imp
      (fun h p hp hpos => h ⟨p, hmem p hp hpos, rfl⟩) fun h p hp hpos => h ⟨p, hmem p hp hpos, rfl⟩
  have himg : Γ '' R' ∈ 𝓝 (Γ p₀) := by
    rw [← hΓ.map_nhds_eq_of_equiv]
    exact image_mem_map hR'nhds
  have hzero : ∀ p ∈ R', p.2 = g p.1 → Γ p ∈ S.circle j := fun p hp h =>
    (hRgraph p (hR'R hp)).2 h
  have hin : ∃ p ∈ R', Γ p ∈ S.openDisc j := by
    have hcl : Γ p₀ ∈ closure (S.openDisc j) :=
      frontier_subset_closure ((S.frontier_openDisc j).symm ▸ hq)
    obtain ⟨q, ⟨p, hp, rfl⟩, hq'⟩ := mem_closure_iff_nhds.1 hcl _ himg
    exact ⟨p, hp, hq'⟩
  have hout : ∃ p ∈ R', Γ p ∉ S.disc j := by
    have hcl : Γ p₀ ∈ closure (S.disc j)ᶜ := by
      rw [closure_compl, S.interior_disc]
      exact fun hc => disjoint_left.1 (S.disjoint_openDisc_circle j) hc hq
    obtain ⟨q, ⟨p, hp, rfl⟩, hq'⟩ := mem_closure_iff_nhds.1 hcl _ himg
    exact ⟨p, hp, hq'⟩
  obtain ⟨σ, hσ, hpos, hneg⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ p ∈ R', 0 < σ * (p.2 - g p.1) → Γ p ∈ S.openDisc j) ∧
      ∀ p ∈ R', σ * (p.2 - g p.1) < 0 → Γ p ∉ S.disc j := by
    rcases hside 1 (Or.inl rfl) with h1 | h1 <;> rcases hside (-1) (Or.inr rfl) with h2 | h2
    · obtain ⟨p, hp, hnp⟩ := hout
      rcases lt_trichotomy (p.2 - g p.1) 0 with h | h | h
      · exact absurd (S.openDisc_subset_disc j (h2 p hp (by linarith))) hnp
      · exact absurd (S.circle_subset_disc j (hzero p hp (sub_eq_zero.1 h))) hnp
      · exact absurd (S.openDisc_subset_disc j (h1 p hp (by linarith))) hnp
    · exact ⟨1, Or.inl rfl, h1, fun p hp h => h2 p hp (by linarith)⟩
    · exact ⟨-1, Or.inr rfl, h2, fun p hp h => h1 p hp (by linarith)⟩
    · obtain ⟨p, hp, hip⟩ := hin
      rcases lt_trichotomy (p.2 - g p.1) 0 with h | h | h
      · exact absurd (S.openDisc_subset_disc j hip) (h2 p hp (by linarith))
      · exact absurd hip fun hc => disjoint_left.1 (S.disjoint_openDisc_circle j) hc
          (hzero p hp (sub_eq_zero.1 h))
      · exact absurd (S.openDisc_subset_disc j hip) (h1 p hp (by linarith))
  have hσ0 : σ ≠ 0 := by rcases hσ with e | e <;> rw [e] <;> norm_num
  have hiff : ∀ p ∈ R', (Γ p ∈ S.openDisc j ↔ 0 < σ * (p.2 - g p.1)) ∧
      (Γ p ∈ S.disc j ↔ 0 ≤ σ * (p.2 - g p.1)) := by
    intro p hp
    rcases lt_trichotomy (σ * (p.2 - g p.1)) 0 with h | h | h
    · exact ⟨iff_of_false (fun hc => hneg p hp h (S.openDisc_subset_disc j hc)) h.not_gt,
        iff_of_false (hneg p hp h) h.not_ge⟩
    · have hc := hzero p hp (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hσ0))
      exact ⟨iff_of_false (fun ho => disjoint_left.1 (S.disjoint_openDisc_circle j) ho hc)
        h.le.not_gt, iff_of_true (S.circle_subset_disc j hc) h.ge⟩
    · exact ⟨iff_of_true (hpos p hp h) h,
        iff_of_true (S.openDisc_subset_disc j (hpos p hp h)) h.le⟩
  refine ⟨σ, hσ, ?_, ?_⟩
  · filter_upwards [hR'nhds] with p hp
    exact ⟨(hiff p hp).2, hRgraph p (hR'R hp)⟩
  · obtain ⟨c, hc, hlt⟩ := exists_infDist_slope (U := S.openDisc j) (C := S.circle j) hΓ hg hσ
      (by filter_upwards [hR'nhds] with p hp using ⟨(hiff p hp).1, hRgraph p (hR'R hp)⟩)
      (fun T hT hd hne => (S.subset_openDisc_or j hT hd).resolve_right fun h => by
        obtain ⟨v, hv, hv'⟩ := hne
        exact h hv (S.openDisc_subset_disc j hv'))
    refine ⟨c, hc, ?_⟩
    have hc1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ)) (t₀, g t₀, g t₀) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
    have hc2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => ((p.1, p.2.2) : ℝ × ℝ)) (t₀, g t₀, g t₀) :=
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
    have hdepth : ∀ᶠ p in 𝓝 p₀,
        0 ≤ σ * (p.2 - g p.1) → S.depth j (Γ p) = infDist (Γ p) (S.circle j) := by
      filter_upwards [hR'nhds, hΓ.continuousAt.eventually (S.eventually_depth_eq hq)]
        with p hp hd h0
      rw [hd, gap]
      split_ifs with ho
      · rfl
      · refine (infDist_zero_of_mem (hzero p hp ?_)).symm
        rcases h0.eq_or_lt with h | h
        · exact sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left hσ0)
        · exact absurd ((hiff p hp).1.2 h) ho
    filter_upwards [hlt, hc1.eventually hdepth, hc2.eventually hdepth] with p hp h1 h2 h0 hww
    rw [h1 h0, h2 (by linarith)]
    exact hp h0 hww

end BoxSystem.StateDiscs

end SkeinStructure.StateSurface
