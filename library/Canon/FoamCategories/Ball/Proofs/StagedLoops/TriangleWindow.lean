/-
Parameter windows about the three branches over a double point of the rest.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.TriangleBranches
import Canon.Lemmas.Diagram.EventTriangle

/-!
# Windows about three branches

At the level of a double point of the rest three branches of the shadow are over its point: two
of the rest and the middle of the arc.  Small windows about their parameters hold all the
parameters near that point and tell the branches apart.

## Main results

* `FloerLinks.Sweep.IsTriangleWindow`: what the windows satisfy.
* `FloerLinks.Sweep.IsSweepRest.exists_triangleWindow`: **small windows satisfy it.**
* `FloerLinks.Sweep.IsSweepRest.exists_branch_over`: only the three branches are over the
  point.
-/

noncomputable section

open FoamCat Knot Set Filter
open FloerLinks.SphereLoops
open Diagram (vertProj planeDet SameParam)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L M K : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ σ : ℝ}

/-- What small windows of half width `w` about the parameters `τ` of the branches `I` of the
shadow of `K` over one point satisfy: branches zero and one are off the arc and rise in level,
branch two is on the middle, each one runs out of its point within `ε`, they are apart, and the two
of the rest meet once. -/
structure IsTriangleWindow (M K : Link (𝓡 3) Space n) (i : Fin n) (a b θ₁ θ₂ c σ ε : ℝ)
    (I : Fin 3 → Fin n) (τ : Fin 3 → ℝ) (w : ℝ) : Prop where
  pos : 0 < w
  small : w < Real.pi
  rest : ∀ q : Fin 3, q ≠ 2 → ∀ v, |v - τ q| ≤ w → OffArc i a b (I q) v ∧ |M (I q) v 0| < 1 ∧
    0 < deriv (level M c σ (I q)) v
  middle : ∀ v, |v - τ 2| ≤ w → v ∈ Ioo θ₁ θ₂ ∧ |M i v 0| < 1
  radial : ∀ q t, |t - τ q| ≤ w → t ≠ τ q → 0 < (t - τ q) *
    inner ℝ (vertProj (K (I q) t) - vertProj (K (I q) (τ q)))
      (deriv (fun u => vertProj (K (I q) u)) t)
  near : ∀ q t, |t - τ q| ≤ w → dist (vertProj (K (I q) t)) (vertProj (K (I q) (τ q))) < ε
  apart : ∀ q q', q ≠ q' → ∀ s t, |s - τ q| ≤ w → |t - τ q'| ≤ w →
    ¬ SameParam (I q) (I q') s t
  meet : ∀ s t, |s - τ 0| ≤ w → |t - τ 1| ≤ w →
    vertProj (M (I 0) s) = vertProj (M (I 1) t) → s = τ 0 ∧ t = τ 1

/-- A property near a parameter holds on all small windows about it. -/
theorem eventually_window {P : ℝ → Prop} {τ : ℝ} (hP : ∀ᶠ v in 𝓝 τ, P v) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ v, |v - τ| ≤ w → P v := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hP
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ)] with w hw v hv
  exact hball (by rw [Real.dist_eq]; exact hv.trans_lt hw)

namespace IsTriangleWindow

variable {ε w : ℝ} {I : Fin 3 → Fin n} {τ : Fin 3 → ℝ}
  (W : IsTriangleWindow M K i a b θ₁ θ₂ c σ ε I τ w)

include W

/-- Parameters of one branch over one point of the shadow at rest are one. -/
theorem rest_injOn {q : Fin 3} (hq : q ≠ 2) {s t : ℝ} (hs : |s - τ q| ≤ w) (ht : |t - τ q| ≤ w)
    (e : vertProj (M (I q) s) = vertProj (M (I q) t)) : s = t := by
  obtain ⟨e₀, e₁⟩ := vertProj_eq_iff_coord.1 e
  refine (strictMonoOn_of_deriv_pos (convex_Icc (τ q - w) (τ q + w))
    (contDiff_level M c σ (I q)).continuous.continuousOn fun v hv => ?_).injOn
    ?_ ?_ (show level M c σ (I q) s = level M c σ (I q) t by rw [level, level, e₀, e₁])
  · obtain ⟨h₁, h₂⟩ := interior_subset hv
    exact (W.rest q hq v (abs_le.2 ⟨by linarith, by linarith⟩)).2.2
  all_goals constructor <;> linarith [abs_le.1 hs, abs_le.1 ht]

end IsTriangleWindow

namespace IsSweepRest

variable (h : IsSweepRest L M i a b ρ c θ₁ θ₂) {j k : Fin n} {θ κ φ : ℝ}
  (hj : OffArc i a b j θ) (hk : OffArc i a b k κ) (hp : planeProj (M j θ) = planeProj (M k κ))
  (hlt : M k κ 2 < M j θ 2)

include h hj hk hp hlt

omit h hj hk in
/-- The double point is double. -/
theorem isDouble_pair : DrawingCode.IsDouble M (M j θ) ∧ DrawingCode.IsDouble M (M k κ) :=
  ⟨⟨mem_iUnion.2 ⟨j, θ, rfl⟩, M k κ, mem_iUnion.2 ⟨k, κ, rfl⟩,
    fun e => hlt.ne (congrArg (fun p : Space => p 2) e), hp.symm⟩,
    ⟨mem_iUnion.2 ⟨k, κ, rfl⟩, M j θ, mem_iUnion.2 ⟨j, θ, rfl⟩,
    fun e => hlt.ne' (congrArg (fun p : Space => p 2) e), hp⟩⟩

omit h in
/-- The three branches are three parameter points. -/
theorem not_sameParam_branches (hφ : φ ∈ Ioo a b) :
    ¬ SameParam j k θ κ ∧ ¬ SameParam j i θ φ ∧ ¬ SameParam k i κ φ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, z, hz⟩
    rw [show θ = κ + z * (2 * Real.pi) by linarith, (M.periodic j).int_mul z κ] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨rfl, z, hz⟩
    exact not_offArc (z := z) hφ (by rwa [show φ + z * (2 * Real.pi) = θ by linarith])
  · rintro ⟨rfl, z, hz⟩
    exact not_offArc (z := z) hφ (by rwa [show φ + z * (2 * Real.pi) = κ by linarith])

variable (hσ : σ = 1 ∨ σ = -1)
  (hK : ∀ l v, K l v = sweptCurve M i ρ σ (sideLine c σ (level M c σ j θ)) l v)
  (hpos : 0 < planeDet (deriv (fun u => vertProj (M j u)) θ)
    (deriv (fun u => vertProj (M k u)) κ))
  (hφ : φ ∈ Ioo θ₁ θ₂) (hX : M i φ 0 = M j θ 0)

include hσ hK hφ hX

/-- The middle and both branches are over one point. -/
theorem branches_eq :
    vertProj (K k κ) = vertProj (K j θ) ∧ vertProj (K i φ) = vertProj (K j θ) := by
  refine ⟨?_, (h.middle_meet_iff hK hφ (hX ▸ (h.abs_place_lt hj hk hp hlt).le) hj).2
    ⟨hX, ?_⟩⟩
  · rw [h.swept_off hK hk, h.swept_off hK hj, vertProj_eq_iff, hp]
  · rw [restGap_sideLine hσ h.pos.ne']
    simp

include hpos in
/-- **Small windows satisfy the conditions.** -/
theorem exists_triangleWindow {ε : ℝ} (hε : 0 < ε) :
    ∃ w, IsTriangleWindow M K i a b θ₁ θ₂ c σ ε ![j, k, i] ![θ, κ, φ] w := by
  have hz := h.abs_place_lt hj hk hp hlt
  obtain ⟨dj, dk⟩ := isDouble_pair hp hlt
  obtain ⟨njk, nji, nki⟩ := not_sameParam_branches hj hk hp hlt
    (show φ ∈ Ioo a b from ⟨h.turn_mem.1.trans hφ.1, hφ.2.trans h.turn_mem.2.2⟩)
  have hzk : |M k κ 0| < 1 := by rwa [show M k κ 0 = M j θ 0 from (congrArg Prod.fst hp).symm]
  have hrest : ∀ {l : Fin n} {v : ℝ}, OffArc i a b l v → |M l v 0| < 1 →
      DrawingCode.IsDouble M (M l v) →
      ∀ᶠ u in 𝓝 v, OffArc i a b l u ∧ |M l u 0| < 1 ∧ 0 < deriv (level M c σ l) u :=
    fun {l v} hv hX hd => (h.eventually_offArc hv hX).and
      (((contDiff_linkCoord M l 0).continuous.abs.tendsto v).eventually_lt_const hX |>.and
        (((contDiff_level M c σ l).continuous_deriv (by simp)).tendsto v
          |>.eventually_const_lt (h.forward σ hσ l v hv hd)))
  have hmid : ∀ᶠ v in 𝓝 φ, v ∈ Ioo θ₁ θ₂ ∧ |M i v 0| < 1 :=
    (show ∀ᶠ v in 𝓝 φ, v ∈ Ioo θ₁ θ₂ from Ioo_mem_nhds hφ.1 hφ.2).and
      (((contDiff_linkCoord M i 0).continuous.abs.tendsto φ).eventually_lt_const (by rwa [hX]))
  set γ := fun (l : Fin n) u => vertProj (K l u)
  have hγ : ∀ l, ContDiff ℝ 1 (γ l) := fun l =>
    ((Diagram.vertProjL.contDiff.comp (K.contDiff l) : ContDiff ℝ ∞ (γ l))).of_le (by simp)
  have hne : ∀ q : Fin 3, deriv (γ (![j, k, i] q)) (![θ, κ, φ] q) ≠ 0 := by
    intro q
    fin_cases q <;> simp only [γ, deriv_shadow]
    · show vertProj (deriv (K j) θ) ≠ 0
      rw [h.deriv_swept_off hK (contDiff_sideLine c σ _) hj, ← deriv_shadow]
      exact fun e => hpos.ne' (by simp [planeDet, e])
    · show vertProj (deriv (K k) κ) ≠ 0
      rw [h.deriv_swept_off hK (contDiff_sideLine c σ _) hk, ← deriv_shadow]
      exact fun e => hpos.ne' (by simp [planeDet, e])
    · show vertProj (deriv (K i) φ) ≠ 0
      intro e
      have e₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
      simp [vertProj, (h.deriv_swept_arc hK (contDiff_sideLine c σ _)
        (show φ ∈ Ioo a b from ⟨h.turn_mem.1.trans hφ.1, hφ.2.trans h.turn_mem.2.2⟩)).1] at e₀
      exact (h.deriv_place_neg hφ).ne e₀
  have hradial : ∀ q : Fin 3, ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ t, |t - ![θ, κ, φ] q| ≤ w →
      t ≠ ![θ, κ, φ] q → 0 < (t - ![θ, κ, φ] q) *
        inner ℝ (γ (![j, k, i] q) t - γ (![j, k, i] q) (![θ, κ, φ] q))
          (deriv (γ (![j, k, i] q)) t) := fun q => by
    obtain ⟨w₀, hw₀, H⟩ := Diagram.exists_pos_forall_mul_inner_pos (hγ _) (hne q)
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hw₀)] with w hw t ht
    exact H t (ht.trans hw.le)
  have hnear : ∀ q : Fin 3, ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ t, |t - ![θ, κ, φ] q| ≤ w →
      dist (γ (![j, k, i] q) t) (γ (![j, k, i] q) (![θ, κ, φ] q)) < ε := fun q =>
    eventually_window (((hγ _).continuous.tendsto _).eventually (Metric.ball_mem_nhds _ hε))
  have hpair : ∀ {l l' : Fin n} {s₀ t₀ : ℝ}, ¬ SameParam l l' s₀ t₀ → ∀ᶠ w in 𝓝[>] (0 : ℝ),
      ∀ s t, |s - s₀| ≤ w → |t - t₀| ≤ w → ¬ SameParam l l' s t := fun hn => by
    obtain ⟨d, hd, H⟩ := Diagram.exists_pos_forall_not_sameParam hn
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hd)] with w hw s t hs ht
    exact H s t (hs.trans hw.le) (ht.trans hw.le)
  have hmeet : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ s t, |s - θ| ≤ w → |t - κ| ≤ w →
      vertProj (M j s) = vertProj (M k t) → s = θ ∧ t = κ := by
    have hs : ∀ l : Fin n, ContDiff ℝ ∞
        (Function.uncurry fun (_ : ℝ) u => vertProj (M l u)) := fun l =>
      (Diagram.vertProjL.contDiff.comp (M.contDiff l)).comp contDiff_snd
    obtain ⟨x, -, hx, -, -, ρ₁, hρ₁, H⟩ := Reidemeister.Smooth.exists_crossing_family
      (e := (0 : ℝ)) (hs j) (hs k) (vertProj_eq_iff.2 hp) hpos.ne'
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hρ₁)] with w hw s t hst htt e
    obtain ⟨δ, hδ, H'⟩ := H ρ₁ hρ₁ le_rfl
    obtain ⟨-, -, -, huniq⟩ := H' 0 (by simpa using hδ)
    have hmem : ∀ {v v₀ : ℝ}, |v - v₀| ≤ w → v ∈ Icc (v₀ - ρ₁) (v₀ + ρ₁) := fun hv =>
      ⟨by linarith [(abs_le.1 hv).1], by linarith [(abs_le.1 hv).2]⟩
    have := huniq s (hmem hst) t (hmem htt) e
    rw [hx, Prod.mk.injEq] at this
    exact this
  obtain ⟨w, hw, hwπ, hwj, hwk, hwm, hwr, hwn, h01, h02, h12, hwp⟩ :=
    ((show ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < w from self_mem_nhdsWithin).and
      ((show ∀ᶠ w in 𝓝[>] (0 : ℝ), w < Real.pi from
        nhdsWithin_le_nhds (eventually_lt_nhds Real.pi_pos)).and
      ((eventually_window (hrest hj hz dj)).and ((eventually_window (hrest hk hzk dk)).and
      ((eventually_window hmid).and ((eventually_all.2 hradial).and ((eventually_all.2 hnear).and
      ((hpair njk).and ((hpair nji).and ((hpair nki).and hmeet)))))))))).exists
  refine ⟨w, hw, hwπ, fun q hq => ?_, hwm, hwr, hwn, fun q q' hqq s t hs ht => ?_, hwp⟩
  · fin_cases q
    exacts [hwj, hwk, absurd rfl hq]
  · fin_cases q <;> fin_cases q' <;> first
      | exact absurd rfl hqq
      | exact h01 s t hs ht
      | exact h02 s t hs ht
      | exact h12 s t hs ht
      | exact fun e => h01 t s ht hs e.symm
      | exact fun e => h02 t s ht hs e.symm
      | exact fun e => h12 t s ht hs e.symm

omit hσ hpos in
/-- **Only the three branches are over the point.** -/
theorem exists_branch_over {l : Fin n} {v : ℝ} (e : vertProj (K l v) = vertProj (K j θ)) :
    ∃ q : Fin 3, SameParam (![j, k, i] q) l (![θ, κ, φ] q) v := by
  obtain ⟨z, hz⟩ := exists_reduced i a b l v
  set u := v + z * (2 * Real.pi) with hu
  rw [← (K.periodic l).int_mul z v, ← hu] at e
  have hback : ∀ {q : Fin n} {τ : ℝ}, SameParam l q u τ → SameParam q l τ v := by
    rintro q τ ⟨rfl, m, hm⟩
    exact ⟨rfl, z - m, by rw [hu] at hm; push_cast; linarith⟩
  rcases hz with ⟨rfl, hI⟩ | hO
  · obtain ⟨e₀, h4, -⟩ := h.restGap_eq_zero hK hI hj (vertProj_eq_iff.1 e)
    refine ⟨2, hback ⟨rfl, 0, ?_⟩⟩
    have := h.strictAntiOn_middle.injOn
      (Ioo_subset_Icc_self (h.mem_middle (Ioo_subset_Icc_self hI)
        (e₀ ▸ h.abs_place_lt hj hk hp hlt))) (Ioo_subset_Icc_self hφ)
      (e₀.trans hX.symm)
    show u - φ = _
    simp [this]
  · rw [h.swept_off hK hO, h.swept_off hK hj, vertProj_eq_iff] at e
    rcases h.sameParam_of_eq hp hlt.ne' e with h' | h'
    exacts [⟨0, hback h'⟩, ⟨1, hback h'⟩]

end IsSweepRest

end FloerLinks.Sweep

end
