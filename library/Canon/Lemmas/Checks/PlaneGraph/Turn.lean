import Canon.Lemmas.Checks.PlaneGraph.Euler
import Canon.Lemmas.Checks.PlaneGraph.Trim
import Canon.Lemmas.CombinatorialMap.EdgeSurgery

/-!
# The turn of a plane graph, from the directions of its edges

The halves of the edges of a graph in the plane are arcs. Those that leave a vertex in certain
directions follow each other around it in the order of the angles, and the order of the halves
around the vertices satisfies Euler's formula.

## Main results

* `Checks.PlaneGraph.exists_turn`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Jordan CombinatorialMapB

namespace Checks.PlaneGraph

/-- The angles of a list of directions grow, and they stay within one full turn. -/
def IsTurning {D : Type*} (θ : D → ℝ) (l : List D) : Prop :=
  l.Pairwise fun d e => θ d < θ e ∧ θ e < θ d + 2 * Real.pi

namespace StraightStarts

variable {D : Type*} {α : Equiv.Perm D} (A : StraightStarts α)

/-- If all half edges at a vertex are listed by growing angles, then each is followed,
counterclockwise, by the next one in the list. -/
theorem map_eq_rotate {σ : Equiv.Perm D} (hσ : ∀ d, A.base (σ d) = A.base d)
    (hnext : ∀ d, ∃ τ : ℝ, 0 < τ ∧
      A.bend (σ d) - A.base (σ d) = Complex.exp (τ * Complex.I) * (A.bend d - A.base d) ∧
        ∀ φ ∈ Ioo 0 τ, ∀ e, A.base e = A.base d →
          A.bend e - A.base e ≠ Complex.exp (φ * Complex.I) * (A.bend d - A.base d))
    {θ : D → ℝ} {l : List D} (hl : ∀ d ∈ l, ∀ e, A.base e = A.base d → e ∈ l)
    (hl' : ∀ d ∈ l, ∀ e ∈ l, A.base e = A.base d)
    (hθ : ∀ d ∈ l, A.bend d - A.base d = A.r * Complex.exp (θ d * Complex.I))
    (h : IsTurning θ l) : l.map σ = l.rotate 1 := by
  have hturn : ∀ d ∈ l, ∀ e ∈ l, ∀ φ : ℝ,
      A.bend e - A.base e = Complex.exp (φ * Complex.I) * (A.bend d - A.base d) ↔
        ∃ k : ℤ, θ e = θ d + φ + k * (2 * Real.pi) := by
    intro d hd e he φ
    rw [hθ d hd, hθ e he, mul_exp_eq_exp_mul_iff A.r_pos.ne']
  have hij := List.pairwise_iff_getElem.1 h
  have hpi := Real.pi_pos
  refine List.ext_getElem (by simp) fun i hi hi' => ?_
  rw [List.getElem_map, List.getElem_rotate]
  rw [List.length_map] at hi
  have hi1 : (i + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  obtain ⟨τ, hτ, h1, h2⟩ := hnext l[i]
  obtain ⟨j, hj, hjσ⟩ := List.getElem_of_mem (hl _ (List.getElem_mem hi) _ (hσ l[i]))
  rw [← hjσ] at h1 ⊢
  obtain ⟨k, hk⟩ := (hturn _ (List.getElem_mem hi) _ (List.getElem_mem hj) τ).1 h1
  -- the angle from the half edge to the next one in the list
  obtain ⟨ψ, k', hψ, hψ', hk'⟩ : ∃ (ψ : ℝ) (k' : ℤ), 0 < ψ ∧ (τ < ψ → False) ∧
      θ l[(i + 1) % l.length] = θ l[i] + ψ + k' * (2 * Real.pi) := by
    have hk1 : k ≤ -1 → (k : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := fun h3 => by
      have : (k : ℝ) ≤ -1 := by exact_mod_cast h3
      nlinarith
    have hk2 : 0 ≤ k → 0 ≤ (k : ℝ) * (2 * Real.pi) := fun h3 => by
      have : (0 : ℝ) ≤ k := by exact_mod_cast h3
      positivity
    have hk3 : 1 ≤ k → 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := fun h3 => by
      have : (1 : ℝ) ≤ k := by exact_mod_cast h3
      nlinarith
    by_cases hn : i + 1 < l.length
    · have e1 : l[(i + 1) % l.length] = l[i + 1] := by
        congr 1
        exact Nat.mod_eq_of_lt hn
      rw [e1]
      have h3 := hij i (i + 1) hi hn (Nat.lt_succ_self i)
      refine ⟨θ l[i + 1] - θ l[i], 0, by linarith [h3.1], fun h4 => ?_, by simp⟩
      rcases lt_trichotomy j i with h5 | rfl | h5
      · have h6 := hij j i hj hi h5
        have h7 := hij j (i + 1) hj hn (by omega)
        rcases le_or_gt k (-1) with h8 | h8
        · linarith [hk1 h8]
        · linarith [hk2 (by omega)]
      · rcases le_or_gt k (-1) with h8 | h8
        · linarith [hk1 h8]
        · linarith [hk2 (by omega)]
      · have h6 := hij i j hi hj h5
        have h7 : θ l[i + 1] ≤ θ l[j] := by
          rcases (Nat.succ_le_of_lt h5).eq_or_lt with h7 | h7
          · simp only [← h7, Nat.succ_eq_add_one, le_refl]
          · exact (hij (i + 1) j hn hj h7).1.le
        rcases le_or_gt k 0 with h8 | h8
        · have : (k : ℝ) * (2 * Real.pi) ≤ 0 := by
            have : (k : ℝ) ≤ 0 := by exact_mod_cast h8
            nlinarith
          linarith
        · linarith [hk3 (by omega)]
    · have h0 : l.length = i + 1 := by omega
      have e1 : l[(i + 1) % l.length] = l[0] := by
        congr 1
        rw [h0, Nat.mod_self]
      rw [e1]
      have h3 : ∀ j (hj : j < l.length), θ l[0] ≤ θ l[j] ∧ θ l[j] ≤ θ l[i] := fun j hj => by
        constructor
        · rcases Nat.eq_zero_or_pos j with rfl | h4
          · exact le_rfl
          · exact (hij 0 j (by omega) hj h4).1.le
        · rcases (by omega : j = i ∨ j < i) with rfl | h4
          · exact le_rfl
          · exact (hij j i hj hi h4).1.le
      have h4 : θ l[i] < θ l[0] + 2 * Real.pi := by
        rcases Nat.eq_zero_or_pos i with rfl | h4
        · linarith
        · exact (hij 0 i (by omega) hi h4).2
      refine ⟨θ l[0] - θ l[i] + 2 * Real.pi, -1, by linarith, fun h5 => ?_, by push_cast; ring⟩
      have h6 := h3 j hj
      rcases le_or_gt k (-1) with h8 | h8
      · linarith [hk1 h8]
      · linarith [hk2 (by omega)]
  have h3 := (hturn _ (List.getElem_mem hi) _ (List.getElem_mem hi1) ψ).2 ⟨k', hk'⟩
  have h4 : τ = ψ := le_antisymm (not_lt.1 fun h4 => h2 ψ ⟨hψ, h4⟩ _
    (hl' _ (List.getElem_mem hi) _ (List.getElem_mem hi1)) h3) (not_lt.1 hψ')
  refine A.bend_injective ?_
  rw [← h4, ← h1, hl' _ (List.getElem_mem hi) _ (List.getElem_mem hi1),
    hl' _ (List.getElem_mem hi) _ (List.getElem_mem hj)] at h3
  exact (sub_left_injective h3).symm

end StraightStarts

/-- **The turn of a plane graph.** The halves of the edges of a finite graph in the plane have an
order around the vertices for which flows have face potentials. Where the halves at a vertex leave
it in certain directions, this is the order of the angles. -/
theorem exists_turn {D : Type*} [Fintype D] {α : Equiv.Perm D} (hα : ∀ d, α (α d) = d)
    (hα' : ∀ d, α d ≠ d) {P m : D → ℂ} {H : D → Set ℂ} (hH : ∀ d, IsArc (H d) (P d) (m d))
    (hm : ∀ d, m (α d) = m d)
    (hd : ∀ d d', d ≠ d' → ∀ x ∈ H d, x ∈ H d' → x = P d ∧ x = P d' ∨ d' = α d ∧ x = m d)
    {θ : D → ℝ} {S : Set D}
    (hθ : ∀ d ∈ S, Tendsto (fun q => (q - P d) / ‖q - P d‖) (𝓝[H d \ {P d}] (P d))
      (𝓝 (Complex.exp (θ d * Complex.I)))) :
    ∃ σ : Equiv.Perm D, (∀ d, P (σ d) = P d) ∧ (∀ d d', P d = P d' → σ.SameCycle d d') ∧
      HasFacePotentials σ α ∧ ∀ l : List D, (∀ d ∈ l, d ∈ S) →
        (∀ d ∈ l, ∀ e, P e = P d ↔ e ∈ l) → IsTurning θ l → l.map σ = l.rotate 1 := by
  classical
  have hexp : ∀ t : ℝ, Complex.exp (t * Complex.I) ≠ 0 := fun t => Complex.exp_ne_zero _
  -- angles that differ by less than `δ` from the given ones are in the same order
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ d e, (θ d < θ e → 2 * δ < θ e - θ d) ∧
      (θ e < θ d + 2 * Real.pi → 2 * δ < θ d + 2 * Real.pi - θ e) := by
    have key : ∀ a : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < a → 2 * δ < a := fun a => by
      by_cases ha : 0 < a
      · filter_upwards [Ioo_mem_nhdsGT (half_pos ha)] with δ hδ _
        linarith [hδ.2]
      · exact Eventually.of_forall fun δ h => absurd h ha
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ ∀ d e, (0 < θ e - θ d → 2 * δ < θ e - θ d) ∧
        (0 < θ d + 2 * Real.pi - θ e → 2 * δ < θ d + 2 * Real.pi - θ e) :=
      Eventually.and self_mem_nhdsWithin (eventually_all.2 fun d => eventually_all.2 fun e =>
        (key _).and (key _))
    obtain ⟨δ, h2, h3⟩ := h1.exists
    exact ⟨δ, h2, fun d e => ⟨fun h => (h3 d e).1 (sub_pos.2 h), fun h => (h3 d e).2 (sub_pos.2 h)⟩⟩
  -- close to its vertex a half has almost its angle
  let ω : D → ℂ → ℝ := fun d q =>
    Complex.arg ((q - P d) / ‖q - P d‖ / Complex.exp (θ d * Complex.I))
  have hω : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ ∀ d ∈ S, ∀ q ∈ H d, dist q (P d) = r → |ω d q| < δ := by
    refine Eventually.and self_mem_nhdsWithin (eventually_all.2 fun d => ?_)
    by_cases hdS : d ∈ S
    · have h1 : Tendsto (ω d) (𝓝[H d \ {P d}] (P d)) (𝓝 0) := by
        have h2 := (hθ d hdS).div_const (Complex.exp (θ d * Complex.I))
        rw [div_self (hexp _)] at h2
        have h3 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h2
        rwa [Complex.arg_one] at h3
      have h2 := eventually_nhdsWithin_iff.1 (h1.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ0))
      obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
      filter_upwards [Ioo_mem_nhdsGT hε] with r hr _ q hq hqr
      have h4 := h3 (hqr.trans_lt hr.2) ⟨hq, fun h4 => by
        rw [mem_singleton_iff.1 h4, dist_self] at hqr
        exact hr.1.ne hqr⟩
      rwa [Real.dist_eq, sub_zero] at h4
    · exact Eventually.of_forall fun r h => absurd h hdS
  obtain ⟨r, ⟨A, rfl, rfl, hAH⟩, hr, hωr⟩ :=
    ((eventually_exists_straightStarts hH hm hd).and hω).exists
  obtain ⟨σ, hσ, hσ', hnext⟩ := A.exists_next
  refine ⟨σ, hσ, hσ', (hasFacePotentials_iff_euler σ α hα hα').2 (A.euler hα hα' hσ hnext),
    fun l hlS hl hθl => ?_⟩
  have hω' : ∀ d ∈ l, |ω d (A.bend d)| < δ := fun d hd =>
    hωr d (hlS d hd) _ (hAH d) (A.dist_bend d)
  refine A.map_eq_rotate (θ := fun d => θ d + ω d (A.bend d)) hσ hnext
    (fun d hd e he => (hl d hd e).1 he) (fun d hd e he => (hl d hd e).2 he) (fun d hd => ?_) ?_
  · have h1 : ‖A.bend d - A.base d‖ = A.r := by rw [← dist_eq_norm, A.dist_bend]
    have h2 : ‖(A.bend d - A.base d) / ‖A.bend d - A.base d‖ /
        Complex.exp (θ d * Complex.I)‖ = 1 := by
      rw [norm_div, norm_div, Complex.norm_exp_ofReal_mul_I, div_one, Complex.norm_real, norm_norm,
        div_self (by rw [h1]; exact hr.ne')]
    have h3 := Complex.norm_mul_exp_arg_mul_I
      ((A.bend d - A.base d) / ‖A.bend d - A.base d‖ / Complex.exp (θ d * Complex.I))
    rw [h2, Complex.ofReal_one, one_mul] at h3
    push_cast
    rw [add_mul, Complex.exp_add, h3, mul_div_cancel₀ _ (hexp _), h1,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  · refine hθl.imp_of_mem fun {d e} hd he h1 => ?_
    have h2 := abs_lt.1 (hω' d hd)
    have h3 := abs_lt.1 (hω' e he)
    have h4 := (hδ d e).1 h1.1
    have h5 := (hδ d e).2 h1.2
    constructor <;> linarith

end Checks.PlaneGraph
