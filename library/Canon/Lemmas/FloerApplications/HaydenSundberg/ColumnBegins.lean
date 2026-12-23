/-
A change of time in a column brings a band in a window to the beginning.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.ColumnShift
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowBand
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A band brought early in a column

The band of a window changes only over its square and only between the times `1 / 4` and `5 / 8`.
If in an open set about the square the slices of a subset of space times time are those of the
band at the times read by an increasing affine function of the time, and at small times the subset
is static everywhere, then a weight supported in the open set and a change of time that is affine
while the band changes carry the subset to one that begins with the band.

## Main results

* `FarFloer.HaydenSundberg.IsBandWindow.mem_windowCarrier_iff_zero`: off the square the band is
  static.
* `FarFloer.HaydenSundberg.exists_earlyTime`: the change of time.
* `FarFloer.HaydenSundberg.exists_columnBegins`: the weight and the change of time.
-/

open scoped Manifold ContDiff Topology
open Set Knot
open TopologicalFour.BallSurfaces (bandFun bandLevel bandLevel_of_ge)

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Link 𝓘(ℝ, E3) E3 n} {w : ℝ}

/-- From the time `5 / 8` on the band is static. -/
theorem mem_windowCarrier_iff_of_ge (x : E3) {t t' : ℝ} (ht : 5 / 8 ≤ t) (ht' : 5 / 8 ≤ t') :
    (x, t) ∈ windowCarrier L w ↔ (x, t') ∈ windowCarrier L w := by
  simp only [windowCarrier, mem_ofPred_eq, bandFun, saddlePlaneCoord_apply,
    bandLevel_of_ge _ ht, bandLevel_of_ge _ ht']

/-- Off the square in its plane the band is static. -/
theorem IsBandWindow.mem_windowCarrier_iff_zero (hL : IsBandWindow L w) {x : E3}
    (hx : ¬(|x 0| ≤ w ∧ |x 1| ≤ 3 / 5 ∧ x 2 = 0)) (t : ℝ) :
    (x, t) ∈ windowCarrier L w ↔ (x, (0 : ℝ)) ∈ windowCarrier L w := by
  by_cases h2 : x 2 = 0
  · have h : w < |x 0| ∨ 3 / 5 < |x 1| := by
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      exact hx ⟨hcon.1, hcon.2, h2⟩
    rw [hL.mem_windowCarrier_iff_of_outside (p := (x, t)) h,
      hL.mem_windowCarrier_iff_of_outside (p := (x, (0 : ℝ))) h]
  · simp [windowCarrier, h2]

/-- **A change of time that brings `[s₀, s₀ + κ]` early.**  It is affine on the times of the
change of a band and moves `s₀ + κ` beyond `1 / 8`. -/
theorem exists_earlyTime {s₀ κ : ℝ} (hs₀ : 1 / 4 ≤ s₀) (hκ : 0 < κ) (hend : s₀ + κ ≤ 3 / 4) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t, t < 1 / 512 ∨ 1 - 1 / 512 < t → θ t = t) ∧
      (∀ s, s₀ + κ / 4 ≤ s → s ≤ s₀ + 5 / 8 * κ → θ s = 1 / 16 * ((s - s₀) / κ)) ∧
      1 / 8 < θ (s₀ + κ) := by
  have line : ∀ a b : ℝ, 0 < a → (ContDiff ℝ ∞ fun t => a * t + b) ∧
      ∀ t, 0 < deriv (fun t => a * t + b) t := fun a b ha =>
    ⟨(contDiff_const.mul contDiff_id).add contDiff_const, fun t => by
      rw [(((hasDerivAt_id' t).const_mul a).add_const b).deriv, mul_one]
      exact ha⟩
  obtain ⟨hm, hm'⟩ := line (1 / 256) (1 / 256) (by norm_num)
  obtain ⟨hl, hl'⟩ := line (1 / (16 * κ)) (-(s₀ / (16 * κ))) (by positivity)
  obtain ⟨hk, hk'⟩ := line (1 / (4 * κ)) (-(s₀ / (4 * κ)) - 15 / 128) (by positivity)
  -- the lines read in the time of the band
  have el : ∀ t, 1 / (16 * κ) * t + -(s₀ / (16 * κ)) = 1 / 16 * ((t - s₀) / κ) := fun t => by
    field_simp
    ring
  have ek : ∀ t, 1 / (4 * κ) * t + (-(s₀ / (4 * κ)) - 15 / 128) =
      1 / 4 * ((t - s₀) / κ) - 15 / 128 := fun t => by
    field_simp
    ring
  obtain ⟨h₁, g₁, g₁', h₁l, h₁r⟩ := exists_glue_of_le (f := id) contDiff_id hm
    (fun t => by simp) hm' (a := 1 / 512) (b := 1 / 256) (by norm_num) fun t ht => by
      show t ≤ 1 / 256 * t + 1 / 256
      linarith [ht.1, ht.2]
  obtain ⟨h₂, g₂, g₂', h₂l, h₂r⟩ := exists_glue_of_le g₁ hl g₁' hl' (a := s₀ + κ / 8)
    (b := s₀ + κ / 4) (by linarith) fun t ht => by
      rw [h₁r t (by linarith [ht.1]), el]
      have hu : 1 / 8 ≤ (t - s₀) / κ := (le_div_iff₀ hκ).2 (by linarith [ht.1])
      linarith [ht.2]
  obtain ⟨h₃, g₃, g₃', h₃l, h₃r⟩ := exists_glue_of_le g₂ hk g₂' hk' (a := s₀ + 5 / 8 * κ)
    (b := s₀ + 15 / 16 * κ) (by linarith) fun t ht => by
      rw [h₂r t (by linarith [ht.1]), el, ek]
      have hu : 5 / 8 ≤ (t - s₀) / κ := (le_div_iff₀ hκ).2 (by linarith [ht.1])
      linarith
  obtain ⟨θ, g₄, g₄', h₄l, h₄r⟩ := exists_glue_of_le g₃ (g := id) contDiff_id g₃'
    (fun t => by simp) (a := s₀ + κ) (b := s₀ + 5 / 4 * κ) (by linarith) fun t ht => by
      rw [h₃r t (by linarith [ht.1]), ek]
      have hu : (t - s₀) / κ ≤ 5 / 4 := (div_le_iff₀ hκ).2 (by linarith [ht.2])
      show _ ≤ t
      linarith [ht.1]
  refine ⟨θ, g₄, g₄', fun t ht => ?_, fun s hs hs' => ?_, ?_⟩
  · rcases ht with ht | ht
    · rw [h₄l t (by linarith), h₃l t (by linarith), h₂l t (by linarith), h₁l t ht.le, id]
    · rw [h₄r t (by linarith), id]
  · rw [h₄l s (by linarith), h₃l s hs', h₂r s hs, el]
  · rw [h₄l _ le_rfl, h₃r _ (by linarith), ek, add_sub_cancel_left, div_self hκ.ne']
    norm_num

/-- **A band brought early in a column.**  The set `A` is the band of a window read by `q`; the
set `S` has the slices of the band, read at the times `(s - s₀) / κ`, over an open set about the
square, and is static up to the time `1 / 8`. -/
theorem exists_columnBegins (hL : IsBandWindow L w) {q : E3 → E3} (hq : Continuous q)
    {A S : Set (E3 × ℝ)} (hA : ∀ x t, (x, t) ∈ A ↔ (q x, t) ∈ windowCarrier L w) {s₀ κ : ℝ}
    (hs₀ : 1 / 4 ≤ s₀) (hκ : 0 < κ) (hend : s₀ + κ ≤ 3 / 4)
    (hlow : ∀ x, ∀ t ≤ 1 / 8, (x, t) ∈ S ↔ (x, (0 : ℝ)) ∈ A) {U : Set E3} (hU : IsOpen U)
    (hsq : ∀ x, |q x 0| ≤ w → |q x 1| ≤ 3 / 5 → q x 2 = 0 → x ∈ U)
    (hcol : ∀ x ∈ U, ∀ s < s₀ + κ, (x, s) ∈ S ↔ (q x, (s - s₀) / κ) ∈ windowCarrier L w) :
    ∃ (b : E3 → ℝ) (θ : ℝ → ℝ), ContDiff ℝ ∞ b ∧ (∀ x, 0 ≤ b x) ∧ (∀ x, b x ≤ 1) ∧
      ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t, t < 1 / 512 ∨ 1 - 1 / 512 < t → θ t = t) ∧
      ∀ x, ∀ t < (1 / 8 : ℝ), (x, t) ∈ columnShift b θ '' S ↔ (x, (1 / 16 : ℝ)⁻¹ * t) ∈ A := by
  set K : Set E3 := {x | |q x 0| ≤ w ∧ |q x 1| ≤ 3 / 5 ∧ q x 2 = 0}
  have hc : ∀ i, Continuous fun x => q x i := fun i => (EuclideanSpace.proj i).continuous.comp hq
  have hK : IsClosed K := (isClosed_le (hc 0).abs continuous_const).inter
    ((isClosed_le (hc 1).abs continuous_const).inter (isClosed_eq (hc 2) continuous_const))
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E3) (n := ⊤)
    hU.isClosed_compl hK (disjoint_left.2 fun x hx hx' => hx (hsq x hx'.1 hx'.2.1 hx'.2.2))
  obtain ⟨θ, hθ, hθ', hθend, hθmid, hθtop⟩ := exists_earlyTime hs₀ hκ hend
  refine ⟨f, θ, f.contMDiff.contDiff, fun x => (hf x).1, fun x => (hf x).2, hθ, hθ', hθend,
    fun x t ht => ?_⟩
  obtain ⟨s, hs⟩ := surjective_of_eq_id_outside
    (g := fun t => t + f x * (θ t - t))
    (continuous_id.add (continuous_const.mul (hθ.continuous.sub continuous_id)))
    (fun t ht => by simp [hθend t (Or.inl (ht.trans_lt (by norm_num)))])
    (fun t ht => by simp [hθend t (Or.inr (by linarith))]) t
  simp only at hs
  rw [← hs, mk_mem_image_columnShift_iff hθ hθ' (hf x).1 (hf x).2, hs, hA]
  by_cases hxU : x ∈ U
  · -- the point of the set is at a time before the end of the band
    have hmono : Monotone θ := (strictMono_of_deriv_pos hθ').monotone
    have hlt : s < s₀ + κ := by
      by_contra hcon
      have h1 : 0 ≤ f x * (θ s - 1 / 8) :=
        mul_nonneg (hf x).1 (by linarith [hmono (not_lt.1 hcon)])
      have h2 : 0 ≤ (1 - f x) * (s - 1 / 8) :=
        mul_nonneg (sub_nonneg.2 (hf x).2) (by linarith)
      linarith [show s + f x * (θ s - s) - 1 / 8 = f x * (θ s - 1 / 8) + (1 - f x) * (s - 1 / 8)
        by ring]
    rw [hcol x hxU s hlt]
    by_cases hxK : x ∈ K
    · -- the weight is one and the band runs at the affine time
      have ht' : t = θ s := by rw [← hs, hf1 hxK, Pi.one_apply]; ring
      rcases le_or_gt s (s₀ + κ / 4) with h₁ | h₁
      · have hu : (s - s₀) / κ ≤ 1 / 4 := (div_le_iff₀ hκ).2 (by linarith)
        have h := hmono h₁
        rw [hθmid _ le_rfl (by linarith), add_sub_cancel_left, div_right_comm,
          div_self hκ.ne'] at h
        rw [hL.mem_windowCarrier_iff_of_le _ hu,
          hL.mem_windowCarrier_iff_of_le _ (by rw [ht']; norm_num; linarith)]
      rcases le_or_gt s (s₀ + 5 / 8 * κ) with h₂ | h₂
      · rw [ht', hθmid s h₁.le h₂, inv_mul_cancel_left₀ (by norm_num : (1 / 16 : ℝ) ≠ 0)]
      · have h := hmono h₂.le
        rw [hθmid _ (by linarith) le_rfl, add_sub_cancel_left, mul_div_assoc, div_self hκ.ne',
          mul_one] at h
        exact mem_windowCarrier_iff_of_ge _ ((le_div_iff₀ hκ).2 (by linarith))
          (by rw [ht']; norm_num; linarith)
    · rw [hL.mem_windowCarrier_iff_zero hxK ((s - s₀) / κ),
        hL.mem_windowCarrier_iff_zero hxK ((1 / 16 : ℝ)⁻¹ * t)]
  · -- outside the column nothing moves and nothing changes
    have h0 : f x = 0 := hf0 hxU
    have e : s = t := by rw [← hs, h0]; ring
    rw [e, hlow x t ht.le, hA, hL.mem_windowCarrier_iff_zero
      (fun h => hxU (hsq x h.1 h.2.1 h.2.2)) ((1 / 16 : ℝ)⁻¹ * t)]

end FarFloer.HaydenSundberg

end
