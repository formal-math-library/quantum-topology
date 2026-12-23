/-
Functions on a punctured surface that are switched at the necks.
-/
import Canon.Lemmas.Analysis.SmoothTransitionBound
import Canon.Lemmas.FloerApplications.Taubes.Gluing.DeformedOperators

/-!
# Functions that are switched at the necks

Operators are deformed to complex linear ones near the negative ends, or on all the surface but near
the positive ends.  For necks of all lengths there are functions that do so, and they are close to
each other for necks of nearly the same length.

## Main definitions

* `FarFloer.Taubes.switchValue s`: the constant of these functions near an end of the sign `s`.
* `FarFloer.Taubes.nearPairs n`: pairs of lengths of `n` necks.

## Main result

* `FarFloer.Taubes.AreNecks.exists_areSwitches`
-/

universe u

open Complex EmbeddedContact Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

/-- The part of the deformation to a complex linear operator that is made near the ends of the sign
`s`: all of it at negative ends, none at positive ones. -/
def switchValue (s : ℤˣ) : ℝ := (1 - ((s : ℤ) : ℝ)) / 2

theorem smoothTransition_of_one_le (s : ℤˣ) {x : ℝ} (hx : 1 ≤ x) :
    Real.smoothTransition (-((s : ℤ) * x)) = switchValue s := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [Real.smoothTransition.zero_of_nonpos (by push_cast; linarith)]
    simp [switchValue]
  · rw [Real.smoothTransition.one_of_one_le (by push_cast; linarith)]
    norm_num [switchValue]

theorem smoothTransition_of_le_neg_one (s : ℤˣ) {x : ℝ} (hx : x ≤ -1) :
    Real.smoothTransition (-((s : ℤ) * x)) = switchValue (-s) := by
  have h := smoothTransition_of_one_le (-s) (x := -x) (by linarith)
  push_cast at h
  rwa [neg_mul_neg] at h

variable (n : ℕ) in
/-- Pairs of points of `ℝⁿ` that go to infinity and come close to each other. -/
def nearPairs : Filter ((Fin n → ℝ) × (Fin n → ℝ)) :=
  comap Prod.fst atTop ⊓ comap (fun p => p.2 - p.1) (𝓝 0)

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {n : ℕ} {e : Fin n → v.Domain} {K : Fin n → Set v.Domain}
  {H : Fin n → v.Domain → ℝ} {R : ℝ} {s : ℤˣ}

theorem tendsto_nearPairs_apply (k : Fin n) : Tendsto (fun p => p.1 k) (nearPairs n) atTop := by
  have h : Tendsto (fun τ : Fin n → ℝ => τ k) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop fun _ => b).mono fun τ hτ => hτ k
  exact h.comp (tendsto_comap.mono_left inf_le_left)

theorem tendsto_nearPairs_sub (k : Fin n) : Tendsto (fun p => p.2 k - p.1 k) (nearPairs n) (𝓝 0) :=
  ((continuous_apply k).tendsto (0 : Fin n → ℝ)).comp (tendsto_comap.mono_left inf_le_right)

variable (v σ) in
/-- Functions with these constants near the punctures exist. -/
theorem exists_isSwitch [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] :
    ∃ b, IsSwitch v (fun p => switchValue (σ p)) b := by
  obtain ⟨H, hH⟩ := exists_isHeight v σ fun _ => -1
  refine ⟨fun z => Real.smoothTransition (H z),
    Real.smoothTransition.contDiff.contMDiff.comp_contMDiffOn hH.contMDiffOn, fun p hp => ?_⟩
  filter_upwards [hH.eventually_eq p hp,
    (tendsto_re_endCoordinate p (σ p)).eventually_ge_atTop 1] with z hz hz'
  rw [hz, ← smoothTransition_of_one_le (σ p) hz']
  congr 1
  have h1 : ((σ p : ℤ) : ℝ) * (σ p : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  linear_combination (endCoordinate v p (σ p) z).re * h1

variable (H s) in
/-- The function that is switched at the heights `τ k`. -/
private def neckSwitch (τ : Fin n → ℝ) (z : v.Domain) : ℝ :=
  switchValue (-s) +
    ∑ k, (Real.smoothTransition (-((s : ℤ) * (H k z - τ k))) - switchValue (-s))

private theorem neckSwitch_eq (hN : AreNecks σ l X e K H R) {τ : Fin n → ℝ}
    (hτ : ∀ k, R + 1 ≤ τ k) {z : v.Domain} (hz : z ∈ v.interior) {k : Fin n} (hk : R < H k z) :
    neckSwitch H s τ z = Real.smoothTransition (-((s : ℤ) * (H k z - τ k))) := by
  rw [neckSwitch, Finset.sum_eq_single k (fun j _ hj => ?_) fun h => (h (Finset.mem_univ k)).elim,
    add_sub_cancel]
  rw [smoothTransition_of_le_neg_one, sub_self]
  by_contra! h
  exact hj (hN.eq_of_lt hz (by linarith [hτ j]) hk)

private theorem neckSwitch_of_forall_le {τ : Fin n → ℝ} {z : v.Domain}
    (h : ∀ k, H k z - τ k ≤ -1) : neckSwitch H s τ z = switchValue (-s) := by
  rw [neckSwitch, Finset.sum_eq_zero fun k _ => ?_, add_zero]
  rw [smoothTransition_of_le_neg_one s (h k), sub_self]

/-- The functions are switched at the necks. -/
private theorem isSwitch_neckSwitch [T1Space v.Domain] (hN : AreNecks σ l X e K H R)
    (hs : ∀ k, σ (e k) = s)
    (he : ∀ p ∈ v.punctures, σ p = s → p ∈ range e) {τ : Fin n → ℝ} (hτ : ∀ k, R + 1 ≤ τ k) :
    IsSwitch v (fun p => switchValue (σ p)) (neckSwitch H s τ) where
  contMDiffOn := by
    refine contMDiffOn_const.add (contMDiffOn_finsetSum fun k _ => .sub ?_ contMDiffOn_const)
    have h1 : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (-((s : ℤ) * (x - τ k))) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact h1.contMDiff.comp_contMDiffOn (hN.contMDiffOn k)
  eventually_eq p hp := by
    by_cases h : σ p = s
    · obtain ⟨k, rfl⟩ := he p hp h
      filter_upwards [(hN.tendsto k).eventually_ge_atTop (τ k + 1), eventually_mem_interior (e k)]
        with z hz hzi
      rw [neckSwitch_eq hN hτ hzi (by linarith [hτ k]), smoothTransition_of_one_le s (by linarith),
        h]
    · have h1 (k : Fin n) : ∀ᶠ z in 𝓝[≠] p, H k z = 0 :=
        hN.eventually_eq_zero k hp fun h1 => h (h1 ▸ hs k)
      filter_upwards [eventually_all.2 h1] with z hz
      rw [neckSwitch_of_forall_le fun k => by linarith [hz k, hτ k, hN.pos],
        Int.units_ne_iff_eq_neg.1 h]

/-- **Functions that are switched at the necks**, for necks of all lengths. -/
theorem AreNecks.exists_areSwitches [T1Space v.Domain] (hN : AreNecks σ l X e K H R)
    (hs : ∀ k, σ (e k) = s)
    (he : ∀ p ∈ v.punctures, σ p = s → p ∈ range e) : ∃ b : (Fin n → ℝ) → v.Domain → ℝ,
      AreSwitches v σ (fun p => switchValue (σ p)) e H (switchValue (-s)) (nearPairs n) Prod.fst
        fun p => b p.2 := by
  have h1 : ∀ᶠ p in nearPairs n, ∀ k, 3 * (R + 2) ≤ p.1 k ∧ |p.2 k - p.1 k| ≤ 1 := by
    refine eventually_all.2 fun k => ((tendsto_nearPairs_apply k).eventually_ge_atTop _).and ?_
    have h := (tendsto_nearPairs_sub k).abs
    rw [abs_zero] at h
    exact h.eventually_le_const one_pos
  have h2 : ∀ᶠ p in nearPairs n, ∀ k, R + 1 ≤ p.2 k := h1.mono fun p hp k => by
    linarith [(hp k).1, (abs_le.1 (hp k).2).1, hN.pos]
  refine ⟨neckSwitch H s, h2.mono fun p hp => isSwitch_neckSwitch hN hs he hp, fun ε hε => ?_,
    fun k ε hε => ?_⟩
  · filter_upwards [h1] with p hp z hz hzp
    rw [neckSwitch_of_forall_le fun k => ?_, sub_self, abs_zero]
    · exact hε.le
    · linarith [(hp k).1, (abs_le.1 (hp k).2).1, hN.pos, hzp k]
  · have h := (tendsto_nearPairs_sub k).abs
    rw [abs_zero] at h
    filter_upwards [h1, h2, h.eventually_le_const (show 0 < ε / 22 by positivity)] with p hp hp'
      hpk z hz hzp
    have h3 : R < H k z := by linarith [(hp k).1, hN.pos]
    have h4 := (hN.far k hz h3).2.1
    rw [tubeCoordinate_fst _ (σ (e k)), hs k] at h4
    have h5 := Real.smoothTransition.lipschitzWith.dist_le_mul (-((s : ℤ) * (H k z - p.2 k)))
      (-((endCoordinate v (e k) s z).re - (s : ℤ) * p.1 k))
    rw [neckSwitch_eq hN hp' hz h3, hs k]
    have h6 : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    have h7 : -((s : ℤ) * (H k z - p.2 k)) - -((endCoordinate v (e k) s z).re - (s : ℤ) * p.1 k) =
        (s : ℤ) * (p.2 k - p.1 k) := by
      linear_combination (endCoordinate v (e k) s z).re * -h6 + (s : ℤ) * h4
    refine h5.trans ?_
    rw [Real.dist_eq, h7, abs_mul, abs_unit_intCast, one_mul]
    exact (mul_le_mul_of_nonneg_left hpk (by positivity)).trans_eq (mul_div_cancel₀ ε (by simp))

end FarFloer.Taubes
