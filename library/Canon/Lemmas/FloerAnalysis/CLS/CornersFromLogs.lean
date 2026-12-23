/-
A function with logarithms off either family of curves gives a function on the regions with the
corners of its windings.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.Topology.PoleDegree

/-!
# Corners from logarithms

Let a function on a surface have a continuous logarithm off the curves of each of two crossing
families.  The difference of the two logarithms is `2πi` times an integer, constant on the
regions, and round a crossing its alternating sum is minus the winding of the function there.

## Main results

* `FloerAnalysis.DomainBoundary.exists_hasCorners_of_logs`: the function on the regions.
-/

noncomputable section

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily PoleDegree Manifold3
open scoped Real

namespace FloerAnalysis.DomainBoundary

/-- Two continuous logarithms of one function on a connected set differ by a constant. -/
theorem sub_eq_sub_of_exp_eq_on {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsPreconnected K) {L M : X → ℂ} (hL : ContinuousOn L K) (hM : ContinuousOn M K)
    (h : ∀ p ∈ K, Complex.exp (L p) = Complex.exp (M p)) {p q : X} (hp : p ∈ K) (hq : q ∈ K) :
    L p - M p = L q - M q := by
  have hsub : (fun p => L p - M p) '' K ⊆ range fun k : ℤ => (k : ℂ) * (2 * π * Complex.I) := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h r hr)
    exact ⟨k, by simp [hk]⟩
  exact Set.Countable.isTotallyDisconnected ((countable_range _).mono hsub) _ subset_rfl
    (hK.image _ (hL.sub hM)) ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b : Fin d → Circle → S}
  {h lA lB : S → ℂ} {x y : SymmetricProductSpace S d}

open Classical in
/-- **Corners from logarithms.**  When a function has continuous logarithms off either family and
winds `ε` times the number of points of `x` less that of `y` round each crossing, some function on
the regions has the corners of `x` and `y`, and vanishes where the logarithms agree. -/
theorem exists_hasCorners_of_logs [RiemannSurface S] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hlA : ContinuousOn lA (⋃ k, range (a k))ᶜ)
    (heA : ∀ p ∉ ⋃ k, range (a k), Complex.exp (lA p) = h p)
    (hlB : ContinuousOn lB (⋃ k, range (b k))ᶜ)
    (heB : ∀ p ∉ ⋃ k, range (b k), Complex.exp (lB p) = h p) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hwind : ∀ p ∈ (⋃ k, range (a k)) ∩ ⋃ k, range (b k), ∀ Ψ : OpenPartialHomeomorph S ℂ,
      IsStraightening 1 p Ψ →
      (∀ q ∈ Ψ.source, (q ∈ ⋃ k, range (a k)) ↔ (Ψ q).im = 0) →
      (∀ q ∈ Ψ.source, (q ∈ ⋃ k, range (b k)) ↔ (Ψ q).re = 0) →
      Winds (fun θ => h (Ψ.symm ((1 + Complex.I) / 2 * rim θ)))
        (ε * (((SymmetricProductSpace.points x).count p : ℤ) -
          (SymmetricProductSpace.points y).count p))) :
    ∃ f : S → ℤ, (∀ p, lA p = lB p → f p = 0) ∧
      (∀ p ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
        ∀ q ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ p, f q = f p) ∧
      HasCorners (⋃ k, range (a k)) (⋃ k, range (b k)) f x y := by
  set A := ⋃ k, range (a k)
  set B := ⋃ k, range (b k)
  set f : S → ℤ := fun p => -ε * round (((lA p - lB p) / (2 * π * Complex.I)).re) with hf
  refine ⟨f, fun p h => by simp [hf, h], fun p _ q hq => ?_, fun p hp => ?_⟩
  · have hsub : connectedComponentIn (A ∪ B)ᶜ p ⊆ Aᶜ ∩ Bᶜ := fun r hr => by
      have hr' := connectedComponentIn_subset _ _ hr
      rw [mem_compl_iff, mem_union, not_or] at hr'
      exact hr'
    have hp' : p ∈ connectedComponentIn (A ∪ B)ᶜ p :=
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩)
    have e := sub_eq_sub_of_exp_eq_on isPreconnected_connectedComponentIn
      (hlA.mono fun r hr => (hsub hr).1) (hlB.mono fun r hr => (hsub hr).2)
      (fun r hr => (heA r (hsub hr).1).trans (heB r (hsub hr).2).symm) hq hp'
    simp only [hf, e]
  -- a crossing chart
  obtain ⟨i, u, hiu⟩ := mem_iUnion.1 hp.1
  obtain ⟨j, w, hw⟩ := mem_iUnion.1 hp.2
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective w
  subst hiu
  obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hw.symm (U := univ) Filter.univ_mem
  refine ⟨Ψ, hΨ, hax, ?_⟩
  obtain ⟨l, hl, hle, hln⟩ := hwind _ hp Ψ hΨ (fun q hq => (hax q hq).1) fun q hq => (hax q hq).2
  generalize ((SymmetricProductSpace.points x).count (a i (Circle.exp θ)) : ℤ) -
    (SymmetricProductSpace.points y).count (a i (Circle.exp θ)) = n at hln ⊢
  -- the loop through the middles of the quarters
  have hmem : ∀ t, (1 + Complex.I) / 2 * rim t ∈ Ψ.target := fun t => by
    rw [hΨ.target_eq, mem_ball_zero_iff, rim, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      norm_div, Complex.norm_def, show Complex.normSq (1 + Complex.I) = 2 by
        norm_num [Complex.normSq_apply]]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num, div_lt_one two_pos]
    exact (Real.sqrt_lt' two_pos).2 (by norm_num)
  set c : ℝ → S := fun t => Ψ.symm ((1 + Complex.I) / 2 * rim t) with hc
  have hcc : Continuous c :=
    Ψ.continuousOn_symm.comp_continuous (by unfold rim; fun_prop) hmem
  have him : ∀ t, ((1 + Complex.I) / 2 * rim t).im = (Real.cos t + Real.sin t) / 2 := fun t => by
    simp [rim, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have hre : ∀ t, ((1 + Complex.I) / 2 * rim t).re = (Real.cos t - Real.sin t) / 2 := fun t => by
    simp [rim, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have hA : ∀ t, c t ∈ A ↔ Real.cos t + Real.sin t = 0 := fun t => by
    rw [(hax _ (Ψ.map_target (hmem t))).1, Ψ.right_inv (hmem t), him]
    simp
  have hB : ∀ t, c t ∈ B ↔ Real.cos t - Real.sin t = 0 := fun t => by
    rw [(hax _ (Ψ.map_target (hmem t))).2, Ψ.right_inv (hmem t), hre]
    simp
  -- on each half one logarithm differs from the angle by a constant
  have key : ∀ {L : S → ℂ} {C : Set S}, ContinuousOn L Cᶜ →
      (∀ q ∉ C, Complex.exp (L q) = h q) → ∀ t t', t ≤ t' →
      (∀ s ∈ Icc t t', c s ∉ C) → L (c t') - L (c t) = l t' - l t := by
    intro L C hL he t t' htt hC
    have e := sub_eq_sub_of_exp_eq_on (K := Icc t t') isPreconnected_Icc
      (L := fun s => L (c s)) (M := l) (hL.comp hcc.continuousOn hC) hl.continuousOn
      (fun s hs => (he _ (hC s hs)).trans (hle s).symm) (right_mem_Icc.2 htt) (left_mem_Icc.2 htt)
    linear_combination e
  have hcos : ∀ t, Real.cos t + Real.sin t = √2 * Real.sin (t + π / 4) := fun t => by
    rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linear_combination (-(Real.cos t + Real.sin t) / 2) * this
  have hcos' : ∀ t, Real.cos t - Real.sin t = √2 * Real.cos (t + π / 4) := fun t => by
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linear_combination (-(Real.cos t - Real.sin t) / 2) * this
  have hs2 : √2 ≠ 0 := by positivity
  have hoffA : ∀ k : ℤ, ∀ s ∈ Icc (k * π) (k * π + π / 2), c s ∉ A := fun k s hs h' => by
    rw [hA, hcos, mul_eq_zero, or_iff_right hs2, Real.sin_eq_zero_iff] at h'
    obtain ⟨m, hm⟩ := h'
    have h1 : (k : ℝ) < m := by nlinarith [Real.pi_pos, hs.1]
    have h2 : (m : ℝ) < k + 1 := by nlinarith [Real.pi_pos, hs.2]
    have : k < m := by exact_mod_cast h1
    have : m < k + 1 := by exact_mod_cast h2
    omega
  have hoffB : ∀ k : ℤ, ∀ s ∈ Icc (k * π + π / 2) (k * π + π), c s ∉ B := fun k s hs h' => by
    rw [hB, hcos', mul_eq_zero, or_iff_right hs2, Real.cos_eq_zero_iff] at h'
    obtain ⟨m, hm⟩ := h'
    have h1 : (k : ℝ) < m := by nlinarith [Real.pi_pos, hs.1]
    have h2 : (m : ℝ) < k + 1 := by nlinarith [Real.pi_pos, hs.2]
    have : k < m := by exact_mod_cast h1
    have : m < k + 1 := by exact_mod_cast h2
    omega
  have hquad : ∀ k : ZMod 4, quadrantPoint (CornerChart.onUniv Ψ) k =
      c (k.val * (π / 2)) := fun k => by
    simp only [quadrantPoint, CornerChart.onUniv_symm_apply, hc]
    congr 2
    rw [rim, show (((k.val : ℝ) * (π / 2) : ℝ) : ℂ) * Complex.I =
      (k.val : ℕ) * ((π : ℂ) / 2 * Complex.I) by push_cast; ring, Complex.exp_nat_mul,
      Complex.exp_pi_div_two_mul_I]
  have h4 : c (2 * π) = c 0 := by
    simp [hc, rim, Complex.exp_two_pi_mul_I]
  have eA₀ := key hlA heA 0 (π / 2) (by positivity) (by simpa using hoffA 0)
  have eA₁ := key hlA heA π (3 * π / 2) (by linarith [Real.pi_pos])
    (fun s hs => hoffA 1 s ⟨by simpa using hs.1, by push_cast; linarith [hs.2]⟩)
  have eB₀ := key hlB heB (π / 2) π (by linarith [Real.pi_pos]) (by simpa using hoffB 0)
  have eB₁ := key hlB heB (3 * π / 2) (2 * π) (by linarith [Real.pi_pos])
    (fun s hs => hoffB 1 s ⟨by push_cast; linarith [hs.1], by push_cast; linarith [hs.2]⟩)
  rw [h4] at eB₁
  -- the differences at the four middles
  have hint : ∀ t, c t ∉ A → c t ∉ B → ∃ k : ℤ,
      lA (c t) - lB (c t) = k * (2 * π * Complex.I) := fun t hta htb => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((heA _ hta).trans (heB _ htb).symm)
    exact ⟨k, by rw [hk]; ring⟩
  obtain ⟨k₀, e₀⟩ := hint 0 (by simpa using hoffA 0 0 ⟨by simp, by simp; positivity⟩)
    (fun h' => by simp [hB] at h')
  obtain ⟨k₁, e₁⟩ := hint (π / 2) (fun h' => by simp [hA] at h') (fun h' => by simp [hB] at h')
  obtain ⟨k₂, e₂⟩ := hint π (fun h' => by simp [hA] at h') (fun h' => by simp [hB] at h')
  obtain ⟨k₃, e₃⟩ := hint (3 * π / 2)
    (fun h' => by
      rw [hA, show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.sin_add_pi] at h'
      simp at h')
    (fun h' => by
      rw [hB, show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.sin_add_pi] at h'
      simp at h')
  have hne : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hsum : k₀ - k₁ + k₂ - k₃ = -(ε * n) := by
    have : ((k₀ - k₁ + k₂ - k₃ : ℤ) : ℂ) * (2 * π * Complex.I) =
        ((-(ε * n) : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast at hln ⊢
      linear_combination -e₀ + e₁ - e₂ + e₃ - eA₀ - eA₁ - eB₀ - eB₁ - hln
    exact_mod_cast mul_right_cancel₀ hne this
  have hval : ∀ t (k : ℤ), lA (c t) - lB (c t) = k * (2 * π * Complex.I) → f (c t) = -ε * k :=
    fun t k hk => by simp [hf, hk, mul_div_cancel_right₀ _ hne]
  simp only [CornerChart.alternatingSum, hquad, show (0 : ZMod 4).val = 0 from rfl,
    show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul,
    one_mul, show (2 : ℝ) * (π / 2) = π by ring, show (3 : ℝ) * (π / 2) = 3 * π / 2 by ring,
    hval _ _ e₀, hval _ _ e₁, hval _ _ e₂, hval _ _ e₃]
  rcases hε with rfl | rfl <;> linarith

end FloerAnalysis.DomainBoundary
