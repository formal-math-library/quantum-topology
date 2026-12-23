/-
Rotations by spinors, and the change of the pole degree on a subdisc.
-/
import Canon.Lemmas.Topology.PoleDegree
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spinor rotations and degrees on subdiscs

A non-zero pair of complex numbers acts on `ℝ × ℂ` by a rotation and a positive factor, so a map
of the disc to `ℝ × ℂ` without zeros is the first vector of a continuous family of frames.  When
two maps agree outside a subdisc, their pole degrees differ as much as their degrees on the
subdisc do.

## Main definitions and results

* `EulerVect.spinorRotation`, `EulerVect.exists_frame_of_ne_zero`: frames extending a vector.
* `EulerVect.hasPoleDegree_excision`: the change of the degree on a subdisc.
* `EulerVect.hasPoleDegree_model`: the degrees of the models.
* `EulerVect.exists_spinor_rim_eq`: a lift which is constant on the boundary.
-/

open Set Metric Function PoleDegree ComplexConjugate

noncomputable section

namespace EulerVect

/-- The rotation with factor of `ℝ × ℂ` given by a pair `s`: conjugation of `[[a, c̄], [c, -a]]`
by the matrix `[[s₁, -s̄₂], [s₂, s̄₁]]`. -/
def spinorRotation (s : ℂ × ℂ) : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ((Complex.normSq s.1 - Complex.normSq s.2) * p.1 -
          2 * (s.1 * s.2 * conj p.2).re,
        2 * (p.1 : ℂ) * (conj s.1 * s.2) + conj s.1 ^ 2 * p.2 - s.2 ^ 2 * conj p.2)
      map_add' := fun p q => by
        ext <;> simp [mul_add, Complex.add_re] <;> ring
      map_smul' := fun t p => by
        ext <;> simp [Complex.real_smul] <;> ring }

/-- The value of the rotation. -/
theorem spinorRotation_apply (s : ℂ × ℂ) (p : ℝ × ℂ) :
    spinorRotation s p = ((Complex.normSq s.1 - Complex.normSq s.2) * p.1 -
          2 * (s.1 * s.2 * conj p.2).re,
        2 * (p.1 : ℂ) * (conj s.1 * s.2) + conj s.1 ^ 2 * p.2 - s.2 ^ 2 * conj p.2) :=
  rfl

/-- The rotation of the conjugate pair undoes the rotation up to the square of the factor. -/
theorem spinorRotation_conj (s : ℂ × ℂ) (p : ℝ × ℂ) :
    spinorRotation (conj s.1, -s.2) (spinorRotation s p) =
      (Complex.normSq s.1 + Complex.normSq s.2) ^ 2 • p := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [spinorRotation_apply, Complex.normSq_apply, pow_two] <;> ring

/-- A non-zero pair has a positive square norm. -/
theorem normSq_add_pos {s : ℂ × ℂ} (hs : s ≠ 0) :
    0 < Complex.normSq s.1 + Complex.normSq s.2 := by
  rcases eq_or_ne s.1 0 with h | h
  · have h2 : s.2 ≠ 0 := fun h2 => hs (Prod.ext h h2)
    have := Complex.normSq_pos.2 h2
    simp [h, this]
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 h) (Complex.normSq_nonneg _)

/-- The rotation by a non-zero pair is injective. -/
theorem injective_spinorRotation {s : ℂ × ℂ} (hs : s ≠ 0) : Injective (spinorRotation s) :=
  fun p q h => by
    have := congrArg (spinorRotation (conj s.1, -s.2)) h
    rw [spinorRotation_conj, spinorRotation_conj] at this
    exact smul_right_injective (ℝ × ℂ) (pow_ne_zero 2 (normSq_add_pos hs).ne') this

/-- The rotations by a continuous family of pairs are continuous. -/
theorem continuousOn_spinorRotation {X : Type*} [TopologicalSpace X] {S : Set X}
    {s : X → ℂ × ℂ} (hs : ContinuousOn s S) :
    ContinuousOn (fun x => spinorRotation (s x)) S := by
  refine continuousOn_clm_apply.2 fun p => ?_
  simp only [spinorRotation_apply]
  exact (by fun_prop : Continuous fun s : ℂ × ℂ =>
    (((Complex.normSq s.1 - Complex.normSq s.2) * p.1 - 2 * (s.1 * s.2 * conj p.2).re,
      2 * (p.1 : ℂ) * (conj s.1 * s.2) + conj s.1 ^ 2 * p.2 - s.2 ^ 2 * conj p.2) : ℝ × ℂ)
    ).comp_continuousOn hs

/-- The rotation by a lift of `v` sends the positive pole to the direction of `v`. -/
theorem spinorRotation_north {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) :
    len v • spinorRotation s (1, 0) = (Complex.normSq s.1 + Complex.normSq s.2) • v := by
  obtain ⟨h1, h2⟩ := h.eq
  simp only [Complex.mul_conj] at h1 h2
  simp only [spinorRotation_apply, Prod.smul_def]
  refine Prod.ext ?_ ?_
  · have h1' : v.1 * (Complex.normSq s.1 + Complex.normSq s.2) =
        len v * (Complex.normSq s.1 - Complex.normSq s.2) := by exact_mod_cast h1
    simp only [map_zero, mul_zero, Complex.zero_re, mul_one, sub_zero, smul_eq_mul]
    linarith
  · simp only [Complex.ofReal_one, mul_one, mul_zero, add_zero, map_zero, sub_zero,
      Complex.real_smul, Complex.ofReal_add]
    linear_combination -h2

/-- **Frames.**  A map of the disc without zeros is the first vector of a continuous family of
bijective maps. -/
theorem exists_frame_of_ne_zero {v : ℂ → ℝ × ℂ} (hv : ContinuousOn v (closedBall 0 1))
    (h0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, v ζ ≠ 0) :
    ∃ A : ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ, ContinuousOn A (closedBall 0 1) ∧
      ∀ ζ ∈ closedBall (0 : ℂ) 1, Bijective (A ζ) ∧ A ζ (1, 0) = v ζ := by
  obtain ⟨s, hs, hsx⟩ := exists_hasPoleDegree_lift hv h0
  refine ⟨fun ζ => (len (v ζ) / (Complex.normSq (s ζ).1 + Complex.normSq (s ζ).2)) •
    spinorRotation (s ζ), ?_, fun ζ hζ => ⟨?_, ?_⟩⟩
  · exact ((continuous_len.comp_continuousOn hv).div
      ((Complex.continuous_normSq.comp_continuousOn hs.fst).add
        (Complex.continuous_normSq.comp_continuousOn hs.snd))
      fun ζ hζ => (normSq_add_pos (hsx ζ hζ).2).ne').smul (continuousOn_spinorRotation hs)
  · have hc : len (v ζ) / (Complex.normSq (s ζ).1 + Complex.normSq (s ζ).2) ≠ 0 :=
      div_ne_zero (len_pos (h0 ζ hζ)).ne' (normSq_add_pos (hsx ζ hζ).2).ne'
    have hi : Injective ((len (v ζ) / (Complex.normSq (s ζ).1 + Complex.normSq (s ζ).2)) •
        spinorRotation (s ζ)) :=
      (smul_right_injective (ℝ × ℂ) hc).comp (injective_spinorRotation (hsx ζ hζ).2)
    exact ⟨hi, (LinearMap.injective_iff_surjective
      (f := ((len (v ζ) / (Complex.normSq (s ζ).1 + Complex.normSq (s ζ).2)) •
        spinorRotation (s ζ)).toLinearMap)).1 hi⟩
  · rw [smul_apply, div_eq_mul_inv, mul_comm, mul_smul, spinorRotation_north (hsx ζ hζ).1,
      smul_smul, inv_mul_cancel₀ (normSq_add_pos (hsx ζ hζ).2).ne', one_smul]

/-! ### Degrees on subdiscs -/

/-- The factor from one spinor to a proportional one. -/
def spinorFactor (s s' : ℂ × ℂ) : ℂ :=
  (conj s.1 * s'.1 + conj s.2 * s'.2) / (s.1 * conj s.1 + s.2 * conj s.2)

/-- Two spinors of one vector differ by their factor. -/
theorem eq_spinorFactor {v : ℝ × ℂ} {s s' : ℂ × ℂ} (hv : v ≠ 0) (h : IsSpinor v s) (hs : s ≠ 0)
    (h' : IsSpinor v s') : s' = (spinorFactor s s' * s.1, spinorFactor s s' * s.2) :=
  exists_factor hv h hs h'

/-- The factor to a multiple is the multiplier. -/
theorem spinorFactor_mul {s : ℂ × ℂ} (hs : s ≠ 0) (c : ℂ) :
    spinorFactor s (c * s.1, c * s.2) = c := by
  rw [spinorFactor, div_eq_iff (sum_conj_ne_zero hs)]
  ring

/-- The factors of continuous lifts are continuous. -/
theorem continuousOn_spinorFactor {X : Type*} [TopologicalSpace X] {S : Set X} {s s' : X → ℂ × ℂ}
    (hs : ContinuousOn s S) (hs' : ContinuousOn s' S) (h0 : ∀ x ∈ S, s x ≠ 0) :
    ContinuousOn (fun x => spinorFactor (s x) (s' x)) S :=
  (((Complex.continuous_conj.comp_continuousOn hs.fst).mul hs'.fst).add
    ((Complex.continuous_conj.comp_continuousOn hs.snd).mul hs'.snd)).div
    ((hs.fst.mul (Complex.continuous_conj.comp_continuousOn hs.fst)).add
      (hs.snd.mul (Complex.continuous_conj.comp_continuousOn hs.snd)))
    fun x hx => sum_conj_ne_zero (h0 x hx)

/-- The number of turns of the factor between lifts of two homotopies which agree on the
boundary does not change. -/
theorem exists_winds_spinorFactor {f f' : ℝ × ℂ → ℝ × ℂ} {S S' : ℝ × ℂ → ℂ × ℂ}
    (hS : ContinuousOn S (Icc 0 1 ×ˢ closedBall 0 1))
    (hS' : ContinuousOn S' (Icc 0 1 ×ˢ closedBall 0 1))
    (hSx : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, IsSpinor (f x) (S x) ∧ S x ≠ 0)
    (hSx' : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, IsSpinor (f' x) (S' x) ∧ S' x ≠ 0)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, f (t, rim θ) ≠ 0)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, f' (t, rim θ) = f (t, rim θ)) :
    ∃ k : ℤ, ∀ t ∈ Icc (0 : ℝ) 1,
      Winds (fun θ => spinorFactor (S (t, rim θ)) (S' (t, rim θ))) k := by
  set c : ℝ → ℝ := fun t => max 0 (min t 1)
  have hm : ∀ p : ℝ × ℝ, (c p.1, rim p.2) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun p =>
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, rim_mem _⟩
  set g : ℝ × ℝ → ℂ := fun p => spinorFactor (S (c p.1, rim p.2)) (S' (c p.1, rim p.2))
  have hg : Continuous g :=
    (continuousOn_spinorFactor hS hS' fun x hx => (hSx x hx).2).comp_continuous
      (f := fun p : ℝ × ℝ => (c p.1, rim p.2))
      ((by fun_prop : Continuous fun p : ℝ × ℝ => c p.1).prodMk
        (continuous_rim.comp continuous_snd)) hm
  have hg0 : ∀ p, g p ≠ 0 := fun p e => by
    have h1 := eq_spinorFactor (h0 _ (hm p).1 p.2) (hSx _ (hm p)).1 (hSx _ (hm p)).2
      (heq _ (hm p).1 p.2 ▸ (hSx' _ (hm p)).1)
    have e' : spinorFactor (S (c p.1, rim p.2)) (S' (c p.1, rim p.2)) = 0 := e
    exact (hSx' _ (hm p)).2 (by rw [h1, e']; simp)
  obtain ⟨L, hL, hLe⟩ := CircleLog.exists_continuous_log g hg hg0
  have hper : ∀ t, Complex.exp (L (t, 2 * Real.pi) - L (t, 0)) = 1 := fun t => by
    rw [Complex.exp_sub, hLe, hLe, div_eq_one_iff_eq (hg0 _)]
    show spinorFactor (S (_, rim _)) (S' (_, rim _)) = spinorFactor (S (_, rim _)) (S' (_, rim _))
    rw [rim_two_pi]
  have hd : Continuous fun t : ℝ => L (t, 2 * Real.pi) - L (t, 0) :=
    (hL.comp (by fun_prop)).sub (hL.comp (by fun_prop))
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (hper 0)
  refine ⟨k, fun t ht => ?_⟩
  have hconst := log_sub_eq hd (continuous_const (y := (0 : ℂ)))
    (fun t => by rw [hper, Complex.exp_zero]) t
  rw [sub_self, sub_eq_zero] at hconst
  refine ⟨fun θ => L (t, θ), hL.comp (by fun_prop), fun θ => ?_, hconst.trans hk⟩
  rw [hLe]
  simp [g, c, min_eq_left ht.2, max_eq_right ht.1]

/-- The number of turns of the factor does not depend on the lifts. -/
theorem winds_spinorFactor_change {f f' : ℂ → ℝ × ℂ} {a a' b b' : ℂ → ℂ × ℂ} {k : ℤ}
    (h0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≠ 0) (h0' : ∀ ζ ∈ closedBall (0 : ℂ) 1, f' ζ ≠ 0)
    (ha : ContinuousOn a (closedBall 0 1)) (ha' : ContinuousOn a' (closedBall 0 1))
    (hb : ContinuousOn b (closedBall 0 1)) (hb' : ContinuousOn b' (closedBall 0 1))
    (hax : ∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (f ζ) (a ζ) ∧ a ζ ≠ 0)
    (hax' : ∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (f' ζ) (a' ζ) ∧ a' ζ ≠ 0)
    (hbx : ∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (f ζ) (b ζ) ∧ b ζ ≠ 0)
    (hbx' : ∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (f' ζ) (b' ζ) ∧ b' ζ ≠ 0)
    (heq : ∀ θ, f' (rim θ) = f (rim θ))
    (h : Winds (fun θ => spinorFactor (a (rim θ)) (a' (rim θ))) k) :
    Winds (fun θ => spinorFactor (b (rim θ)) (b' (rim θ))) k := by
  have hν : ∀ ζ ∈ closedBall (0 : ℂ) 1, spinorFactor (b ζ) (a ζ) ≠ 0 := fun ζ hζ e =>
    (hax ζ hζ).2 (by rw [eq_spinorFactor (h0 ζ hζ) (hbx ζ hζ).1 (hbx ζ hζ).2 (hax ζ hζ).1, e]; simp)
  have hν' : ∀ ζ ∈ closedBall (0 : ℂ) 1, spinorFactor (a' ζ) (b' ζ) ≠ 0 := fun ζ hζ e =>
    (hbx' ζ hζ).2 (by
      rw [eq_spinorFactor (h0' ζ hζ) (hax' ζ hζ).1 (hax' ζ hζ).2 (hbx' ζ hζ).1, e]; simp)
  have h1 := ((winds_of_ne_zero (continuousOn_spinorFactor ha' hb' fun ζ hζ => (hax' ζ hζ).2)
    hν').mul h).mul (winds_of_ne_zero
      (continuousOn_spinorFactor hb ha fun ζ hζ => (hbx ζ hζ).2) hν)
  rw [zero_add, add_zero] at h1
  obtain ⟨ℓ, hℓ, he, hn⟩ := h1
  refine ⟨ℓ, hℓ, fun θ => (he θ).trans ?_, hn⟩
  have hm := rim_mem θ
  have e1 := eq_spinorFactor (h0 _ hm) (hbx _ hm).1 (hbx _ hm).2 (hax _ hm).1
  have e2 := eq_spinorFactor (h0 _ hm) (hax _ hm).1 (hax _ hm).2 (heq θ ▸ (hax' _ hm).1)
  have e3 := eq_spinorFactor (h0' _ hm) (hax' _ hm).1 (hax' _ hm).2 (hbx' _ hm).1
  dsimp only
  set p := spinorFactor (b (rim θ)) (a (rim θ))
  set q := spinorFactor (a (rim θ)) (a' (rim θ))
  set r := spinorFactor (a' (rim θ)) (b' (rim θ))
  rw [e3, e2, e1]
  dsimp only
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, spinorFactor_mul (hbx _ hm).2]

/-- **Excision.**  Let two maps agree outside the disc of radius `ρ` and let their restrictions
to this disc be joined, by homotopies which agree on its boundary, to maps of the degrees `m`
and `m'`.  Then the degrees of the maps differ by `m' - m`. -/
theorem hasPoleDegree_excision {f f' : ℂ → ℝ × ℂ} {F F' : ℝ × ℂ → ℝ × ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≠ 0)
    (heq : ∀ ζ ∈ closedBall (0 : ℂ) 1, ρ ≤ ‖ζ‖ → f' ζ = f ζ)
    (hF : ContinuousOn F (Icc 0 1 ×ˢ closedBall 0 1))
    (hF' : ContinuousOn F' (Icc 0 1 ×ˢ closedBall 0 1))
    (hF0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, F x ≠ 0)
    (hF0' : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, F' x ≠ 0)
    (hFr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, F' (t, rim θ) = F (t, rim θ))
    (hFf : ∀ ζ ∈ closedBall (0 : ℂ) 1, F (0, ζ) = f ((ρ : ℂ) * ζ))
    (hFf' : ∀ ζ ∈ closedBall (0 : ℂ) 1, F' (0, ζ) = f' ((ρ : ℂ) * ζ))
    {n n' m m' : ℤ} (hn : HasPoleDegree f n) (hn' : HasPoleDegree f' n')
    (hm : HasPoleDegree (fun ζ => F (1, ζ)) m) (hm' : HasPoleDegree (fun ζ => F' (1, ζ)) m') :
    n' - n = m' - m := by
  obtain ⟨s, hs, hsx, hw⟩ := hn
  obtain ⟨s', hs', hsx', hw'⟩ := hn'
  -- the annulus, as a family of circles
  set σ : ℝ → ℝ := fun t => t + (1 - t) * ρ with hσ
  have hσm : ∀ t ∈ Icc (0 : ℝ) 1, ρ ≤ σ t ∧ σ t ≤ 1 := fun t ht =>
    ⟨by simp only [σ]; nlinarith [ht.1, ht.2], by simp only [σ]; nlinarith [ht.1, ht.2]⟩
  have hmul : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1,
      (σ x.1 : ℂ) * x.2 ∈ closedBall (0 : ℂ) 1 := fun x hx => by
    have h1 := mem_closedBall_zero_iff.1 hx.2
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le hρ (hσm _ hx.1).1)]
    exact mul_le_one₀ (hσm _ hx.1).2 (norm_nonneg _) h1
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ closedBall (0 : ℂ) 1,
      (t, ζ) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun t ht ζ hζ => ⟨ht, hζ⟩
  have hσc : Continuous fun x : ℝ × ℂ => (σ x.1 : ℂ) * x.2 :=
    (Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_snd
  have hrimρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, ρ ≤ ‖(σ t : ℂ) * rim θ‖ := fun t ht θ => by
    rw [norm_mul, Complex.norm_real, norm_rim, mul_one, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le hρ (hσm t ht).1)]
    exact (hσm t ht).1
  obtain ⟨k, hk⟩ := exists_winds_spinorFactor (f := fun x => f ((σ x.1 : ℂ) * x.2))
    (f' := fun x => f' ((σ x.1 : ℂ) * x.2)) (S := fun x => s ((σ x.1 : ℂ) * x.2))
    (S' := fun x => s' ((σ x.1 : ℂ) * x.2)) (hs.comp hσc.continuousOn hmul)
    (hs'.comp hσc.continuousOn hmul) (fun x hx => hsx _ (hmul x hx))
    (fun x hx => hsx' _ (hmul x hx)) (fun t ht θ => h0 _ (hmul _ (hin t ht _ (rim_mem θ))))
    fun t ht θ => heq _ (hmul _ (hin t ht _ (rim_mem θ))) (hrimρ t ht θ)
  obtain ⟨S, hS, hSx⟩ := exists_spinor F hF hF0
  obtain ⟨S', hS', hSx'⟩ := exists_spinor F' hF' hF0'
  obtain ⟨j, hj⟩ := exists_winds_spinorFactor hS hS' hSx hSx'
    (fun t ht θ => hF0 _ (hin t ht _ (rim_mem θ))) hFr
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsl : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ S : ℝ × ℂ → ℂ × ℂ,
      ContinuousOn S (Icc 0 1 ×ˢ closedBall 0 1) →
      ContinuousOn (fun ζ => S (t, ζ)) (closedBall 0 1) := fun ht _ hS =>
    hS.comp (Continuous.continuousOn (by fun_prop)) fun ζ hζ => hin _ ht ζ hζ
  have hσ0 : σ 0 = ρ := by simp [σ]
  have hσ1 : σ 1 = 1 := by simp [σ]
  have hjk : j = k := by
    refine (hj 0 h01).unique ?_
    refine winds_spinorFactor_change (f := fun ζ => F (0, ζ)) (f' := fun ζ => F' (0, ζ))
      (a := fun ζ => s ((σ 0 : ℂ) * ζ)) (a' := fun ζ => s' ((σ 0 : ℂ) * ζ))
      (fun ζ hζ => hF0 _ (hin 0 h01 ζ hζ)) (fun ζ hζ => hF0' _ (hin 0 h01 ζ hζ))
      (b := fun ζ => S (0, ζ)) (b' := fun ζ => S' (0, ζ))
      (hsl h01 (fun x => s ((σ x.1 : ℂ) * x.2)) (hs.comp hσc.continuousOn hmul))
      (hsl h01 (fun x => s' ((σ x.1 : ℂ) * x.2)) (hs'.comp hσc.continuousOn hmul))
      (hsl h01 S hS) (hsl h01 S' hS') (fun ζ hζ => ?_) (fun ζ hζ => ?_)
      (fun ζ hζ => hSx _ (hin 0 h01 ζ hζ)) (fun ζ hζ => hSx' _ (hin 0 h01 ζ hζ))
      (hFr 0 h01) (hk 0 h01)
    · have := hsx _ (hmul (0, ζ) (hin 0 h01 ζ hζ))
      dsimp only at this ⊢
      rw [hFf ζ hζ]
      rw [hσ0] at this ⊢
      exact this
    · have := hsx' _ (hmul (0, ζ) (hin 0 h01 ζ hζ))
      dsimp only at this ⊢
      rw [hFf' ζ hζ]
      rw [hσ0] at this ⊢
      exact this
  have e1 : n' = k + n := by
    refine hw'.unique ?_
    obtain ⟨ℓ, hℓ, he, hℓn⟩ := (hk 1 h11).mul hw
    refine ⟨ℓ, hℓ, fun θ => (he θ).trans ?_, hℓn⟩
    dsimp only
    rw [hσ1, Complex.ofReal_one, one_mul]
    have hρθ : ρ ≤ ‖rim θ‖ := by rw [norm_rim]; exact hρ1
    exact (congrArg Prod.fst (eq_spinorFactor (h0 _ (rim_mem θ)) (hsx _ (rim_mem θ)).1
      (hsx _ (rim_mem θ)).2 (heq _ (rim_mem θ) hρθ ▸ (hsx' _ (rim_mem θ)).1))).symm
  have e2 : m' = j + m := by
    refine (hm'.winds_of_lift (fun ζ hζ => hF0' _ (hin 1 h11 ζ hζ)) (hsl h11 S' hS')
      fun ζ hζ => hSx' _ (hin 1 h11 ζ hζ)).unique ?_
    obtain ⟨ℓ, hℓ, he, hℓn⟩ := (hj 1 h11).mul (hm.winds_of_lift
      (fun ζ hζ => hF0 _ (hin 1 h11 ζ hζ)) (hsl h11 S hS) fun ζ hζ => hSx _ (hin 1 h11 ζ hζ))
    refine ⟨ℓ, hℓ, fun θ => (he θ).trans ?_, hℓn⟩
    have hmem := hin 1 h11 _ (rim_mem θ)
    exact (congrArg Prod.fst (eq_spinorFactor (hF0 _ hmem) (hSx _ hmem).1 (hSx _ hmem).2
      (hFr 1 h11 θ ▸ (hSx' _ hmem).1))).symm
  omega

/-- A map `(m, k)` with `k` joined to the identity away from the centre has the degree of
`(m 0, id)`. -/
theorem hasPoleDegree_model {m : ℂ → ℝ} {k : ℂ → ℂ} (hm : ContinuousOn m (closedBall 0 1))
    (hk : ContinuousOn k (closedBall 0 1))
    (hkid : ∀ ζ ∈ closedBall (0 : ℂ) 1, ζ ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 - t : ℝ) : ℂ) * k ζ + (t : ℂ) * ζ ≠ 0) (h : m 0 ≠ 0) :
    HasPoleDegree (fun ζ => (m ζ, k ζ)) (if 0 < m 0 then 0 else -1) := by
  have h1 : HasPoleDegree (fun ζ : ℂ => (m 0, ζ)) (if 0 < m 0 then 0 else -1) := by
    have hc : ContinuousOn (fun ζ : ℂ => (m 0, ζ)) (closedBall 0 1) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hlen : ∀ ζ : ℂ, 0 ≤ len (m 0, ζ) := fun ζ => Real.sqrt_nonneg _
    split_ifs with hp
    · refine hasPoleDegree_of_not_south hc fun ζ _ => ?_
      have := hlen ζ
      dsimp only
      linarith
    · refine hasPoleDegree_of_not_north hc (fun ζ _ => ?_) fun θ => ?_
      · have := hlen ζ
        have := lt_of_le_of_ne (not_lt.1 hp) h
        dsimp only
        linarith
      · show 0 < (rim θ * conj (rim θ)).re
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rim]
        norm_num
  set F : ℝ × ℂ → ℝ × ℂ := fun x =>
    ((1 - x.1) * m 0 + x.1 * m x.2, (x.1 : ℂ) * k x.2 + ((1 - x.1 : ℝ) : ℂ) * x.2) with hF
  have hne : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, x.2 ≠ 0 → (F x).2 ≠ 0 := by
    intro x hx hx0
    have := hkid x.2 hx.2 hx0 (1 - x.1) ⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩
    rwa [sub_sub_cancel] at this
  have hm2 : ContinuousOn (fun x : ℝ × ℂ => m x.2) (Icc 0 1 ×ˢ closedBall 0 1) :=
    hm.comp continuous_snd.continuousOn fun x hx => hx.2
  have hk2 : ContinuousOn (fun x : ℝ × ℂ => k x.2) (Icc 0 1 ×ˢ closedBall 0 1) :=
    hk.comp continuous_snd.continuousOn fun x hx => hx.2
  refine hasPoleDegree_homotopy (F := F)
    ((((continuous_const.sub continuous_fst).mul continuous_const).continuousOn.add
      (continuous_fst.continuousOn.mul hm2)).prodMk
        (((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul hk2).add
          (Continuous.continuousOn (by fun_prop))))
    (fun x hx e => ?_) (fun t ht θ => hne (t, rim θ) ⟨ht, rim_mem θ⟩ ?_)
    (fun ζ _ => by simp [F]) (fun ζ _ => by simp [F]) h1
  · rcases eq_or_ne x.2 0 with hx0 | hx0
    · have e1 : (F x).1 = 0 := by rw [e]; rfl
      simp only [F, hx0] at e1
      exact h (by linarith)
    · exact hne x hx hx0 (by rw [e]; rfl)
  · exact norm_ne_zero_iff.1 (by rw [norm_rim]; exact one_ne_zero)

/-- A logarithm of the loop of a map without zeros on the circle which does not turn extends to
the disc. -/
theorem exists_log_extension {g : ℂ → ℂ} (h : Winds (fun θ => g (rim θ)) 0) :
    ∃ l : ℂ → ℂ, Continuous l ∧ ∀ θ, Complex.exp (l (rim θ)) = g (rim θ) := by
  obtain ⟨ℓ, hℓ, he, hn⟩ := h
  have hper : Periodic ℓ (2 * Real.pi) := fun θ => by
    have hrim : ∀ t : ℝ, rim (t + 2 * Real.pi) = rim t := fun t => by
      simp [rim, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
    have hc : Continuous fun t => ℓ (t + 2 * Real.pi) := hℓ.comp (by fun_prop)
    have h1 := log_sub_eq hc hℓ (fun t => by rw [he, he]; simp only [hrim]) θ
    simp only [zero_add] at h1
    simp only [Int.cast_zero, zero_mul] at hn
    linear_combination h1 + hn
  set q : Circle → ℂ := fun z => ℓ (Complex.arg z) with hq
  have hqexp : q ∘ Circle.exp = ℓ := by
    funext θ
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    simp only [comp_apply, hq, hm]
    exact hper.int_mul m θ
  have hqc : Continuous q := by
    rw [(Circle.isCoveringMap_exp.isQuotientMap fun z => ⟨_, Circle.exp_arg z⟩).continuous_iff,
      hqexp]
    exact hℓ
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1))
    ⟨fun z => q ⟨z.1, z.2⟩, hqc.comp (continuous_subtype_val.subtype_mk _)⟩
  refine ⟨G, G.continuous, fun θ => ?_⟩
  have hmem : rim θ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 (norm_rim θ)
  have h1 : G (rim θ) = q (Circle.exp θ) := ContinuousMap.congr_fun hG ⟨rim θ, hmem⟩
  rw [h1, ← comp_apply (f := q), hqexp, he]

/-- **Normalised lifts.**  A map of degree `0` which points to the positive pole on the boundary
has a lift which is `(1, 0)` on the boundary. -/
theorem exists_spinor_rim_eq {f : ℂ → ℝ × ℂ} {n : ℤ} (hn : HasPoleDegree f n) (h : n = 0)
    (hb : ∀ θ, (f (rim θ)).2 = 0 ∧ 0 < (f (rim θ)).1) :
    ∃ s : ℂ → ℂ × ℂ, ContinuousOn s (closedBall 0 1) ∧
      (∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (f ζ) (s ζ) ∧ s ζ ≠ 0) ∧
      ∀ θ, s (rim θ) = (1, 0) := by
  subst h
  obtain ⟨s, hs, hsx, hw⟩ := hn
  obtain ⟨l, hl, hle⟩ := exists_log_extension (g := fun ζ => (s ζ).1) hw
  refine ⟨fun ζ => (Complex.exp (-l ζ) * (s ζ).1, Complex.exp (-l ζ) * (s ζ).2),
    ((hl.neg.cexp.continuousOn.mul hs.fst).prodMk (hl.neg.cexp.continuousOn.mul hs.snd)),
    fun ζ hζ => ⟨(hsx ζ hζ).1.mul _, fun e => ?_⟩, fun θ => ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.mk_eq_zero.1 e
    simp only [mul_eq_zero, Complex.exp_ne_zero, false_or] at e1 e2
    exact (hsx ζ hζ).2 (Prod.ext e1 e2)
  · have h2 : (s (rim θ)).2 = 0 := by
      obtain ⟨h1, -⟩ := (hsx _ (rim_mem θ))
      have h3 := h1.2
      rw [(hb θ).1, zero_mul, eq_comm, mul_eq_zero, Complex.ofReal_eq_zero] at h3
      refine h3.resolve_left fun e => ?_
      have : 0 ≤ len (f (rim θ)) := Real.sqrt_nonneg _
      linarith [(hb θ).2]
    have h4 := hle θ
    refine Prod.ext ?_ ?_
    · show Complex.exp (-l (rim θ)) * (s (rim θ)).1 = 1
      rw [← h4, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    · show Complex.exp (-l (rim θ)) * (s (rim θ)).2 = 0
      rw [h2, mul_zero]

end EulerVect
