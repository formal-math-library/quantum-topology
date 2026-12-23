import Canon.Subfactor.StronglyAmenable
import Canon.Subfactor.Witnesses.RelativeCommutantLattice
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# A trace that is not extremal on the relative commutants of a tower

Let `p k` be projections in the centres of the relative commutants `(T 0)' ∩ T k` of a Jones tower.
For every ultrafilter on the natural numbers the limit of `tr (x * p k)` is a trace of `x`, below
`tr`, on the union of the relative commutants. If the `p k` have trace `1 / 2` and some `p j` lies
mostly below the later ones, this limit is no multiple of `tr`, so `tr` is not extremal.

## Main result

* `ComparisonTheorems.StronglyAmenable.DiagonalTower.not_isExtremalTraceOn`.
-/

open Filter Topology Subfactor

namespace ComparisonTheorems.StronglyAmenable

namespace DiagonalTower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- An element is a combination of four elements `star b * b`. -/
theorem four_smul_eq (a : B) :
    (4 : ℂ) • a = star (a + 1) * (a + 1) - star (a - 1) * (a - 1) +
      Complex.I • (star (a + Complex.I • 1) * (a + Complex.I • 1)) -
      Complex.I • (star (a - Complex.I • 1) * (a - Complex.I • 1)) := by
  have hI : star (Complex.I • (1 : B)) = -(Complex.I • (1 : B)) := by
    rw [star_smul, star_one, Complex.star_def, Complex.conj_I, neg_smul]
  simp only [star_add, star_sub, star_one, hI, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_sub, smul_neg, smul_smul,
    Complex.I_mul_I]
  module

/-- The trace is nonnegative at `star x * x`. -/
theorem exists_nonneg_tr_eq (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B} (hx : x ∈ T k) :
    ∃ r : ℝ, 0 ≤ r ∧ tr (star x * x) = r := by
  by_cases h0 : x = 0
  · exact ⟨0, le_rfl, by rw [h0, mul_zero, map_zero, Complex.ofReal_zero]⟩
  · obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos k x hx h0
    exact ⟨r, hr.le, hr'⟩

/-- Cutting `star x * x` by a projection that commutes with `x` gives a value of the trace between
`0` and the full one. -/
theorem exists_mem_Icc_tr_mul_eq (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x p : B}
    (hx : x ∈ T k) (hp : p ∈ T k) (hpp : IsStarProjection p) (hxp : x * p = p * x) :
    ∃ r ∈ Set.Icc (0 : ℝ) (tr (star x * x)).re, tr (star x * x * p) = r := by
  have key : ∀ q ∈ T k, IsStarProjection q → x * q = q * x →
      ∃ r : ℝ, 0 ≤ r ∧ tr (star x * x * q) = r := by
    intro q hq hqq hxq
    obtain ⟨r, hr, hr'⟩ := exists_nonneg_tr_eq h (mul_mem hx hq)
    refine ⟨r, hr, ?_⟩
    have h1 : star (x * q) * (x * q) = star x * x * q := by
      have h2 : star x * q = q * star x := by
        have h3 := congrArg star hxq
        rw [star_mul, star_mul, hqq.2.star_eq] at h3
        exact h3.symm
      rw [star_mul, hqq.2.star_eq, ← h2, mul_assoc, ← mul_assoc q, ← hxq, mul_assoc x, hqq.1.eq,
        mul_assoc]
    rw [← h1, hr']
  obtain ⟨r, hr, hr'⟩ := key p hp hpp hxp
  obtain ⟨s, hs, hs'⟩ := key (1 - p) (sub_mem (one_mem _) hp) hpp.one_sub (by
    rw [mul_sub, sub_mul, hxp, mul_one, one_mul])
  refine ⟨r, ⟨hr, ?_⟩, hr'⟩
  have h1 : tr (star x * x) = ((r + s : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, ← hr', ← hs', ← map_add, ← mul_add, add_sub_cancel, mul_one]
  rw [h1, Complex.ofReal_re]
  linarith

/-- **A trace that is not extremal.** Let `p k` be projections in the centres of the relative
commutants `(T 0)' ∩ T k` of a Jones tower, each of trace `1 / 2`, such that some `p j` lies
mostly below all later ones. Then the trace is not extremal on the union of the relative
commutants. -/
theorem not_isExtremalTraceOn (h : IsAlgebraicJonesTower T e tr) (p : ℕ → B)
    (hp : ∀ k, p k ∈ relativeCommutant (T 0) (T k)) (hpp : ∀ k, IsStarProjection (p k))
    (hcent : ∀ k, ∀ x ∈ relativeCommutant (T 0) (T k), x * p k = p k * x)
    (hhalf : ∀ k, 0 < k → tr (p k) = 1 / 2)
    (hset : ∃ j, 0 < j ∧ ∀ k, j ≤ k → 3 / 8 ≤ (tr (p j * p k)).re) :
    ¬ IsExtremalTraceOn tr (⨆ j, relativeCommutant (T 0) (T j)) := by
  intro hext
  have hS : ∀ {x : B}, x ∈ (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) ↔
      ∃ j, x ∈ relativeCommutant (T 0) (T j) := Tower.mem_iSup_relativeCommutant_iff h
  have hT : ∀ {k : ℕ} {x : B}, x ∈ relativeCommutant (T 0) (T k) → x ∈ T k :=
    fun hx => (Tower.mem_relativeCommutant_iff.1 hx).1
  have hmono : ∀ {j k : ℕ} {x : B}, j ≤ k → x ∈ relativeCommutant (T 0) (T j) →
      x ∈ relativeCommutant (T 0) (T k) := fun hjk hx =>
    Tower.mem_relativeCommutant_of_le le_rfl (h.mono_le hjk) hx
  have hlarge : ∀ j : ℕ, ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), j ≤ k := fun j =>
    Nat.hyperfilter_le_atTop (eventually_ge_atTop j)
  have hle : ∀ j : ℕ, ∀ x ∈ relativeCommutant (T 0) (T j), ∀ k, j ≤ k → x * p k = p k * x :=
    fun j x hx k hk => hcent k x (hmono hk hx)
  -- the limits at the elements `star y * y`
  have hlim : ∀ y ∈ (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
      ∃ r ∈ Set.Icc (0 : ℝ) (tr (star y * y)).re,
        Tendsto (fun k => tr (star y * y * p k)) (hyperfilter ℕ) (𝓝 (r : ℂ)) := by
    intro y hy
    obtain ⟨j, hj⟩ := hS.1 hy
    have hK : IsCompact ((fun r : ℝ => (r : ℂ)) '' Set.Icc (0 : ℝ) (tr (star y * y)).re) :=
      isCompact_Icc.image Complex.continuous_ofReal
    have hmem : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), tr (star y * y * p k) ∈
        (fun r : ℝ => (r : ℂ)) '' Set.Icc (0 : ℝ) (tr (star y * y)).re := by
      filter_upwards [hlarge j] with k hk
      obtain ⟨r, hr, hr'⟩ := exists_mem_Icc_tr_mul_eq h (hT (hmono hk hj)) (hT (hp k)) (hpp k)
        (hle j y hj k hk)
      exact ⟨r, hr, hr'.symm⟩
    obtain ⟨_, ⟨r, hr, rfl⟩, hr'⟩ := hK.ultrafilter_le_nhds'
      ((hyperfilter ℕ).map fun k => tr (star y * y * p k)) hmem
    exact ⟨r, hr, hr'⟩
  -- the limits at all elements
  have hlim' : ∀ x : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B), ∃ l : ℂ,
      Tendsto (fun k => tr (x * p k)) (hyperfilter ℕ) (𝓝 l) := by
    intro x
    have h1 := one_mem (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B)
    obtain ⟨r₁, -, h₁⟩ := hlim _ (add_mem x.2 h1)
    obtain ⟨r₂, -, h₂⟩ := hlim _ (sub_mem x.2 h1)
    obtain ⟨r₃, -, h₃⟩ := hlim _ (add_mem x.2 (SMulMemClass.smul_mem Complex.I h1))
    obtain ⟨r₄, -, h₄⟩ := hlim _ (sub_mem x.2 (SMulMemClass.smul_mem Complex.I h1))
    refine ⟨4⁻¹ * (r₁ - r₂ + Complex.I * r₃ - Complex.I * r₄), ?_⟩
    refine ((((h₁.sub h₂).add (h₃.const_mul Complex.I)).sub
      (h₄.const_mul Complex.I)).const_mul 4⁻¹).congr fun k => ?_
    have h5 := congrArg (fun a => tr (a * p k)) (four_smul_eq (x : B))
    simp only [smul_mul_assoc, sub_mul _ _ (p k), add_mul _ _ (p k), map_sub, map_add, map_smul,
      smul_eq_mul] at h5
    rw [← h5, inv_mul_cancel_left₀ (by norm_num)]
  choose φ hφ using hlim'
  have huniq : ∀ (x : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B)) (l : ℂ),
      Tendsto (fun k => tr (x * p k)) (hyperfilter ℕ) (𝓝 l) → φ x = l :=
    fun x l hl => tendsto_nhds_unique (hφ x) hl
  obtain ⟨c, hc⟩ := hext
    { toFun := φ
      map_add' := fun x y => huniq _ _ (((hφ x).add (hφ y)).congr fun k => by
        rw [← map_add, ← add_mul]
        rfl)
      map_smul' := fun a x => huniq _ _ (((hφ x).const_mul a).congr fun k => by
        rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc]
        rfl) }
    (fun x y => huniq _ _ ((hφ (y * x)).congr' (by
      obtain ⟨i, hi⟩ := hS.1 x.2
      obtain ⟨j, hj⟩ := hS.1 y.2
      filter_upwards [hlarge i, hlarge j] with k hik hjk
      have hx := hT (hmono hik hi)
      have hy := hT (hmono hjk hj)
      change tr (y * x * p k) = tr (x * y * p k)
      rw [mul_assoc, h.tr_mul_comm k _ hy _ (mul_mem hx (hT (hp k))), mul_assoc, ← hle j _ hj k hjk,
        mul_assoc])))
    (fun x => by
      obtain ⟨r, hr, hr'⟩ := hlim _ x.2
      exact ⟨r, hr, huniq _ _ hr'⟩)
  -- the values at `1` and at `p j`
  have hc1 : c = 1 / 2 := by
    have h1 := hc 1
    rw [OneMemClass.coe_one, h.tr_one, mul_one] at h1
    rw [← h1]
    refine huniq _ _ (tendsto_const_nhds.congr' ?_)
    filter_upwards [hlarge 1] with k hk
    rw [OneMemClass.coe_one, one_mul, hhalf k hk]
  obtain ⟨j, hj, hset⟩ := hset
  have h2 := hc ⟨p j, hS.2 ⟨j, hp j⟩⟩
  rw [hc1, hhalf j hj] at h2
  have h3 : (3 / 8 : ℝ) ≤ (φ ⟨p j, hS.2 ⟨j, hp j⟩⟩).re :=
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hφ ⟨p j, hS.2 ⟨j, hp j⟩⟩)) (by
      filter_upwards [hlarge j] with k hk
      exact hset k hk)
  have h4 : (φ ⟨p j, hS.2 ⟨j, hp j⟩⟩).re = 1 / 4 := by
    rw [show φ ⟨p j, hS.2 ⟨j, hp j⟩⟩ = ((1 / 4 : ℝ) : ℂ) from h2.trans (by norm_num),
      Complex.ofReal_re]
  rw [h4] at h3
  norm_num at h3

end DiagonalTower

end ComparisonTheorems.StronglyAmenable
