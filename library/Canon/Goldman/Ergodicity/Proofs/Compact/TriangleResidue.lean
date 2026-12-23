/-
The second order condition of the good pair lemma forces additivity along the triangles of roots.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.CotSeparation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Residues along triangles of roots

Let `α i` be finitely many pairwise non-proportional functionals, positive at one point, let
`s i` be numbers and `τ` an alternating array supported on the triples in which one functional is
the sum of the other two.  Suppose that for every `H'` the combination
`∑ s k α b H' τ a b k cot (π α b H) cot (π α k H)` differs from a combination of single cotangents
by a constant.  Then `s` is additive on every such triple with non-zero `τ`.  The proof takes
residues on `α c H = k` for the largest member `c`, by descending induction: the triangles with
a larger member drop out, and those with largest member `c` are separated by their restrictions
to the kernel of `α c` and their phases in `k`.

## Main results

* `Goldman.CompactErgodicity.add_eq_of_cot_identity`: the additivity.
-/

open Finset Filter
open scoped Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {𝔱 : Type*} [AddCommGroup 𝔱] [Module ℝ 𝔱]

/-- Finitely many non-zero functionals on a real vector space are non-zero at one common point. -/
theorem exists_forall_apply_ne_zero {κ : Type*} (S : Finset κ) (f : κ → 𝔱 →ₗ[ℝ] ℝ) :
    ∃ x, ∀ i ∈ S, f i ≠ 0 → f i x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨x, hx⟩ := ih
    by_cases hfa : f a = 0
    · exact ⟨x, fun i hi hne => (mem_insert.1 hi).elim (fun h => absurd (h ▸ hfa) hne)
        fun h => hx i h hne⟩
    obtain ⟨y, hy⟩ : ∃ y, f a y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hfa (LinearMap.ext fun y => hcon y)
    obtain ⟨t, ht⟩ := Finset.exists_notMem ((insert a S).image fun i => -f i x / f i y)
    refine ⟨x + t • y, fun i hi hne => ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hiy : f i y = 0
    · rcases mem_insert.1 hi with rfl | hi
      · exact absurd hiy hy
      · simpa [hiy] using hx i hi hne
    · intro h0
      refine ht (mem_image.2 ⟨i, hi, ?_⟩)
      rw [div_eq_iff hiy]
      linarith

/-- The line `x ↦ φ + q x` meets the zeros of `sin (π ·)` in a countable set when `q ≠ 0`. -/
theorem countable_sin_eq_zero (φ : ℝ) {q : ℝ} (hq : q ≠ 0) :
    {x : ℝ | Real.sin (Real.pi * (φ + q * x)) = 0}.Countable := by
  refine (Set.countable_range fun n : ℤ => ((n : ℝ) - φ) / q).mono fun x hx => ?_
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hx
  refine ⟨n, ?_⟩
  have h1 : (n : ℝ) = φ + q * x := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  simp only [h1]
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

/-- **The residue at one functional.**  On `α c H = k` only the products with one factor at `c`
have a pole. -/
theorem residue_eq_zero (α : ι → 𝔱 →ₗ[ℝ] ℝ) (c : ι) (M : ι → ι → ℝ) (hM : M c c = 0) (ω : ι → ℝ)
    (ρ : ℝ)
    (h : ∀ H, (∀ i, Real.sin (Real.pi * α i H) ≠ 0) →
      ∑ b, ∑ l, M b l * (Real.cot (Real.pi * α b H) * Real.cot (Real.pi * α l H)) +
        ∑ b, ω b * Real.cot (Real.pi * α b H) + ρ = 0)
    (H : 𝔱) (Hc : 𝔱) (hc : α c Hc = 1) (k : ℤ) (hH : α c H = k)
    (hgen : ∀ i, i ≠ c → Real.sin (Real.pi * α i H) ≠ 0) :
    ∑ j, (M c j + M j c) * Real.cot (Real.pi * α j H) + ω c = 0 := by
  classical
  let T : ι → ℝ → ℝ := fun i y => Real.cot (Real.pi * α i (H + y • Hc))
  let u : ℝ → ℝ := fun y => Real.tan (Real.pi * y)
  have hu : Tendsto u (𝓝[≠] 0) (𝓝 0) := by
    have h1 : ContinuousAt u 0 :=
      (Real.continuousAt_tan.2 (by simp)).comp (continuousAt_const.mul continuousAt_id)
    simpa [u] using h1.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : ∀ i, i ≠ c → Tendsto (T i) (𝓝[≠] 0) (𝓝 (Real.cot (Real.pi * α i H))) := by
    intro i hi
    have h1 : ContinuousAt (fun y : ℝ => Real.cos (Real.pi * α i (H + y • Hc)) /
        Real.sin (Real.pi * α i (H + y • Hc))) 0 := by
      simp only [map_add, map_smul, smul_eq_mul]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hgen i hi)
    simpa [T, Real.cot_eq_cos_div_sin] using h1.tendsto.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ y in 𝓝[≠] (0 : ℝ), -(1 / 2) < y ∧ y < 1 / 2 ∧ y ≠ 0 := by
    refine (eventually_nhdsWithin_of_eventually_nhds (Eventually.and (eventually_gt_nhds ?_)
      (eventually_lt_nhds ?_))).and self_mem_nhdsWithin |>.mono fun y hy =>
        ⟨hy.1.1, hy.1.2, hy.2⟩ <;> norm_num
  have hone : ∀ᶠ y in 𝓝[≠] (0 : ℝ), u y * T c y = 1 ∧
      Real.sin (Real.pi * α c (H + y • Hc)) ≠ 0 := by
    filter_upwards [hsmall] with y hy
    obtain ⟨hlo, hhi, hne⟩ := hy
    have he : Real.pi * α c (H + y • Hc) = Real.pi * y + k * Real.pi := by
      simp [hH, hc]
      ring
    have hs : Real.sin (Real.pi * y) ≠ 0 := fun h0 => by
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
      have h1 : (n : ℝ) = y := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      have h2 : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
      have h3 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
      exact hne (by rw [← h1, show n = 0 by omega, Int.cast_zero])
    have hco : Real.cos (Real.pi * y) ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
    have hp : ((-1 : ℝ) ^ k) ≠ 0 := zpow_ne_zero _ (by norm_num)
    simp only [u, T, he, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos,
      Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
    exact ⟨by field_simp, mul_ne_zero hp hs⟩
  -- the limits of the products
  have hprod : ∀ b l, Tendsto (fun y => u y * (M b l * (T b y * T l y))) (𝓝[≠] 0)
      (𝓝 ((if b = c then M c l * Real.cot (Real.pi * α l H) else 0) +
        if l = c then M b c * Real.cot (Real.pi * α b H) else 0)) := by
    intro b l
    by_cases hb : b = c <;> by_cases hl : l = c
    · rw [hb, hl]
      simp [hM]
    · rw [hb, if_pos rfl, if_neg hl, add_zero]
      refine ((hlim l hl).const_mul (M c l)).congr' (hone.mono fun y hy => ?_)
      linear_combination (-(M c l * T l y)) * hy.1
    · rw [hl, if_neg hb, if_pos rfl, zero_add]
      refine ((hlim b hb).const_mul (M b c)).congr' (hone.mono fun y hy => ?_)
      linear_combination (-(M b c * T b y)) * hy.1
    · rw [if_neg hb, if_neg hl, add_zero]
      simpa using hu.mul (((hlim b hb).mul (hlim l hl)).const_mul (M b l))
  have hsingle : ∀ b, Tendsto (fun y => u y * (ω b * T b y)) (𝓝[≠] 0)
      (𝓝 (if b = c then ω c else 0)) := by
    intro b
    by_cases hb : b = c
    · rw [hb, if_pos rfl]
      exact tendsto_const_nhds.congr' (hone.mono fun y hy => by linear_combination (-ω c) * hy.1)
    · rw [if_neg hb]
      simpa using hu.mul ((hlim b hb).const_mul (ω b))
  have hgood : ∀ᶠ y in 𝓝[≠] (0 : ℝ), ∀ i, Real.sin (Real.pi * α i (H + y • Hc)) ≠ 0 := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i = c
    · exact hone.mono fun y hy => hi ▸ hy.2
    · refine eventually_nhdsWithin_of_eventually_nhds
        (ContinuousAt.eventually_ne ?_ (by simpa using hgen i hi))
      simp only [map_add, map_smul, smul_eq_mul]
      fun_prop
  have htot := ((tendsto_finsetSum univ fun b _ => tendsto_finsetSum univ fun l _ => hprod b l).add
    (tendsto_finsetSum univ fun b _ => hsingle b)).add (hu.mul_const ρ)
  have h0 := tendsto_nhds_unique htot (tendsto_const_nhds.congr' (hgood.mono fun y hy => by
    simp only [← mul_sum, ← mul_add]
    rw [h _ hy, mul_zero]))
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, zero_mul, add_zero] at h0
  rw [sum_comm (f := fun b l => if b = c then M c l * Real.cot (Real.pi * α l H) else 0)] at h0
  simp only [sum_ite_eq', mem_univ, if_true, ← sum_add_distrib, ← add_mul] at h0
  exact h0

/-- The double sum of an alternating array along one index, paired with its two ends. -/
theorem two_mul_sum_mul_sum (τ : ι → ι → ι → ℝ) (h13 : ∀ a b l, τ a b l = -τ l b a) (c : ι)
    (f : ι → ℝ) :
    2 * ∑ j, f j * ∑ a, τ a c j = ∑ j, ∑ a, τ a c j * (f j - f a) := by
  simp only [mul_sub, sum_sub_distrib, mul_sum]
  rw [sum_comm (f := fun j a => τ a c j * f a)]
  rw [show (∑ a, ∑ j, τ a c j * f a) = -∑ j, ∑ a, τ a c j * f j by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [h13 a c j, neg_mul]]
  rw [sub_neg_eq_add, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

/-- The cotangent has period `π`. -/
theorem cot_add_int_mul_pi (x : ℝ) (k : ℤ) : Real.cot (x + k * Real.pi) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_add_int_mul_pi,
    Real.sin_add_int_mul_pi, mul_div_mul_left _ _ (zpow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))]

/-- The cotangent is odd. -/
theorem cot_neg (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

/-- **The residue sum over the triangles at `c`.**  If the triangles with a larger member are
additive, and `C` is odd on complementary pairs and even on differences equal to `α c`, the
residue is the sum of the defects of the triangles with largest member `c`. -/
theorem sum_residue_eq_sum_defect [DecidableEq (𝔱 →ₗ[ℝ] ℝ)] (α : ι → 𝔱 →ₗ[ℝ] ℝ) (H₀ : 𝔱)
    (hpos : ∀ i, 0 < α i H₀)
    (τ : ι → ι → ι → ℝ) (h12 : ∀ a b l, τ a b l = -τ b a l) (h23 : ∀ a b l, τ a b l = -τ a l b)
    (htri : ∀ a b l, τ a b l ≠ 0 →
      α l = α a + α b ∨ α a = α b + α l ∨ α b = α a + α l)
    (s : ι → ℝ) (c : ι)
    (ih : ∀ y, α c H₀ < α y H₀ → ∀ a b, α y = α a + α b → τ a b y ≠ 0 → s y = s a + s b)
    {Hc : 𝔱} (hHc : α c Hc = 1) (C : ι → ℝ)
    (hodd : ∀ j a, α j + α a = α c → C a = -C j) (heven : ∀ j a, α a = α c + α j → C a = C j) :
    (∑ j, ∑ a, if α j + α a = α c then τ a c j * (s j + s a - s c) * C j else 0) =
      2 * ∑ j, (s j - s c * α j Hc) * C j * ∑ a, τ a c j := by
  have h13 : ∀ a b l, τ a b l = -τ l b a := fun a b l => by
    rw [h12 a b l, h23 b a l, neg_neg, h12 b l a]
  rw [two_mul_sum_mul_sum τ h13 c fun j => (s j - s c * α j Hc) * C j]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  by_cases hja : α j + α a = α c
  · have h1 := LinearMap.congr_fun hja Hc
    simp only [LinearMap.add_apply, hHc] at h1
    rw [if_pos hja, hodd j a hja]
    linear_combination (s c * τ a c j * C j) * h1
  rw [if_neg hja]
  by_cases hτ0 : τ a c j = 0
  · rw [hτ0, zero_mul]
  -- the larger member is one of the ends
  rcases htri a c j hτ0 with h1 | h1 | h1
  · have hv := LinearMap.congr_fun h1 H₀
    simp only [LinearMap.add_apply] at hv
    have hs := ih j (by linarith [hpos a]) a c h1 hτ0
    have e1 := LinearMap.congr_fun h1 Hc
    simp only [LinearMap.add_apply, hHc] at e1
    rw [heven a j (by rw [h1, add_comm])]
    linear_combination (-(τ a c j * C a)) * hs + (τ a c j * s c * C a) * e1
  · have hv := LinearMap.congr_fun h1 H₀
    simp only [LinearMap.add_apply] at hv
    have hτ1 : τ c j a ≠ 0 := by
      rw [h12 c j a, h23 j c a, neg_neg, h13 j a c, neg_ne_zero]
      rwa [h12 c a j, neg_ne_zero]
    have hs := ih a (by linarith [hpos j]) c j h1 hτ1
    have e1 := LinearMap.congr_fun h1 Hc
    simp only [LinearMap.add_apply, hHc] at e1
    rw [heven j a h1]
    linear_combination (τ a c j * C j) * hs - (τ a c j * s c * C j) * e1
  · exact absurd (by rw [add_comm]; exact h1.symm) hja

omit [Fintype ι] in
/-- On a line in `α c = k` the cotangents at complementary members are opposite. -/
theorem cot_complement (α : ι → 𝔱 →ₗ[ℝ] ℝ) {c j a : ι} {Hc K : 𝔱} (hHc : α c Hc = 1)
    (hK : α c K = 0) (hja : α j + α a = α c) (k : ℤ) (x : ℝ) :
    Real.cot (Real.pi * (α a Hc * k + α a K * x)) =
      -Real.cot (Real.pi * (α j Hc * k + α j K * x)) := by
  have h1 := LinearMap.congr_fun hja Hc
  have h2 := LinearMap.congr_fun hja K
  simp only [LinearMap.add_apply, hHc, hK] at h1 h2
  rw [← cot_neg, ← cot_add_int_mul_pi (-_) k]
  congr 1
  linear_combination (Real.pi * k) * h1 + (Real.pi * x) * h2

/-- A sum over a set with a sign-reversing involution on the support is twice the sum over its
positive half. -/
theorem sum_mul_eq_two_mul_sum_pos (h C w : ι → ℝ) (σ : ι → ι)
    (hσ : ∀ j, h j ≠ 0 →
      h (σ j) = -h j ∧ C (σ j) = -C j ∧ w (σ j) = -w j ∧ σ (σ j) = j ∧ w j ≠ 0) :
    ∑ j, h j * C j = 2 * ∑ j ∈ ({j | h j ≠ 0 ∧ 0 < w j} : Finset ι), h j * C j := by
  classical
  have hflip : ∑ j ∈ ({j | h j ≠ 0 ∧ 0 < w j} : Finset ι), h j * C j =
      ∑ j ∈ ({j | h j ≠ 0 ∧ w j < 0} : Finset ι), h j * C j := by
    refine sum_nbij' σ σ ?_ ?_ ?_ ?_ ?_
    all_goals
      intro j hj
      obtain ⟨hj0, hjw⟩ := (mem_filter.1 hj).2
      obtain ⟨hh, hC, hw, hσσ, -⟩ := hσ j hj0
    · exact mem_filter.2 ⟨mem_univ _, by rw [hh]; exact neg_ne_zero.2 hj0, by linarith⟩
    · exact mem_filter.2 ⟨mem_univ _, by rw [hh]; exact neg_ne_zero.2 hj0, by linarith⟩
    · exact hσσ
    · exact hσσ
    · rw [hh, hC]
      ring
  rw [two_mul]
  nth_rw 2 [hflip]
  rw [← sum_union (disjoint_filter.2 fun j _ h1 h2 => by linarith [h1.2, h2.2])]
  refine (sum_subset (subset_univ _) fun j _ hj => ?_).symm
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_and] at hj
  by_contra hne
  have hj0 : h j ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  rcases lt_trichotomy (w j) 0 with hlt | heq | hgt
  · exact hj.2 hj0 hlt
  · exact (hσ j hj0).2.2.2.2 heq
  · exact hj.1 hj0 hgt

/-- The kernel of `α c` has a point at which every other functional is non-zero and two functionals
agree only if they differ by a multiple of `α c`. -/
theorem exists_generic_ker_point (α : ι → 𝔱 →ₗ[ℝ] ℝ) (hprop : ∀ i j (r : ℝ), α i = r • α j → i = j)
    (c : ι) {Hc : 𝔱} (hHc : α c Hc = 1) :
    ∃ K, α c K = 0 ∧ (∀ j, j ≠ c → α j K ≠ 0) ∧
      ∀ i l, α i K = α l K → α i - α l = (α i Hc - α l Hc) • α c := by
  classical
  obtain ⟨⟨K, hK⟩, hgen⟩ := exists_forall_apply_ne_zero (𝔱 := LinearMap.ker (α c))
    (univ : Finset (ι ⊕ ι × ι))
    (Sum.elim (fun i => α i ∘ₗ (LinearMap.ker (α c)).subtype)
      fun p => (α p.1 - α p.2) ∘ₗ (LinearMap.ker (α c)).subtype)
  have hmul : ∀ f : 𝔱 →ₗ[ℝ] ℝ, f ∘ₗ (LinearMap.ker (α c)).subtype = 0 → f = f Hc • α c := by
    intro f hf
    refine LinearMap.ext fun H => ?_
    have h1 := LinearMap.congr_fun hf
      ⟨H - α c H • Hc, by simp [LinearMap.mem_ker, hHc]⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, map_sub, map_smul, smul_eq_mul,
      LinearMap.zero_apply] at h1
    simp only [LinearMap.smul_apply, smul_eq_mul]
    linarith
  refine ⟨K, hK, fun j hj => hgen (Sum.inl j) (mem_univ _) fun h0 =>
    hj (hprop j c (α j Hc) (hmul _ h0)), fun i l hil => ?_⟩
  have h0 : (α i - α l) ∘ₗ (LinearMap.ker (α c)).subtype = 0 := by
    by_contra h0
    exact hgen (Sum.inr (i, l)) (mem_univ _) h0 (by simp [hil])
  simpa using hmul _ h0

omit [Fintype ι] in
/-- Two members of triangles with largest member `c` that differ by an integer multiple of `α c`
are equal. -/
theorem eq_of_sub_eq_intCast_smul (α : ι → 𝔱 →ₗ[ℝ] ℝ) (H₀ : 𝔱) (hpos : ∀ i, 0 < α i H₀)
    {i a l a' c : ι} (hi : α i + α a = α c) (hl : α l + α a' = α c) (n : ℤ)
    (hn : α i - α l = (n : ℝ) • α c) : α i = α l := by
  have hv := LinearMap.congr_fun hn H₀
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hv
  have hvi := LinearMap.congr_fun hi H₀
  have hvl := LinearMap.congr_fun hl H₀
  simp only [LinearMap.add_apply] at hvi hvl
  have hn1 : (n : ℝ) < 1 := by nlinarith [hpos i, hpos l, hpos a, hpos a', hpos c]
  have hn2 : (-1 : ℝ) < n := by nlinarith [hpos i, hpos l, hpos a, hpos a', hpos c]
  have hn0 : n = 0 := by
    have : n < 1 := by exact_mod_cast hn1
    have : -1 < n := by exact_mod_cast hn2
    omega
  exact sub_eq_zero.1 (by rw [hn, hn0]; simp)

/-- **The residues at `c`.**  If the triangles with a larger member are additive, then on every
affine line in `α c = k` the defects of the triangles with largest member `c` give a constant
combination of cotangents. -/
theorem sum_defect_mul_cot_eq [DecidableEq (𝔱 →ₗ[ℝ] ℝ)] (α : ι → 𝔱 →ₗ[ℝ] ℝ) (H₀ : 𝔱)
    (hpos : ∀ i, 0 < α i H₀) (τ : ι → ι → ι → ℝ) (h12 : ∀ a b l, τ a b l = -τ b a l)
    (h23 : ∀ a b l, τ a b l = -τ a l b)
    (htri : ∀ a b l, τ a b l ≠ 0 →
      α l = α a + α b ∨ α a = α b + α l ∨ α b = α a + α l)
    (s : ι → ℝ) (c : ι)
    (ih : ∀ y, α c H₀ < α y H₀ → ∀ a b, α y = α a + α b → τ a b y ≠ 0 → s y = s a + s b)
    {Hc K : 𝔱} (hHc : α c Hc = 1) (hK : α c K = 0) (ω : ι → ℝ) (ρ : ℝ)
    (hω : ∀ H, (∀ i, Real.sin (Real.pi * α i H) ≠ 0) →
      ∑ b, ∑ l, (s l * α b Hc * ∑ a, τ a b l) *
          (Real.cot (Real.pi * α b H) * Real.cot (Real.pi * α l H)) +
        ∑ b, ω b * Real.cot (Real.pi * α b H) + ρ = 0)
    (k : ℤ) (x : ℝ) (hx : ∀ i, i ≠ c → Real.sin (Real.pi * (α i Hc * k + α i K * x)) ≠ 0) :
    ∑ j, (∑ a, if α j + α a = α c then τ a c j * (s j + s a - s c) else 0) *
        Real.cot (Real.pi * (α j Hc * k + α j K * x)) = -(2 * ω c) := by
  set M : ι → ι → ℝ := fun b l => s l * α b Hc * ∑ a, τ a b l with hMdef
  have hMcc : M c c = 0 := by
    have : ∀ a, τ a c c = 0 := fun a => by linarith [h23 a c c]
    simp [M, this]
  have hH : ∀ i, α i ((k : ℝ) • Hc + x • K) = α i Hc * k + α i K * x := fun i => by
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hr := residue_eq_zero α c M hMcc ω ρ hω _ Hc hHc k
    (by rw [hH, hHc, hK]; ring) fun i hi => by rw [hH]; exact hx i hi
  simp only [hH] at hr
  have hsum' := sum_residue_eq_sum_defect α H₀ hpos τ h12 h23 htri s c ih hHc
    (fun j => Real.cot (Real.pi * (α j Hc * k + α j K * x)))
    (fun j a hja => cot_complement α hHc hK hja k x) fun j a h1 => by
      have e1 := LinearMap.congr_fun h1 Hc
      have e2 := LinearMap.congr_fun h1 K
      simp only [LinearMap.add_apply, hHc, hK] at e1 e2
      conv_rhs => rw [← cot_add_int_mul_pi _ k]
      rw [e1, e2]
      congr 1
      ring
  rw [sum_congr rfl fun j _ => show (M c j + M j c) *
      Real.cot (Real.pi * (α j Hc * k + α j K * x)) = (s j - s c * α j Hc) *
        Real.cot (Real.pi * (α j Hc * k + α j K * x)) * ∑ a, τ a c j by
    have e : ∑ a, τ a j c = -∑ a, τ a c j := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun a _ => h23 a j c
    simp only [M, hHc, e]
    ring] at hr
  simp only [sum_mul, ite_mul, zero_mul]
  linarith

/-- **Additivity along triangles.**  If for every `H'` the second order combination of cotangents
is a combination of single cotangents and a constant, then `s` is additive on every triangle
`α c = α a + α b` with a non-zero entry of `τ`. -/
theorem add_eq_of_cot_identity (α : ι → 𝔱 →ₗ[ℝ] ℝ) (H₀ : 𝔱) (hpos : ∀ i, 0 < α i H₀)
    (hprop : ∀ i j (r : ℝ), α i = r • α j → i = j)
    (τ : ι → ι → ι → ℝ) (h12 : ∀ a b l, τ a b l = -τ b a l) (h23 : ∀ a b l, τ a b l = -τ a l b)
    (htri : ∀ a b l, τ a b l ≠ 0 →
      α l = α a + α b ∨ α a = α b + α l ∨ α b = α a + α l)
    (s : ι → ℝ)
    (hid : ∀ H', ∃ (ω : ι → ℝ) (ρ : ℝ), ∀ H, (∀ i, Real.sin (Real.pi * α i H) ≠ 0) →
      ∑ b, ∑ l, (s l * α b H' * ∑ a, τ a b l) *
          (Real.cot (Real.pi * α b H) * Real.cot (Real.pi * α l H)) +
        ∑ b, ω b * Real.cot (Real.pi * α b H) + ρ = 0)
    {a b c : ι} (hc : α c = α a + α b) (hτ : τ a b c ≠ 0) : s c = s a + s b := by
  classical
  have h13 : ∀ a b l, τ a b l = -τ l b a := fun a b l => by
    rw [h12 a b l, h23 b a l, neg_neg, h12 b l a]
  have hinj : ∀ i j, α i = α j → i = j := fun i j h => hprop i j 1 (by rw [one_smul, h])
  let v : ι → ℝ := fun i => α i H₀
  suffices key : ∀ c a b, α c = α a + α b → τ a b c ≠ 0 → s c = s a + s b from key c a b hc hτ
  intro c
  have : IsTrans ι (InvImage (· > ·) v) := ⟨fun x y z hxy hyz => gt_trans hxy hyz⟩
  have : Std.Irrefl (InvImage (· > ·) v) := ⟨fun x hx => lt_irrefl (v x) hx⟩
  induction c using (Finite.wellFounded_of_trans_of_irrefl (InvImage (· > ·) v)).induction with
  | _ c ih =>
  -- a point with value `1` at `c` and a generic point of the kernel of `α c`
  obtain ⟨Hc, hHc⟩ : ∃ H, α c H = 1 := ⟨(α c H₀)⁻¹ • H₀, by simp [(hpos c).ne']⟩
  obtain ⟨K, hK, hq, hsep⟩ := exists_generic_ker_point α hprop c hHc
  obtain ⟨ω, ρ, hω⟩ := hid Hc
  -- the triangles with largest member `c`
  set h : ι → ℝ := fun j =>
    ∑ a, if α j + α a = α c then τ a c j * (s j + s a - s c) else 0 with hhdef
  have htop : ∀ j, h j ≠ 0 → ∃ a, α j + α a = α c ∧ j ≠ c := by
    intro j hj
    obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero hj
    have hja : α j + α a = α c := by
      by_contra hne
      exact ha (if_neg hne)
    refine ⟨a, hja, fun hjc => ?_⟩
    have := LinearMap.congr_fun (hjc ▸ hja) H₀
    simp at this
    exact (hpos a).ne' this
  have hsum : ∀ j a, α j + α a = α c → h j = τ a c j * (s j + s a - s c) := fun j a hja => by
    rw [hhdef]
    refine (sum_eq_single a (fun a' _ ha' => if_neg fun h' => ha' ?_) (by simp)).trans (if_pos hja)
    exact hinj _ _ (add_left_cancel (h'.trans hja.symm))
  choose! σ hσ using htop
  -- the partner of a member of a triangle with largest member `c`
  have hpart : ∀ j, h j ≠ 0 → h (σ j) = -h j ∧ σ (σ j) = j ∧ α (σ j) K = -α j K := by
    intro j hj
    obtain ⟨hja, -⟩ := hσ j hj
    have haj : α (σ j) + α j = α c := by rw [add_comm]; exact hja
    have hha : h (σ j) = -h j := by
      rw [hsum j _ hja, hsum _ j haj, h13 j c (σ j)]
      ring
    have hne : h (σ j) ≠ 0 := by rw [hha]; exact neg_ne_zero.2 hj
    refine ⟨hha, hinj _ _ (add_left_cancel ((hσ _ hne).1.trans haj.symm)), ?_⟩
    have hK2 := LinearMap.congr_fun hja K
    simp only [LinearMap.add_apply, hK] at hK2
    linarith
  -- separation of the triangles with largest member `c`
  set P : Finset ι := {j | h j ≠ 0 ∧ 0 < α j K}
  have hzero : ∀ j ∈ P, h j = 0 := by
    refine eq_zero_of_sum_cot_eq_const P (fun j => α j Hc) (fun j => α j K) h
      (fun j hj => (mem_filter.1 hj).2.2) ?_ fun k => ⟨-ω c, ?_⟩
    · rintro i hi l hl hKil ⟨n, hn⟩
      exact hinj i l (eq_of_sub_eq_intCast_smul α H₀ hpos (hσ i (mem_filter.1 hi).2.1).1
        (hσ l (mem_filter.1 hl).2.1).1 n (by rw [← hn]; exact hsep i l hKil))
    · refine (Set.Countable.dense_compl ℝ (Set.countable_iUnion fun i : {i // i ≠ c} =>
        countable_sin_eq_zero (α i.1 Hc * k) (hq i.1 i.2))).mono fun x hx => ?_
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Subtype.forall] at hx
      have h1 : ∑ j, h j * Real.cot (Real.pi * (α j Hc * k + α j K * x)) = -(2 * ω c) :=
        sum_defect_mul_cot_eq α H₀ hpos τ h12 h23 htri s c ih hHc hK ω ρ hω k x fun i hi => hx i hi
      rw [sum_mul_eq_two_mul_sum_pos h _ (fun j => α j K) σ fun j hj =>
        ⟨(hpart j hj).1, cot_complement α hHc hK (hσ j hj).1 k x, (hpart j hj).2.2,
          (hpart j hj).2.1, hq j (hσ j hj).2⟩] at h1
      simp only [Set.mem_ofPred_eq]
      linarith
  have hall : ∀ j, h j = 0 := fun j => by
    by_contra hj
    obtain ⟨hha, -, hσK⟩ := hpart j hj
    have hne : h (σ j) ≠ 0 := by rw [hha]; exact neg_ne_zero.2 hj
    rcases lt_or_gt_of_ne (hq j (hσ j hj).2) with hlt | hgt
    · exact hne (hzero _ (mem_filter.2 ⟨mem_univ _, hne, by linarith⟩))
    · exact hj (hzero j (mem_filter.2 ⟨mem_univ _, hj, hgt⟩))
  intro a b hab hτab
  have h0 := hall a
  rw [hsum a b hab.symm, mul_eq_zero] at h0
  have hτ' : τ b c a ≠ 0 := by rwa [h23 b c a, h12 b a c, neg_neg]
  linarith [h0.resolve_left hτ']

end Goldman.CompactErgodicity
