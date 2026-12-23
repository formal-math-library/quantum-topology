import Canon.Lemmas.FloerAnalysis.REG.PlaneCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The maximum principle and a linear barrier on a rectangle

A function of the rectangle `[0, a] × [t₀ - a, t₀ + a]` that is not positive on the side `s = 0`,
is bounded above, and has Laplacian bounded below, grows at most linearly in `s` along the middle
line `t = t₀`.  The comparison function is a quadratic polynomial.
-/

open Filter Set
open scoped Topology

namespace FloerAnalysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Laplacian of a finite sum of maps of class `C²`. -/
theorem planeLaplacian_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → F} {p : ℝ × ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) p) :
    planeLaplacian (fun q => ∑ i ∈ s, f i q) p = ∑ i ∈ s, planeLaplacian (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h (e : ℝ × ℝ) : dirDeriv e (fun _ : ℝ × ℝ => (0 : F)) = fun _ => 0 := by
      funext q
      simp [dirDeriv]
    simp [planeLaplacian, h]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]
    exact planeLaplacian_add (hf i (Finset.mem_insert_self i s))
      (ContDiffAt.sum fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- A constant factor comes out of the Laplacian of a real function. -/
theorem planeLaplacian_const_mul {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (c : ℝ) (hf : ContDiffAt ℝ 2 f p) :
    planeLaplacian (fun q => c * f q) p = c * planeLaplacian f p :=
  planeLaplacian_clm (ContinuousLinearMap.mul ℝ ℝ c) hf

/-- The Laplacian of the square of a real function. -/
theorem planeLaplacian_sq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    planeLaplacian (fun q => f q ^ 2) p =
      2 * (dirDeriv (1, 0) f p ^ 2 + dirDeriv (0, 1) f p ^ 2) + 2 * f p * planeLaplacian f p := by
  simp only [pow_two]
  rw [planeLaplacian_mul hf hf]
  ring

/-- The Laplacian of a quadratic polynomial of the shape of the barriers below. -/
theorem planeLaplacian_barrier (L m k t₀ : ℝ) (p : ℝ × ℝ) :
    planeLaplacian (fun q : ℝ × ℝ => L * q.1 + m * (q.2 - t₀) ^ 2 + k * q.1 ^ 2) p =
      2 * m + 2 * k := by
  have hd : ∀ q : ℝ × ℝ, HasFDerivAt
      (fun q : ℝ × ℝ => L * q.1 + m * (q.2 - t₀) ^ 2 + k * q.1 ^ 2)
      ((L + 2 * k * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * m * (q.2 - t₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := fun q => by
    have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul L
    have h₂ := (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub_const t₀).pow 2).const_mul m
    have h₃ := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).pow 2).const_mul k
    refine ((h₁.add h₂).add h₃).congr_fderiv ?_
    ext <;> simp <;> ring
  have h₁ : dirDeriv (1, 0) (fun q : ℝ × ℝ => L * q.1 + m * (q.2 - t₀) ^ 2 + k * q.1 ^ 2) =
      fun q => L + 2 * k * q.1 := by
    funext q
    simp [dirDeriv, (hd q).fderiv]
  have h₂ : dirDeriv (0, 1) (fun q : ℝ × ℝ => L * q.1 + m * (q.2 - t₀) ^ 2 + k * q.1 ^ 2) =
      fun q => 2 * m * (q.2 - t₀) := by
    funext q
    simp [dirDeriv, (hd q).fderiv]
  have e₁ : HasFDerivAt (fun q : ℝ × ℝ => L + 2 * k * q.1)
      ((2 * k) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (2 * k)).const_add L
  have e₂ : HasFDerivAt (fun q : ℝ × ℝ => 2 * m * (q.2 - t₀))
      ((2 * m) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const t₀).const_mul (2 * m)
  simp only [planeLaplacian, h₁, h₂]
  simp [dirDeriv, e₁.fderiv, e₂.fderiv]
  ring

/-- An affine change of the variable in a second directional derivative. -/
theorem dirDeriv_dirDeriv_comp_affine {f : ℝ × ℝ → F} (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c e : ℝ × ℝ)
    {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f (c + A p)) :
    dirDeriv e (dirDeriv e fun q => f (c + A q)) p =
      dirDeriv (A e) (dirDeriv (A e) f) (c + A p) := by
  have hA : ∀ x, HasFDerivAt (fun q => c + A q) A x := fun x => A.hasFDerivAt.const_add c
  have hev : dirDeriv e (fun q => f (c + A q)) =ᶠ[𝓝 p] fun q => dirDeriv (A e) f (c + A q) := by
    have hc : ContinuousAt (fun q => c + A q) p := (hA p).continuousAt
    filter_upwards [hc.eventually (hf.eventually (by simp))] with x hx
    have h := (hx.differentiableAt (by norm_num)).hasFDerivAt.comp
      (f := fun q => c + A q) x (hA x)
    change fderiv ℝ (f ∘ fun q => c + A q) x e = _
    rw [h.fderiv]
    rfl
  rw [(dirDeriv_congr hev).eq_of_nhds]
  have hd : DifferentiableAt ℝ (dirDeriv (A e) f) (c + A p) :=
    (contDiffAt_dirDeriv (m := 1) hf (by norm_num)).differentiableAt (by norm_num)
  change fderiv ℝ (dirDeriv (A e) f ∘ fun q => c + A q) p e = _
  rw [(hd.hasFDerivAt.comp p (hA p)).fderiv]
  rfl

/-- The maximum principle: a function with positive Laplacian on an open subset `U` of a compact
set, which is not positive off `U`, is not positive anywhere. -/
theorem nonpos_of_planeLaplacian_pos {f : ℝ × ℝ → ℝ} {s U : Set (ℝ × ℝ)} (hs : IsCompact s)
    (hU : IsOpen U) (hUs : U ⊆ s) (hf : ContinuousOn f s) (hf2 : ContDiffOn ℝ 2 f U)
    (hpos : ∀ z ∈ U, 0 < planeLaplacian f z) (hbd : ∀ z ∈ s, z ∉ U → f z ≤ 0) {z : ℝ × ℝ}
    (hz : z ∈ s) : f z ≤ 0 := by
  obtain ⟨m, hm, hmax⟩ := hs.exists_isMaxOn ⟨z, hz⟩ hf
  refine le_trans (hmax hz) ?_
  by_contra hlt
  have hmU : m ∈ U := by
    by_contra hmU
    exact hlt (hbd m hm hmU)
  have hloc : IsLocalMax f m :=
    hmax.isLocalMax (mem_of_superset (hU.mem_nhds hmU) hUs)
  exact absurd (planeLaplacian_nonpos_of_isLocalMax (hf2.contDiffAt (hU.mem_nhds hmU)) hloc)
    (not_le.2 (hpos m hmU))

/-- A function of the rectangle `[0, a] × [t₀ - a, t₀ + a]` that is not positive at `s = 0`, at
most `M` everywhere and has Laplacian at least `-N` is at most `(2M/a + Na/2) s` on `t = t₀`. -/
theorem le_mul_of_planeLaplacian_ge {f : ℝ × ℝ → ℝ} {a t₀ M N s : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hN : 0 ≤ N) (hf : ContinuousOn f (Icc 0 a ×ˢ Icc (t₀ - a) (t₀ + a)))
    (hf2 : ContDiffOn ℝ 2 f (Ioo 0 a ×ˢ Ioo (t₀ - a) (t₀ + a)))
    (hlap : ∀ z ∈ Ioo 0 a ×ˢ Ioo (t₀ - a) (t₀ + a), -N ≤ planeLaplacian f z)
    (hbot : ∀ t ∈ Icc (t₀ - a) (t₀ + a), f (0, t) ≤ 0)
    (hle : ∀ z ∈ Icc 0 a ×ˢ Icc (t₀ - a) (t₀ + a), f z ≤ M) (hs : s ∈ Icc 0 a) :
    f (s, t₀) ≤ (2 * M / a + N * a / 2) * s := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, η * a / 2 * s ≤ ε := by
    refine ⟨2 * ε / (a ^ 2 + 1), by positivity, ?_⟩
    have h : 2 * ε / (a ^ 2 + 1) * a / 2 * s = ε * (a * s / (a ^ 2 + 1)) := by ring
    rw [h]
    refine mul_le_of_le_one_right hε.le ?_
    rw [div_le_one (by positivity)]
    nlinarith [hs.1, hs.2]
  set L : ℝ := 2 * M / a + (N + η) * a / 2 with hL
  set h : ℝ × ℝ → ℝ := fun q =>
    L * q.1 + M / a ^ 2 * (q.2 - t₀) ^ 2 + (-(M / a ^ 2) - (N + η) / 2) * q.1 ^ 2 with hh
  have hh2 : ContDiff ℝ 2 h := by
    rw [hh]
    fun_prop
  have hLa : L * a = 2 * M + (N + η) * a ^ 2 / 2 := by
    rw [hL]
    field_simp
  have hmain : f (s, t₀) - h (s, t₀) ≤ 0 := by
    refine nonpos_of_planeLaplacian_pos (f := fun q => f q - h q)
      (isCompact_Icc.prod isCompact_Icc) (isOpen_Ioo.prod isOpen_Ioo)
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) (hf.sub hh2.continuous.continuousOn)
      (hf2.sub hh2.contDiffOn) ?_ ?_ ⟨hs, by constructor <;> linarith⟩
    · intro z hz
      have hzf := hf2.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)
      have := planeLaplacian_add (f := f) (g := fun q => -h q) hzf hh2.contDiffAt.neg
      simp only [← sub_eq_add_neg, planeLaplacian_neg] at this
      rw [this, hh, planeLaplacian_barrier]
      linarith [hlap z hz]
    · rintro ⟨x, t⟩ ⟨⟨hx0, hxa⟩, ht₁, ht₂⟩ hnot
      rw [sub_nonpos]
      have hMa : 0 ≤ M / a ^ 2 := by positivity
      have htt : (t - t₀) ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have hlin : h (x, t) = x * (a * (N + η) / 2 - x * ((N + η) / 2)) + M / a ^ 2 *
          ((t - t₀) ^ 2 + 2 * (a * x) - x ^ 2) := by
        simp only [hh, hL]
        field_simp
        ring
      rw [hlin]
      have hfirst : 0 ≤ x * (a * (N + η) / 2 - x * ((N + η) / 2)) :=
        mul_nonneg hx0 (by nlinarith [mul_le_mul_of_nonneg_right hxa (by linarith : 0 ≤ N + η)])
      rcases hx0.lt_or_eq with hx | hx
      · have key : a ^ 2 ≤ (t - t₀) ^ 2 + 2 * (a * x) - x ^ 2 := by
          simp only [mem_prod, mem_Ioo, not_and_or, not_lt] at hnot
          rcases hnot with (h' | h') | (h' | h')
          · linarith
          · obtain rfl : x = a := le_antisymm hxa h'
            nlinarith [sq_nonneg (t - t₀)]
          · have : (t - t₀) ^ 2 = a ^ 2 := by nlinarith
            nlinarith
          · have : (t - t₀) ^ 2 = a ^ 2 := by nlinarith
            nlinarith
        have := mul_le_mul_of_nonneg_left key hMa
        rw [div_mul_cancel₀ M (by positivity)] at this
        linarith [hle (x, t) ⟨⟨hx0, hxa⟩, ht₁, ht₂⟩]
      · subst hx
        exact (hbot t ⟨ht₁, ht₂⟩).trans (add_nonneg hfirst (mul_nonneg hMa (by nlinarith)))
  have hval : h (s, t₀) ≤ (2 * M / a + N * a / 2) * s + η * a / 2 * s := by
    have h₁ : 0 ≤ (M / a ^ 2 + (N + η) / 2) * s ^ 2 := by positivity
    simp only [hh, hL, sub_self]
    linarith
  linarith

end FloerAnalysis
