/-
Linear equations on the line with right hand sides orthogonal to the kernel.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Paths
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Solutions which converge

Let `T` be a symmetric operator with discrete spectrum.  On the complement of its kernel the
equation `v' = s T v + f` on the line has one bounded solution for each bounded right hand side `f`.
The solution converges at an end of the line if `f` does.  So the equation `v'' = T² v + f`, a
system of two such equations, has a solution which converges with zero velocity.

## Main results

* `SemilinearFlow.tendsto_atTop_of_isSolution`, `SemilinearFlow.tendsto_atBot_of_isSolution`:
  bounded solutions converge if the right hand sides do.
* `SemilinearFlow.exists_solution_of_tendsto`: the equation of first order.
* `SemilinearFlow.exists_solution_sq`: the equation of second order.
-/

open Filter Set Topology UniformSpace Module
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open FurtherProofs.MonopoleKnot (exists_isCompact_of_tendsto)
open scoped RealInnerProductSpace BoundedContinuousFunction ContDiff

noncomputable section

namespace SemilinearFlow

section Diagonal

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {μ : ℝ}

/-- A path is differentiable if its coefficients are those of a continuous path. -/
private theorem hasDerivAt_of_coefficients [CompleteSpace H] {v g : ℝ → H} (hg : Continuous g)
    (h : ∀ k t, HasDerivAt (fun s => ⟪b k, v s⟫) ⟪b k, g t⟫ t) (t : ℝ) : HasDerivAt v (g t) t := by
  have h1 (t : ℝ) : HasDerivAt (fun s => v 0 + ∫ r in (0 : ℝ)..s, g r) (g t) t :=
    ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  refine (h1 t).congr_of_eventuallyEq (.of_forall fun s => ext_inner (b := b) fun k => ?_)
  have h2 (r : ℝ) : HasDerivAt (fun s => ⟪b k, v s⟫ - ⟪b k, v 0 + ∫ r in (0 : ℝ)..s, g r⟫) 0 r :=
    ((h k r).sub ((innerSL ℝ (b k)).hasFDerivAt.comp_hasDerivAt r (h1 r))).congr_deriv
      (by simp)
  have h3 := is_const_of_deriv_eq_zero (fun r => (h2 r).differentiableAt) (fun r => (h2 r).deriv)
    s 0
  simpa [sub_eq_zero] using h3

/-- Bounded solutions tend to zero late if the right hand side does. -/
private theorem tendsto_zero_of_isSolution (hμ : 0 < μ) (hlam : ∀ k, μ ≤ |lam k|)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) {f v : ℝ →ᵇ H} (hv : IsSolution b lam f v)
    (hf : Tendsto f atTop (𝓝 0)) : Tendsto v atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set δ := η * μ / 16 with hδ'
  have hδ : 0 < δ := by positivity
  set M := ‖v‖ / δ + 1
  have hM : 0 < M := by positivity
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hf δ hδ)
  have h1 : Tendsto (fun T => Real.sigmoid ((T₁ - T) / M) * ‖f‖) atTop (𝓝 0) := by
    have h2 : Tendsto (fun T => (T₁ - T) / M) atTop atBot :=
      (tendsto_atBot_add_const_left _ T₁ tendsto_neg_atTop_atBot).atBot_div_const hM
    simpa using (Real.tendsto_sigmoid_atBot.comp h2).mul_const ‖f‖
  obtain ⟨T, hT⟩ := (h1.eventually_lt_const hδ).exists
  set φ : ℝ → ℝ := fun t => Real.sigmoid ((t - T) / M)
  have hφ0 (t : ℝ) : 0 ≤ φ t := Real.sigmoid_nonneg _
  have hφ1 (t : ℝ) : φ t ≤ 1 := Real.sigmoid_le_one _
  have hφ (t : ℝ) : HasDerivAt φ (φ t * (1 - φ t) / M) t := by
    refine ((Real.hasDerivAt_sigmoid ((t - T) / M)).comp t
      (((hasDerivAt_id t).sub_const T).div_const M)).congr_deriv ?_
    ring
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  have hb (t : ℝ) : ‖φ t • f t + (φ t * (1 - φ t) / M) • v t‖ ≤ 2 * δ := by
    have h2 : ‖φ t • f t‖ ≤ δ := by
      rw [norm_smul, Real.norm_of_nonneg (hφ0 t)]
      rcases le_total T₁ t with ht | ht
      · have h3 := hT₁ t ht
        rw [dist_zero_right] at h3
        exact (mul_le_of_le_one_left (norm_nonneg _) (hφ1 t)).trans h3.le
      · exact (mul_le_mul (Real.sigmoid_monotone (by gcongr)) (f.norm_coe_le_norm t)
          (norm_nonneg _) (Real.sigmoid_nonneg _)).trans hT.le
    have h3 : ‖(φ t * (1 - φ t) / M) • v t‖ ≤ δ := by
      have h4 : φ t * (1 - φ t) ≤ 1 := by nlinarith [hφ0 t, hφ1 t]
      have h5 : 0 ≤ φ t * (1 - φ t) := mul_nonneg (hφ0 t) (sub_nonneg.2 (hφ1 t))
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg h5 hM.le), div_mul_eq_mul_div,
        div_le_iff₀ hM]
      have h6 : δ * M = ‖v‖ + δ := by
        simp only [M]
        field_simp
      rw [h6]
      exact (mul_le_mul h4 (v.norm_coe_le_norm t) (norm_nonneg _) zero_le_one).trans
        (by linarith [norm_nonneg v])
    linarith [norm_add_le (φ t • f t) ((φ t * (1 - φ t) / M) • v t)]
  set g : ℝ →ᵇ H := .ofNormedAddCommGroup (fun t => φ t • f t + (φ t * (1 - φ t) / M) • v t)
    (by fun_prop) (2 * δ) hb
  set w : ℝ →ᵇ H := .ofNormedAddCommGroup (fun t => φ t • v t) (by fun_prop) ‖v‖ fun t => by
    rw [norm_smul, Real.norm_of_nonneg (hφ0 t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hφ1 t)).trans (v.norm_coe_le_norm t)
  have hw : IsSolution b lam g w := fun k t => by
    have h2 := (hφ t).mul (hv k t)
    simp only [g, w, BoundedContinuousFunction.coe_ofNormedAddCommGroup, inner_add_right,
      real_inner_smul_right]
    exact h2.congr_deriv (by ring)
  obtain ⟨w', hw', hn⟩ := exists_isSolution hμ hlam hfin g (b := b)
  obtain rfl := hw.ext hμ hlam hw'
  have hg : ‖g‖ ≤ 2 * δ :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) hb
  filter_upwards [eventually_ge_atTop T] with t ht
  have h2 : 1 / 2 ≤ φ t := by
    have h3 := Real.sigmoid_monotone (div_nonneg (sub_nonneg.2 ht) hM.le)
    rw [Real.sigmoid_zero] at h3
    linarith
  have h3 : φ t * ‖v t‖ ≤ 2 * (2 * δ) / μ := by
    have h4 := w.norm_coe_le_norm t
    have h5 : ‖w t‖ = φ t * ‖v t‖ := by
      simp only [w, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [norm_smul, Real.norm_of_nonneg (hφ0 t)]
    rw [← h5]
    refine h4.trans (hn.trans ?_)
    gcongr
  rw [dist_zero_right]
  have h4 : 2 * (2 * δ) / μ = η / 4 := by
    rw [hδ']
    field_simp
    ring
  rw [h4] at h3
  nlinarith [norm_nonneg (v t)]

/-- **Bounded solutions converge** late if the right hand side does. -/
theorem tendsto_atTop_of_isSolution (hμ : 0 < μ) (hlam : ∀ k, μ ≤ |lam k|)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) {f v : ℝ →ᵇ H} (hv : IsSolution b lam f v)
    {x p : H} (hx : ∀ k, ⟪b k, p⟫ = lam k * ⟪b k, x⟫) (hf : Tendsto f atTop (𝓝 p)) :
    Tendsto v atTop (𝓝 x) := by
  set f' : ℝ →ᵇ H := f - .const ℝ p
  set v' : ℝ →ᵇ H := v - .const ℝ x
  have hf' (t : ℝ) : f' t = f t - p := rfl
  have hv' (t : ℝ) : v' t = v t - x := rfl
  have h1 : IsSolution b lam f' v' := fun k t => by
    simp only [hf', hv', inner_sub_right]
    refine ((hv k t).sub_const _).congr_deriv ?_
    rw [hx]
    ring
  have h2 : Tendsto (fun t => v t - x) atTop (𝓝 0) :=
    tendsto_zero_of_isSolution hμ hlam hfin h1 (tendsto_sub_nhds_zero_iff.2 hf)
  exact tendsto_sub_nhds_zero_iff.1 h2

/-- **Bounded solutions converge** early if the right hand side does. -/
theorem tendsto_atBot_of_isSolution (hμ : 0 < μ) (hlam : ∀ k, μ ≤ |lam k|)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) {f v : ℝ →ᵇ H} (hv : IsSolution b lam f v)
    {x p : H} (hx : ∀ k, ⟪b k, p⟫ = lam k * ⟪b k, x⟫) (hf : Tendsto f atBot (𝓝 p)) :
    Tendsto v atBot (𝓝 x) := by
  set f' : ℝ →ᵇ H := -f.compContinuous ⟨Neg.neg, continuous_neg⟩
  set v' : ℝ →ᵇ H := v.compContinuous ⟨Neg.neg, continuous_neg⟩
  have hf' (t : ℝ) : f' t = -f (-t) := rfl
  have hv' (t : ℝ) : v' t = v (-t) := rfl
  have h1 : IsSolution b (-lam) f' v' := fun k t => by
    refine ((hv k (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
    simp only [hf', hv', inner_neg_right, Pi.neg_apply, smul_eq_mul]
    ring
  have h2 := tendsto_atTop_of_isSolution hμ (by simpa using hlam) (by simpa using hfin) h1
    (x := x) (p := -p) (by simpa using hx) (hf.comp tendsto_neg_atTop_atBot).neg
  simpa [Function.comp_def, hv'] using h2.comp tendsto_neg_atBot_atTop

end Diagonal

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

section Coefficients

variable {ι : Type*} {b : HilbertBasis ι ℝ (Completion S)} {ev : ι → S} {lam : ι → ℝ}
  (hb : ∀ k, (ev k : Completion S) = b k) (heig : ∀ k, T (ev k) = lam k • ev k)

include hb heig

/-- The operator multiplies the coefficients of an order by the eigenvalues. -/
private theorem inner_embed_apply (n : ℕ) (u : S) (k : ι) :
    ⟪b k, hT.embed n (T u)⟫ = lam k * ⟪b k, hT.embed n u⟫ := by
  rw [← hb, hT.embed_apply, hT.embed_apply, Completion.inner_coe, Completion.inner_coe,
    ← hT.apply_shiftEquiv_pow, ← hT.isSymmetric, heig, real_inner_smul_left]

/-- Vectors orthogonal to the kernel have no coefficients there. -/
private theorem inner_embed_eq_zero (n : ℕ) {u : S} (hu : ∀ z, T z = 0 → ⟪u, z⟫ = 0) {k : ι}
    (hk : lam k = 0) : ⟪b k, hT.embed n u⟫ = 0 := by
  have h : T (ev k) = 0 := by rw [heig, hk, zero_smul]
  rw [← hb, hT.embed_apply, Completion.inner_coe, ← hT.inner_shiftEquiv_pow,
    hT.shiftEquiv_pow_of_apply_eq_zero _ h, real_inner_smul_left, real_inner_comm, hu _ h, mul_zero]

/-- Vectors without coefficients in the kernel are orthogonal to it. -/
private theorem inner_eq_zero_of_coefficients (hT : SolvableOperator T) {u : S}
    (hu : ∀ k, lam k = 0 → ⟪b k, (u : Completion S)⟫ = 0) {z : S} (hz : T z = 0) : ⟪u, z⟫ = 0 := by
  have h := b.hasSum_inner_mul_inner (u : Completion S) z
  rw [Completion.inner_coe] at h
  refine h.unique (hasSum_zero.congr_fun fun k => ?_)
  by_cases hk : lam k = 0
  · rw [real_inner_comm, hu k hk, zero_mul]
  · have h1 := inner_embed_apply (hT := hT) hb heig 0 z k
    rw [hz, map_zero, inner_zero_right, zero_eq_mul] at h1
    rw [← hT.embed_zero z, h1.resolve_left hk, mul_zero]

end Coefficients

/-- A diagonal equation with a right hand side in every order has a bounded solution there. -/
private theorem exists_isSolution_embed (hc : FurtherProofs.InstantonKnot.HasSmoothCore hT)
    {ι : Type*} {b : HilbertBasis ι ℝ (Completion S)} {ρ lam : ι → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hρ : ∀ k x, ⟪b k, hT.inclusion x⟫ = ρ k * ⟪b k, x⟫) (hlam : ∀ k, μ ≤ |lam k|)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) {f : ℝ → S} {F : ℕ → ℝ →ᵇ Completion S}
    (hf : ∀ n t, F n t = hT.embed n (f t)) : ∃ (v : ℝ → S) (V : ℕ → ℝ →ᵇ Completion S),
      (∀ n t, V n t = hT.embed n (v t)) ∧ ∀ n, IsSolution b lam (F n) (V n) := by
  set V : ℕ → ℝ →ᵇ Completion S := fun n => diagGreen (b := b) hμ hlam hfin (F n)
  have hV (n : ℕ) : IsSolution b lam (F n) (V n) := isSolution_diagGreen hμ hlam hfin (F n)
  have h1 (n : ℕ) (t : ℝ) : hT.inclusion (V (n + 1) t) = V n t := by
    set W : ℝ →ᵇ Completion S := .ofNormedAddCommGroup (fun t => hT.inclusion (V (n + 1) t))
      (by fun_prop) (‖hT.inclusion‖ * ‖V (n + 1)‖) fun t =>
        (hT.inclusion.le_opNorm _).trans (by gcongr; exact (V (n + 1)).norm_coe_le_norm t)
    have hW : IsSolution b lam (F n) W := fun k t => by
      simp only [W, BoundedContinuousFunction.coe_ofNormedAddCommGroup, hρ]
      refine ((hV (n + 1) k t).const_mul (ρ k)).congr_deriv ?_
      rw [hf n, ← hT.inclusion_embed, ← hf, hρ]
      ring
    exact DFunLike.congr_fun (hW.ext hμ hlam (hV n)) t
  have h2 (n : ℕ) (t : ℝ) : (hT.inclusion ^ n) (V n t) = V 0 t := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, h1, ih]
  choose v hv using fun t => hc (V 0 t) fun n => ⟨V n t, h2 n t⟩
  refine ⟨v, V, fun n t => hT.injective_inclusion_pow n ?_, hV⟩
  rw [h2, inclusion_pow_embed_self, hv]

/-- There is a basis in which the operator is diagonal on the complement of its kernel, with
eigenvalues away from zero. -/
private theorem exists_basis_complement (hT : SolvableOperator T) {s : ℝ} (hs : s ≠ 0) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion S)) (ρ lam : ι → ℝ) (I : Set ι) (μ : ℝ), 0 < μ ∧
      (∀ k x, ⟪b k, hT.inclusion x⟫ = ρ k * ⟪b k, x⟫) ∧ (∀ k, μ ≤ |lam k|) ∧
      (∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) ∧
      (∀ u : S, (∀ z, T z = 0 → ⟪u, z⟫ = 0) ↔ ∀ k ∈ I, ⟪b k, (u : Completion S)⟫ = 0) ∧
      ∀ n (u : S), (∀ z, T z = 0 → ⟪u, z⟫ = 0) → ∀ k,
        ⟪b k, hT.embed n (s • T u)⟫ = -(lam k * ⟪b k, hT.embed n u⟫) := by
  obtain ⟨ι, b, ev, lam, hb, heig, hfin, hρ⟩ := exists_scaleBasis hT
  classical
  set lam' : ι → ℝ := fun k => if lam k = 0 then 1 else -(s * lam k) with hlam'
  have h0 (k : ι) : lam' k ≠ 0 := by
    simp only [hlam']
    split_ifs with h
    · exact one_ne_zero
    · exact neg_ne_zero.2 (mul_ne_zero hs h)
  have hfin' (N : ℝ) : ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam' k| := by
    obtain ⟨F, hF⟩ := hfin (|N| / |s| + 1)
    refine ⟨F, fun k hk => ?_⟩
    have h1 := hF k hk
    have h2 : lam k ≠ 0 := fun h => by
      rw [h, abs_zero] at h1
      have : 0 ≤ |N| / |s| := by positivity
      linarith
    simp only [hlam', if_neg h2, abs_neg, abs_mul]
    have h3 : |N| ≤ |s| * |lam k| := by
      rw [← div_le_iff₀' (abs_pos.2 hs)]
      linarith
    exact (le_abs_self N).trans h3
  obtain ⟨μ, hμ, hgap⟩ := exists_gap h0 hfin'
  refine ⟨ι, b, _, lam', {k | lam k = 0}, μ, hμ, hρ, hgap, hfin', fun u =>
    ⟨fun hu k hk => inner_embed_eq_zero (hT := hT) hb heig 0 hu hk, fun hu z hz =>
      inner_eq_zero_of_coefficients hb heig hT hu hz⟩, fun n u hu k => ?_⟩
  rw [map_smul, real_inner_smul_right, inner_embed_apply hb heig]
  simp only [hlam']
  split_ifs with h
  · rw [inner_embed_eq_zero hb heig n hu h]
    ring
  · ring

/-- Limits of vectors orthogonal to the kernel are values of the operator. -/
private theorem exists_add_smul_eq_zero (hT : SolvableOperator T) {s : ℝ} (hs : s ≠ 0)
    {f : ℝ → S} {g : S} {l : Filter ℝ} [l.NeBot] (hk : ∀ t z, T z = 0 → ⟪f t, z⟫ = 0)
    (hg : Tendsto (fun t => (f t : Completion S)) l (𝓝 g)) :
    ∃ u, g + s • T u = 0 ∧ ∀ z, T z = 0 → ⟪u, z⟫ = 0 := by
  have hgk (z : S) (hz : T z = 0) : ⟪g, z⟫ = 0 := by
    have h1 := hg.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (z : Completion S)))
    simp only [Completion.inner_coe, hk _ z hz] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨u, hu, huk⟩ := hT.exists_apply_sub_eq 0 (f := -s⁻¹ • g) fun z hz => by
    rw [real_inner_smul_left, hgk z (by rw [hz, zero_smul]), mul_zero]
  rw [zero_smul, sub_zero] at hu
  refine ⟨u, ?_, fun z hz => huk z (by rw [hz, zero_smul])⟩
  rw [hu, smul_smul, mul_neg, mul_inv_cancel₀ hs, neg_one_smul, add_neg_cancel]

/-- **Linear equations on the line** whose right hand sides converge and are orthogonal to the
kernel have solutions which converge. -/
theorem exists_solution_of_tendsto (hc : FurtherProofs.InstantonKnot.HasSmoothCore hT) {s : ℝ}
    (hs : s ≠ 0) {f : ℝ → S} {f₀ f₁ : S} (hf : ∀ n, Continuous fun t => hT.embed n (f t))
    (hk : ∀ t z, T z = 0 → ⟪f t, z⟫ = 0)
    (h₀ : ∀ n, Tendsto (fun t => hT.embed n (f t)) atBot (𝓝 (hT.embed n f₀)))
    (h₁ : ∀ n, Tendsto (fun t => hT.embed n (f t)) atTop (𝓝 (hT.embed n f₁))) :
    ∃ (v : ℝ → S) (v₀ v₁ : S),
      (∀ n t, HasDerivAt (fun r => hT.embed n (v r)) (hT.embed n (f t + s • T (v t))) t) ∧
      (∀ t z, T z = 0 → ⟪v t, z⟫ = 0) ∧ f₀ + s • T v₀ = 0 ∧ f₁ + s • T v₁ = 0 ∧
      (∀ n, Tendsto (fun t => hT.embed n (v t)) atBot (𝓝 (hT.embed n v₀))) ∧
      ∀ n, Tendsto (fun t => hT.embed n (v t)) atTop (𝓝 (hT.embed n v₁)) := by
  obtain ⟨ι, b, ρ, lam, I, μ, hμ, hρ, hgap, hfin, hI, hT'⟩ := exists_basis_complement hT hs
  have hF (n : ℕ) : ∃ F : ℝ →ᵇ Completion S, ∀ t, F t = hT.embed n (f t) := by
    obtain ⟨L, hL, hfL⟩ := exists_isCompact_of_tendsto (hf n) (h₀ n) (h₁ n)
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn continuousOn_id
    exact ⟨.ofNormedAddCommGroup _ (hf n) C fun t => hC _ (hfL t), fun t => rfl⟩
  choose F hF using hF
  obtain ⟨v, V, hV, hsol⟩ := exists_isSolution_embed hc hμ hρ hgap hfin hF
  have hvk (t : ℝ) : ∀ z, T z = 0 → ⟪v t, z⟫ = 0 := (hI _).2 fun k hk0 => by
    have h1 : (fun t => ⟪b k, V 0 t⟫) = 0 := by
      refine eq_zero_of_hasDerivAt (a := lam k) (η := 0) (ε := 0) (C := ‖V 0‖ / 2) (fun r => ?_)
        (by simpa using (abs_pos.1 (hμ.trans_le (hgap k))).lt_or_gt) fun r => ?_
      · refine (hsol 0 k r).congr_deriv ?_
        rw [hF, hT.embed_zero, (hI _).1 (hk r) k hk0]
        ring
      · have h2 := (abs_inner_le (b := b) k (V 0 r)).trans ((V 0).norm_coe_le_norm r)
        simpa [← mul_two] using h2
    rw [← hT.embed_zero, ← hV]
    exact congrFun h1 t
  obtain ⟨v₀, hv₀, hv₀'⟩ := exists_add_smul_eq_zero hT hs hk (h₀ 0)
  obtain ⟨v₁, hv₁, hv₁'⟩ := exists_add_smul_eq_zero hT hs hk (h₁ 0)
  have key {g u : S} (hu : g + s • T u = 0) (hu' : ∀ z, T z = 0 → ⟪u, z⟫ = 0) (n : ℕ) (k : ι) :
      ⟪b k, hT.embed n g⟫ = lam k * ⟪b k, hT.embed n u⟫ := by
    rw [eq_neg_of_add_eq_zero_left hu, map_neg, inner_neg_right, hT' n u hu', neg_neg]
  have hVv (n : ℕ) : (fun t => hT.embed n (v t)) = V n := funext fun t => (hV n t).symm
  have hFf (n : ℕ) : (fun t => hT.embed n (f t)) = F n := funext fun t => (hF n t).symm
  simp only [hFf] at h₀ h₁
  refine ⟨v, v₀, v₁, fun n => ?_, hvk, hv₀, hv₁, fun n => ?_, fun n => ?_⟩
  · rw [hVv]
    refine hasDerivAt_of_coefficients (b := b) ?_ fun k t => ?_
    · have h1 : Continuous fun t => hT.embed n (T (v t)) :=
        ((SolvableOperator.scaleMap (hT.isScaleBounded_self n)).continuous.comp
          (V (n + 1)).continuous).congr fun t => by
            rw [Function.comp_apply, hV, SolvableOperator.scaleMap_embed]
      simp only [map_add, map_smul]
      exact (hf n).add (h1.const_smul s)
    · refine (hsol n k t).congr_deriv ?_
      rw [map_add, inner_add_right, hT' n _ (hvk t), ← hV, ← hF, ← sub_eq_add_neg]
  · rw [hVv]
    exact tendsto_atBot_of_isSolution hμ hgap hfin (hsol n) (key hv₀ hv₀' n) (h₀ n)
  · rw [hVv]
    exact tendsto_atTop_of_isSolution hμ hgap hfin (hsol n) (key hv₁ hv₁' n) (h₁ n)

/-- Solutions of linear equations with smooth right hand sides are smooth in every order. -/
theorem contDiff_embed_of_hasDerivAt {s : ℝ} {f v : ℝ → S}
    (hf : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (f t))
    (hv : ∀ n t, HasDerivAt (fun r => hT.embed n (v r)) (hT.embed n (f t + s • T (v t))) t)
    (n : ℕ) : ContDiff ℝ ∞ fun t => hT.embed n (v t) := by
  refine contDiff_infty.2 fun m => ?_
  induction m generalizing n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hv n t).continuousAt)
  | succ m ih =>
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_deriv.2 ⟨fun t => (hv n t).differentiableAt, by simp, ?_⟩
    rw [funext fun t => (hv n t).deriv]
    simp only [map_add, map_smul]
    have h1 := (SolvableOperator.scaleMap (hT.isScaleBounded_self n)).contDiff.comp (ih (n + 1))
    simp only [Function.comp_def, SolvableOperator.scaleMap_embed] at h1
    exact ((hf n).of_le (mod_cast le_top)).add (h1.const_smul s)

/-- **The equation `v'' = T² v + f`** on the line has a solution which converges if `f` converges
and is orthogonal to the kernel. -/
theorem exists_solution_sq (hc : FurtherProofs.InstantonKnot.HasSmoothCore hT) {f : ℝ → S}
    {f₀ f₁ : S} (hf : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (f t))
    (hk : ∀ t z, T z = 0 → ⟪f t, z⟫ = 0)
    (h₀ : ∀ n, Tendsto (fun t => hT.embed n (f t)) atBot (𝓝 (hT.embed n f₀)))
    (h₁ : ∀ n, Tendsto (fun t => hT.embed n (f t)) atTop (𝓝 (hT.embed n f₁))) :
    ∃ (v w : ℝ → S) (v₀ v₁ : S),
      (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (v t)) ∧
      (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (w t)) ∧
      (∀ n t, HasDerivAt (fun r => hT.embed n (v r)) (hT.embed n (w t)) t) ∧
      (∀ n t, HasDerivAt (fun r => hT.embed n (w r)) (hT.embed n (T (T (v t)) + f t)) t) ∧
      (∀ t z, T z = 0 → ⟪v t, z⟫ = 0) ∧
      (∀ n, Tendsto (fun t => hT.embed n (v t)) atBot (𝓝 (hT.embed n v₀))) ∧
      (∀ n, Tendsto (fun t => hT.embed n (v t)) atTop (𝓝 (hT.embed n v₁))) ∧
      (∀ n, Tendsto (fun t => hT.embed n (w t)) atBot (𝓝 0)) ∧
      ∀ n, Tendsto (fun t => hT.embed n (w t)) atTop (𝓝 0) := by
  obtain ⟨g, g₀, g₁, hg, hgk, hg₀, hg₁, hgl₀, hgl₁⟩ :=
    exists_solution_of_tendsto hc one_ne_zero (fun n => (hf n).continuous) hk h₀ h₁
  have hg' := contDiff_embed_of_hasDerivAt hf hg
  obtain ⟨v, v₀, v₁, hv, hvk, hv₀, hv₁, hvl₀, hvl₁⟩ := exists_solution_of_tendsto hc
    (neg_ne_zero.2 one_ne_zero) (fun n => (hg' n).continuous) hgk hgl₀ hgl₁
  have hv' := contDiff_embed_of_hasDerivAt hg' hv
  set L : ℕ → Completion S →L[ℝ] Completion S :=
    fun n => SolvableOperator.scaleMap (hT.isScaleBounded_self n)
  have hL (n : ℕ) (u : S) : L n (hT.embed (n + 1) u) = hT.embed n (T u) :=
    SolvableOperator.scaleMap_embed _ u
  have hw (n : ℕ) (t : ℝ) : hT.embed n (g t + (-1 : ℝ) • T (v t)) =
      hT.embed n (g t) - L n (hT.embed (n + 1) (v t)) := by
    rw [hL, neg_one_smul, ← sub_eq_add_neg, map_sub]
  have hlim {l : Filter ℝ} {g' v' : S} (h : g' + (-1 : ℝ) • T v' = 0)
      (h1 : ∀ n, Tendsto (fun t => hT.embed n (g t)) l (𝓝 (hT.embed n g')))
      (h2 : ∀ n, Tendsto (fun t => hT.embed n (v t)) l (𝓝 (hT.embed n v'))) (n : ℕ) :
      Tendsto (fun t => hT.embed n (g t + (-1 : ℝ) • T (v t))) l (𝓝 0) := by
    have h3 := (h1 n).sub (((L n).continuous.tendsto _).comp (h2 (n + 1)))
    rw [hL, ← map_sub, sub_eq_add_neg, ← neg_one_smul ℝ (T v'), h, map_zero] at h3
    exact h3.congr fun t => (hw n t).symm
  refine ⟨v, fun t => g t + (-1 : ℝ) • T (v t), v₀, v₁, hv', fun n => ?_, hv, fun n t => ?_, hvk,
    hvl₀, hvl₁, hlim hv₀ hgl₀ hvl₀, hlim hv₁ hgl₁ hvl₁⟩
  · simp only [hw]
    exact (hg' n).sub ((L n).contDiff.comp (hv' (n + 1)))
  · simp only [hw]
    refine ((hg n t).sub ((L n).hasFDerivAt.comp_hasDerivAt t (hv (n + 1) t))).congr_deriv ?_
    rw [hL, ← map_sub]
    congr 1
    simp only [map_add, map_neg, one_smul, neg_one_smul]
    abel

end SemilinearFlow
