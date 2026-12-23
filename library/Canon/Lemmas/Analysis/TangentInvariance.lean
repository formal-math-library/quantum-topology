import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall

/-!
# Trajectories of tangent fields

Let a smooth vector field be tangent to a set `S` that is, over a set `B` of parameters, near a
point the image of a linear space under a smooth parametrisation.  Then the trajectories through
this point do not leave `S` as long as they lie over `B`, forwards and backwards in time.  This
holds also where `B` has a boundary.

Tangent vectors are those in the span of the tangent cone.

## Main results

* `TangentFlow.eventually_mem_of_chart`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace TangentFlow

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {S B : Set A} {X : A → A} {w : A}

/-- A function that vanishes at a point of an interval and whose derivative is bounded by a multiple
of the function vanishes near that point. -/
theorem eventually_eq_zero_of_norm_deriv_le {f f' : ℝ → F} {K a b u : ℝ} (hu : u ∈ Icc a b)
    (h : ∀ᶠ s in 𝓝[Icc a b] u, HasDerivAt f (f' s) s ∧ ‖f' s‖ ≤ K * ‖f s‖) (h0 : f u = 0) :
    ∀ᶠ s in 𝓝[Icc a b] u, f s = 0 := by
  obtain ⟨δ, hδ, h⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1 h
  refine Metric.nhdsWithin_basis_ball.eventually_iff.2 ⟨δ, hδ, fun s hs => ?_⟩
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, u + t * (s - u) ∈ Metric.ball u δ ∩ Icc a b := fun t ht =>
    ((convex_ball u δ).inter (convex_Icc a b)).add_smul_sub_mem ⟨Metric.mem_ball_self hδ, hu⟩ hs ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => f (u + t * (s - u)))
      ((s - u) • f' (u + t * (s - u))) t := fun t ht =>
    (h (hI t ht)).1.scomp t ((((hasDerivAt_id t).mul_const (s - u)).const_add u).congr_deriv
      (one_mul _))
  have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := |s - u| * K)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simpa using h0)
    (fun t ht => by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h (hI t (Ico_subset_Icc_self ht))).2 (abs_nonneg _))
    1 (by simp)
  simpa using this

/-- Let `f` vanish on `S` and let `ρ` take the points of `B` near `w` to `S`, over a distance of at
most a multiple of `f`.  If the field `X` is tangent to `S`, then its trajectories through `w` in
`B` do not leave `S` near `w`. -/
theorem eventually_mem_of_isTangent {f : A → F} {ρ : A → A} {K : ℝ} (hw : w ∈ S)
    (hf : ContDiffAt ℝ ∞ f w) (hX : ContDiffAt ℝ ∞ X w) (hρ : ContinuousAt ρ w) (hρw : ρ w = w)
    (hfS : ∀ᶠ z in 𝓝 w, z ∈ S → f z = 0) (hρS : ∀ᶠ z in 𝓝 w, z ∈ B → ρ z ∈ S)
    (hρf : ∀ᶠ z in 𝓝 w, ‖z - ρ z‖ ≤ K * ‖f z‖)
    (hXS : ∀ z ∈ S, X z ∈ Submodule.span ℝ (tangentConeAt ℝ S z)) {γ : ℝ → A} {a b τ : ℝ}
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (X (γ t)) t) (hγB : ∀ t ∈ Icc a b, γ t ∈ B)
    (hτ : τ ∈ Icc a b) (hγw : γ τ = w) : ∀ᶠ t in 𝓝[Icc a b] τ, γ t ∈ S := by
  let h : A → F := fun z => fderiv ℝ f z (X z)
  have hh : ContDiffAt ℝ 1 h w := ((hf.fderiv_right (m := 1) (by norm_cast)).clm_apply
    (hX.of_le (by norm_cast)))
  obtain ⟨C, N, hN, hC⟩ := hh.exists_lipschitzOnWith
  have hf1 : ∀ᶠ z in 𝓝 w, DifferentiableAt ℝ f z :=
    ((hf.of_le (m := 1) (by norm_cast)).eventually (by simp)).mono fun z hz =>
      hz.differentiableAt one_ne_zero
  have hh0 : ∀ᶠ z in 𝓝 w, z ∈ S → h z = 0 := by
    filter_upwards [hfS.eventually_nhds, hf1] with z hz hd hzS
    have h1 : HasFDerivWithinAt f (0 : A →L[ℝ] F) S z :=
      (hasFDerivWithinAt_const 0 z S).congr_of_eventuallyEq
        (eventually_nhdsWithin_iff.2 hz) (hz.self_of_nhds hzS)
    have h2 : Submodule.span ℝ (tangentConeAt ℝ S z) ≤ LinearMap.ker (fderiv ℝ f z).toLinearMap :=
      Submodule.span_le.2 fun v hv => hd.hasFDerivAt.hasFDerivWithinAt.unique_on h1 hv
    exact h2 (hXS z hzS)
  -- near `w` the derivative of `f` along the field is bounded by `f`
  have hev : ∀ᶠ z in 𝓝 w, z ∈ B → DifferentiableAt ℝ f z ∧ ‖h z‖ ≤ C * K * ‖f z‖ ∧
      (f z = 0 → z ∈ S) := by
    have hρ' : Tendsto ρ (𝓝 w) (𝓝 w) := by simpa [ContinuousAt, hρw] using hρ
    filter_upwards [hf1, hρS, hρf, hN, hρ' hN, hρ'.eventually hh0] with z h1 h2 h3 h4 h5 h6 hB
    refine ⟨h1, ?_, fun h0 => ?_⟩
    · have h7 := hC.norm_sub_le h4 h5
      rw [h6 (h2 hB), sub_zero] at h7
      rw [mul_assoc]
      exact h7.trans (mul_le_mul_of_nonneg_left h3 C.2)
    · rw [h0, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h3
      exact h3 ▸ h2 hB
  subst hγw
  have hc : Tendsto γ (𝓝[Icc a b] τ) (𝓝 (γ τ)) :=
    (hγ τ hτ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[Icc a b] τ, (HasDerivAt (fun t => f (γ t)) (h (γ t)) t ∧
      ‖h (γ t)‖ ≤ C * K * ‖f (γ t)‖) ∧ (f (γ t) = 0 → γ t ∈ S) := by
    filter_upwards [hc.eventually hev, self_mem_nhdsWithin] with t ht htI
    obtain ⟨h1, h2, h3⟩ := ht (hγB t htI)
    exact ⟨⟨h1.hasFDerivAt.comp_hasDerivAt t (hγ t htI), h2⟩, h3⟩
  filter_upwards [eventually_eq_zero_of_norm_deriv_le hτ (hev.mono fun t ht => ht.1)
    (hfS.self_of_nhds hw), hev] with t h0 ht using ht.2 h0

/-- **Trajectories of a tangent field do not leave a set `S`** that is, over `B` and near `w`, the
image of a linear space under a parametrisation `κ` with the left inverse `φ`. -/
theorem eventually_mem_of_chart {Y Z V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set (Z × V)} {B : Set V} {X : Z × V → Z × V} {w : Z × V} (hw : w ∈ S) {φ : Z × V → Y}
    {κ : Y × V → Z} {l : Y →L[ℝ] ℝ} {e : Y} (hl : ∀ y, l y = l y * l e)
    (hφ : ContDiffAt ℝ ∞ φ w) (hκ : ContDiffAt ℝ ∞ κ (φ w, w.2))
    (hφκ : ∀ᶠ y in 𝓝 (φ w, w.2), φ (κ y, y.2) = y.1)
    (hS : ∀ᶠ z in 𝓝 w, z ∈ S ↔ z.2 ∈ B ∧ l (φ z) = 0 ∧ κ (φ z, z.2) = z.1)
    (hX : ContDiffAt ℝ ∞ X w) (hXS : ∀ z ∈ S, X z ∈ Submodule.span ℝ (tangentConeAt ℝ S z))
    {γ : ℝ → Z × V} {a b τ : ℝ} (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (X (γ t)) t)
    (hγB : ∀ t ∈ Icc a b, (γ t).2 ∈ B) (hτ : τ ∈ Icc a b) (hγw : γ τ = w) :
    ∀ᶠ t in 𝓝[Icc a b] τ, γ t ∈ S := by
  obtain ⟨hwB, hlw, hκw⟩ := hS.self_of_nhds.1 hw
  have h1 : ContDiffAt ℝ ∞ (fun z : Z × V => (φ z, z.2)) w := hφ.prodMk contDiffAt_snd
  let q : Z × V → Y × V := fun z => (φ z - l (φ z) • e, z.2)
  have hqw : q w = (φ w, w.2) := by simp [q, hlw]
  have hq : ContDiffAt ℝ ∞ q w :=
    (hφ.sub ((l.contDiff.contDiffAt.comp w hφ).smul contDiffAt_const)).prodMk contDiffAt_snd
  let ρ : Z × V → Z × V := fun z => (κ (q z), z.2)
  have hρw : ρ w = w := Prod.ext (by simp only [ρ, hqw, hκw]) rfl
  have hρ : ContinuousAt ρ w :=
    (ContinuousAt.comp (g := κ) (hqw ▸ hκ.continuousAt) hq.continuousAt).prodMk continuousAt_snd
  obtain ⟨C, N, hN, hC⟩ := (hκ.of_le (m := 1) (by norm_cast)).exists_lipschitzOnWith
  refine eventually_mem_of_isTangent (B := {z | z.2 ∈ B}) (ρ := ρ) (K := 1 + C * ‖e‖)
    (f := fun z => (z.1 - κ (φ z, z.2), l (φ z))) hw ?_ hX hρ hρw ?_ ?_ ?_ hXS hγ hγB hτ hγw
  · exact (contDiffAt_fst.sub (hκ.comp w h1)).prodMk (l.contDiff.contDiffAt.comp w hφ)
  · filter_upwards [hS] with z hz hzS
    obtain ⟨-, h2, h3⟩ := hz.1 hzS
    rw [h2, h3, sub_self, Prod.mk_zero_zero]
  · have hq' : Tendsto q (𝓝 w) (𝓝 (φ w, w.2)) := hqw ▸ hq.continuousAt.tendsto
    have hρ' : Tendsto ρ (𝓝 w) (𝓝 w) := by simpa [ContinuousAt, hρw] using hρ
    filter_upwards [hq'.eventually hφκ, hρ'.eventually hS] with z h2 h3 hB
    have h4 : φ (ρ z) = (q z).1 := h2
    refine h3.2 ⟨hB, ?_, ?_⟩
    · rw [h4]
      simp only [q, map_sub, map_smul, smul_eq_mul, ← hl, sub_self]
    · rw [h4]
  · have hq' : Tendsto q (𝓝 w) (𝓝 (φ w, w.2)) := hqw ▸ hq.continuousAt.tendsto
    filter_upwards [hq' hN, h1.continuousAt hN] with z h2 h3
    have h4 : ‖κ (φ z, z.2) - κ (q z)‖ ≤ C * ‖e‖ * |l (φ z)| := by
      refine (hC.norm_sub_le h3 h2).trans (le_of_eq ?_)
      rw [Prod.mk_sub_mk, sub_sub_cancel, sub_self, Prod.norm_mk, norm_zero,
        max_eq_left (norm_nonneg _), norm_smul, Real.norm_eq_abs]
      ring
    have h5 : z - ρ z = (z.1 - κ (φ z, z.2) + (κ (φ z, z.2) - κ (q z)), 0) :=
      Prod.ext (sub_add_sub_cancel _ _ _).symm (sub_self _)
    rw [h5, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), add_mul, one_mul]
    refine (norm_add_le _ _).trans (add_le_add (norm_fst_le (_, _))
      (h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))))
    exact norm_snd_le (z.1 - κ (φ z, z.2), l (φ z))

end TangentFlow
