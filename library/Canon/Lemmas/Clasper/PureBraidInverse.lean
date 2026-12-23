/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Clasper.StringLinkMonoid
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Pure braids are invertible string links

The class of a pure braid is an invertible element of the monoid of string links: its inverse
is the class of the braid run backwards.

* `Clasper.VerticalStringLink.isotopic_reparam`: changing the parameters of the strands by
  increasing diffeomorphisms of the line that are the identity near `0` and near `1` gives an
  isotopic string link.
* `Clasper.VerticalStringLink.IsPureBraid.exists_isotopic_height_eq`: a pure braid is isotopic to
  one whose strands are parametrised by the height.
* `Clasper.VerticalStringLink.exists_isotopic_stack_trivial`: a braid parametrised by the height,
  stacked with the braid run backwards, is isotopic to the trivial string link.
* `Clasper.StringLinkClass.isUnit_of_mem_pureBraids`: the classes of the pure braids are
  invertible.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {x : Fin n ↪ I.interior S}

namespace VerticalStringLink

/-! ### Changes of the parameters of the strands -/

/-- A curve with nonzero velocity keeps a nonzero velocity after a change of parameter with
nonzero derivative. -/
theorem mfderiv_comp_ne_zero {f : ℝ → S} (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ f) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (hd : deriv ψ t ≠ 0) (h : mfderiv 𝓘(ℝ, ℝ) I f (ψ t) ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t => f (ψ t)) t ≠ 0 := by
  have hψ' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ψ t
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv ψ t)) :=
    ((hψ.differentiable (by simp)).differentiableAt.hasDerivAt).hasFDerivAt.hasMFDerivAt
  have hf' : HasMFDerivAt 𝓘(ℝ, ℝ) I f (ψ t) (mfderiv 𝓘(ℝ, ℝ) I f (ψ t)) :=
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  intro h0
  let L : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I f (ψ t)
  have h3 : L (deriv ψ t) = 0 := by
    have h3 := congrArg (fun L : ℝ →L[ℝ] E => L 1) ((hf'.comp t hψ').mfderiv.symm.trans h0)
    change L (ContinuousLinearMap.toSpanSingleton ℝ (deriv ψ t) (1 : ℝ)) = 0 at h3
    rwa [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h3
  have hL : L = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [zero_apply]
    calc L v = L ((v / deriv ψ t) • deriv ψ t) := by rw [smul_eq_mul, div_mul_cancel₀ _ hd]
      _ = 0 := by rw [L.map_smul, h3, smul_zero]
  exact h hL

/-- A change of the parameters of the strands: for each strand an increasing diffeomorphism of
the line, with positive derivative, that is the identity near `0` and near `1`. -/
def IsReparam (ψ : Fin n → ℝ → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (ψ i)) ∧ (∀ i t, 0 < deriv (ψ i) t) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ i t, t ≤ δ ∨ 1 - δ ≤ t → ψ i t = t

/-- A change of the parameters of the strands maps the open unit interval into itself: `0 < ψ i t`
and `ψ i t < 1` for `0 < t < 1`. -/
theorem IsReparam.mem_Ioo {ψ : Fin n → ℝ → ℝ} (hψ : IsReparam ψ) (i : Fin n) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) : 0 < ψ i t ∧ ψ i t < 1 := by
  obtain ⟨-, hd, δ, hδ, hcol⟩ := hψ
  have hmono : StrictMono (ψ i) := strictMono_of_deriv_pos (hd i)
  have e0 : ψ i 0 = 0 := hcol i 0 (Or.inl hδ.le)
  have e1 : ψ i 1 = 1 := hcol i 1 (Or.inr (by linarith))
  exact ⟨e0 ▸ hmono h0, e1 ▸ hmono h1⟩

/-- The strands of a string link run with other parameters form a string link. -/
theorem isVerticalStringLink_reparam (γ : VerticalStringLink I x) {ψ : Fin n → ℝ → ℝ}
    (hψ : IsReparam ψ) :
    IsVerticalStringLink I x (fun i t => γ.strand i (ψ i t)) fun i t => γ.height i (ψ i t) := by
  obtain ⟨ε, hε, -, hcol⟩ := γ.exists_collar
  obtain ⟨hs, hd, δ, hδ, hcolψ⟩ := id hψ
  refine ⟨fun i => (γ.contMDiff_strand i).comp (hs i).contMDiff,
    fun i => (γ.contDiff_height i).comp (hs i), ⟨min ε δ, lt_min hε hδ, fun i t ht => ?_⟩,
    fun i t => γ.strand_mem_interior i _, fun i t h0 h1 => ?_, fun i t => ?_,
    fun i j t t' hst hht => ?_⟩
  · have h1 := min_le_left ε δ
    have h2 := min_le_right ε δ
    have e : ψ i t = t := hcolψ i t (ht.imp (fun h => by linarith) fun h => by linarith)
    show γ.strand i (ψ i t) = x i ∧ γ.height i (ψ i t) = t
    rw [e]
    exact hcol i t (ht.imp (fun h => by linarith) fun h => by linarith)
  · exact γ.height_mem_Ioo i (hψ.mem_Ioo i h0 h1).1 (hψ.mem_Ioo i h0 h1).2
  · rcases γ.velocity_ne_zero i (ψ i t) with hv | hv
    · exact Or.inl (mfderiv_comp_ne_zero (γ.contMDiff_strand i) (hs i) (hd i t).ne' hv)
    · refine Or.inr ?_
      have h1 : HasDerivAt (γ.height i) (deriv (γ.height i) (ψ i t)) (ψ i t) :=
        ((γ.contDiff_height i).differentiable (by simp)).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (ψ i) (deriv (ψ i) t) t :=
        ((hs i).differentiable (by simp)).differentiableAt.hasDerivAt
      have h4 : HasDerivAt (fun t => γ.height i (ψ i t))
          (deriv (γ.height i) (ψ i t) * deriv (ψ i) t) t := h1.comp t h2
      show deriv (fun t => γ.height i (ψ i t)) t ≠ 0
      rw [h4.deriv]
      exact mul_ne_zero hv (hd i t).ne'
  · obtain ⟨rfl, htt⟩ := γ.eq_of_eq hst hht
    exact ⟨rfl, (strictMono_of_deriv_pos (hd i)).injective htt⟩

/-- The string link `γ` with the parameters of its strands changed by `ψ`. -/
def reparam (γ : VerticalStringLink I x) (ψ : Fin n → ℝ → ℝ) (hψ : IsReparam ψ) :
    VerticalStringLink I x :=
  ⟨(fun i t => γ.strand i (ψ i t), fun i t => γ.height i (ψ i t)),
    isVerticalStringLink_reparam γ hψ⟩

/-- Changing the parameters of the strands of a string link gives an isotopic string link: the
change of parameters is joined to the identity by a segment. -/
theorem isotopic_reparam (γ : VerticalStringLink I x) {ψ : Fin n → ℝ → ℝ} (hψ : IsReparam ψ) :
    Isotopic γ (γ.reparam ψ hψ) := by
  obtain ⟨ε, hε, -, hcol⟩ := γ.exists_collar
  obtain ⟨hs, hd, δ, hδ, hcolψ⟩ := id hψ
  have ρ0 : ∀ s, 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg
  have ρ1 : ∀ s, Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one
  have hΨ : ∀ s, IsReparam fun i t =>
      (1 - Real.smoothTransition s) * t + Real.smoothTransition s * ψ i t := by
    intro s
    refine ⟨fun i => (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hs i)),
      fun i t => ?_, δ, hδ, fun i t ht => ?_⟩
    · have h2 : HasDerivAt (ψ i) (deriv (ψ i) t) t :=
        ((hs i).differentiable (by simp)).differentiableAt.hasDerivAt
      have h3 : HasDerivAt
          (fun t => (1 - Real.smoothTransition s) * t + Real.smoothTransition s * ψ i t)
          ((1 - Real.smoothTransition s) * 1 + Real.smoothTransition s * deriv (ψ i) t) t :=
        ((hasDerivAt_id t).const_mul (1 - Real.smoothTransition s)).add
          (h2.const_mul (Real.smoothTransition s))
      show 0 < deriv
        (fun t => (1 - Real.smoothTransition s) * t + Real.smoothTransition s * ψ i t) t
      rw [h3.deriv, mul_one]
      have := hd i t
      nlinarith [ρ0 s, ρ1 s, mul_nonneg (ρ0 s) this.le]
    · show (1 - Real.smoothTransition s) * t + Real.smoothTransition s * ψ i t = t
      rw [hcolψ i t ht]
      ring
  have inner : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 - Real.smoothTransition p.1) * p.2 + Real.smoothTransition p.1 * ψ i p.2 := fun i =>
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hs i).comp contDiff_snd))
  refine ⟨fun s => γ.reparam _ (hΨ s), ⟨⟨min ε δ, lt_min hε hδ, fun s i t ht => ?_⟩,
    fun i => (γ.contMDiff_strand i).comp (inner i).contMDiff,
    fun i => (γ.contDiff_height i).comp (inner i)⟩, ?_, ?_⟩
  · have h1 := min_le_left ε δ
    have h2 := min_le_right ε δ
    have e : (1 - Real.smoothTransition s) * t + Real.smoothTransition s * ψ i t = t := by
      rw [hcolψ i t (ht.imp (fun h => by linarith) fun h => by linarith)]
      ring
    show γ.strand i ((1 - Real.smoothTransition s) * t + Real.smoothTransition s * ψ i t) = x i ∧
      γ.height i ((1 - Real.smoothTransition s) * t + Real.smoothTransition s * ψ i t) = t
    rw [e]
    exact hcol i t (ht.imp (fun h => by linarith) fun h => by linarith)
  · refine VerticalStringLink.ext (fun i t => ?_) fun i t => ?_
    · show γ.strand i ((1 - Real.smoothTransition 0) * t + Real.smoothTransition 0 * ψ i t) = _
      rw [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
    · show γ.height i ((1 - Real.smoothTransition 0) * t + Real.smoothTransition 0 * ψ i t) = _
      rw [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
  · refine VerticalStringLink.ext (fun i t => ?_) fun i t => ?_
    · show γ.strand i ((1 - Real.smoothTransition 1) * t + Real.smoothTransition 1 * ψ i t) = _
      rw [Real.smoothTransition.one, sub_self, zero_mul, one_mul, zero_add]
      rfl
    · show γ.height i ((1 - Real.smoothTransition 1) * t + Real.smoothTransition 1 * ψ i t) = _
      rw [Real.smoothTransition.one, sub_self, zero_mul, one_mul, zero_add]
      rfl

/-! ### Braids parametrised by the height -/

/-- A pure braid is isotopic to a braid whose strands are parametrised by the height: the
parameter of each strand is changed by the inverse of its height function. -/
theorem IsPureBraid.exists_isotopic_height_eq {γ : VerticalStringLink I x} (hγ : γ.IsPureBraid) :
    ∃ β : VerticalStringLink I x, Isotopic γ β ∧ ∀ i t, β.height i t = t := by
  obtain ⟨ε, hε, -, hcol⟩ := γ.exists_collar
  have hmono : ∀ i, StrictMono (γ.height i) := fun i => strictMono_of_deriv_pos (hγ i)
  have hsurj : ∀ i, Function.Surjective (γ.height i) := by
    intro i y
    rcases le_or_gt y 0 with h0 | h0
    · exact ⟨y, γ.height_of_nonpos i h0⟩
    rcases le_or_gt 1 y with h1 | h1
    · exact ⟨y, γ.height_of_one_le i h1⟩
    have hsub := intermediate_value_Icc (zero_le_one' ℝ)
      (γ.contDiff_height i).continuous.continuousOn
    rw [γ.height_of_nonpos i le_rfl, γ.height_of_one_le i le_rfl] at hsub
    obtain ⟨t, -, ht⟩ := hsub ⟨h0.le, h1.le⟩
    exact ⟨t, ht⟩
  let e : Fin n → ℝ ≃ₜ ℝ := fun i =>
    (StrictMono.orderIsoOfSurjective (γ.height i) (hmono i) (hsurj i)).toHomeomorph
  have he : ∀ i t, e i t = γ.height i t := fun i t => rfl
  have hdiff : ∀ i t, HasDerivAt (γ.height i) (deriv (γ.height i) t) t := fun i t =>
    ((γ.contDiff_height i).differentiable (by simp)).differentiableAt.hasDerivAt
  have hsymm : ∀ i, ContDiff ℝ ∞ ((e i).symm : ℝ → ℝ) := fun i =>
    (e i).contDiff_symm_deriv (f' := deriv (γ.height i)) (fun t => (hγ i t).ne') (hdiff i)
      (γ.contDiff_height i)
  have hψ : IsReparam fun i => ((e i).symm : ℝ → ℝ) := by
    refine ⟨hsymm, fun i u => ?_, ε, hε, fun i t ht => ?_⟩
    · have h1 : HasDerivAt ((e i).symm : ℝ → ℝ) (deriv ((e i).symm : ℝ → ℝ) u) u :=
        ((hsymm i).differentiable (by simp)).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun u => γ.height i ((e i).symm u))
          (deriv (γ.height i) ((e i).symm u) * deriv ((e i).symm : ℝ → ℝ) u) u :=
        (hdiff i _).comp u h1
      have h3 : (fun u => γ.height i ((e i).symm u)) = fun u => u :=
        funext fun u => (e i).apply_symm_apply u
      rw [h3] at h2
      have h4 := h2.unique (hasDerivAt_id' u)
      exact (mul_pos_iff_of_pos_left (hγ i _)).1 (h4 ▸ one_pos)
    · have h1 : e i t = t := (he i t).trans (hcol i t ht).2
      exact (congrArg (e i).symm h1).symm.trans ((e i).symm_apply_apply t)
  exact ⟨γ.reparam _ hψ, isotopic_reparam γ hψ, fun i t => (e i).apply_symm_apply t⟩

/-- A braid whose strands are parametrised by the height, with the time of all its strands
changed by one function `m` that carries the times near `0` and near `1` into the collar of the
braid: the `i`-th strand is `t ↦ (σ i (m t), t)`. -/
theorem isVerticalStringLink_along (β : VerticalStringLink I x) (hβ : ∀ i t, β.height i t = t)
    {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) {δ : ℝ} (hδ : 0 < δ)
    (hcol : ∀ i t, t ≤ δ ∨ 1 - δ ≤ t → β.strand i (m t) = x i) :
    IsVerticalStringLink I x (fun i t => β.strand i (m t)) fun _ t => t := by
  refine ⟨fun i => (β.contMDiff_strand i).comp hm.contMDiff, fun _ => contDiff_id,
    ⟨δ, hδ, fun i t ht => ⟨hcol i t ht, rfl⟩⟩, fun i t => β.strand_mem_interior i _,
    fun _ t h0 h1 => ⟨h0, h1⟩, fun i t => Or.inr ?_, fun i j t t' hs hh => ?_⟩
  · rw [deriv_id'']
    exact one_ne_zero
  · obtain rfl : t = t' := hh
    exact ⟨(β.eq_of_eq hs (by rw [hβ, hβ])).1, rfl⟩

/-- The braid `β`, parametrised by the height, with the time of its strands changed by `m`. -/
def along (β : VerticalStringLink I x) (hβ : ∀ i t, β.height i t = t) (m : ℝ → ℝ)
    (hm : ContDiff ℝ ∞ m) (δ : ℝ) (hδ : 0 < δ)
    (hcol : ∀ i t, t ≤ δ ∨ 1 - δ ≤ t → β.strand i (m t) = x i) : VerticalStringLink I x :=
  ⟨(fun i t => β.strand i (m t), fun _ t => t), isVerticalStringLink_along β hβ hm hδ hcol⟩

/-- A smooth family of changes of the time gives a smooth family of string links. -/
theorem isIsotopy_along (β : VerticalStringLink I x) (hβ : ∀ i t, β.height i t = t)
    {M : ℝ → ℝ → ℝ} (hM : ContDiff ℝ ∞ fun p : ℝ × ℝ => M p.1 p.2) {δ : ℝ} (hδ : 0 < δ)
    (hcol : ∀ s i t, t ≤ δ ∨ 1 - δ ≤ t → β.strand i (M s t) = x i) :
    IsIsotopy fun s => β.along hβ (M s) (hM.comp (contDiff_prodMk_right s)) δ hδ (hcol s) :=
  ⟨⟨δ, hδ, fun s i t ht => ⟨hcol s i t ht, rfl⟩⟩,
    fun i => (β.contMDiff_strand i).comp hM.contMDiff, fun _ => contDiff_snd⟩

/-- A braid `β` whose strands are parametrised by the height has an inverse up to isotopy: the
braid `β'` run backwards, whose `i`-th strand is `t ↦ (σ i (1 - t), t)`.  The stack of `β` and
`β'` is isotopic to the trivial string link: each strand is pulled back along itself. -/
theorem exists_isotopic_stack_trivial (β : VerticalStringLink I x)
    (hβ : ∀ i t, β.height i t = t) :
    ∃ β' : VerticalStringLink I x, (∀ i t, β'.height i t = t) ∧
      (∀ i t, β'.strand i t = β.strand i (1 - t)) ∧
        Isotopic (stack (1 / 2) one_half_pos one_half_lt_one β β') (trivial x) := by
  obtain ⟨ε, hε, hε2, hcol⟩ := β.exists_collar
  have hrev : ∀ i t, t ≤ ε ∨ 1 - ε ≤ t → β.strand i (1 - t) = x i := fun i t ht =>
    (hcol i (1 - t) (ht.symm.imp (fun h => by linarith) fun h => by linarith)).1
  refine ⟨β.along hβ (fun t => 1 - t) (contDiff_const.sub contDiff_id) ε hε hrev,
    fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  -- the smooth tent: `2 t` up to `1/2 - ε/2`, `2 - 2 t` from `1/2 + ε/2` on
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - 1 / 2) / ε + 1 / 2)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).div_const ε).add contDiff_const)
  have χ0 : ∀ t, 0 ≤ χ t := fun t => Real.smoothTransition.nonneg _
  have χ1 : ∀ t, χ t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have χlow : ∀ t, t ≤ 1 / 2 - ε / 2 → χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by
      have : (t - 1 / 2) / ε ≤ -(1 / 2) := by
        rw [div_le_iff₀ hε]
        linarith
      linarith)
  have χhigh : ∀ t, 1 / 2 + ε / 2 ≤ t → χ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by
      have : 1 / 2 ≤ (t - 1 / 2) / ε := by
        rw [le_div_iff₀ hε]
        linarith
      linarith)
  let T : ℝ → ℝ := fun t => 2 * t * (1 - χ t) + (2 - 2 * t) * χ t
  have hT : ContDiff ℝ ∞ T :=
    ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub hχ)).add
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).mul hχ)
  have Tlow : ∀ t, t ≤ 1 / 2 - ε / 2 → T t = 2 * t := fun t ht => by
    show 2 * t * (1 - χ t) + (2 - 2 * t) * χ t = 2 * t
    rw [χlow t ht]
    ring
  have Thigh : ∀ t, 1 / 2 + ε / 2 ≤ t → T t = 2 - 2 * t := fun t ht => by
    show 2 * t * (1 - χ t) + (2 - 2 * t) * χ t = 2 - 2 * t
    rw [χhigh t ht]
    ring
  have Tmid : ∀ t, 1 / 2 - ε / 2 ≤ t → t ≤ 1 / 2 + ε / 2 → 1 - ε ≤ T t := fun t h1 h2 => by
    show 1 - ε ≤ 2 * t * (1 - χ t) + (2 - 2 * t) * χ t
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * t - (1 - ε)) (by linarith [χ1 t] :
      (0 : ℝ) ≤ 1 - χ t), mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - 2 * t - (1 - ε)) (χ0 t)]
  have ρ0 : ∀ s, 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg
  have ρ1 : ∀ s, Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one
  have hM : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - Real.smoothTransition p.1) * T p.2 :=
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (hT.comp contDiff_snd)
  have hcolM : ∀ s i t, t ≤ ε / 2 ∨ 1 - ε / 2 ≤ t →
      β.strand i ((1 - Real.smoothTransition s) * T t) = x i := by
    intro s i t ht
    refine (hcol i _ (Or.inl ?_)).1
    have hT' : T t ≤ ε := by
      rcases ht with ht | ht
      · rw [Tlow t (by linarith)]
        linarith
      · rw [Thigh t (by linarith)]
        linarith
    rcases le_or_gt 0 (T t) with h0 | h0
    · nlinarith [mul_nonneg (ρ0 s) h0]
    · nlinarith [mul_nonneg (by linarith [ρ1 s] : (0 : ℝ) ≤ 1 - Real.smoothTransition s)
        (neg_nonneg.2 h0.le)]
  refine ⟨_, isIsotopy_along β hβ hM (half_pos hε) hcolM, ?_, ?_⟩
  · refine VerticalStringLink.ext (fun i t => ?_) fun i t => ?_
    · show β.strand i ((1 - Real.smoothTransition 0) * T t) = _
      rw [Real.smoothTransition.zero, sub_zero, one_mul, stack_strand, rescale_strand,
        rescale_strand]
      show _ = if t ≤ 1 / 2 then β.strand i ((t - 0) / (1 / 2))
        else β.strand i (1 - (t - 1 / 2) / (1 - 1 / 2))
      rcases le_or_gt t (1 / 2 - ε / 2) with h1 | h1
      · rw [Tlow t h1, if_pos (by linarith)]
        congr 1
        ring
      rcases le_or_gt (1 / 2 + ε / 2) t with h2 | h2
      · rw [Thigh t h2, if_neg (by linarith)]
        congr 1
        ring
      rw [(hcol i _ (Or.inr (Tmid t h1.le h2.le))).1]
      split_ifs with h
      · exact ((hcol i _ (Or.inr (by
          rw [sub_zero, le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith))).1).symm
      · exact ((hcol i _ (Or.inr (by
          have e : (t - 1 / 2) / (1 - 1 / 2) = 2 * t - 1 := by ring
          rw [e]
          linarith))).1).symm
    · show t = _
      rw [stack_height, rescale_height, rescale_height, hβ]
      show t = if t ≤ 1 / 2 then 0 + 1 / 2 * ((t - 0) / (1 / 2))
        else 1 / 2 + (1 - 1 / 2) * ((t - 1 / 2) / (1 - 1 / 2))
      split_ifs <;> ring
  · refine VerticalStringLink.ext (fun i t => ?_) fun i t => rfl
    show β.strand i ((1 - Real.smoothTransition 1) * T t) = x i
    rw [Real.smoothTransition.one, sub_self, zero_mul]
    exact β.strand_of_nonpos i le_rfl

end VerticalStringLink

namespace StringLinkClass

open VerticalStringLink

/-- The class of a pure braid is invertible in the monoid of string links. -/
theorem isUnit_mk_of_isPureBraid {γ : VerticalStringLink I x} (hγ : γ.IsPureBraid) :
    IsUnit (mk γ) := by
  obtain ⟨β, hγβ, hβ⟩ := hγ.exists_isotopic_height_eq
  obtain ⟨β', hβ', hs', hiso⟩ := exists_isotopic_stack_trivial β hβ
  obtain ⟨β'', hβ'', hs'', hiso'⟩ := exists_isotopic_stack_trivial β' hβ'
  have e : β'' = β := VerticalStringLink.ext
    (fun i t => by rw [hs'', hs', sub_sub_cancel]) fun i t => by rw [hβ'', hβ]
  rw [e] at hiso'
  rw [mk_eq_mk hγβ]
  exact ⟨⟨mk β, mk β', mk_eq_mk hiso, mk_eq_mk hiso'⟩, rfl⟩

/-- The classes of the pure braids are invertible elements of the monoid of string links. -/
theorem isUnit_of_mem_pureBraids {a : StringLinkClass I x} (ha : a ∈ pureBraids) : IsUnit a := by
  obtain ⟨γ, hγ, rfl⟩ := ha
  exact isUnit_mk_of_isPureBraid hγ

end StringLinkClass

end Clasper
