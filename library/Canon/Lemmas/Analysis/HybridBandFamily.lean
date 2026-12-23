/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.HybridBand
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Hybrids of a family of bands with a fixed band

The family form of `HybridBand.exists_forall_injOn_hybrid`: for a family `F u`, `u ∈ [0, 1]`,
of embedded bands `[0, s₁] × [c, d] → E` and a band `N` with the same edge `s = 0`, the hybrids
`F u + (τ * μ t * w s) • (N - F u)` are embedded bands for all `u` and `τ` in `[0, 1]`, with one
choice of the constants for all members of the family, all weights `μ` with bounded derivative
and all profiles `w` of logarithmic type.  The family is read as one map of the box
`[0, s₁] × ([0, 1] × [c, d])` into `ℝ × E` which records the parameter.

## Main statements

* `HybridBand.fderivWithin_slice`: the derivative of a slice `u = const`.
* `HybridBand.exists_forall_injOn_hybrid_family`: the hybrids of a family.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HybridBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear map `(a, b) ↦ (a, (0, b))`: the derivative of the inclusion of a slice
`u = const` of `ℝ × (ℝ × ℝ)`, with coordinates `(s, (u, t))`. -/
def sliceIncl : ℝ × ℝ →L[ℝ] ℝ × (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The values of the derivative of the inclusion of a slice. -/
theorem sliceIncl_apply (v : ℝ × ℝ) : sliceIncl v = (v.1, ((0 : ℝ), v.2)) := rfl

/-- The derivative of the inclusion of a slice is injective. -/
theorem injective_sliceIncl : Injective sliceIncl := fun v v' h => by
  rw [sliceIncl_apply, sliceIncl_apply] at h
  exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2

/-- The derivative of a slice `u = const` of a map of a box `[0, s₁] × ([0, 1] × [c, d])`, with
coordinates `(s, (u, t))`: it is the derivative of the map on the vectors `(a, (0, b))`. -/
theorem fderivWithin_slice {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : ℝ × (ℝ × ℝ) → E'} {s₁ c d : ℝ} (hs₁ : 0 < s₁) (hcd : c < d) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ Icc 0 s₁ ×ˢ Icc c d)
    (hf : DifferentiableWithinAt ℝ f (Icc 0 s₁ ×ˢ (Icc 0 1 ×ˢ Icc c d)) (p.1, (u, p.2))) :
    fderivWithin ℝ (fun q : ℝ × ℝ => f (q.1, (u, q.2))) (Icc 0 s₁ ×ˢ Icc c d) p =
      (fderivWithin ℝ f (Icc 0 s₁ ×ˢ (Icc 0 1 ×ˢ Icc c d)) (p.1, (u, p.2))).comp sliceIncl := by
  have hι : HasFDerivWithinAt (fun q : ℝ × ℝ => ((q.1, (u, q.2)) : ℝ × (ℝ × ℝ))) sliceIncl
      (Icc 0 s₁ ×ˢ Icc c d) p :=
    (hasFDerivAt_fst.prodMk ((hasFDerivAt_const u p).prodMk hasFDerivAt_snd)).hasFDerivWithinAt
  have hm : MapsTo (fun q : ℝ × ℝ => ((q.1, (u, q.2)) : ℝ × (ℝ × ℝ))) (Icc 0 s₁ ×ˢ Icc c d)
      (Icc 0 s₁ ×ˢ (Icc 0 1 ×ˢ Icc c d)) := fun q hq => ⟨hq.1, hu, hq.2⟩
  have hKu : UniqueDiffOn ℝ (Icc (0 : ℝ) s₁ ×ˢ Icc c d) :=
    (uniqueDiffOn_Icc hs₁).prod (uniqueDiffOn_Icc hcd)
  exact (hf.hasFDerivWithinAt.comp p hι hm).fderivWithin (hKu p hp)

/-- A linear map of `ℝ × (ℝ × ℝ)`, with coordinates `(s, (u, t))`, into a product `ℝ × E` whose
first component is the coordinate `u` and which is `(0, L w)` on the vectors `(a, (0, b))` of a
slice, `w = (a, b)`, is injective if `L` is. -/
theorem injective_of_slice {Lh : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × E} {L : ℝ × ℝ →L[ℝ] E}
    (h1 : ∀ v, (Lh v).1 = v.2.1) (h2 : ∀ w, Lh (sliceIncl w) = (0, L w)) (hL : Injective L) :
    Injective Lh := by
  refine (injective_iff_map_eq_zero Lh).2 fun v hv => ?_
  have hv1 : v.2.1 = 0 := by rw [← h1 v, hv]; rfl
  have hvs : v = sliceIncl (v.1, v.2.2) := by
    rw [sliceIncl_apply]
    exact Prod.ext rfl (Prod.ext hv1 rfl)
  have h3 := h2 (v.1, v.2.2)
  rw [← hvs, hv] at h3
  have h4 : L (v.1, v.2.2) = 0 := (congrArg Prod.snd h3).symm
  have h5 := hL (h4.trans (map_zero L).symm)
  rw [hvs, h5, map_zero]

/-- **The hybrids of a family of bands with a fixed band.**  Let `F u`, `u ∈ [0, 1]`, be a
family of embeddings of the rectangle `[0, s₁] × [c, d]`, of class `C¹` jointly in `u` and the
point, and let `N` be a map of class `C¹` on the rectangle which agrees with every `F u` on the
edge `s = 0`.  Let every convex combination of the derivatives of `F u` and `N` at a point of
the edge be injective.  Then there are `η > 0` and `s₂ > 0` such that the hybrids
`F u + (τ * μ t * w s) • (N - F u)` are embeddings of the rectangle, for all `u` and `τ` in
`[0, 1]`, all weights `μ` with values in `[0, 1]` and `|μ'| ≤ X`, and all profiles `w` with
values in `[0, 1]` which vanish where `s ≥ s₂` and satisfy `-η ≤ s * w' s ≤ 0` for `s ≥ 0`. -/
theorem exists_forall_injOn_hybrid_family {c d s₁ : ℝ} (hcd : c < d) (hs₁ : 0 < s₁)
    {F : ℝ → ℝ × ℝ → E} {N : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ 1 (fun x : ℝ × ℝ × ℝ => F x.1 x.2) (Icc 0 1 ×ˢ (Icc 0 s₁ ×ˢ Icc c d)))
    (hN : ContDiffOn ℝ 1 N (Icc 0 s₁ ×ˢ Icc c d))
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c d, N (0, t) = F u (0, t))
    (hFinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (F u) (Icc 0 s₁ ×ˢ Icc c d))
    (hFd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc 0 s₁ ×ˢ Icc c d,
      Injective (fderivWithin ℝ (F u) (Icc 0 s₁ ×ˢ Icc c d) p))
    (hconv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c d, ∀ b ∈ Icc (0 : ℝ) 1, Injective
      ((1 - b) • fderivWithin ℝ (F u) (Icc 0 s₁ ×ˢ Icc c d) (0, t) +
        b • fderivWithin ℝ N (Icc 0 s₁ ×ˢ Icc c d) (0, t)))
    (X : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∃ s₂ : ℝ, 0 < s₂ ∧ s₂ ≤ s₁ ∧ ∀ (w μ : ℝ → ℝ) (τ : ℝ),
      ContDiff ℝ 1 w → ContDiff ℝ 1 μ → τ ∈ Icc (0 : ℝ) 1 → (∀ s, 0 ≤ w s ∧ w s ≤ 1) →
      (∀ t, 0 ≤ μ t ∧ μ t ≤ 1) → (∀ s, s₂ ≤ s → w s = 0) →
      (∀ s, 0 ≤ s → -η ≤ s * deriv w s ∧ s * deriv w s ≤ 0) → (∀ t, |deriv μ t| ≤ X) →
      ∀ u ∈ Icc (0 : ℝ) 1,
        InjOn (fun p : ℝ × ℝ => F u p + (τ * μ p.2 * w p.1) • (N p - F u p))
          (Icc 0 s₁ ×ˢ Icc c d) ∧
        ∀ p ∈ Icc 0 s₁ ×ˢ Icc c d, Injective (fderivWithin ℝ
          (fun p : ℝ × ℝ => F u p + (τ * μ p.2 * w p.1) • (N p - F u p))
          (Icc 0 s₁ ×ˢ Icc c d) p) := by
  set K₀ : Set (ℝ × ℝ) := Icc 0 s₁ ×ˢ Icc c d with hK₀
  set Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc c d with hQ
  set K : Set (ℝ × (ℝ × ℝ)) := Icc 0 s₁ ×ˢ Q with hK
  have hK₀u : UniqueDiffOn ℝ K₀ := (uniqueDiffOn_Icc hs₁).prod (uniqueDiffOn_Icc hcd)
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQv : Convex ℝ Q := (convex_Icc 0 1).prod (convex_Icc c d)
  have hQi : (interior Q).Nonempty := by
    rw [hQ, interior_prod_eq, interior_Icc, interior_Icc]
    exact (nonempty_Ioo.2 zero_lt_one).prod (nonempty_Ioo.2 hcd)
  have hKu : UniqueDiffOn ℝ K :=
    (uniqueDiffOn_Icc hs₁).prod ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hcd))
  have hmemK : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ K₀, ((p.1, (u, p.2)) : ℝ × (ℝ × ℝ)) ∈ K :=
    fun u hu p hp => ⟨hp.1, hu, hp.2⟩
  -- the maps with the parameter as a coordinate
  have hFt : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => F x.2.1 (x.1, x.2.2)) K := by
    have h1 : ContDiff ℝ 1 (fun x : ℝ × (ℝ × ℝ) => ((x.2.1, (x.1, x.2.2)) : ℝ × ℝ × ℝ)) := by
      fun_prop
    exact hF.comp h1.contDiffOn (fun x hx => ⟨hx.2.1, hx.1, hx.2.2⟩)
  have hNt : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => N (x.1, x.2.2)) K := by
    have h1 : ContDiff ℝ 1 (fun x : ℝ × (ℝ × ℝ) => ((x.1, x.2.2) : ℝ × ℝ)) := by fun_prop
    exact hN.comp h1.contDiffOn (fun x hx => ⟨hx.1, hx.2.2⟩)
  have hpr : ContDiff ℝ 1 (fun x : ℝ × (ℝ × ℝ) => x.2.1) := by fun_prop
  have hFhC : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => (x.2.1, F x.2.1 (x.1, x.2.2))) K :=
    hpr.contDiffOn.prodMk hFt
  have hNhC : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => (x.2.1, N (x.1, x.2.2))) K :=
    hpr.contDiffOn.prodMk hNt
  -- the slices of `F`
  have hFu : ∀ u ∈ Icc (0 : ℝ) 1, DifferentiableOn ℝ (F u) K₀ := by
    intro u hu
    have h1 : ContDiff ℝ 1 (fun q : ℝ × ℝ => ((u, q) : ℝ × ℝ × ℝ)) := by fun_prop
    exact (hF.comp h1.contDiffOn (fun q hq => ⟨hu, hq⟩)).differentiableOn one_ne_zero
  have hNd : DifferentiableOn ℝ N K₀ := hN.differentiableOn one_ne_zero
  -- the first component of the derivative
  have hfst : ∀ (P : ℝ × (ℝ × ℝ) → E), DifferentiableOn ℝ P K → ∀ x ∈ K, ∀ v,
      (fderivWithin ℝ (fun x : ℝ × (ℝ × ℝ) => (x.2.1, P x)) K x v).1 = v.2.1 := by
    intro P hP x hx v
    have h1 : HasFDerivWithinAt (fun x : ℝ × (ℝ × ℝ) => x.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) K x :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivWithinAt
    rw [(h1.prodMk (hP x hx).hasFDerivWithinAt).fderivWithin (hKu x hx)]
    rfl
  -- the derivative on the slices
  have hslice : ∀ (P : ℝ → ℝ × ℝ → E),
      DifferentiableOn ℝ (fun x : ℝ × (ℝ × ℝ) => P x.2.1 (x.1, x.2.2)) K →
      ∀ u ∈ Icc (0 : ℝ) 1, DifferentiableOn ℝ (P u) K₀ → ∀ p ∈ K₀, ∀ w,
      fderivWithin ℝ (fun x : ℝ × (ℝ × ℝ) => (x.2.1, P x.2.1 (x.1, x.2.2))) K (p.1, (u, p.2))
        (sliceIncl w) = (0, fderivWithin ℝ (P u) K₀ p w) := by
    intro P hP u hu hPu p hp w
    have hd : DifferentiableWithinAt ℝ (fun x : ℝ × (ℝ × ℝ) => (x.2.1, P x.2.1 (x.1, x.2.2))) K
        (p.1, (u, p.2)) :=
      (hpr.differentiable one_ne_zero).differentiableAt.differentiableWithinAt.prodMk
        (hP _ (hmemK u hu p hp))
    have h1 := fderivWithin_slice hs₁ hcd hu hp hd
    have h2 : HasFDerivWithinAt (fun q : ℝ × ℝ => ((u, P u q) : ℝ × E))
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (fderivWithin ℝ (P u) K₀ p)) K₀ p :=
      (hasFDerivWithinAt_const u p K₀).prodMk (hPu p hp).hasFDerivWithinAt
    rw [h2.fderivWithin (hK₀u p hp)] at h1
    have h3 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × E => L w) h1
    exact h3.symm
  obtain ⟨η, hη, s₂, hs₂, hs₂le, hW⟩ := exists_forall_injOn_hybrid hQc hQv hQi hs₁ hFhC hNhC
    (fun q hq => by
      show (q.1, N (0, q.2)) = (q.1, F q.1 (0, q.2))
      rw [h0 q.1 hq.1 q.2 hq.2])
    (by
      intro x hx x' hx' h
      have h' : ((x.2.1, F x.2.1 (x.1, x.2.2)) : ℝ × E) = (x'.2.1, F x'.2.1 (x'.1, x'.2.2)) := h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      rw [← h1] at h2
      have h3 := hFinj x.2.1 hx.2.1 (⟨hx.1, hx.2.2⟩ : (x.1, x.2.2) ∈ K₀)
        (⟨hx'.1, hx'.2.2⟩ : (x'.1, x'.2.2) ∈ K₀) h2
      exact Prod.ext (Prod.mk.inj h3).1 (Prod.ext h1 (Prod.mk.inj h3).2))
    (by
      intro x hx
      have hx₀ : ((x.1, x.2.2) : ℝ × ℝ) ∈ K₀ := ⟨hx.1, hx.2.2⟩
      exact injective_of_slice (hfst _ (hFt.differentiableOn one_ne_zero) x hx)
        (hslice F (hFt.differentiableOn one_ne_zero) x.2.1 hx.2.1 (hFu _ hx.2.1) _ hx₀)
        (hFd x.2.1 hx.2.1 _ hx₀))
    (by
      intro q hq b hb
      have hp : (((0 : ℝ), q.2) : ℝ × ℝ) ∈ K₀ := ⟨⟨le_rfl, hs₁.le⟩, hq.2⟩
      have hx : (((0 : ℝ), q) : ℝ × (ℝ × ℝ)) ∈ K := ⟨⟨le_rfl, hs₁.le⟩, hq⟩
      refine injective_of_slice (L := (1 - b) • fderivWithin ℝ (F q.1) K₀ (0, q.2) +
        b • fderivWithin ℝ N K₀ (0, q.2)) (fun v => ?_) (fun w => ?_) (hconv q.1 hq.1 q.2 hq.2 b hb)
      · have e1 := hfst _ (hFt.differentiableOn one_ne_zero) _ hx v
        have e2 := hfst _ (hNt.differentiableOn one_ne_zero) _ hx v
        simp only [add_apply, smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [e1, e2]
        ring
      · have e1 := hslice F (hFt.differentiableOn one_ne_zero) q.1 hq.1 (hFu _ hq.1) _ hp w
        have e2 := hslice (fun _ => N) (hNt.differentiableOn one_ne_zero) q.1 hq.1 hNd _ hp w
        simp only [add_apply, smul_apply]
        rw [e1, e2]
        ext <;> simp)
    X
  refine ⟨η, hη, s₂, hs₂, hs₂le, ?_⟩
  intro w μ τ hw hμ hτ hw01 hμ01 hwsupp hws hμX u hu
  -- the profile
  have hWd : ∀ x : ℝ × (ℝ × ℝ), HasFDerivAt (fun x : ℝ × (ℝ × ℝ) => τ * μ x.2.2 * w x.1)
      ((τ * μ x.2.2) • (deriv w x.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
        w x.1 • (τ • (deriv μ x.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) x := by
    intro x
    have h1 : HasFDerivAt (fun x : ℝ × (ℝ × ℝ) => w x.1)
        (deriv w x.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) x :=
      ((hw.differentiable one_ne_zero) x.1).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_fst
    have h2 : HasFDerivAt (fun x : ℝ × (ℝ × ℝ) => μ x.2.2)
        (deriv μ x.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
      ((hμ.differentiable one_ne_zero) x.2.2).hasDerivAt.comp_hasFDerivAt x
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    exact (h2.const_mul τ).mul h1
  have hWC : ContDiff ℝ 1 (fun x : ℝ × (ℝ × ℝ) => τ * μ x.2.2 * w x.1) := by fun_prop
  obtain ⟨hinj, himm⟩ := hW (fun x => τ * μ x.2.2 * w x.1) hWC.contDiffOn
    (fun x _ => ⟨mul_nonneg (mul_nonneg hτ.1 (hμ01 _).1) (hw01 _).1,
      mul_le_one₀ (mul_le_one₀ hτ.2 (hμ01 _).1 (hμ01 _).2) (hw01 _).1 (hw01 _).2⟩)
    (fun x _ hx => by rw [hwsupp _ hx, mul_zero])
    (fun x hx => by
      rw [(hWd x).hasFDerivWithinAt.fderivWithin (hKu x hx)]
      have hs := hws x.1 hx.1.1
      have h1 : 0 ≤ τ * μ x.2.2 := mul_nonneg hτ.1 (hμ01 _).1
      have h2 : τ * μ x.2.2 ≤ 1 := mul_le_one₀ hτ.2 (hμ01 _).1 (hμ01 _).2
      have hval : ((τ * μ x.2.2) • (deriv w x.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
          w x.1 • (τ • (deriv μ x.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) =
          τ * μ x.2.2 * deriv w x.1 := by
        simp
      rw [show (((1 : ℝ), (0 : ℝ × ℝ)) : ℝ × (ℝ × ℝ)) = ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) from rfl,
        hval]
      constructor
      · nlinarith [mul_nonneg h1 (neg_nonneg.2 hs.2), mul_nonneg (sub_nonneg.2 h2)
          (neg_nonneg.2 hs.2)]
      · nlinarith [mul_nonneg h1 (neg_nonneg.2 hs.2)])
    (fun x hx y => by
      rw [(hWd x).hasFDerivWithinAt.fderivWithin (hKu x hx)]
      have hval : ((τ * μ x.2.2) • (deriv w x.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
          w x.1 • (τ • (deriv μ x.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) ((0 : ℝ), y) =
          w x.1 * (τ * (deriv μ x.2.2 * y.2)) := by
        simp
      rw [hval]
      have h1 : |w x.1| ≤ 1 := abs_le.2 ⟨by linarith [(hw01 x.1).1], (hw01 x.1).2⟩
      have h2 : |τ| ≤ 1 := abs_le.2 ⟨by linarith [hτ.1], hτ.2⟩
      have h3 : |y.2| ≤ ‖y‖ := norm_snd_le y
      have h4 := hμX x.2.2
      have hX0 : 0 ≤ X := (abs_nonneg _).trans h4
      rw [abs_mul, abs_mul, abs_mul]
      calc |w x.1| * (|τ| * (|deriv μ x.2.2| * |y.2|)) ≤ 1 * (1 * (X * ‖y‖)) := by gcongr
        _ = X * ‖y‖ := by ring)
  -- the slices of the hybrid
  have hHeq : ∀ q : ℝ × ℝ,
      (fun x : ℝ × (ℝ × ℝ) => ((x.2.1, F x.2.1 (x.1, x.2.2)) : ℝ × E) +
        (τ * μ x.2.2 * w x.1) • (((x.2.1, N (x.1, x.2.2)) : ℝ × E) -
          (x.2.1, F x.2.1 (x.1, x.2.2)))) (q.1, (u, q.2)) =
      (u, F u q + (τ * μ q.2 * w q.1) • (N q - F u q)) := by
    intro q
    ext <;> simp
  constructor
  · intro p hp p' hp' h
    have h1 := hinj (hmemK u hu p hp) (hmemK u hu p' hp') (by
      rw [hHeq p, hHeq p']
      exact congrArg (Prod.mk u) h)
    exact Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj (Prod.mk.inj h1).2).2
  · intro p hp
    have hdiffH : DifferentiableWithinAt ℝ
        (fun p : ℝ × ℝ => F u p + (τ * μ p.2 * w p.1) • (N p - F u p)) K₀ p := by
      have hprof : Differentiable ℝ (fun p : ℝ × ℝ => τ * μ p.2 * w p.1) := by
        have : ContDiff ℝ 1 (fun p : ℝ × ℝ => τ * μ p.2 * w p.1) := by fun_prop
        exact this.differentiable one_ne_zero
      exact (hFu u hu p hp).add ((hprof p).differentiableWithinAt.smul
        ((hNd p hp).sub (hFu u hu p hp)))
    have hd : DifferentiableWithinAt ℝ
        (fun x : ℝ × (ℝ × ℝ) => ((x.2.1, F x.2.1 (x.1, x.2.2)) : ℝ × E) +
          (τ * μ x.2.2 * w x.1) • (((x.2.1, N (x.1, x.2.2)) : ℝ × E) -
            (x.2.1, F x.2.1 (x.1, x.2.2)))) K (p.1, (u, p.2)) :=
      ((hFhC.differentiableOn one_ne_zero) _ (hmemK u hu p hp)).add
        (((hWC.differentiable one_ne_zero) _).differentiableWithinAt.smul
          (((hNhC.differentiableOn one_ne_zero) _ (hmemK u hu p hp)).sub
            ((hFhC.differentiableOn one_ne_zero) _ (hmemK u hu p hp))))
    have h1 := fderivWithin_slice hs₁ hcd hu hp hd
    have h2 : HasFDerivWithinAt (fun q : ℝ × ℝ =>
        ((u, F u q + (τ * μ q.2 * w q.1) • (N q - F u q)) : ℝ × E))
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (fderivWithin ℝ
          (fun p : ℝ × ℝ => F u p + (τ * μ p.2 * w p.1) • (N p - F u p)) K₀ p)) K₀ p :=
      (hasFDerivWithinAt_const u p K₀).prodMk hdiffH.hasFDerivWithinAt
    have h3 : (fun q : ℝ × ℝ => (fun x : ℝ × (ℝ × ℝ) => ((x.2.1, F x.2.1 (x.1, x.2.2)) : ℝ × E) +
        (τ * μ x.2.2 * w x.1) • (((x.2.1, N (x.1, x.2.2)) : ℝ × E) -
          (x.2.1, F x.2.1 (x.1, x.2.2)))) (q.1, (u, q.2))) =
        fun q : ℝ × ℝ => ((u, F u q + (τ * μ q.2 * w q.1) • (N q - F u q)) : ℝ × E) :=
      funext hHeq
    rw [h3, h2.fderivWithin (hK₀u p hp)] at h1
    have hcomp : Injective ((fderivWithin ℝ
        (fun x : ℝ × (ℝ × ℝ) => ((x.2.1, F x.2.1 (x.1, x.2.2)) : ℝ × E) +
          (τ * μ x.2.2 * w x.1) • (((x.2.1, N (x.1, x.2.2)) : ℝ × E) -
            (x.2.1, F x.2.1 (x.1, x.2.2)))) K (p.1, (u, p.2))).comp sliceIncl) :=
      (himm _ (hmemK u hu p hp)).comp injective_sliceIncl
    rw [← h1] at hcomp
    intro v v' hvv
    exact hcomp (Prod.ext rfl hvv)

end HybridBand
