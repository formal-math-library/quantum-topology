import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Second derivatives at critical points

Calculus lemmas about the second derivative `fderiv ℝ (fderiv ℝ f) x` of a real function on a
normed space, used for non-degenerate critical points.

* `SecondDerivative.fderiv_fderiv_comp`: at a critical point of `g`, the second derivative of
  `g ∘ ψ` is the second derivative of `g` transported by the derivative of `ψ`.
* `SecondDerivative.nondegenerate_comp_iff`: non-degenerate critical points are preserved by
  local diffeomorphisms.
* `SecondDerivative.fderiv_fderiv_bilin_self`: the second derivative of `v ↦ B v v` is
  `B + B.flip`.
* `SecondDerivative.eventually_fderiv_ne_zero`: a non-degenerate critical point is isolated
  among the critical points.
* `SecondDerivative.fderivWithin_fderivWithin_eq`: first and second derivatives within a set with
  unique differentials, for a function that agrees near a point with a `C²` function.
* `SecondDerivative.fderiv_fderiv_real`: the second derivative of a function of one variable.
* `SecondDerivative.fderiv_half_norm_sq`, `SecondDerivative.fderiv_fderiv_half_norm_sq`: the
  derivatives of `z ↦ (c + ‖z‖²) / 2` on a real inner product space.
-/

open Filter Topology

namespace SecondDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Chain rule for the second derivative at a critical point: if the derivative of `g` vanishes
at `ψ p`, then `D² (g ∘ ψ) (p) (u, v) = D² g (ψ p) (Dψ u, Dψ v)`. -/
theorem fderiv_fderiv_comp {g : F → ℝ} {ψ : E → F} {p : E}
    (hψ : ContDiffAt ℝ 2 ψ p) (hg : ContDiffAt ℝ 2 g (ψ p)) (h0 : fderiv ℝ g (ψ p) = 0)
    (u v : E) :
    fderiv ℝ (fderiv ℝ (g ∘ ψ)) p u v =
      fderiv ℝ (fderiv ℝ g) (ψ p) (fderiv ℝ ψ p u) (fderiv ℝ ψ p v) := by
  have hψ1 : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ ψ y := by
    filter_upwards [hψ.eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  have hg1 : ∀ᶠ z in 𝓝 (ψ p), DifferentiableAt ℝ g z := by
    filter_upwards [hg.eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  have hg1' : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ g (ψ y) := hψ.continuousAt.eventually hg1
  have heq : fderiv ℝ (g ∘ ψ) =ᶠ[𝓝 p] fun y => (fderiv ℝ g (ψ y)).comp (fderiv ℝ ψ y) := by
    filter_upwards [hψ1, hg1'] with y hy hy'
    exact fderiv_comp y hy' hy
  rw [heq.fderiv_eq]
  have hA : HasFDerivAt (fun y => fderiv ℝ g (ψ y))
      ((fderiv ℝ (fderiv ℝ g) (ψ p)).comp (fderiv ℝ ψ p)) p := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ g) (ψ p) :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact h1.hasFDerivAt.comp p (hψ.differentiableAt (by norm_num)).hasFDerivAt
  have hL : HasFDerivAt (fun y => fderiv ℝ ψ y) (fderiv ℝ (fderiv ℝ ψ) p) p :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have := (hA.clm_comp hL).fderiv
  rw [this, h0]
  simp

/-- Non-degenerate critical points are preserved by local diffeomorphisms of normed spaces: if
`ψ` is of class `C²` at `p` and has a local inverse `χ` that is differentiable at `ψ p`, then
`p` is a non-degenerate critical point of `g ∘ ψ` if and only if `ψ p` is one of `g`. -/
theorem nondegenerate_comp_iff {g : F → ℝ} {ψ : E → F} {χ : F → E} {p : E}
    (hψ : ContDiffAt ℝ 2 ψ p) (hχ : DifferentiableAt ℝ χ (ψ p)) (hg : ContDiffAt ℝ 2 g (ψ p))
    (h1 : χ ∘ ψ =ᶠ[𝓝 p] id) (h2 : ψ ∘ χ =ᶠ[𝓝 (ψ p)] id) :
    (fderiv ℝ (g ∘ ψ) p = 0 ∧
        ∀ u : E, u ≠ 0 → ∃ v : E, fderiv ℝ (fderiv ℝ (g ∘ ψ)) p u v ≠ 0) ↔
      (fderiv ℝ g (ψ p) = 0 ∧
        ∀ u : F, u ≠ 0 → ∃ v : F, fderiv ℝ (fderiv ℝ g) (ψ p) u v ≠ 0) := by
  have hψd : DifferentiableAt ℝ ψ p := hψ.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g (ψ p) := hg.differentiableAt (by norm_num)
  have hχp : χ (ψ p) = p := h1.self_of_nhds
  -- the derivatives of `ψ` and `χ` are inverse to each other
  have hBA : ∀ u, fderiv ℝ χ (ψ p) (fderiv ℝ ψ p u) = u := by
    intro u
    have h := h1.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp p hχ hψd, fderiv_id] at h
    exact congrArg (fun L : E →L[ℝ] E => L u) h
  have hAB : ∀ w, fderiv ℝ ψ p (fderiv ℝ χ (ψ p) w) = w := by
    intro w
    have h := h2.fderiv_eq (𝕜 := ℝ)
    have hψd' : DifferentiableAt ℝ ψ (χ (ψ p)) := by rw [hχp]; exact hψd
    rw [fderiv_comp (ψ p) hψd' hχ, fderiv_id, hχp] at h
    exact congrArg (fun L : F →L[ℝ] F => L w) h
  have hcomp : fderiv ℝ (g ∘ ψ) p = (fderiv ℝ g (ψ p)).comp (fderiv ℝ ψ p) :=
    fderiv_comp p hgd hψd
  have hcrit : fderiv ℝ (g ∘ ψ) p = 0 ↔ fderiv ℝ g (ψ p) = 0 := by
    rw [hcomp]
    constructor
    · intro h
      ext w
      have := congrArg (fun L : E →L[ℝ] ℝ => L (fderiv ℝ χ (ψ p) w)) h
      simpa [hAB] using this
    · intro h
      rw [h, ContinuousLinearMap.zero_comp]
  rw [hcrit]
  refine and_congr_right fun h0 => ?_
  constructor
  · intro h u hu
    have hu' : fderiv ℝ χ (ψ p) u ≠ 0 := fun h' => hu (by rw [← hAB u, h', map_zero])
    obtain ⟨v, hv⟩ := h _ hu'
    rw [fderiv_fderiv_comp hψ hg h0, hAB] at hv
    exact ⟨_, hv⟩
  · intro h u hu
    have hu' : fderiv ℝ ψ p u ≠ 0 := fun h' => hu (by rw [← hBA u, h', map_zero])
    obtain ⟨w, hw⟩ := h _ hu'
    refine ⟨fderiv ℝ χ (ψ p) w, ?_⟩
    rw [fderiv_fderiv_comp hψ hg h0, hAB]
    exact hw

/-- The derivative of the quadratic function `v ↦ B v v` at `x` is `v ↦ B x v + B v x`. -/
theorem hasFDerivAt_bilin_self (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun v => B v v) (B x + B.flip x) x := by
  have h : HasFDerivAt (fun v => B v v) (B.precompR E x (ContinuousLinearMap.id ℝ E) +
      B.precompL E (ContinuousLinearMap.id ℝ E) x) x :=
    B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
  refine h.congr_fderiv ?_
  ext v
  simp

/-- The derivative of the quadratic function `v ↦ B v v`. -/
theorem fderiv_bilin_self (B : E →L[ℝ] E →L[ℝ] ℝ) :
    fderiv ℝ (fun v => B v v) = fun x => (B + B.flip) x := by
  funext x
  exact (hasFDerivAt_bilin_self B x).fderiv

/-- The second derivative of the quadratic function `v ↦ B v v` is `B + B.flip`. -/
theorem fderiv_fderiv_bilin_self (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (fun v => B v v)) x = B + B.flip := by
  rw [fderiv_bilin_self]
  exact (B + B.flip).fderiv

/-- A non-degenerate critical point of a `C²` function on a finite-dimensional space is isolated
among the critical points. -/
theorem eventually_fderiv_ne_zero [FiniteDimensional ℝ E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (h0 : fderiv ℝ f x = 0)
    (hnd : ∀ u : E, u ≠ 0 → ∃ v : E, fderiv ℝ (fderiv ℝ f) x u v ≠ 0) :
    ∀ᶠ y in 𝓝[≠] x, fderiv ℝ f y ≠ 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set A : E →L[ℝ] (E →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ f) x with hA
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hne
    obtain ⟨v, hv⟩ := hnd u hne
    exact hv (by rw [hu]; rfl)
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  have hbij : Function.Bijective A :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f := A.toLinearMap)).1
      hinj⟩
  let A' : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
    (LinearEquiv.ofBijective A.toLinearMap hbij).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (fderiv ℝ f) (A' : E →L[ℝ] (E →L[ℝ] ℝ)) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
    have hA' : (A' : E →L[ℝ] (E →L[ℝ] ℝ)) = A := by ext u v; rfl
    rw [hA']
    exact h1.hasStrictFDerivAt (by norm_num)
  have hx : x ∈ (hstrict.toOpenPartialHomeomorph (fderiv ℝ f)).source :=
    hstrict.mem_toOpenPartialHomeomorph_source
  have hmem : (hstrict.toOpenPartialHomeomorph (fderiv ℝ f)).source ∈ 𝓝 x :=
    (hstrict.toOpenPartialHomeomorph (fderiv ℝ f)).open_source.mem_nhds hx
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with y hy hne h
  apply hne
  apply (hstrict.toOpenPartialHomeomorph (fderiv ℝ f)).injOn hy hx
  rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe, h, h0]

/-- Derivatives within a set with unique differentials of a function that agrees, near a point
of the set, with a function of class `C²`: the first and the second derivative within the set
are those of the `C²` function. -/
theorem fderivWithin_fderivWithin_eq {s : Set E} (hs : UniqueDiffOn ℝ s)
    {g g' : E → ℝ} {p : E} (hp : p ∈ s) (hg' : ContDiffAt ℝ 2 g' p)
    (h : g =ᶠ[𝓝[s] p] g') :
    fderivWithin ℝ g s p = fderiv ℝ g' p ∧
      fderivWithin ℝ (fderivWithin ℝ g s) s p = fderiv ℝ (fderiv ℝ g') p := by
  have hdiff : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ g' y := by
    filter_upwards [hg'.eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  have key : ∀ᶠ y in 𝓝[s] p, fderivWithin ℝ g s y = fderiv ℝ g' y := by
    have h1 : ∀ᶠ y in 𝓝[s] p, g =ᶠ[𝓝[s] y] g' := eventually_eventually_nhdsWithin.2 h
    filter_upwards [h1, nhdsWithin_le_nhds hdiff, self_mem_nhdsWithin] with y hy hy' hys
    rw [hy.fderivWithin_eq (hy.self_of_nhdsWithin hys), hy'.fderivWithin (hs y hys)]
  have key0 : fderivWithin ℝ g s p = fderiv ℝ g' p := key.self_of_nhdsWithin hp
  refine ⟨key0, ?_⟩
  have key' : fderivWithin ℝ g s =ᶠ[𝓝[s] p] fderiv ℝ g' := key
  rw [key'.fderivWithin_eq key0]
  exact ((hg'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).fderivWithin
    (hs p hp)

/-- The second derivative of a function of one real variable, as a bilinear form:
`D² f (x) (u, v) = u v f'' (x)`. -/
theorem fderiv_fderiv_real (f : ℝ → ℝ) (x u v : ℝ) :
    fderiv ℝ (fderiv ℝ f) x u v = u * v * deriv (deriv f) x := by
  have h : fderiv ℝ f = (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)) ∘ deriv f := by
    funext y
    exact (toSpanSingleton_deriv (f := f) (x := y)).symm
  rw [h, ContinuousLinearEquiv.comp_fderiv]
  change (ContinuousLinearMap.toSpanSingleton ℝ (fderiv ℝ (deriv f) x u)) v = _
  simp [ContinuousLinearMap.toSpanSingleton_apply, fderiv_eq_smul_deriv]
  ring

section Inner

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The function `z ↦ (c + ‖z‖²) / 2` on a real inner product space is smooth. -/
theorem contDiff_half_norm_sq (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : G => (c + ‖z‖ ^ 2) / 2) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2

/-- The derivative of `z ↦ (c + ‖z‖²) / 2` at `z` is the inner product with `z`. -/
theorem fderiv_half_norm_sq (c : ℝ) :
    fderiv ℝ (fun z : G => (c + ‖z‖ ^ 2) / 2) = fun z => innerSL ℝ z := by
  funext z
  have h : HasFDerivAt (fun z : G => (c + ‖z‖ ^ 2) / 2) ((2 : ℝ)⁻¹ • (2 • innerSL ℝ z)) z := by
    have h1 := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add c).const_mul (2 : ℝ)⁻¹
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [div_eq_inv_mul]
  rw [h.fderiv]
  ext w
  simp

/-- The second derivative of `z ↦ (c + ‖z‖²) / 2` is the inner product. -/
theorem fderiv_fderiv_half_norm_sq (c : ℝ) (z : G) :
    fderiv ℝ (fderiv ℝ (fun z : G => (c + ‖z‖ ^ 2) / 2)) z = innerSL ℝ := by
  rw [fderiv_half_norm_sq]
  exact (innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).fderiv

end Inner

end SecondDerivative
