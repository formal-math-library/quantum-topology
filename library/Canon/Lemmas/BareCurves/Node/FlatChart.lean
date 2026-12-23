/-
Lemmas only: flat coordinates near a threefold.
-/
import Canon.Lemmas.BareCurves.HolomorphicCoordinate
import Canon.Lemmas.BareCurves.Node.Sheets
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Flat coordinates

In flat coordinates the threefold is `ℝ³`, and they stay flat after real linear changes.  The
coordinates of a curve are holomorphic functions on it.

## Main results

* `BareCurves.exists_continuousLinearEquiv`: real linear changes of coordinates.
* `BareCurves.IsFlatChart.affine`: flat coordinates after such a change.
* `BareCurves.IsFlatChart.eventually_exists_eq`: all near values are taken.
* `BareCurves.IsFlatChart.exists_hasDerivAt`: the velocity of a moving point.
* `BareCurves.IsFlatChart.isHolomorphicFunctionOn`: the coordinates of a curve.
-/

open Filter Manifold Metric Set SkeinCount Topology
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- Independent real vectors are independent over the complex numbers. -/
theorem linearIndependent_complex {b : Fin 3 → Fin 3 → ℂ} (hb : ∀ k j, (b k j).im = 0)
    (h : LinearIndependent ℝ b) : LinearIndependent ℂ b := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg k
  have h1 (j : Fin 3) : ∑ k, g k * b k j = 0 := by simpa using congrFun hg j
  have h2 := h (fun k => (g k).re) (funext fun j => by
    apply Complex.ext
    · simpa [hb] using congrArg Complex.re (h1 j)
    · simp [hb]) k
  have h3 := h (fun k => (g k).im) (funext fun j => by
    apply Complex.ext
    · simpa [hb] using congrArg Complex.im (h1 j)
    · simp [hb]) k
  exact Complex.ext h2 h3

/-- Real linear changes of coordinates. -/
theorem exists_continuousLinearEquiv {b b' : Fin 3 → Fin 3 → ℂ} (hb : ∀ k j, (b k j).im = 0)
    (hb' : ∀ k j, (b' k j).im = 0) (h : LinearIndependent ℝ b) (h' : LinearIndependent ℝ b') :
    ∃ L : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ),
      (∀ z, (∀ j, (L z j).im = 0) ↔ ∀ j, (z j).im = 0) ∧ ∀ k, L (b k) = b' k := by
  let B := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_complex hb h) (by simp)
  let B' := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_complex hb' h') (by simp)
  have hB (k) : B k = b k := by simp [B]
  have hB' (k) : B' k = b' k := by simp [B']
  let L := (B.equiv B' (Equiv.refl _)).toContinuousLinearEquiv
  have hL (k) : L (b k) = b' k := by
    rw [← hB, ← hB']
    exact B.equiv_apply k B' _
  have hstar (z : Fin 3 → ℂ) : L (star z) = star (L z) := by
    have h1 {b : Fin 3 → Fin 3 → ℂ} (hb : ∀ k j, (b k j).im = 0) (k : Fin 3) : star (b k) = b k :=
      funext fun j => Complex.conj_eq_iff_im.2 (hb k j)
    have h2 : z = ∑ k, B.repr z k • b k := by simpa only [hB] using (B.sum_repr z).symm
    generalize B.repr z = f at h2
    rw [h2]
    simp only [star_sum, star_smul, map_sum, map_smul, h1 hb, h1 hb', hL]
  have hi (z : Fin 3 → ℂ) : (∀ j, (z j).im = 0) ↔ star z = z := by
    simp [funext_iff, Complex.conj_eq_iff_im]
  refine ⟨L, fun z => ?_, hL⟩
  rw [hi, hi, ← hstar, L.injective.eq_iff]

/-- Vectors that are independent modulo the real vectors have independent imaginary parts. -/
theorem linearIndependent_im {r : Fin 3 → Fin 3 → ℂ} {V W : Fin 3 → ℂ} (hr : ∀ k j, (r k j).im = 0)
    (hr' : LinearIndependent ℝ r)
    (h : LinearIndependent ℝ ![Complex.I • V, V, r 0, r 1, r 2, W]) :
    LinearIndependent ℝ ![(fun j => ((V j).re : ℂ) : Fin 3 → ℂ), fun j => ((V j).im : ℂ),
      fun j => ((W j).im : ℂ)] := by
  obtain ⟨L, hL, hLr⟩ := exists_continuousLinearEquiv (b' := fun k => Pi.single k 1) hr (by
    intro k j
    rw [Pi.single_apply]
    split_ifs <;> simp) hr' (by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    simpa [Pi.single_apply] using congrFun hg k)
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  set Z : Fin 3 → ℂ := g 0 • Complex.I • V + g 1 • V + g 2 • W with hZ
  have h1 (j) : (Z j).im = 0 := by
    have h2 := congrArg Complex.re (congrFun hg j)
    simp only [Fin.sum_univ_three] at h2
    simpa [hZ] using h2
  have h3 : Z = ∑ k, (L Z k).re • r k := L.injective (funext fun j => by
    have h4 : ((L Z j).re : ℂ) = L Z j := Complex.ext rfl ((hL Z).2 h1 j).symm
    simp only [map_sum, ← Complex.coe_smul, map_smul, hLr]
    simpa [Pi.single_apply] using h4.symm)
  have h4 := h ![g 0, g 1, -(L Z 0).re, -(L Z 1).re, -(L Z 2).re, g 2] (by
    rw [Fin.sum_univ_three] at h3
    rw [Fin.sum_univ_six]
    change g 0 • Complex.I • V + g 1 • V + -(L Z 0).re • r 0 + -(L Z 1).re • r 1 +
      -(L Z 2).re • r 2 + g 2 • W = 0
    linear_combination (norm := module) hZ.symm.trans h3)
  intro k
  fin_cases k
  exacts [h4 0, h4 1, h4 5]

/-- A complex linear map is onto if its values contain a basis. -/
theorem surjective_of_linearIndependent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E →L[ℝ] Fin 3 → ℂ} {J : E → E} (hJ : ∀ v, D (J v) = Complex.I • D v) {v : Fin 3 → E}
    (hv : LinearIndependent ℂ fun k => D (v k)) : Function.Surjective D := by
  intro z
  let B := basisOfLinearIndependentOfCardEqFinrank hv (by simp)
  have hB (k) : B k = D (v k) := by simp [B]
  refine ⟨∑ k, ((B.repr z k).re • v k + (B.repr z k).im • J (v k)), ?_⟩
  nth_rw 3 [← B.sum_repr z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, map_smul, map_smul, hJ, hB]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc, ← add_mul, Complex.re_add_im]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {D : E →L[ℝ] Fin 3 → ℂ}

/-- The derivatives of changed coordinates. -/
theorem hasMFDerivAt_affine {f : X → Fin 3 → ℂ} {x : X}
    (hf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) f x D) (L : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ))
    (c : Fin 3 → ℂ) : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (fun x => L (f x - c)) x
      (((L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)).restrictScalars ℝ).comp D) := by
  have h1 : HasFDerivAt (fun z : Fin 3 → ℂ => L (z - c))
      ((L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)).restrictScalars ℝ) (f x) :=
    ((L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)).restrictScalars ℝ).hasFDerivAt.comp (f x)
      ((hasFDerivAt_id (f x)).sub_const c)
  exact h1.hasMFDerivAt.comp x hf

/-- The derivatives of the coordinates of a map. -/
theorem partialDeriv_apply {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {u : S → X} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {f : X → Fin 3 → ℂ} {p : S}
    (hf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) f (u p) D) (j : Fin 3) (k : Fin 2) :
    partialDeriv (fun q => f (u q) j) k p =
      D (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single k (1 : ℝ))) j := by
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) j).hasMFDerivAt.comp p
    (hf.comp p (hu.mdifferentiable (by simp) p).hasMFDerivAt)
  exact DFunLike.congr_fun h1.mfderiv _

namespace IsFlatChart

variable (h : IsFlatChart J' i φ U)
include h

theorem contMDiffAt {t : ℝ} {x : X} (hx : (t, x) ∈ U) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ (φ t) x :=
  ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)).comp x
    (contMDiffAt_const.prodMk contMDiffAt_id) :)

/-- The derivatives of flat coordinates are injective and complex linear. -/
theorem exists_hasMFDerivAt {t : ℝ} {x : X} (hx : (t, x) ∈ U) :
    ∃ D : E →L[ℝ] Fin 3 → ℂ, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) x D ∧
      Function.Injective D ∧ ∀ v : E, D (J' t x v) = Complex.I • D v :=
  ⟨_, ((h.contMDiffAt hx).mdifferentiableAt (by simp)).hasMFDerivAt, h.injective_mfderiv _ hx,
    h.mfderiv_structure _ hx⟩

/-- Linear changes of flat coordinates. -/
theorem affine {L : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ)}
    (hL : ∀ z, (∀ j, (L z j).im = 0) ↔ ∀ j, (z j).im = 0) {c : Fin 3 → ℂ}
    (hc : ∀ j, (c j).im = 0) : IsFlatChart J' i (fun t x => L (φ t x - c)) U := by
  have hA : ContDiff ℝ ∞ fun z : Fin 3 → ℂ => L (z - c) :=
    ((L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)).restrictScalars ℝ).contDiff.comp
      (contDiff_id.sub contDiff_const)
  refine ⟨h.isOpen, hA.contMDiff.comp_contMDiffOn h.contMDiffOn, fun t x hx y hy hxy =>
    h.injOn t hx hy (sub_left_injective (L.injective hxy)), fun q hq => ?_, fun q hq => ?_,
      fun q hq v => ?_⟩
  · rw [h.mem_range_iff q hq, hL]
    simp [hc]
  · obtain ⟨D, hD, hDi, -⟩ := h.exists_hasMFDerivAt hq
    rw [(hasMFDerivAt_affine hD L c).mfderiv]
    exact L.injective.comp hDi
  · obtain ⟨D, hD, -, hDJ⟩ := h.exists_hasMFDerivAt hq
    rw [(hasMFDerivAt_affine hD L c).mfderiv]
    exact (congrArg L (hDJ v)).trans (map_smul L _ _)

/-- Where the derivative is onto, all near values are taken. -/
theorem eventually_exists_eq {t : ℝ} {x : X} (hx : (t, x) ∈ U)
    (hD : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) x D) (hs : Function.Surjective D) :
    ∀ᶠ z in 𝓝 (φ t x), ∃ y, (t, y) ∈ U ∧ φ t y = z := by
  have hE : FiniteDimensional ℝ E :=
    .of_injective D.toLinearMap (hD.mfderiv ▸ h.injective_mfderiv _ hx)
  have := FiniteDimensional.complete ℝ E
  set e := extChartAt 𝓘(ℝ, E) x
  have h1 : ContDiffAt ℝ ∞ (φ t ∘ e.symm) (e x) := by
    have h2 := (contMDiffAt_iff.1 (h.contMDiffAt hx)).2
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h2
    exact h2
  have h2 : HasFDerivAt (φ t ∘ e.symm) D (e x) := by
    have h3 : HasFDerivWithinAt (φ t ∘ e.symm) D (range 𝓘(ℝ, E)) (e x) := hD.2
    rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h3
  have h3 := (h1.hasStrictFDerivAt' h2 (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hs)
  have h4 : (φ t ∘ e.symm) (e x) = φ t x := congrArg (φ t) (extChartAt_to_inv x)
  rw [← h4, ← h3, eventually_map]
  have h5 : ContinuousAt (fun y => (t, e.symm y)) (e x) :=
    continuousAt_const.prodMk (continuousAt_extChartAt_symm x)
  have h6 : (t, e.symm (e x)) ∈ U := by rwa [show e.symm (e x) = x from extChartAt_to_inv x]
  filter_upwards [h5.eventually (h.isOpen.mem_nhds h6)] with y hy using ⟨_, hy, rfl⟩

/-- The velocity of a moving point in coordinates that move, too. -/
theorem exists_hasDerivAt {t : ℝ} {x : X} (hx : (t, x) ∈ U)
    (hD : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) x D) : ∃ a : Fin 3 → ℂ, ∀ c : ℝ → X,
    c t = x → MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t →
      HasDerivAt (fun s => φ s (c s)) (a + D (velocity E c t)) t := by
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ × E →L[ℝ] Fin 3 → ℂ, HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      𝓘(ℝ, Fin 3 → ℂ) (fun q : ℝ × X => φ q.1 q.2) (t, x) D' :=
    ⟨_, ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt
      (by simp)).hasMFDerivAt⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) x
      (D'.comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) :=
    hD'.comp x ((hasMFDerivAt_const t x).prodMk (hasMFDerivAt_id x))
  refine ⟨D' (1, 0), fun c hc hd => ?_⟩
  subst hc
  obtain ⟨V, hV⟩ : ∃ V : ℝ →L[ℝ] E, V = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t := ⟨_, rfl⟩
  have h2 : HasFDerivAt (fun s => φ s (c s)) (D'.comp ((ContinuousLinearMap.id ℝ ℝ).prod V)) t := by
    rw [hV]
    exact (hD'.comp t ((hasMFDerivAt_id t).prodMk hd.hasMFDerivAt)).hasFDerivAt
  refine h2.hasDerivAt.congr_deriv ?_
  have h3 : V 1 = velocity E c t := congrArg (fun V : ℝ →L[ℝ] E => V 1) hV
  have h4 : D (V 1) = D' (0, V 1) :=
    DFunLike.congr_fun (show D = _ from hasMFDerivAt_unique hD h1) (V 1)
  rw [← h3, h4]
  change D' (1, V 1) = _
  rw [← map_add]
  simp

/-- The derivatives of the threefold are real in flat coordinates. -/
theorem im_apply_mfderiv [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {t : ℝ}
    {m : M} (hm : (t, i m) ∈ U)
    (hD : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (i m) D)
    (hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) i m) (v : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    (D (mfderiv (𝓡 3) 𝓘(ℝ, E) i m v) j).im = 0 := by
  have h1 := (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 3 => ℂ) j)).hasMFDerivAt.comp m (hD.comp m hi.hasMFDerivAt)
  have h2 : ∀ᶠ m' in 𝓝 m, (t, i m') ∈ U :=
    (continuousAt_const.prodMk hi.continuousAt).eventually (h.isOpen.mem_nhds hm)
  have h3 := h1.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ)) (by
    filter_upwards [h2] with m' hm'
    exact ((h.mem_range_iff _ hm').1 ⟨m', rfl⟩ j).symm)
  exact DFunLike.congr_fun (hasMFDerivAt_unique h3 (hasMFDerivAt_const (0 : ℝ) m)) v

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X}
  (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
include hu

/-- The coordinates of a curve are holomorphic. -/
theorem isHolomorphicFunctionOn {t : ℝ} (hJ : ∀ p,
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ)) =
        J' t (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ)))) (j : Fin 3) :
    IsHolomorphicFunctionOn (fun q => φ t (u q) j) {q | (t, u q) ∈ U} := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) j).contMDiff.contMDiffAt
      (n := ∞)).comp q ((h.contMDiffAt hq).comp q (hu q))).contMDiffWithinAt
  · obtain ⟨D, hD, -, hDJ⟩ := h.exists_hasMFDerivAt hq
    rw [partialDeriv_apply hu hD, partialDeriv_apply hu hD, hJ]
    exact congrFun (hDJ _) j

end IsFlatChart

end BareCurves
