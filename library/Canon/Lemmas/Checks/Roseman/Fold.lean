/-
Folded spheres: projections `(x, y, z k(x, y))` of the unit sphere.
-/
import Canon.Lemmas.Checks.Roseman.Spheres
import Canon.Lemmas.SurfaceKnot.Parametrisation

/-!
# Folded spheres

A sphere of a surface-knot whose projection is `(x, y, z) ↦ (x, y, z k(x, y))` is folded along the
circle `z = 0`.  It has double points over the zeros of `k` in the open unit disc and branch points
over those on the unit circle.

## Main definitions

* `Checks.Roseman.foldMap`: the map of three-space.
* `Checks.Roseman.foldNormal`: its normal on the unit sphere.

## Main results

* `Checks.Roseman.IsSpheres.isWhitneyUmbrella`: the branch points are Whitney umbrellas.
-/

noncomputable section

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter SurfaceKnot Module

namespace Checks.Roseman

/-! ### Second derivatives -/

/-- A second derivative of a function on the plane. -/
def second (φ : E2 → ℝ) (z v w : E2) : ℝ := fderiv ℝ (fun y => fderiv ℝ φ y w) z v

/-- The second derivatives at a point depend only on the values near this point. -/
theorem second_congr {φ ψ : E2 → ℝ} {z : E2} (h : φ =ᶠ[𝓝 z] ψ) (v w : E2) :
    second φ z v w = second ψ z v w := by
  have : (fun y => fderiv ℝ φ y w) =ᶠ[𝓝 z] fun y => fderiv ℝ ψ y w :=
    (h.fderiv (𝕜 := ℝ)).mono fun y hy => by simp only [hy]
  rw [second, this.fderiv_eq, second]

/-- A smooth function is differentiable near a point. -/
theorem eventually_differentiableAt {φ : E2 → ℝ} {z : E2} (hφ : ContDiffAt ℝ ∞ φ z) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ φ y :=
  ((hφ.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h =>
    h.differentiableAt one_ne_zero

/-- The derivatives of a smooth function are differentiable. -/
theorem differentiableAt_fderiv_apply {φ : E2 → ℝ} {z : E2} (hφ : ContDiffAt ℝ ∞ φ z) (w : E2) :
    DifferentiableAt ℝ (fun y => fderiv ℝ φ y w) z :=
  ((hφ.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
    contDiffAt_const).differentiableAt one_ne_zero

/-- Second derivatives of a sum. -/
theorem second_add {φ ψ : E2 → ℝ} {z : E2} (hφ : ContDiffAt ℝ ∞ φ z) (hψ : ContDiffAt ℝ ∞ ψ z)
    (v w : E2) : second (fun y => φ y + ψ y) z v w = second φ z v w + second ψ z v w := by
  have he : (fun y => fderiv ℝ (fun y => φ y + ψ y) y w) =ᶠ[𝓝 z]
      fun y => fderiv ℝ φ y w + fderiv ℝ ψ y w := by
    filter_upwards [eventually_differentiableAt hφ, eventually_differentiableAt hψ] with y h1 h2
    simp [fderiv_fun_add h1 h2]
  unfold second
  rw [he.fderiv_eq, fderiv_fun_add (differentiableAt_fderiv_apply hφ w)
    (differentiableAt_fderiv_apply hψ w)]
  rfl

/-- Second derivatives of a product. -/
theorem second_mul {φ ψ : E2 → ℝ} {z : E2} (hφ : ContDiffAt ℝ ∞ φ z) (hψ : ContDiffAt ℝ ∞ ψ z)
    (v w : E2) : second (fun y => φ y * ψ y) z v w = fderiv ℝ φ z v * fderiv ℝ ψ z w +
      φ z * second ψ z v w + (fderiv ℝ ψ z v * fderiv ℝ φ z w + ψ z * second φ z v w) := by
  have he : (fun y => fderiv ℝ (fun y => φ y * ψ y) y w) =ᶠ[𝓝 z]
      fun y => φ y * fderiv ℝ ψ y w + ψ y * fderiv ℝ φ y w := by
    filter_upwards [eventually_differentiableAt hφ, eventually_differentiableAt hψ] with y h1 h2
    simp [fderiv_fun_mul h1 h2]
  have h1 := (eventually_differentiableAt hφ).self_of_nhds
  have h2 := (eventually_differentiableAt hψ).self_of_nhds
  have h3 := differentiableAt_fderiv_apply hφ w
  have h4 := differentiableAt_fderiv_apply hψ w
  unfold second
  rw [he.fderiv_eq, fderiv_fun_add (h1.fun_mul h4) (h2.fun_mul h3), fderiv_fun_mul h1 h4,
    fderiv_fun_mul h2 h3]
  simp
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- A coordinate of the second differential is a second derivative of that coordinate. -/
theorem shadowHessian_apply (K : SurfaceKnot M) (a : M) (v w : E2) (i : Fin 3) :
    K.shadowHessian a v w i =
      second (fun y => K.localShadow a y i) (extChartAt (𝓡 2) a a) v w := by
  have hK := K.contDiffAt_localShadow a
  let L : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd : ∀ᶠ y in 𝓝 (extChartAt (𝓡 2) a a), DifferentiableAt ℝ (K.localShadow a) y :=
    ((hK.of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun y h => h.differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (fderiv ℝ (K.localShadow a)) (extChartAt (𝓡 2) a a) :=
    (hK.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
  have he : (fun y => fderiv ℝ (fun y => K.localShadow a y i) y w) =ᶠ[𝓝 (extChartAt (𝓡 2) a a)]
      fun y => L (fderiv ℝ (K.localShadow a) y w) := by
    filter_upwards [hd] with y hy
    show fderiv ℝ (L ∘ K.localShadow a) y w = _
    rw [fderiv_comp y L.differentiableAt hy, L.fderiv]
    rfl
  unfold second
  rw [he.fderiv_eq]
  have h3 : HasFDerivAt (fun y => fderiv ℝ (K.localShadow a) y w)
      ((ContinuousLinearMap.apply ℝ _ w).comp (K.shadowHessian a)) (extChartAt (𝓡 2) a a) :=
    (ContinuousLinearMap.apply ℝ E3 w).hasFDerivAt.comp _ h2.hasFDerivAt
  rw [show fderiv ℝ (fun y => L (fderiv ℝ (K.localShadow a) y w)) (extChartAt (𝓡 2) a a) = _ from
    (L.hasFDerivAt.comp (extChartAt (𝓡 2) a a) h3).fderiv]
  rfl

/-! ### The fold -/

/-- The map of three-space that folds the unit sphere along the circle `z = 0`. -/
def foldMap (k : ℝ × ℝ → ℝ) (x : E3) : E3 := !₂[x 0, x 1, x 2 * k (x 0, x 1)]

/-- The normal of the folded unit sphere, for a function with the partial derivatives `k₀` and
`k₁`. -/
def foldNormal (k k₀ k₁ : ℝ × ℝ → ℝ) (x : E3) : E3 :=
  !₂[k (x 0, x 1) * x 0 - x 2 ^ 2 * k₀ (x 0, x 1), k (x 0, x 1) * x 1 - x 2 ^ 2 * k₁ (x 0, x 1),
    x 2]

/-- The function `k` has the partial derivatives `k₀` and `k₁`. -/
def HasPartials (k k₀ k₁ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ k ∧ ∀ p, HasFDerivAt k
    (k₀ p • ContinuousLinearMap.fst ℝ ℝ ℝ + k₁ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p

section Fold

variable {k k₀ k₁ : ℝ × ℝ → ℝ} (hk : HasPartials k k₀ k₁)

include hk

/-- The map that folds the unit sphere is smooth. -/
theorem contDiff_foldMap : ContDiff ℝ ∞ (foldMap k) := by
  have h := hk.1
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [foldMap] <;> fun_prop

/-- The differential of the fold. -/
theorem fderiv_foldMap_apply (x v : E3) : fderiv ℝ (foldMap k) x v =
    !₂[v 0, v 1, v 2 * k (x 0, x 1) + x 2 * (k₀ (x 0, x 1) * v 0 + k₁ (x 0, x 1) * v 1)] := by
  have hd := ((contDiff_foldMap hk).differentiable (by simp) x).hasFDerivAt
  have hi : ∀ i, HasFDerivAt (fun q : E3 => q i) (EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hc : ∀ i, HasFDerivAt (fun q => foldMap k q i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (foldMap k) x)) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd
  ext i
  fin_cases i
  · exact DFunLike.congr_fun ((hc 0).unique (hi 0)) v
  · exact DFunLike.congr_fun ((hc 1).unique (hi 1)) v
  · have h2 := (hi 2).fun_mul ((hk.2 (x 0, x 1)).comp x ((hi 0).prodMk (hi 1)))
    have := DFunLike.congr_fun ((hc 2).unique h2) v
    simp at this
    simp
    rw [this]
    ring

omit hk in
/-- The normal of the fold is zero at the branch points alone. -/
theorem foldNormal_eq_zero_iff {x : E3} (hx : ‖x‖ = 1) :
    foldNormal k k₀ k₁ x = 0 ↔ x 2 = 0 ∧ k (x 0, x 1) = 0 := by
  have hs := (norm_eq_one_iff x).1 hx
  constructor
  · intro h
    have h' := fun i => congrArg (fun z : E3 => z i) h
    have h2 : x 2 = 0 := by simpa [foldNormal] using h' 2
    have h0 : k (x 0, x 1) * x 0 = 0 := by simpa [foldNormal, h2] using h' 0
    have h1 : k (x 0, x 1) * x 1 = 0 := by simpa [foldNormal, h2] using h' 1
    refine ⟨h2, ?_⟩
    rw [h2] at hs
    linear_combination -k (x 0, x 1) * hs + x 0 * h0 + x 1 * h1
  · rintro ⟨h2, h0⟩
    ext i
    fin_cases i <;> simp [foldNormal, h2, h0]

/-- The normal of the fold is orthogonal to it. -/
theorem inner_foldNormal {x v : E3} (hv : ⟪x, v⟫ = 0) :
    ⟪foldNormal k k₀ k₁ x, fderiv ℝ (foldMap k) x v⟫ = 0 := by
  rw [fderiv_foldMap_apply hk]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hv ⊢
  simp [foldNormal]
  linear_combination k (x 0, x 1) * hv

/-- The fold is an immersion of the sphere where the normal is not zero. -/
theorem eq_zero_of_fderiv_foldMap_eq_zero {x v : E3} (hx : ‖x‖ = 1) (hv : ⟪x, v⟫ = 0)
    (hN : foldNormal k k₀ k₁ x ≠ 0) (h : fderiv ℝ (foldMap k) x v = 0) : v = 0 := by
  rw [fderiv_foldMap_apply hk] at h
  have h' := fun i => congrArg (fun z : E3 => z i) h
  have h0 : v 0 = 0 := by simpa using h' 0
  have h1 : v 1 = 0 := by simpa using h' 1
  have h2 : v 2 * k (x 0, x 1) = 0 := by simpa [h0, h1] using h' 2
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, h0, h1,
    zero_mul, zero_add] at hv
  have h3 : v 2 = 0 := by
    by_contra hne
    exact hN ((foldNormal_eq_zero_iff hx).2 ⟨(mul_eq_zero.1 hv).resolve_left hne,
      (mul_eq_zero.1 h2).resolve_left hne⟩)
  ext i
  fin_cases i <;> simp [h0, h1, h3]

/-- A branch point of a folded sphere is a Whitney umbrella when the function `k` is not critical
along the unit circle. -/
theorem IsSpheres.isWhitneyUmbrella {n : ℕ} {pt : M → E3} {c : M → Fin n} (h : IsSpheres pt c)
    (L : SurfaceKnot M) {g : Fin n → E3 → E3} (hL : ∀ a, L.shadow a = g (c a) (pt a)) {a : M}
    (hg : g (c a) = foldMap k) (h2 : pt a 2 = 0) (h0 : k (pt a 0, pt a 1) = 0)
    (hne : k₁ (pt a 0, pt a 1) * pt a 0 ≠ k₀ (pt a 0, pt a 1) * pt a 1) :
    L.IsWhitneyUmbrella a := by
  have hs := (norm_eq_one_iff _).1 (h.norm_eq a)
  rw [h2] at hs
  set e := extChartAt (𝓡 2) a with he
  set z := e a with hz
  set φ : Fin 3 → E2 → ℝ := fun i y => (pt ∘ e.symm) y i with hφdef
  have hφ : ∀ i, ContDiffAt ℝ ∞ (φ i) z := fun i => contDiffAt_euclidean.1 (h.contDiffAt_chart a) i
  have hφz : ∀ i, φ i z = pt a i := fun i => by
    simp only [φ, Function.comp_apply, z, e, extChartAt_to_inv]
  have hφd : ∀ i u, fderiv ℝ (φ i) z u = dpt pt a u i := fun i u => DFunLike.congr_fun
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z (h.hasFDerivAt_chart a)).fderiv u
  set η : E2 → ℝ := fun y => k (φ 0 y, φ 1 y) with hηdef
  have hη : ContDiffAt ℝ ∞ η z := hk.1.contDiffAt.comp z ((hφ 0).prodMk (hφ 1))
  have hηz : η z = 0 := by simp only [hηdef, hφz, h0]
  have hηd : ∀ u, fderiv ℝ η z u = k₀ (pt a 0, pt a 1) * dpt pt a u 0 +
      k₁ (pt a 0, pt a 1) * dpt pt a u 1 := fun u => by
    have h5 := (hk.2 (φ 0 z, φ 1 z)).comp z
      (((hφ 0).differentiableAt (by simp)).hasFDerivAt.prodMk
        ((hφ 1).differentiableAt (by simp)).hasFDerivAt)
    rw [show η = k ∘ fun y => (φ 0 y, φ 1 y) from rfl, h5.fderiv]
    simp [hφz, hφd]
  have hF : L.localShadow a =ᶠ[𝓝 z] fun y => !₂[φ 0 y, φ 1 y, φ 2 y * η y] := by
    have hc : ∀ᶠ y in 𝓝 z, c (e.symm y) = c a := by
      have := (continuousAt_extChartAt_symm (I := 𝓡 2) a).tendsto
      rw [extChartAt_to_inv] at this
      exact this.eventually (h.eventually_eq a)
    filter_upwards [hc] with y hy
    rw [localShadow, Function.comp_apply, hL, hy, hg]
    rfl
  have hH : ∀ (i : Fin 3) u u', L.shadowHessian a u u' i =
      second (fun y => (!₂[φ 0 y, φ 1 y, φ 2 y * η y] : E3) i) z u u' := fun i u u' => by
    rw [shadowHessian_apply]
    exact second_congr (hF.mono fun y hy => congrArg (fun w : E3 => w i) hy) u u'
  obtain ⟨v, hv⟩ := h.exists_dpt_eq a (u := EuclideanSpace.single 2 1)
    (by simp [EuclideanSpace.inner_single_right, h2])
  obtain ⟨w, hw⟩ := h.exists_dpt_eq a (u := !₂[-pt a 1, pt a 0, 0])
    (by simp [PiLp.inner_apply, Fin.sum_univ_three]; ring)
  have hA : L.shadowHessian a v v 2 = 0 := by
    rw [hH]
    simp [second_mul (hφ 2) hη, hφd, hηd, hφz, hηz, h2, hv]
  have hB : L.shadowHessian a v w 2 =
      k₁ (pt a 0, pt a 1) * pt a 0 - k₀ (pt a 0, pt a 1) * pt a 1 := by
    rw [hH]
    simp [second_mul (hφ 2) hη, hφd, hηd, hφz, hηz, h2, hv, hw]
    ring
  have hone : second (fun y => φ 0 y * φ 0 y + φ 1 y * φ 1 y + φ 2 y * φ 2 y) z v v = 0 := by
    have : (fun y => φ 0 y * φ 0 y + φ 1 y * φ 1 y + φ 2 y * φ 2 y) = fun _ => (1 : ℝ) :=
      funext fun y => by
        simp only [φ, Function.comp_apply]
        linear_combination (norm_eq_one_iff _).1 (h.norm_eq (e.symm y))
    simp [second, this]
  rw [second_add (((hφ 0).mul (hφ 0)).add ((hφ 1).mul (hφ 1))) ((hφ 2).mul (hφ 2)),
    second_add ((hφ 0).mul (hφ 0)) ((hφ 1).mul (hφ 1)), second_mul (hφ 0) (hφ 0),
    second_mul (hφ 1) (hφ 1), second_mul (hφ 2) (hφ 2)] at hone
  simp [hφd, hφz, h2, hv] at hone
  have hC : pt a 0 * L.shadowHessian a v v 0 + pt a 1 * L.shadowHessian a v v 1 = -1 := by
    rw [hH, hH]
    simp
    linarith
  have hD : ∀ u, L.shadowDeriv a u = !₂[dpt pt a u 0, dpt pt a u 1, 0] := fun u => by
    rw [h.shadowDeriv_eq L hL (by rw [hg]; exact (contDiff_foldMap hk).differentiable (by simp) _),
      hg, fderiv_foldMap_apply hk, h0, h2]
    simp
  refine ⟨v, w, ?_, ?_⟩
  · rw [hD, hv]
    ext i
    fin_cases i <;> simp
  · rw [hD, hw, Fintype.linearIndependent_iff]
    intro r hr
    have h' := fun i => congrArg (fun x : E3 => x i) hr
    have e2 := h' 2
    simp [Fin.sum_univ_three, hA, hB] at e2
    have r2 : r 2 = 0 := e2.resolve_right fun h5 => hne (sub_eq_zero.1 h5)
    have e0 := h' 0
    have e1 := h' 1
    simp [Fin.sum_univ_three, r2] at e0 e1
    have r1 : r 1 = 0 := by linear_combination r 1 * hC - pt a 0 * e0 - pt a 1 * e1
    rw [r1] at e0 e1
    have r0 : r 0 = 0 := by linear_combination -r 0 * hs - pt a 1 * e0 + pt a 0 * e1
    intro i
    fin_cases i <;> assumption

end Fold

end Checks.Roseman

end
