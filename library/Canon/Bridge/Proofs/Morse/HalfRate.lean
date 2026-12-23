/-
Fields of rate two at their zeros and gradient-like fields of rate one.
-/
import Canon.Lemmas.Export.Manifold.DiagonalQuadratic
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-!
# Half of a field of rate two

If the field `X` is the gradient of `f` in Morse coordinates at each of its zeros, so that it has
rate two there, then half of it is a gradient-like field of rate one, whose flow is the flow of
`X` at half speed and whose linear zeros have for index the Morse index of `f`.

## Main results

* `Manifold.isGradientLike_halfField`
* `Manifold.morseIndexB_eq_of_isMorseChart`
* `Manifold.isLinearZero_halfField_iff`
* `Manifold.isFlowOf_halfSpeed`
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)}

omit [IsManifold (𝓡 n) ∞ M] in
/-- A chart of the maximal atlas is a local diffeomorphism on its domain. -/
theorem isLocalDiffeomorphAt_chart {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {p : M} (hp : p ∈ χ.source) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ χ p :=
  ⟨{ toPartialEquiv := χ.toPartialEquiv
     open_source := χ.open_source
     open_target := χ.open_target
     contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hχ
     contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hχ }, hp, fun _ _ => rfl⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- In a Morse chart the Morse index is the number of negative squares. -/
theorem morseIndexB_eq_of_isMorseChart {p : M} {i : ℕ} (hi : i ≤ n)
    {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (h : IsMorseChart f p i χ) :
    morseIndexB (𝓡 n) f p = i := by
  obtain ⟨hχ, hp, h0, hf⟩ := h
  have hd := isLocalDiffeomorphAt_chart hχ hp
  let w : Fin n → ℝ := fun l => morseSign i l
  have hw : ∀ l, w l ≠ 0 := fun l => by rcases morseSign_eq_or i l with h | h <;> simp [w, h]
  let q := Export.Manifold.DiagQuadratic.quad w
  have hq : ContDiff ℝ ∞ fun y => f p + q y :=
    contDiff_const.add (Export.Manifold.DiagQuadratic.contDiff_quad w)
  have hq0 : fderiv ℝ q 0 = 0 := ((isCriticalPoint_iff_fderiv).1
    ((Export.Manifold.DiagQuadratic.isCriticalPoint_quad_iff w hw 0).2 rfl)).2
  rw [morseIndex_of_eventuallyEq_comp (g := fun y => f p + q y) (ι := χ)
    BoundarylessManifold.isInteriorPoint (hd.contMDiffAt.of_le (by norm_cast))
    (hd.mfderivToContinuousLinearEquiv (by simp)).bijective
    (hq.contDiffAt.of_le (by norm_cast)) (by rw [h0, fderiv_const_add, hq0])
    (Filter.eventually_of_mem (χ.open_source.mem_nhds hp) fun x hx => by
      simp [q, w, hf x hx, Export.Manifold.DiagQuadratic.quad_apply])]
  rw [show fderiv ℝ (fun y => f p + q y) = fderiv ℝ q from
      funext fun y => fderiv_const_add (f p), h0,
    ← morseIndex_eq_sigNeg_fderiv,
    Export.Manifold.DiagQuadratic.morseIndexB_quad]
  have : {l : Fin n | w l < 0} = range (Fin.castLE hi) := by
    rw [Fin.range_castLE]
    ext l
    by_cases hl : (l : ℕ) < i <;> simp [w, morseSign, hl]
  rw [this, ← image_univ, ncard_image_of_injective _ (Fin.castLE_injective hi), ncard_univ,
    Nat.card_fin]

variable (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
  (hpos : ∀ x, ¬ Canon.IsCriticalPoint (𝓡 n) f x →
    0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x))
  (hzero : ∀ p, Canon.IsCriticalPoint (𝓡 n) f p → X p = 0)
  (hnormal : ∀ p, X p = 0 → ∃ i, ∃ χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
    IsMorseChart f p i χ ∧
      ∀ x ∈ χ.source, ∀ l, differential (𝓡 n) (𝓡 n) χ x (X x) l = 2 * morseSign i l * χ x l)

include hX in
omit hpos hzero hnormal in
/-- Half of a smooth field is smooth. -/
theorem contMDiff_halfField : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
    fun x => (⟨x, (2⁻¹ : ℝ) • X x⟩ : TangentBundle (𝓡 n) M) :=
  hX.const_smul_section

include hpos in
omit hX hzero hnormal [IsManifold (𝓡 n) ∞ M] in
/-- The zeros of the field are critical. -/
theorem isCriticalPoint_of_eq_zero {p : M} (hp : X p = 0) :
    Canon.IsCriticalPoint (𝓡 n) f p := by
  by_contra hc
  have := hpos p hc
  rw [hp, map_zero] at this
  exact lt_irrefl _ this

include hX hpos hzero hnormal in
/-- Half of the field is gradient-like. -/
theorem isGradientLike_halfField : IsGradientLike f fun x => (2⁻¹ : ℝ) • X x := by
  refine ⟨contMDiff_halfField hX, fun x hx => ?_, fun p hp => ?_⟩
  · show (0 : ℝ) < mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ((2⁻¹ : ℝ) • X x)
    show 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x ((2⁻¹ : ℝ) • X x)
    rw [map_smul]
    exact mul_pos (by norm_num : (0 : ℝ) < 2⁻¹) (hpos x hx)
  · obtain ⟨i, χ, hχ, hl⟩ := hnormal p (hzero p hp)
    refine ⟨i, χ, hχ, fun x hx l => ?_⟩
    rw [map_smul, PiLp.smul_apply, hl x hx l, smul_eq_mul, mul_assoc 2,
      inv_mul_cancel_left₀ two_ne_zero]

include hX hpos hzero hnormal in
/-- The linear zeros of half the field are the zeros of the field, indexed by the Morse index. -/
theorem isLinearZero_halfField_iff [T2Space M] (p : M) (i : ℕ) :
    IsLinearZero (fun x => (2⁻¹ : ℝ) • X x) p i ↔ X p = 0 ∧ morseIndexB (𝓡 n) f p = i := by
  have hg := isGradientLike_halfField hX hpos hzero hnormal
  have key : ∀ p, X p = 0 →
      IsLinearZero (fun x => (2⁻¹ : ℝ) • X x) p (morseIndexB (𝓡 n) f p) := fun p hp => by
    obtain ⟨j, χ, hχ, -⟩ := hnormal p hp
    have hj : IsMorseChart f p (min j n) χ := ⟨hχ.1, hχ.2.1, hχ.2.2.1,
      fun w hw => by simpa only [morseSign_min] using hχ.2.2.2 w hw⟩
    rw [morseIndexB_eq_of_isMorseChart (min_le_right _ _) hj]
    exact hg.isLinearZero_of_hasMorseIndex (isCriticalPoint_of_eq_zero hpos hp)
      ⟨min_le_right _ _, χ, hj⟩
  refine ⟨fun h => ?_, fun ⟨hp, hi⟩ => hi ▸ key p hp⟩
  have hp : X p = 0 := by
    obtain ⟨-, χ, hχ, hp, h0, hl⟩ := id h
    have he : differential (𝓡 n) (𝓡 n) χ p ((2⁻¹ : ℝ) • X p) = 0 := by
      ext l
      rw [show differential (𝓡 n) (𝓡 n) χ p ((2⁻¹ : ℝ) • X p) l = _ from hl p hp l, h0]
      simp
    refine (smul_eq_zero.1 (((isLocalDiffeomorphAt_chart hχ hp).mfderivToContinuousLinearEquiv
      (by simp)).injective (he.trans (map_zero _).symm))).resolve_left (by norm_num)
  exact ⟨hp, ((key p hp).unique h)⟩

include hX in
omit hpos hzero hnormal in
/-- At half speed the flow of a field is the flow of half the field. -/
theorem isFlowOf_halfSpeed [T2Space M] [CompactSpace M] {φ : ℝ → M → M} (h0 : ∀ x, φ 0 x = x)
    (hφ : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => φ t x) fun y => X y) :
    IsFlowOf (fun t => φ (t * 2⁻¹)) fun x => (2⁻¹ : ℝ) • X x := by
  have hY := contMDiff_halfField hX
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hY
  have he : (fun t => φ (t * 2⁻¹)) = ψ := funext fun t => funext fun x => congrFun
    (isMIntegralCurve_eq_of_contMDiff (fun _ => BoundarylessManifold.isInteriorPoint)
      (hY.of_le (by simp)) ((hφ x).comp_mul 2⁻¹) (hψ.isIntegralCurve x) (t₀ := 0)
      (by simp [hψ.map_zero, h0])) t
  exact he ▸ hψ

end Manifold

end
