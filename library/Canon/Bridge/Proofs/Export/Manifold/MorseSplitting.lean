import Canon.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Existence
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Morse functions and splittings in both parts of the library

Translations between the critical points, Hessians and indices of `Canon.Manifold.Morse` and the
notions under the older existence theorem of splittings.

## Main results

* `Export.Manifold3.isMorseFunction_of_nondegenerate`: Morse functions in both senses;
* `Export.Manifold3.isLowCritical_iff`: the low critical points are those of index at most one;
* `Export.Manifold3.exists_flowCut_of_noConnection`: the older theorem in these terms.
-/

noncomputable section

open Set Filter QuadraticMap QuadraticForm
open scoped Manifold ContDiff Topology

namespace Export.Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {f : M → ℝ}

/-- The two Hessians agree: on a manifold without boundary no range restriction is left. -/
theorem chartHessianB_eq_chartHessian {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (g : N → ℝ) (x : N) :
    _root_.Manifold.chartHessianB (𝓡 n) g x = Canon.chartHessian (𝓡 n) g x := by
  simp only [_root_.Manifold.chartHessianB, Canon.chartHessian, ModelWithCorners.range_eq_univ,
    fderivWithin_univ]

/-- A smooth function with non-degenerate critical points is a Morse function in the older
sense. -/
theorem isMorseFunction_of_nondegenerate {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {g : N → ℝ} (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g)
    (hnd : ∀ x, _root_.Manifold.IsCriticalPoint (𝓡 n) g x →
      _root_.Manifold.IsNondegenerateCriticalPointB (𝓡 n) g x) :
    Canon.IsMorseFunction (𝓡 n) g := by
  refine ⟨hg, fun x hx => ⟨BoundarylessManifold.isInteriorPoint, ?_, hx, fun u hu => ?_⟩⟩
  · exact (hg x).of_le (by norm_cast)
  · by_contra hne
    obtain ⟨v, hv⟩ := (hnd x hx).2.2 u hne
    rw [chartHessianB_eq_chartHessian] at hv
    exact hv (hu v)

/-- At a critical point of a Morse function on a three-manifold, the second derivative is positive
on a plane exactly when the index is at most one. -/
theorem isLowCritical_iff (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hp : _root_.Manifold.IsCriticalPoint (𝓡 3) f p)
    (hnd : _root_.Manifold.IsNondegenerateCriticalPointB (𝓡 3) f p) :
    Canon.IsLowCritical f p ↔ _root_.Manifold.morseIndexB (𝓡 3) f p ≤ 1 := by
  have hx : (𝓡 3).IsInteriorPoint p := BoundarylessManifold.isInteriorPoint
  have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 f p := hg.contMDiffAt.of_le (by norm_cast)
  set H := Canon.chartHessian (𝓡 3) f p with hH
  have hB : _root_.Manifold.chartHessianB (𝓡 3) f p = H := chartHessianB_eq_chartHessian f p
  let Q : QuadraticForm ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.BilinMap.toQuadraticMap (_root_.Manifold.chartHessianB (𝓡 3) f p).toLinearMap₁₂
  have hQ : ∀ w, Q w = H w w := fun w => by rw [← hB]; rfl
  have hneg : _root_.Manifold.morseIndexB (𝓡 3) f p = sigNeg Q :=
    _root_.Manifold.morseIndex_eq_sigNeg f hx
  have hpos : sigPos Q + sigNeg Q = 3 := by
    have h := _root_.Manifold.morseIndex_const_sub_add hx h2 hnd 0
    rw [_root_.Manifold.morseIndex_const_sub f hx, hneg, finrank_euclideanSpace_fin] at h
    exact h
  constructor
  · rintro ⟨-, L, hL⟩
    have hinj : Function.Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun v hv => by_contra fun hne => ?_
      have := hL v hne
      rw [hv] at this
      simp at this
    have hle : Module.finrank ℝ (LinearMap.range L.toLinearMap) ≤ sigPos Q := by
      have hdef : (Q.restrict (LinearMap.range L.toLinearMap)).PosDef := fun w hw => by
        obtain ⟨v, hv'⟩ := LinearMap.mem_range.1 w.2
        rw [QuadraticMap.restrict_apply, hQ, ← hv']
        exact hL v fun hv => hw (Subtype.ext (by simp [← hv', hv]))
      exact le_sigPos_of_posDef Q hdef
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin] at hle
    omega
  · intro hle
    obtain ⟨V, hV, hdef⟩ := exists_finrank_eq_sigPos_and_posDef Q
    let b := Module.finBasis ℝ V
    let w : Fin 2 → V := b ∘ Fin.castLE (by omega)
    have hw : Function.Injective (Fintype.linearCombination ℝ w) :=
      (b.linearIndependent.comp _ (Fin.castLE_injective _)).fintypeLinearCombination_injective
    let L := V.subtype.comp ((Fintype.linearCombination ℝ w).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap)
    refine ⟨hp, LinearMap.toContinuousLinearMap L, fun v hv => ?_⟩
    have hne : (Fintype.linearCombination ℝ w) (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ) v) ≠ 0 :=
      fun h0 => hv ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).map_eq_zero_iff.1
        (hw (h0.trans (map_zero _).symm)))
    have := hdef _ hne
    rw [QuadraticMap.restrict_apply, hQ] at this
    exact this

/-- A family of global integral curves of a smooth field on a compact manifold is its flow. -/
theorem isFlowOf_of_integralCurves {n : ℕ} {N : Type*} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {X : N → EuclideanSpace ℝ (Fin n)} (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) N)) {φ : ℝ → N → N}
    (hφ : ∀ x, φ 0 x = x ∧ IsMIntegralCurve (I := 𝓡 n) (fun t => φ t x) fun y => X y) :
    Canon.IsFlowOf φ X := by
  obtain ⟨ψ, hψ⟩ := Canon.exists_isFlowOf hX
  convert hψ
  funext t x
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (hX.of_le (by simp)) (hφ x).2 (hψ.isIntegralCurve x)
    ((hφ x).1.trans (hψ.map_zero x).symm)) t

/-- On a closed three-manifold, a field along which a Morse function increases off its critical
points, where the field vanishes, and without orbit from a critical point of index above one to
one of index at most one, has a smooth function that increases along it on its zero level and is
negative exactly at the critical points of index at most one. -/
theorem exists_flowCut_of_noConnection [T2Space M] [CompactSpace M]
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hnd : ∀ x, _root_.Manifold.IsCriticalPoint (𝓡 3) f x →
      _root_.Manifold.IsNondegenerateCriticalPointB (𝓡 3) f x)
    {X : M → EuclideanSpace ℝ (Fin 3)} (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hzero : ∀ p, _root_.Manifold.IsCriticalPoint (𝓡 3) f p → X p = 0)
    (hpos : ∀ x, ¬_root_.Manifold.IsCriticalPoint (𝓡 3) f x →
      (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (X x))
    {φ : ℝ → M → M}
    (hφ : ∀ x, φ 0 x = x ∧ IsMIntegralCurve (I := 𝓡 3) (fun t => φ t x) fun y => X y)
    (hno : ∀ x a b, _root_.Manifold.IsCriticalPoint (𝓡 3) f a →
      _root_.Manifold.IsCriticalPoint (𝓡 3) f b → 1 < _root_.Manifold.morseIndexB (𝓡 3) f a →
      _root_.Manifold.morseIndexB (𝓡 3) f b ≤ 1 → Tendsto (fun t => φ t x) atBot (𝓝 a) →
      ¬Tendsto (fun t => φ t x) atTop (𝓝 b)) :
    ∃ h : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ x, h x = 0 → (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (X x)) ∧
      ∀ p, _root_.Manifold.IsCriticalPoint (𝓡 3) f p →
        (h p < 0 ↔ _root_.Manifold.morseIndexB (𝓡 3) f p ≤ 1) := by
  have hpg : Canon.IsPseudoGradient f X := ⟨hX, hzero, hpos⟩
  have hcrit : ∀ a, X a = 0 → _root_.Manifold.IsCriticalPoint (𝓡 3) f a := fun a ha => by
    by_contra h
    have := hpg.pos a h
    rw [ha, map_zero] at this
    exact lt_irrefl _ this
  have hno' : Canon.HasNoConnection X φ {p | Canon.IsLowCritical f p} := fun x a b ha hb hal hbl =>
    hno x a b (hcrit a ha) (hcrit b hb)
      (not_le.1 fun hle => hal
        ((isLowCritical_iff hf (hcrit a ha) (hnd a (hcrit a ha))).2 hle))
      ((isLowCritical_iff hf (hcrit b hb) (hnd b (hcrit b hb))).1 hbl)
  obtain ⟨h, hh⟩ := hpg.exists_isSplitting (isMorseFunction_of_nondegenerate hf hnd)
    (isFlowOf_of_integralCurves hX hφ) hno'
  exact ⟨h, hh.cut.contMDiff, hh.cut.pos, fun p hp =>
    (hh.neg_iff p hp).trans (isLowCritical_iff hf hp (hnd p hp))⟩

end Export.Manifold3
