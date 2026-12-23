/-
Normal vectors of a holomorphic curve as complex multiples of one of them.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.ComplexLines
import Canon.Lemmas.GaugeAnalysis.NormalValues

/-!
# Quotients of normal vectors

Where a holomorphic curve in a symplectisation is immersed, its normal plane is a complex line.  So
normal vectors are complex multiples of each other.

## Main results

* `FarFloer.Taubes.complexLine_complexQuotient`: the quotient of two normal vectors.
* `FarFloer.Taubes.normalPart_eq_self_iff`: normal vectors are those orthogonal to the curve.
-/

universe u

open Complex EmbeddedContact Manifold3
open GaugeAnalysis (complexStructure_sq curveDeriv_mul_I metricForm_normalPart)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {x : M} {e w d : ℝ × Space}

section Metric

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
include hα hJ

/-- Two orthogonal complex lines span the tangent space of the symplectisation. -/
theorem eq_zero_of_metricForm_eq_zero (he : e ≠ 0) (hd : d ≠ 0) (h1 : metricForm α J x d e = 0)
    (h2 : metricForm α J x d (complexStructure α J x e) = 0) (he0 : metricForm α J x e w = 0)
    (he1 : metricForm α J x (complexStructure α J x e) w = 0) (hd0 : metricForm α J x d w = 0)
    (hd1 : metricForm α J x (complexStructure α J x d) w = 0) : w = 0 := by
  set T := complexStructure α J x
  have hc := metricForm_comm hα hJ x
  have hT : ∀ a b, metricForm α J x (T a) (T b) = metricForm α J x a b :=
    metricForm_complexStructure hα hJ x
  have hT2 : ∀ a, T (T a) = -a := complexStructure_sq hα hJ x
  have hT0 : ∀ a, metricForm α J x a (T a) = 0 := metricForm_complexStructure_self hα hJ x
  have h3 : metricForm α J x (T d) e = 0 := by
    have h := hT (T d) e
    rw [hT2, hc, map_neg, hc, h2, neg_zero] at h
    exact h.symm
  have hpe := (metricForm_self_pos hα hJ x he).ne'
  have hpd := (metricForm_self_pos hα hJ x hd).ne'
  have hli : LinearIndependent ℝ ![e, T e, d, T d] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_four, Matrix.cons_val] at hg
    have k0 := congrArg (metricForm α J x e) hg
    have k1 := congrArg (metricForm α J x (T e)) hg
    have k2 := congrArg (metricForm α J x d) hg
    have k3 := congrArg (metricForm α J x (T d)) hg
    simp only [map_add, map_smul, map_zero, smul_eq_mul, hT, hT0, hc e d, hc e (T d), hc (T e) d,
      hc (T e) e, hc (T d) d, h1, h2, h3, mul_zero, add_zero, zero_add, mul_eq_zero, hpe, hpd,
      or_false] at k0 k1 k2 k3
    intro i
    fin_cases i <;> assumption
  let b : Module.Basis (Fin 4) ℝ (ℝ × Space) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb : (b : Fin 4 → ℝ × Space) = ![e, T e, d, T d] :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli _
  by_contra h0
  refine (metricForm_self_pos hα hJ x h0).ne' ?_
  have h4 := congrArg (metricForm α J x w) (b.sum_repr w)
  simp only [Fin.sum_univ_four, hb, Matrix.cons_val, map_add, map_smul, hc w e, hc w (T e), hc w d,
    hc w (T d), he0, he1, hd0, hd1, smul_zero, add_zero] at h4
  exact h4.symm

variable {v : Parametrisation M} {z : v.Domain} (hv : v.IsHolomorphicAt α J z)
  (h0 : curveDeriv v z 1 ≠ 0)
include hv h0

theorem normalPart_eq_self_iff : normalPart α J v z w = w ↔
    ∀ h, metricForm α J (v.map z).2 (curveDeriv v z h) w = 0 := by
  refine ⟨fun h a => h ▸ (metricForm_normalPart hα hJ hv h0 w a).1, fun h => ?_⟩
  simp [normalPart, h]

/-- **The quotient of two normal vectors.** -/
theorem complexLine_complexQuotient (he0 : e ≠ 0) (he : normalPart α J v z e = e)
    (hw : normalPart α J v z w = w) :
    complexLine α J (v.map z).2 e (complexQuotient α J (v.map z).2 e w) = w := by
  set x := (v.map z).2
  set T := complexStructure α J x
  set c := complexQuotient α J x e w
  have hc := metricForm_comm hα hJ x
  have hT : ∀ a b, metricForm α J x (T a) (T b) = metricForm α J x a b :=
    metricForm_complexStructure hα hJ x
  have hT0 : ∀ a, metricForm α J x a (T a) = 0 := metricForm_complexStructure_self hα hJ x
  have hI : curveDeriv v z I = T (curveDeriv v z 1) := by
    simpa using curveDeriv_mul_I hα hJ hv 1
  have he1 (a : ℂ) : metricForm α J x (curveDeriv v z a) e = 0 ∧
      metricForm α J x (curveDeriv v z a) (T e) = 0 := he ▸ metricForm_normalPart hα hJ hv h0 e a
  have hw1 := (normalPart_eq_self_iff hα hJ hv h0).1 hw
  have h1 (a : ℂ) : metricForm α J x (curveDeriv v z a) (w - complexLine α J x e c) = 0 := by
    rw [map_sub, hw1, complexLine_apply, map_add, map_smul, map_smul, (he1 a).1, (he1 a).2,
      smul_zero, smul_zero, add_zero, sub_zero]
  have hp := (metricForm_self_pos hα hJ x he0).ne'
  refine (sub_eq_zero.1 (eq_zero_of_metricForm_eq_zero hα hJ he0 h0 (he1 1).1 (he1 1).2 ?_ ?_ (h1 1)
    (hI ▸ h1 I))).symm
  · rw [map_sub, complexLine_apply, map_add, map_smul, map_smul, hT0, smul_zero, add_zero,
      smul_eq_mul, show c.re = _ / _ from rfl, div_mul_cancel₀ _ hp, sub_self]
  · rw [map_sub, complexLine_apply, map_add, map_smul, map_smul, hT, hc (T e) e, hT0, smul_zero,
      zero_add, smul_eq_mul, show c.im = _ / _ from rfl, div_mul_cancel₀ _ hp, sub_self]

theorem normalPart_normalPart (w : ℝ × Space) :
    normalPart α J v z (normalPart α J v z w) = normalPart α J v z w :=
  (normalPart_eq_self_iff hα hJ hv h0).2 fun a => (metricForm_normalPart hα hJ hv h0 w a).1

end Metric

end FarFloer.Taubes
