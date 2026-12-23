/-
Small circles of embedded planes about one puncture.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationConj
import Mathlib.Analysis.Complex.Circle

/-!
# Circles of planes about a puncture

In a surface less a point the unit circles of two planes centred at the point are freely homotopic
when the planes have one sense there; for planes of opposite senses one circle is homotopic to the
other run backwards.

## Main definitions

* `Bridge.planeCircle`: the unit circle of a plane, in the complement of its centre.

## Main results

* `Bridge.homotopic_planeCircle_of_isPositiveAt`
* `Bridge.planeCircle_conj`
-/

noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace Bridge

variable {S : Type*} [TopologicalSpace S] {e e' : ℂ → S} {y : S}

/-- The unit circle of a plane, in the complement of the centre of the plane. -/
def planeCircle (he : IsOpenEmbedding e) (h0 : e 0 = y) : C(Circle, ({y}ᶜ : Set S)) :=
  ⟨fun z => ⟨e z, fun h => Circle.coe_ne_zero z 
    (he.injective ((mem_singleton_iff.1 h).trans h0.symm))⟩,
    (he.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The point of the surface of a point of the circle. -/
theorem coe_planeCircle (he : IsOpenEmbedding e) (h0 : e 0 = y) (z : Circle) :
    (planeCircle he h0 z : S) = e z :=
  rfl

/-- The plane after conjugation has the same circle, run backwards. -/
theorem planeCircle_conj (he : IsOpenEmbedding e) (he' : IsOpenEmbedding (e ∘ conj)) (h0 : e 0 = y)
    (z : Circle) :
    planeCircle he' (show (e ∘ conj) 0 = y by simpa using h0) z = planeCircle he h0 z⁻¹ :=
  Subtype.ext (congrArg e (Circle.coe_inv_eq_conj z).symm)

/-- When the change of one plane to the other preserves orientation at the centre, the circles are
homotopic in the complement of the centre. -/
theorem homotopic_planeCircle (he : IsOpenEmbedding e) (he' : IsOpenEmbedding e') (h0 : e 0 = y)
    (h0' : e' 0 = y)
    (hor : Canon.IsPlaneOrientationPreservingAt ((he.toOpenPartialHomeomorph e).symm ∘ e') 0) :
    (planeCircle he' h0').Homotopic (planeCircle he h0) := by
  set K := (he.toOpenPartialHomeomorph e).symm
  set c := Complex.orthonormalBasisOneI.repr
  obtain ⟨ε, hε, hεr⟩ := Metric.eventually_nhds_iff.1
    ((he'.continuous.continuousAt (x := 0)).preimage_mem_nhds
      (he.isOpen_range.mem_nhds ⟨0, h0.trans h0'.symm⟩))
  obtain ⟨r, ⟨F, hF, hFh⟩, hr, hrε⟩ := (hor.and (Ioo_mem_nhdsGT hε)).exists
  let q : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun z => ⟨c z, mem_sphere_zero_iff_norm.2 ((c.norm_map _).trans (Circle.norm_coe z))⟩,
      (c.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let p : C({v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, ({y}ᶜ : Set S)) :=
    ⟨fun v => ⟨e (c.symm v), fun h => v.2 (by
        simpa using he.injective ((mem_singleton_iff.1 h).trans h0.symm))⟩,
      (he.continuous.comp (c.symm.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hid : p.comp ((Canon.sphereToPunctured 2).comp q) = planeCircle he h0 :=
    ContinuousMap.ext fun z => Subtype.ext (congrArg e (c.symm_apply_apply _))
  -- the small circle, and the scaling
  let K' : C(unitInterval × Circle, ({y}ᶜ : Set S)) :=
    ⟨fun w => ⟨e' ((((1 - (w.1 : ℝ)) + w.1 * r : ℝ) : ℂ) * w.2), fun h => by
      have h' := he'.injective ((mem_singleton_iff.1 h).trans h0'.symm)
      rw [mul_eq_zero, Complex.ofReal_eq_zero] at h'
      rcases h' with h' | h'
      · nlinarith [w.1.2.1, w.1.2.2, mul_nonneg w.1.2.1 hr.le]
      · exact Circle.coe_ne_zero _ h'⟩, (he'.continuous.comp (by fun_prop)).subtype_mk _⟩
  refine ContinuousMap.Homotopic.trans ⟨{
    toContinuousMap := K'
    map_zero_left := fun z => Subtype.ext (congrArg e' (by simp))
    map_one_left := fun z => ?_ }⟩
    (hid ▸ (ContinuousMap.Homotopic.refl p).comp (hFh.comp (ContinuousMap.Homotopic.refl q)))
  refine Subtype.ext ?_
  show e' _ = e (c.symm (F (q z)))
  have hval : (F (q z) : EuclideanSpace ℝ (Fin 2)) =
      c (K (e' (c.symm (c 0 + r • c z)))) - c (K (e' (c.symm (c 0)))) := hF (q z)
  rw [hval]
  have hKe : K (e' 0) = 0 := by
    rw [h0', ← h0]; exact (he.toOpenPartialHomeomorph e).left_inv (mem_univ _)
  obtain ⟨w, hw⟩ := hεr (y := (r : ℂ) * z) (by
    rw [dist_zero_right, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact hrε)
  have hKw : K (e' ((r : ℂ) * z)) = w := by
    rw [← hw]; exact (he.toOpenPartialHomeomorph e).left_inv (mem_univ _)
  have e1 : c.symm (c 0 + r • c z) = (r : ℂ) * z := by
    simp [map_smul, Complex.real_smul]
  rw [e1, hKw, LinearIsometryEquiv.symm_apply_apply, hKe, map_zero, sub_zero,
    LinearIsometryEquiv.symm_apply_apply]
  simp [hw]

/-- Planes that are positive at their common centre have homotopic circles. -/
theorem homotopic_planeCircle_of_isPositiveAt {o : Canon.SurfaceOrientation S}
    (he : IsOpenEmbedding e) (he' : IsOpenEmbedding e') (h0 : e 0 = y) (h0' : e' 0 = y)
    (hp : o.IsPositiveAt e 0) (hp' : o.IsPositiveAt e' 0) :
    (planeCircle he' h0').Homotopic (planeCircle he h0) := by
  refine homotopic_planeCircle he he' h0 h0' ?_
  refine Canon.SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp (o := o)
    (e := (he.toOpenPartialHomeomorph e).symm) ?_ hp' ?_
  · have : (he.toOpenPartialHomeomorph e).symm (e' 0) = 0 := by
      rw [h0', ← h0]; exact (he.toOpenPartialHomeomorph e).left_inv (mem_univ _)
    rw [this]
    exact hp
  · simp only [OpenPartialHomeomorph.symm_source]
    exact ⟨0, mem_univ _, h0.trans h0'.symm⟩

end Bridge
