/-
Orientation of homeomorphisms of surfaces at a fixed point.
-/
import Canon.Bridge.Proofs.Manifold.LocalDegreeConj
import Canon.Bridge.Proofs.Manifold.OrientationNearPoint
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Isometry

/-!
# Orientation of a homeomorphism of a surface at a fixed point

An orientation-preserving homeomorphism has local degree one in every plane embedded at a fixed
point, so off that point it deforms the unit circle of the plane to itself.

## Main results

* `Manifold.Orientation.HomeomorphPreserves.otherPreservingAt_of_fixed`
* `Surface.homotopic_comp_circle`
-/

open Set Filter Topology Metric Module
open scoped Manifold unitInterval

noncomputable section

namespace Manifold.Orientation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {o : Orientation (𝓡 n) M}

/-- An orientation-preserving homeomorphism has local degree one at a fixed point, read in any
embedding of the model space. -/
theorem HomeomorphPreserves.otherPreservingAt_of_fixed {f : M ≃ₜ M}
    (h : o.HomeomorphPreserves o f) {e : EuclideanSpace ℝ (Fin n) → M} (he : IsOpenEmbedding e)
    {p : EuclideanSpace ℝ (Fin n)} (hp : f (e p) = e p) :
    Canon.IsOrientationPreservingAt
      (fun v => (he.toOpenPartialHomeomorph e).symm (f (e v))) p := by
  set y := e p
  set c := chartAt (EuclideanSpace ℝ (Fin n)) y
  obtain ⟨L, hL, hdeg⟩ :=
    ((o.homeomorphPreserves_toOther_iff o f).2 h).at (x := y)
  -- the chart at the image point is the chart at the point
  have key : ∀ z, z = y → Canon.PreservesOrientation L.toLinearEquiv.toLinearMap (o.toOther.orient y)
      (o.toOther.orient z) → Canon.IsOrientationPreservingAt
        (fun v => L.symm (extChartAt (𝓡 n) z (f ((extChartAt (𝓡 n) y).symm v))))
        (extChartAt (𝓡 n) y y) →
      0 < LinearMap.det (L.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) ∧
        Canon.IsOrientationPreservingAt (fun v => L.symm (c (f (c.symm v)))) (c y) := by
    rintro z rfl hpres hd
    obtain ⟨A, hA, hAo⟩ := (Canon.preservesOrientation_iff_exists_linearEquiv _ _ _).1 hpres
    refine ⟨?_, ?_⟩
    · have hAL : A = L.toLinearEquiv := LinearEquiv.ext fun v => hA v
      subst hAL
      let u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := o.toFun y
      exact (_root_.Orientation.map_eq_iff_det_pos u L.toLinearEquiv (Fintype.card_fin _)).1
        ((Orientation.reindex_finCongr_self _ _).symm.trans hAo)
    · simpa [extChartAt_coe, extChartAt_coe_symm] using hd
  obtain ⟨hdet, hd⟩ := key (f y) hp hL hdeg
  obtain ⟨V, hV, hVo, hVc, hVi, hVs⟩ := Canon.eventually_chartExpression (f := (f : M → M))
    isOpen_univ (mem_univ y) f.continuous.continuousOn f.injective.injOn L
  set g := fun v => c (f (c.symm v))
  have hg0 : g (c y) = c y := by simp [g, c, hp]
  have hLg : ∀ v ∈ V, L.symm (g v) = L.symm (chartAt (EuclideanSpace ℝ (Fin n)) (f y)
      (f (c.symm v))) := fun v _ => by rw [hp]
  have hVgc : ContinuousOn g V :=
    (L.continuous.comp_continuousOn (hVc.congr hLg)).congr fun v _ => (L.apply_symm_apply _).symm
  have hVgi : InjOn g V := fun v hv w hw hvw => hVi hv hw (by
    show L.symm _ = L.symm _
    rw [← hLg v hv, ← hLg w hw, hvw])
  have hgd : Canon.IsOrientationPreservingAt g (c y) := by
    have hLd : Canon.IsOrientationPreservingAt L ((fun v => L.symm (g v)) (c y)) :=
      (Canon.isOrientationPreservingAt_linear_iff L _).2 hdet
    have := Canon.IsOrientationPreservingAt.comp (f := fun v => L.symm (g v)) (g := L) hLd hd
      (L.symm.continuous.continuousAt.comp (hVgc.continuousAt hV))
      (Eventually.of_forall fun _ => L.continuous.continuousAt)
      (eventually_mem_nhdsWithin.mono fun v hv hvw => hv (L.injective hvw))
    rw [Canon.isOrientationPreservingAt_iff] at this ⊢
    exact this.congr (Eventually.of_forall fun v => L.apply_symm_apply (g v))
  set E := he.toOpenPartialHomeomorph e
  set τ := c.symm.trans E.symm
  have hcy : c.symm (c y) = y := c.left_inv (mem_chart_source _ y)
  have hsrc : c y ∈ τ.source := ⟨c.map_source (mem_chart_source _ y), by
    show c.symm (c y) ∈ E.target
    rw [hcy]
    exact E.map_source (mem_univ p)⟩
  have hτ : τ (c y) = p := by
    show E.symm (c.symm (c y)) = p
    rw [hcy]
    exact E.left_inv (mem_univ p)
  have hconj := Bridge.otherPreservingAt_conj hsrc hgd hg0
    ((eventually_mem_set.2 hV).mono fun v hv => hVgc.continuousAt (hVo.mem_nhds hv))
  rw [hτ, Canon.isOrientationPreservingAt_iff] at hconj
  rw [Canon.isOrientationPreservingAt_iff]
  refine hconj.congr ?_
  have hs : c.source ∈ 𝓝 y := c.open_source.mem_nhds (mem_chart_source _ y)
  filter_upwards [he.continuous.continuousAt.preimage_mem_nhds hs,
    (f.continuous.comp he.continuous).continuousAt.preimage_mem_nhds
      (show c.source ∈ 𝓝 (f (e p)) by rwa [hp])] with v hv hfv
  show E.symm (c.symm (c (f (c.symm (c (E v)))))) = E.symm (f (e v))
  rw [show E v = e v from rfl, c.left_inv hv,
    c.left_inv (show f (e v) ∈ c.source from hfv)]

end Manifold.Orientation

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- A homeomorphism of local degree one at the centre of an embedded plane carries the unit
circle to a loop homotopic to it off the centre. -/
theorem homotopic_comp_circle {y : S} {e : EuclideanSpace ℝ (Fin 2) → S} (he : IsOpenEmbedding e)
    (he0 : e 0 = y) {c : C(Circle, ↥({y}ᶜ : Set S))}
    (hc : ∀ z : Circle, (c z : S) = e (Complex.orthonormalBasisOneI.repr z))
    (f : S ≃ₜ S) (hf : f y = y)
    (hor : Canon.IsOrientationPreservingAt
      (fun v => (he.toOpenPartialHomeomorph e).symm (f (e v))) 0)
    {f' : ↥({y}ᶜ : Set S) ≃ₜ ↥({y}ᶜ : Set S)} (hf' : ∀ z, (f' z : S) = f z) :
    ((f' : C(↥({y}ᶜ : Set S), ↥({y}ᶜ : Set S))).comp c).Homotopic c := by
  let j : C({v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, ↥({y}ᶜ : Set S)) :=
    ⟨fun v => ⟨e v, fun h => v.2 (he.injective ((mem_singleton_iff.1 h).trans he0.symm))⟩,
      (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let u : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun z => ⟨Complex.orthonormalBasisOneI.repr z,
      mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans z.norm_coe)⟩, by fun_prop⟩
  obtain ⟨ρ, hρ, hρE⟩ := Metric.mem_nhds_iff.1 (((f.continuous.comp he.continuous).continuousAt
    (x := 0)).preimage_mem_nhds (he.isOpen_range.mem_nhds ⟨0, show e 0 = f (e 0) by
      rw [he0, hf]⟩))
  obtain ⟨r, ⟨F, hF, hFh⟩, hr, hrρ⟩ := (hor.and (Ioo_mem_nhdsGT hρ)).exists
  let s : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :=
    ⟨fun w => ⟨r • (w : EuclideanSpace ℝ (Fin 2)),
      smul_ne_zero hr.ne' (ne_of_mem_sphere w.2 one_ne_zero)⟩, by fun_prop⟩
  have hs : (Canon.sphereToPunctured 2).Homotopic s := by
    refine Canon.homotopic_of_family
      (fun t w => AffineMap.lineMap (1 : ℝ) r t • (w : EuclideanSpace ℝ (Fin 2))) (by fun_prop)
      (fun t w => smul_ne_zero ?_ (ne_of_mem_sphere w.2 one_ne_zero))
      (fun w => by simp [Canon.sphereToPunctured]) fun w => by simp [s]
    rw [AffineMap.lineMap_apply_ring']
    nlinarith [t.2.1, t.2.2, hr, mul_nonneg t.2.1 hr.le]
  have hcu : c = j.comp ((Canon.sphereToPunctured 2).comp u) :=
    ContinuousMap.ext fun z => Subtype.ext (hc z)
  have himage : (f' : C(↥({y}ᶜ : Set S), ↥({y}ᶜ : Set S))).comp (j.comp s) = j.comp F := by
    refine ContinuousMap.ext fun w => Subtype.ext ((hf' _).trans ?_)
    have hmem : r • (w : EuclideanSpace ℝ (Fin 2)) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg hr.le]
      exact hrρ
    obtain ⟨v, hv⟩ := hρE hmem
    show f (e (r • (w : EuclideanSpace ℝ (Fin 2)))) = e (F w)
    have hinv : ∀ x, (he.toOpenPartialHomeomorph e).symm (e x) = x := fun x =>
      he.toOpenPartialHomeomorph_left_inv _
    have h0 : (he.toOpenPartialHomeomorph e).symm (f (e 0)) = 0 := by
      rw [he0, hf, ← he0, hinv]
    rw [hF w]
    simp only [zero_add]
    rw [h0, sub_zero, show f (e (r • (w : EuclideanSpace ℝ (Fin 2)))) = e v from
      hv.symm, hinv]
  rw [hcu]
  have h2 := ((ContinuousMap.Homotopic.refl (f' : C(↥({y}ᶜ : Set S), ↥({y}ᶜ : Set S)))).comp
    ((ContinuousMap.Homotopic.refl j).comp hs))
  rw [himage] at h2
  exact (h2.trans ((ContinuousMap.Homotopic.refl j).comp hFh)).comp
    (ContinuousMap.Homotopic.refl u)

end Surface
