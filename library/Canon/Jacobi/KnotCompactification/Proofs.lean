/-
Proof of the compactification theorem for configurations on a knot.
-/
import Canon.Jacobi.KnotCompactification.Statements
import Canon.Lemmas.Jacobi.Compactification.Corner
import Canon.Lemmas.Jacobi.Compactification.KnotForm

/-!
# Compactified configuration spaces of knots: the proof

* `Jacobi.exists_manifoldWithCorners_knotCompactification_proved`: the compactification is a
  manifold with corners to which the Gauss maps and the form of a diagram extend.
-/

open MeasureTheory
open scoped Manifold ContDiff

namespace Jacobi

/-- **Convergence of configuration space integrals** (Bott–Taubes, after Poirier).

Route: Poirier's in outline, the charts being written down on a closure in a product, which is
compact (`Compactification.isCompact_knotCompactification`).  A point of the closure groups the
vertices by their places; in coordinates about each place that straighten the knot and centre the
pole (`Compactification.nonempty_localCoord`) the scales of the clusters are corner coordinates of
the relative directions (`Compactification.nonempty_coneChart`), and so the closure has corner
parametrisations smooth on the surrounding space (`Compactification.exists_cornerSlice`).
Departures: the strata are not listed; the proof of the charts splits off one level of clusters at
a time.  The product takes every set of vertices, in `S³` and with the pole, where Poirier takes
the connected ones up to translation and scale.  So a Gauss map is not a projection; it extends by a
formula in the directions of the pairs and of the triple that its two ends form with the pole
(`Compactification.gaussOn_knotBlowupMap`), and the form is made of the extensions
(`Compactification.exists_knotForm`).  Integrability comes from finitely many sectors
(`Convergence.integrableOn_density_tuples`), not from the compactness. -/
theorem exists_manifoldWithCorners_knotCompactification_proved
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {t s : ℕ}
    (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree) :
    IsCompact (knotCompactification t s (K 0)) ∧
    Set.InjOn (knotBlowupMap (K 0))
      (knotTupleDomain (K 0) : Set ((Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)))) ∧
    (∃ (_ : ChartedSpace (EuclideanQuadrant (t * 3 + s)) (knotCompactification t s (K 0)))
        (_ : IsManifold (modelWithCornersEuclideanQuadrant (t * 3 + s)) ∞
          (knotCompactification t s (K 0))),
      (ContMDiff (modelWithCornersEuclideanQuadrant (t * 3 + s))
          𝓘(ℝ, (Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)) ×
            (Finset (Option (Fin t ⊕ Fin s)) →
              Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)))
          ∞ (Subtype.val (p := (· ∈ knotCompactification t s (K 0)))) ∧
        ∀ z : knotCompactification t s (K 0), Function.Injective
          (mfderiv (modelWithCornersEuclideanQuadrant (t * 3 + s))
            𝓘(ℝ, (Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)) ×
              (Finset (Option (Fin t ⊕ Fin s)) →
                Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)))
            (Subtype.val (p := (· ∈ knotCompactification t s (K 0)))) z)) ∧
      (∀ z : knotCompactification t s (K 0),
        (modelWithCornersEuclideanQuadrant (t * 3 + s)).IsInteriorPoint z ↔
          (z : (Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)) ×
            (Finset (Option (Fin t ⊕ Fin s)) →
              Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4))) ∈
            knotBlowupMap (K 0) '' knotTupleDomain (K 0)) ∧
      (∀ h : (Fin t × Fin 3) ⊕ Fin s,
        ∃ F : knotCompactification t s (K 0) →
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ContMDiff (modelWithCornersEuclideanQuadrant (t * 3 + s)) (𝓡 2) ∞ F ∧
          ∀ c ∈ (knotTupleDomain (K 0) :
              Set ((Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)))),
            ∀ z : knotCompactification t s (K 0), z.1 = knotBlowupMap (K 0) c →
              (F z : EuclideanSpace ℝ (Fin 3)) = knotGaussMap D (K 0) h c) ∧
      ∀ T : Finset ((Fin t × Fin 3) ⊕ Fin s), D.IsEdgeDirection T →
        ∃ Ω : (z : knotCompactification t s (K 0)) →
            TangentSpace (modelWithCornersEuclideanQuadrant (t * 3 + s)) z
              [⋀^Fin (t * 3 + s)]→L[ℝ] ℝ,
          Manifold.IsSmoothForm (modelWithCornersEuclideanQuadrant (t * 3 + s)) Ω ∧
          ∀ (e : Fin (t * 3 + s) ≃ (Fin t × Fin 3) ⊕ Fin s),
          ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
          ∀ ι : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)) →
              knotCompactification t s (K 0),
            (∀ c, Function.Injective (Sum.elim c.2 fun l => K 0 (c.1 l)) →
              (ι c).1 = knotBlowupMap (K 0) c) →
            ∀ c, Function.Injective (Sum.elim c.2 fun l => K 0 (c.1 l)) →
              Ω (ι c) (fun j => mfderiv 𝓘(ℝ, (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)))
                  (modelWithCornersEuclideanQuadrant (t * 3 + s)) ι c
                  (Sum.elim (fun a : Fin t × Fin 3 =>
                      ((0, Pi.single a.1 (EuclideanSpace.single a.2 1)) :
                        (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))))
                    (fun l => (Pi.single l 1, 0)) (e j))) =
                ε * D.knotConfigurationDensity T (K 0) c) ∧
    ∀ T : Finset ((Fin t × Fin 3) ⊕ Fin s), D.IsEdgeDirection T →
      IntegrableOn (D.knotConfigurationDensity T (K 0)) (knotTupleDomain (K 0)) := by
  have hγ : ContDiff ℝ ∞ (K 0) := contMDiff_iff_contDiff.1 (K.contMDiff' 0)
  have hper : Function.Periodic (K 0) (2 * Real.pi) := K.periodic 0
  have hγ' : ∀ u, deriv (K 0) u ≠ 0 := fun u hu => by
    refine K.mfderiv_ne_zero' 0 u ?_
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv, hu]; rfl)
  have hinj : ∀ u v, K 0 u = K 0 v → ∃ k : ℤ, u - v = k * (2 * Real.pi) :=
    fun u v h => (K.injective' 0 0 u v h).2
  choose S hS using fun z : knotCompactification t s (K 0) =>
    Compactification.exists_cornerSlice hγ hper hγ' hinj z.2
  refine ⟨Compactification.isCompact_knotCompactification hper,
    Compactification.injOn_knotBlowupMap hinj,
    ⟨Compactification.cornerChartedSpace S,
      Compactification.isManifold_cornerChartedSpace S,
      ⟨Compactification.contMDiff_corner_val S, Compactification.injective_mfderiv_corner_val S⟩,
      fun z => ?_, ?_⟩,
    fun T hT => Convergence.integrableOn_density_tuples hγ hper hγ' hinj D hD hT⟩
  · rw [Compactification.isInteriorPoint_corner_iff, hS,
      ← Compactification.mem_blowup_image_iff_injective hγ hper z.2]
  have hunit : ∀ h c, Function.Injective (Diagram.knotPosition (K 0) c) →
      knotGaussMap D (K 0) h c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun h c hc =>
    mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize
      (sub_ne_zero.2 fun e => hD h (hc e)))
  choose F hFQ hF hFval using fun h =>
    Compactification.exists_extension (P := knotGaussMap D (K 0) h)
      (fun z hz => Compactification.exists_gauss_local hγ hper (hD h).symm hz)
      Metric.isClosed_sphere (hunit h)
  let := Compactification.cornerChartedSpace S
  have := Compactification.isManifold_cornerChartedSpace S
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨fun h => ⟨fun z => ⟨F h z, hFQ h z⟩,
    ContMDiff.codRestrict_sphere (Compactification.contMDiff_corner_of_local S (hF h)) _,
    fun c hc z hz => hFval h c hc.2 z hz⟩, fun T hT => ?_⟩
  exact Compactification.exists_knotForm hγ D hD hT S F hF
    (fun h z => mem_sphere_zero_iff_norm.1 (hFQ h z)) hFval

end Jacobi
