/-
The first Pontryagin number of a closed four-manifold, and of the complex projective plane.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollapsedBundleExists
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexChern
import Canon.Lemmas.ComparisonTheorems.FramingNumber.RelativeValue
import Canon.Lemmas.Manifold.Pontryagin.EmptyFilling
import Canon.Lemmas.Manifold.Pontryagin.PlaneData
import Canon.Lemmas.RelativeCohomology.ForgetPoint

/-!
# The first Pontryagin number of a closed four-manifold

A closed oriented four-manifold bounds the manifold without points.  So the value of its first
Pontryagin class on the fundamental class is the integral of the Pontryagin form.  For the complex
projective plane it is three.

## Main results

* `ComparisonTheorems.FramingNumber.linearCombination_eq_integral_form`: the number as an integral.
* `ComparisonTheorems.FramingNumber.linearCombination_projectivePlane`: the complex projective plane.
-/

open AlgebraicTopology Bundle KTheory Manifold Module Set
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

/-- The value on a cycle of a cocycle in the class given by a relative class. -/
theorem linearCombination_eq_evalChain {R A X : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [TopologicalSpace X] {S : Set X} {n : ℕ} {c : relativeCohomology R X A S (n + 1)}
    {φ : singularCocyclesB R X A (n + 1)}
    (h : Submodule.Quotient.mk φ = relativeCohomology.forget R X A S (n + 1) c)
    {z : singularChain X (n + 1)} (hz : singularChainBoundary X (n + 1) z = 0) :
    Finsupp.linearCombination ℤ φ.1 z =
      relativeCohomology.evalChain R A z (hz ▸ zero_mem _) c := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_mk_iff.1 h)
  rw [relativeCohomology.evalChain_mk, ← sub_eq_zero, ← linearCombination_sub_cochain]
  refine (congrArg (fun θ => Finsupp.linearCombination ℤ θ z) hη).symm.trans ?_
  rw [linearCombination_singularCoboundary_eq, hz, map_zero]

/-- The map of the tangent bundle of a manifold diffeomorphic to `W` to the bundle over `W/M`. -/
def tangentBundleMap {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {W : BordismB.Bounding (𝓡 3) M o}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (X : CollapsedTangentBundle W τ) {V : Type} [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) V] [IsManifold (𝓡 4) ∞ V]
    (d : V ≃ₘ^∞⟮𝓡 4, boundingCorners⟯ W.carrier) :
    BundleMap ℝ (EuclideanSpace ℝ (Fin 4)) (fun x : V => TangentSpace (𝓡 4) x)
      (EuclideanSpace ℝ (Fin 4)) X.E where
  baseMap x := collapse W (d x)
  fiberEquiv x := (d.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.trans
    (X.fiberEquiv (d x))
  continuous_toFun := X.continuous_fiberEquiv.comp
    (d.contMDiff_toFun.continuous_tangentMap (by simp))

/-- **The first Pontryagin number of a closed four-manifold** is the integral of the Pontryagin form
of tangent data. -/
theorem linearCombination_eq_integral_form (V : BordismB.ClosedOrientedManifold 4) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : TangentData (𝓡 4) V.carrier F) {φ : singularCocyclesB ℤ V.carrier ℤ 4}
    (hφ : IsChernClass (Complexified (EuclideanSpace ℝ (Fin 4)))
      (fun x : V.carrier => Complexified (TangentSpace (𝓡 4) x)) 2 (-Submodule.Quotient.mk φ))
    {z : singularChain V.carrier 4} (hz : IsFundamentalCycle V.orientation z) :
    Finsupp.linearCombination ℤ φ.1 z = integral (𝓡 4) V.orientation D.form := by
  let _ : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  let Y := BordismB.ClosedOrientedManifold.empty 3
  let τ : (p : Y.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
    fun p => isEmptyElim p
  have hτ : IsFraming Y.orientation τ :=
    ⟨continuous_of_const fun q => isEmptyElim q.1, fun p => isEmptyElim p⟩
  have hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ :=
    ⟨fun {p} => isEmptyElim p, fun {p} => isEmptyElim p, fun _ p => isEmptyElim p⟩
  obtain ⟨W, d, cov, hd, hcov, hpar, hint⟩ :=
    exists_bounding_diffeomorph_of_isEmpty Y.orientation τ V D
  obtain ⟨X⟩ := nonempty_collapsedTangentBundle W hτ hsmooth
  have : Nonempty (CollapsedSpace W) := ⟨collapsePoint _⟩
  obtain ⟨c, hc, -⟩ := existsUnique_isChernClass_complexified (EuclideanSpace ℝ (Fin 4)) X.E 2
  obtain ⟨e, he⟩ := (relativeCohomology.forget_singleton_bijective ℤ ℤ
    (collapsePoint (boundingCorners.boundary W.carrier)) 2).2 (-c)
  obtain rfl : -relativeCohomology.forget ℤ _ ℤ _ 4 e = c := by rw [he, neg_neg]
  have hnat := IsChernClass.eq_map_complexified (tangentBundleMap X d) rfl hφ hc
  rw [← hint, ← evalChain_eq_integral_pontryaginForm hτ hsmooth hcov hpar X hc
    (isFundamentalCycle_push hz (by simp) d hd)]
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ e
  let f : C(V.carrier, W.carrier) := ⟨d, d.continuous⟩
  have h : Submodule.Quotient.mk φ = relativeCohomology.forget ℤ V.carrier ℤ
      (f ⁻¹' boundingCorners.boundary W.carrier) 4
      (relativeCohomology.map ℤ ℤ 4 f (mapsTo_preimage f _) (relativeCohomology.map ℤ ℤ 4
        (collapse W) (fun _ hx => collapseIncl_of_mem hx) (Submodule.Quotient.mk ψ))) :=
    neg_injective (hnat.trans (map_neg _ _))
  rw [linearCombination_eq_evalChain h hz.boundary_eq_zero]
  exact congrArg _ (linearCombination_singularChainPush 4 f
    (ψ.1 ∘ singularSimplexMap 4 (collapse W)) z).symm

/-- **The first Pontryagin number of the complex projective plane is three.** -/
theorem linearCombination_projectivePlane {φ : singularCocyclesB ℤ Kirby.ProjectivePlane ℤ 4}
    (hφ : IsChernClass (Complexified (EuclideanSpace ℝ (Fin 4)))
      (fun x : Kirby.ProjectivePlane => Complexified (TangentSpace (𝓡 4) x)) 2
        (-Submodule.Quotient.mk φ)) {z : singularChain Kirby.ProjectivePlane 4}
    (hz : IsFundamentalCycle Kirby.ProjectivePlane.orientation z) :
    Finsupp.linearCombination ℤ φ.1 z = 3 := by
  have h := linearCombination_eq_integral_form
    { carrier := Kirby.ProjectivePlane, orientation := Kirby.ProjectivePlane.orientation }
    PlaneProjection.tangentData hφ hz
  exact_mod_cast h.trans PlaneProjection.integral_tangentData_form

end ComparisonTheorems.FramingNumber
