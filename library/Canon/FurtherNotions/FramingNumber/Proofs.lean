/-
The number of a framing given by Chern–Weil theory is its Hirzebruch defect: proof.
-/
import Canon.Lemmas.BordismPresentation.Signature.Unique
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollapsedBundleExists
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollarCurvature
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CurvatureForm
import Canon.Lemmas.ComparisonTheorems.FramingNumber.Proofs.Unique
import Canon.Lemmas.ComparisonTheorems.FramingNumber.RelativeClass
import Canon.Lemmas.ComparisonTheorems.FramingNumber.RelativeValue
import Canon.FurtherNotions.FramingNumber.Statements

/-!
# The number of a framing is its Hirzebruch defect: proof

Let `W` be a compact oriented four-manifold bounded by the framed three-manifold `M`.  By the
theorem of Chern and Weil relative to the frame near the boundary, the first Pontryagin class of `W`
relative to the framing is represented by a form with compact support in the interior, and so the
relative Pontryagin number is an integral over `W`.

## Main results

* `ComparisonTheorems.FramingNumber.exists_isRelativePontryaginClass`: the relative Pontryagin class and
  number exist and are unique.
* `ComparisonTheorems.FramingNumber.integral_pontryaginForm_eq`: the number is the integral of the form.
* `ComparisonTheorems.FramingNumber.isFramingNumber_iff_eq_hirzebruchDefect_proved`: the theorem.
-/

open AlgebraicTopology Manifold
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The Pontryagin form of a connection for which the outward normal and the framing are parallel
near the boundary represents the relative first Pontryagin class. -/
theorem representsClass_of_isRelativePontryaginClass (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ)
    {W : BordismB.Bounding (𝓡 3) M o} (D : BoundaryParallelConnection W hsmooth)
    {c : relativeCohomology ℤ W.carrier ℤ (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier) 4}
    (hc : IsRelativePontryaginClass W τ c) :
    RepresentsClass boundingCorners (Manifold.pontryaginForm D.toCovariantDerivative) c := by
  obtain ⟨X, e, he, rfl⟩ := hc
  exact representsClass_pontryaginForm hτ hsmooth D.contMDiff D.isParallel X he

/-- **The integral of the Pontryagin form is the relative first Pontryagin number.** -/
theorem integral_pontryaginForm_eq (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ)
    {W : BordismB.Bounding (𝓡 3) M o} [MeasurableSpace BoundingModel] [BorelSpace BoundingModel]
    (D : BoundaryParallelConnection W hsmooth) {n : ℤ} (hn : IsRelativePontryaginNumber W τ n) :
    integral boundingCorners W.orientation (Manifold.pontryaginForm D.toCovariantDerivative) =
      n := by
  obtain ⟨_, z, hz, ⟨X, e, he, rfl⟩, rfl⟩ := hn
  exact (evalChain_eq_integral_pontryaginForm hτ hsmooth D.contMDiff D.isParallel X he hz).symm

/-- The relative Pontryagin number of any bounding manifold, less three times its signature, is the
number of the framing. -/
theorem isFramingNumber_of_isRelativePontryaginNumber [T2Space M] (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ)
    {W : BordismB.Bounding (𝓡 3) M o} {n s : ℤ} (hn : IsRelativePontryaginNumber W τ n)
    (hs : IsSignature 1 W.orientation s) : IsFramingNumber o τ (n - 3 * s) := by
  let _ : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  obtain ⟨cov, hcov, hpar⟩ := exists_connection_isParallelNearBoundary W hsmooth
  refine ⟨hτ, hsmooth, W, s, cov, hs, hcov, hpar, ?_⟩
  rw [integral_pontryaginForm_eq hτ hsmooth ⟨cov, hcov, hpar⟩ hn]

/-- A bounding manifold has exactly one relative first Pontryagin class and exactly one relative
first Pontryagin number. -/
theorem exists_isRelativePontryaginClass (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ) (W : BordismB.Bounding (𝓡 3) M o) :
    ∃ c n, (∀ c', IsRelativePontryaginClass W τ c' ↔ c' = c) ∧
      ∀ n', IsRelativePontryaginNumber W τ n' ↔ n' = n := by
  obtain ⟨X⟩ := nonempty_collapsedTangentBundle W hτ hsmooth
  obtain ⟨e, he, -⟩ := existsUnique_relativeClass X
  obtain ⟨z, hz⟩ : ∃ z : singularChain W.carrier 4, IsFundamentalCycle W.orientation z := by
    obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle
    revert z
    rw [finrank_euclideanSpace_fin]
    exact fun z hz => ⟨z, hz⟩
  set c := relativeCohomology.map ℤ ℤ 4 (collapse W)
    (fun _ hx => KTheory.collapseIncl_of_mem hx) e with hc
  have hclass : ∀ c', IsRelativePontryaginClass W τ c' ↔ c' = c := fun c' =>
    ⟨fun ⟨Y, e', he', h⟩ => by rw [← h, relativeClass_unique he' he], fun h => ⟨X, e, he, h.symm⟩⟩
  exact ⟨c, relativeCohomology.evalChain ℤ ℤ z hz.2.1 c, hclass, fun n' =>
    ⟨fun ⟨c', z', hz', hc', h⟩ => by
      rw [← h, (hclass c').1 hc']
      exact evalChain_eq_of_isFundamentalCycle W hz' hz c,
    fun h => ⟨c, z, hz, (hclass c).2 rfl, h.symm⟩⟩⟩

/-- **The number of a framing given by Chern–Weil theory is its Hirzebruch defect.**

Route: the source defines the defect and gives no proof.  The tangent bundle descends to `W/M` by
`ComparisonTheorems.FramingNumber.nonempty_collapsedTangentBundle`.  The relative class exists and is
unique by `ComparisonTheorems.FramingNumber.existsUnique_relativeClass` and
`ComparisonTheorems.FramingNumber.relativeClass_unique`.  The theorem of Chern and Weil relative to the
frame is `ComparisonTheorems.FramingNumber.representsClass_pontryaginForm`: the complexified tangent
bundle has two coframes with two forms in common, one of them given by the outward normal and the
framing near the boundary (`ComparisonTheorems.FramingNumber.exists_bounding_coframe_pair`), and these
determine both the relative class
(`ComparisonTheorems.FramingNumber.exists_relative_chernClass_coframes`) and the integrals of the form
over relative cycles (`ComparisonTheorems.FramingNumber.chainIntegral_complexPontryaginForm_eq`).  The
defect does not depend on `W` by `ComparisonTheorems.FramingNumber.isFramingNumber_unique`, which glues
two bounding manifolds and applies Hirzebruch's signature theorem.  Departure: no classifying space
and no general Chern–Weil homomorphism is used. -/
theorem isFramingNumber_iff_eq_hirzebruchDefect_proved {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ)
    (W : BordismB.Bounding (𝓡 3) M o) :
    letI : MeasurableSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) := borel _
    haveI : BorelSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) := ⟨rfl⟩
    Nonempty (CollapsedTangentBundle W τ) ∧
    ∃ (c : relativeCohomology ℤ W.carrier ℤ (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier) 4)
      (n s : ℤ),
      (∀ c', IsRelativePontryaginClass W τ c' ↔ c' = c) ∧
      (∀ n', IsRelativePontryaginNumber W τ n' ↔ n' = n) ∧
      (∀ s', IsSignature 1 W.orientation s' ↔ s' = s) ∧
      (∀ (W' : BordismB.Bounding (𝓡 3) M o) h, IsHirzebruchDefect W' τ h ↔ h = n - 3 * s) ∧
      (∀ D : BoundaryParallelConnection W hsmooth, ∃ R,
        (∀ R', IsCurvature D.toCovariantDerivative R' ↔ R' = R) ∧
        (∀ᶠ x in nhdsSet (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier), R x = 0) ∧
        (∃ K, IsCompact K ∧ K ⊆ ((𝓡∂ 1).prod (𝓡 3)).interior W.carrier ∧
          ∀ x ∉ K, pontryaginForm R x = 0) ∧
        extDeriv ((𝓡∂ 1).prod (𝓡 3)) (pontryaginForm R) = 0 ∧
        RepresentsClass ((𝓡∂ 1).prod (𝓡 3)) (pontryaginForm R) c ∧
        integral ((𝓡∂ 1).prod (𝓡 3)) W.orientation (pontryaginForm R) = n) ∧
      ∀ p : ℝ, IsFramingNumber o τ p ↔ p = n - 3 * s := by
  let _ : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  have : CompactSpace M := W.compactSpace_boundary
  obtain ⟨c, n, hclass, hnumber⟩ := exists_isRelativePontryaginClass hτ hsmooth W
  obtain ⟨s, hs⟩ := exists_isSignature_bounding W
  have hframing := isFramingNumber_of_isRelativePontryaginNumber hτ hsmooth ((hnumber _).2 rfl) hs
  have hdefect : ∀ (W' : BordismB.Bounding (𝓡 3) M o) (n' s' : ℤ),
      IsRelativePontryaginNumber W' τ n' → IsSignature 1 W'.orientation s' →
        n' - 3 * s' = n - 3 * s := fun W' n' s' hn' hs' => by
    exact_mod_cast isFramingNumber_unique
      (isFramingNumber_of_isRelativePontryaginNumber hτ hsmooth hn' hs') hframing
  refine ⟨nonempty_collapsedTangentBundle W hτ hsmooth, c, n, s, hclass, hnumber,
    fun s' => ⟨fun h => W.isSignature_unique h hs, fun h => h ▸ hs⟩, fun W' h => ⟨?_, fun hh => ?_⟩,
    fun D => ?_, fun p => ⟨fun hp => isFramingNumber_unique hp hframing, fun hp => hp ▸ hframing⟩⟩
  · rintro ⟨n', s', hn', hs', rfl⟩
    exact hdefect W' n' s' hn' hs'
  · obtain ⟨-, n', -, hn'⟩ := exists_isRelativePontryaginClass hτ hsmooth W'
    obtain ⟨s', hs'⟩ := exists_isSignature_bounding W'
    exact ⟨n', s', (hn' _).2 rfl, hs', hh.trans (hdefect W' n' s' ((hn' _).2 rfl) hs').symm⟩
  · refine ⟨curvatureForm D.toCovariantDerivative, fun R' => isCurvature_iff D.contMDiff, ?_, ?_,
      ?_, ?_, ?_⟩
    · filter_upwards [eventually_chartCurvature_eq_zero D.contMDiff hsmooth D.isParallel] with x hx
      refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
      have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
      rw [hv]
      exact (curvatureForm_eq_chartCurvature D.contMDiff x (v 0) (v 1) w).trans (by rw [hx]; rfl)
    all_goals rw [pontryaginForm_curvatureForm D.contMDiff]
    · exact exists_isCompact_pontryaginForm_eq_zero D.contMDiff hsmooth D.isParallel
    · exact extDeriv_pontryaginForm
    · exact representsClass_of_isRelativePontryaginClass hτ hsmooth D ((hclass c).2 rfl)
    · exact integral_pontryaginForm_eq hτ hsmooth D ((hnumber _).2 rfl)

end ComparisonTheorems.FramingNumber
