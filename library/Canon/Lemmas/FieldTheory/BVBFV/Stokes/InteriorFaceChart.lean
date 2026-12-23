/-
The face of a cluster in the interior in straight coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaceLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFibreIntegrable
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightIntegral
import Canon.Lemmas.Manifold.Integral.Frame

/-!
# The face of an interior cluster in straight coordinates

The face of a cluster in the interior, read in straight coordinates at its base, is a sign times
the determinant and the difference of the integrals of the density over the two slices.  The
change from the chart at the point of collapse to that at the base contributes the sign of its
determinant at each relative position, which is absorbed by the signs of straight coordinates.

* `BVBFV.straightSign_interiorModelMap_zero`: the sign of a collapsed configuration.
* `BVBFV.interiorClusterFace_straight`: the face.
-/

open MeasureTheory Module Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m j kOut : ℕ} {σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k} {P : PolarisedManifold n}
  {x₀ : Fin k → P.M} {y₀ : Fin m → P.N} {z₀ : P.M}

/-- **The sign at a collapsed configuration** is that of the outer configuration times the sign of
the point of collapse for each of the other points of the cluster. -/
theorem straightSign_interiorModelMap_zero (hbase : (x₀, y₀) ∈ interiorLocus P σ)
    (hz₀ : z₀ = x₀ (σ (Sum.inl 0))) (b : ConfigurationVector n (kOut + 1) m) :
    straightSign P x₀ y₀ (interiorModelMap σ 0 (b, 0)) =
      straightSign P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀ b *
        Manifold.frameSign (P.orientation.toFun
            (straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b 0)) (fun a =>
          tangentCoordChange (𝓡∂ (n + 1)) z₀
            (straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b 0)
            (straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b 0)
            (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) ^ (j + 1) := by
  set v := interiorModelMap σ 0 (b, 0)
  set x' : Fin (kOut + 1) → P.M := Fin.cons z₀ (outerBulk P x₀ σ)
  set h : P.M → P.M → ℝ := fun c p => Manifold.frameSign (P.orientation.toFun p) fun a =>
    tangentCoordChange (𝓡∂ (n + 1)) c p p
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)
  have hc : ∀ i, straightBulk P x₀ v (σ (Sum.inl i)) = straightBulk P x' b 0 := fun i => by
    have hi : x₀ (σ (Sum.inl i)) = z₀ := (hbase i).trans hz₀.symm
    simp [straightBulk, configurationBulkPoint, v, x', interiorModelMap_fst_inl, hi]
  have ho : ∀ i, straightBulk P x₀ v (σ (Sum.inr i)) = straightBulk P x' b i.succ := fun i => by
    simp [straightBulk, configurationBulkPoint, v, x', interiorModelMap_fst_inr]
  have hcen : ∀ i, x₀ (σ (Sum.inl i)) = z₀ := fun i => (hbase i).trans hz₀.symm
  have hprod : (∏ i, h (x₀ i) (straightBulk P x₀ v i)) =
      (∏ i, h (x' i) (straightBulk P x' b i)) * h z₀ (straightBulk P x' b 0) ^ (j + 1) := by
    rw [← σ.prod_comp, Fintype.prod_sum_type, Fin.prod_univ_succ
      (f := fun i => h (x' i) (straightBulk P x' b i))]
    simp only [hc, ho, hcen, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    simp [x', pow_succ']
    ring
  show (∏ i, h (x₀ i) (straightBulk P x₀ v i)) * _ =
    (∏ i, h (x' i) (straightBulk P x' b i)) * _ * h z₀ (straightBulk P x' b 0) ^ (j + 1)
  rw [hprod, mul_right_comm]
  rfl

variable {G : GaugeData n P.M P.N} {S : List (PointFactor n k m P.M P.N)}

/-- The sign of the frame of the inverse change of charts. -/
private theorem frameSign_chartChange {x : P.M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) z₀).source) :
    Manifold.frameSign (P.orientation.toFun x) (fun a =>
        tangentCoordChange (𝓡∂ (n + 1)) z₀ x x
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) =
      (SignType.sign (LinearMap.det (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) from
          tangentCoordChange (𝓡∂ (n + 1)) x z₀ x).toLinearMap) : ℝ) *
        Manifold.frameSign (P.orientation.toFun x) (fun a =>
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 :
            EuclideanSpace ℝ (Fin (n + 1)))) := by
  set A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    tangentCoordChange (𝓡∂ (n + 1)) x z₀ x
  set B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    tangentCoordChange (𝓡∂ (n + 1)) z₀ x x
  have hAB : ∀ v, A (B v) = v := fun v => by
    simp only [A, B]
    rw [tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩, tangentCoordChange_self hx]
  have hdet : LinearMap.det A.toLinearMap * LinearMap.det B.toLinearMap = 1 := by
    rw [← LinearMap.det_comp, show A.toLinearMap ∘ₗ B.toLinearMap = LinearMap.id from
      LinearMap.ext hAB, LinearMap.det_id]
  have hA : LinearMap.det A.toLinearMap ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hsignB : SignType.sign (LinearMap.det B.toLinearMap) =
      SignType.sign (LinearMap.det A.toLinearMap) := by
    rcases lt_or_gt_of_ne hA with h | h
    · rw [sign_neg h, sign_neg (show LinearMap.det B.toLinearMap < 0 by nlinarith)]
    · rw [sign_pos h, sign_pos (show 0 < LinearMap.det B.toLinearMap by nlinarith)]
  let sb : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)
  have hsb : ⇑sb = fun a => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 := by
    funext a
    simp [sb]
  set o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1)))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) := P.orientation.toFun x
  change Manifold.frameSign o (fun a =>
    B (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) = _
  rw [← hsb, ← hsignB]
  exact (congrArg _ (funext fun a => congrArg B (congrFun hsb a).symm)).trans
    (Manifold.frameSign_comp_basis o sb B.toLinearMap (right_ne_zero_of_mul_eq_one hdet))

/-- The integrals of the integrand over the slices at the point of collapse. -/
private theorem integral_interiorClusterFace_integrand (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hbase : (x₀, y₀) ∈ interiorLocus P σ)
    (hz₀ : z₀ = x₀ (σ (Sum.inl 0))) (hS : ∀ f ∈ S, f.IsRegular)
    {b : ConfigurationVector n (kOut + 1) m}
    (hb : b ∈ straightInterior P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀)
    (hcol : interiorModelMap σ 0 (b, 0) ∈ straightRegion P x₀ y₀) {x : P.M}
    (hx : x = straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b 0)
    (hsrc : x ∈ (extChartAt (𝓡∂ (n + 1)) z₀).source)
    (w : Fin ((kOut + 1) * (n + 1) + m * n) → ConfigurationVector n (kOut + 1) m) :
    let F : ℝ → ℝ := fun ε => ∫ u in interiorDomain (n := n) (j := j) ε,
      limUnder (𝓝[>] 0) fun t =>
        wedgeValue (valueList G S
            (interiorClusterPoints σ (straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b) ε t u)
            (straightBoundary P y₀ b))
          (interiorClusterDeriv σ x ε t u ∘ Fin.append
            (fun i => (straightTangent P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀ b (w i), 0))
            fun i => (0, configurationBasis n j 1 i))
    F 1 - F (-1) = (SignType.sign (LinearMap.det (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) from
          tangentCoordChange (𝓡∂ (n + 1)) x z₀ x).toLinearMap) : ℝ) ^ (j + 1) *
        ((configurationBasis n (kOut + 1) m).det w *
          ((∫ u in interiorDomain 1, interiorDensity σ P x₀ y₀ G S 1 (b, u)) -
            ∫ u in interiorDomain (-1), interiorDensity σ P x₀ y₀ G S (-1) (b, u))) := by
  intro F
  set A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    tangentCoordChange (𝓡∂ (n + 1)) x z₀ x
  set B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    tangentCoordChange (𝓡∂ (n + 1)) z₀ x x
  have hBA : LeftInverse B A := fun v => by
    simp only [A, B]
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hsrc⟩, mem_extChartAt_source x⟩,
      tangentCoordChange_self (mem_extChartAt_source x)]
  have hAB : Function.RightInverse B A := fun v => by
    simp only [A, B]
    rw [tangentCoordChange_comp ⟨⟨hsrc, mem_extChartAt_source x⟩, hsrc⟩,
      tangentCoordChange_self hsrc]
  set c := (configurationBasis n (kOut + 1) m).det w
  have h := integral_interiorDomain_change (ContinuousLinearEquiv.equivOfInverse A B hBA hAB)
    (F := fun ε u => limUnder (𝓝[>] 0) fun t =>
      wedgeValue (valueList G S
          (interiorClusterPoints σ (straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b) ε t u)
          (straightBoundary P y₀ b))
        (interiorClusterDeriv σ x ε t u ∘ Fin.append
          (fun i => (straightTangent P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀ b (w i), 0))
          fun i => (0, configurationBasis n j 1 i)))
    (f := fun δ v => c * interiorDensity σ P x₀ y₀ G S δ (b, v))
    (fun δ _ => (integrableOn_interiorDensity_fibre heta hbase hz₀ hS hb hcol δ).const_mul c)
    fun δ δ' hδ hδ' u hu =>
      (tendsto_interiorClusterFace_integrand hincl heta hbase hz₀ hS hb hcol hx hδ hδ' hu
        w).limUnder_eq
  simp only [integral_const_mul, ← mul_sub] at h
  exact h

/-- The face with the standard basis as the frame of the relative positions. -/
private theorem interiorClusterFace_eq (oM : Manifold.Orientation (𝓡∂ (n + 1)) P.M)
    (L : (Fin k → P.M) → (Fin m → P.N) → List (HomForm (ConfigurationVector n k m)))
    (x' : Fin (kOut + 1) → P.M) (y : Fin m → P.N)
    (w : Fin ((kOut + 1) * (n + 1) + m * n) → ConfigurationVector n (kOut + 1) m) :
    interiorClusterFace σ oM L x' y w =
      (-1 : ℝ) ^ (n * m + 1) *
          (((sortingSign (interiorClusterOrder (n := n) (m := m) σ) : ℤˣ) : ℤ) : ℝ) *
        Manifold.frameSign (oM.toFun (x' 0))
          (fun a => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 :
            EuclideanSpace ℝ (Fin (n + 1)))) ^ (j + 1) *
        ((∫ u in interiorDomain (n := n) (j := j) 1, limUnder (𝓝[>] 0) fun t =>
            wedgeValue (L (interiorClusterPoints σ x' 1 t u) y)
              (interiorClusterDeriv σ (x' 0) 1 t u ∘
                Fin.append (fun i => (w i, 0)) fun i => (0, configurationBasis n j 1 i))) -
          ∫ u in interiorDomain (n := n) (j := j) (-1), limUnder (𝓝[>] 0) fun t =>
            wedgeValue (L (interiorClusterPoints σ x' (-1) t u) y)
              (interiorClusterDeriv σ (x' 0) (-1) t u ∘
                Fin.append (fun i => (w i, 0)) fun i => (0, configurationBasis n j 1 i))) := by
  rw [interiorClusterFace]
  refine congrArg (_ * ·) (congrArg₂ (· - ·) ?_ ?_) <;>
    refine integral_congr_ae (Eventually.of_forall fun u => congrArg _ (funext fun t =>
      congrArg _ (congrArg _ (congrArg _ (funext fun i => congrArg _ ?_))))) <;>
    rw [configurationBasis_apply] <;>
    cases coordinateIndex n j 1 i <;> rfl

/-- **The face of a cluster in the interior in straight coordinates.** -/
theorem interiorClusterFace_straight (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hbase : (x₀, y₀) ∈ interiorLocus P σ)
    (hz₀ : z₀ = x₀ (σ (Sum.inl 0))) (hS : ∀ f ∈ S, f.IsRegular)
    {b : ConfigurationVector n (kOut + 1) m}
    (hb : b ∈ straightInterior P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀)
    (hcol : interiorModelMap σ 0 (b, 0) ∈ straightRegion P x₀ y₀)
    (w : Fin ((kOut + 1) * (n + 1) + m * n) → ConfigurationVector n (kOut + 1) m) :
    straightSign P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀ b *
        interiorClusterFace σ P.orientation (valueList G S)
          (straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b) (straightBoundary P y₀ b)
          (straightTangent P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀ b ∘ w) =
      -straightSign P x₀ y₀ (interiorModelMap σ 0 (b, 0)) *
        ((-1) ^ (n * m) *
          (((sortingSign (interiorClusterOrder (n := n) (m := m) σ) : ℤˣ) : ℤ) : ℝ)) *
        (configurationBasis n (kOut + 1) m).det w *
        ((∫ u in interiorDomain 1, interiorDensity σ P x₀ y₀ G S 1 (b, u)) -
          ∫ u in interiorDomain (-1), interiorDensity σ P x₀ y₀ G S (-1) (b, u)) := by
  rw [straightSign_interiorModelMap_zero hbase hz₀ b]
  have hsrc : straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b 0 ∈
      (extChartAt (𝓡∂ (n + 1)) z₀).source :=
    (extChartAt (𝓡∂ (n + 1)) z₀).map_target (hb.1.1.1 0)
  have hparts := integral_interiorClusterFace_integrand hincl heta hbase hz₀ hS hb hcol rfl
    hsrc w
  rw [frameSign_chartChange hsrc]
  rw [interiorClusterFace_eq]
  simp only [comp_apply]
  rw [hparts]
  ring

end BVBFV
