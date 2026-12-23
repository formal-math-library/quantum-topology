/-
Blown-up coordinates at a cluster in straight coordinates, and the densities of its faces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterModel
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightCoordinates

/-!
# Blown-up coordinates at a cluster

In straight coordinates at a configuration where a cluster meets, the configuration is given by
the outer configuration, read in straight coordinates at the outer base, and by scale and relative
positions.  Contracting the cluster is a linear map of the coordinates.  The density of the face
is the limit at scale zero of the product of the factors pulled back to outer configuration and
slice.

* `BVBFV.boundaryModelCoordinates`, `BVBFV.interiorModelCoordinates`: the inverse coordinates.
* `BVBFV.boundaryScaling`, `BVBFV.interiorScaling`: the contractions of the cluster.
* `BVBFV.boundaryBlowup`, `BVBFV.interiorBlowup`: configuration of scale, outer configuration and
  relative positions, with `BVBFV.boundaryBlowupRegion`, `BVBFV.interiorBlowupRegion`.
* `BVBFV.boundaryDensity`, `BVBFV.interiorDensity`: the densities.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ}

section Boundary

variable {k' kOut m' mOut : ℕ} (σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k)
  (π : Fin m' ⊕ Fin mOut ≃ Fin m)

/-- The outer configuration and relative positions of a configuration. -/
def boundaryModelCoordinates :
    ConfigurationVector n k m →L[ℝ] BoundaryModel n k' kOut m' mOut :=
  let foot : ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (horizontalProj n).comp (configurationPosition (Sum.inl (σ (Sum.inl 0))))
  ((ContinuousLinearMap.pi fun i => configurationPosition (Sum.inl (σ (Sum.inr i)))).prod
      (ContinuousLinearMap.pi (Fin.cases (motive := fun _ =>
          ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin n)) foot fun i =>
        (ContinuousLinearMap.proj (π (Sum.inr i))).comp (ContinuousLinearMap.snd ℝ _ _)))).prod
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp
        (configurationPosition (Sum.inl (σ (Sum.inl 0))))).prod
      ((ContinuousLinearMap.pi fun i : Fin k' =>
          configurationPosition (Sum.inl (σ (Sum.inl i.succ))) - (horizontalLift n).comp foot).prod
        (ContinuousLinearMap.pi fun b : Fin m' =>
          (ContinuousLinearMap.proj (π (Sum.inl b))).comp (ContinuousLinearMap.snd ℝ _ _) - foot)))

/-- The coordinates invert the model map at scale one. -/
theorem boundaryModelCoordinates_modelMap (z : BoundaryModel n k' kOut m' mOut) :
    boundaryModelCoordinates σ π (boundaryModelMap σ π 1 z) = z := by
  have h0 : (boundaryModelMap σ π 1 z).1 (σ (Sum.inl 0)) =
      horizontalLift n (z.1.2 0) + z.2.1 • EuclideanSpace.single 0 1 := by
    rw [boundaryModelMap_fst_inl]
    simp [boundaryModelBulk]
  have hf : horizontalPart (horizontalLift n (z.1.2 0) + z.2.1 • EuclideanSpace.single 0 1) =
      z.1.2 0 := by
    ext i
    simp [horizontalPart, Fin.succ_ne_zero]
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    (Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
  · simp [boundaryModelCoordinates, configurationPosition_inl, boundaryModelMap_fst_inr]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa [boundaryModelCoordinates, configurationPosition_inl, h0] using hf
    · simp [boundaryModelCoordinates, boundaryModelMap_snd_inr]
  · simp [boundaryModelCoordinates, configurationPosition_inl, h0]
  · simp [boundaryModelCoordinates, configurationPosition_inl, h0, hf, boundaryModelMap_fst_inl,
      boundaryModelBulk]
  · simp [boundaryModelCoordinates, configurationPosition_inl, h0, hf, boundaryModelMap_snd_inl]

/-- The model map at scale one inverts the coordinates. -/
theorem boundaryModelMap_coordinates (w : ConfigurationVector n k m) :
    boundaryModelMap σ π 1 (boundaryModelCoordinates σ π w) = w := by
  refine Prod.ext (funext fun v => ?_) (funext fun b => ?_)
  · obtain ⟨i | i, rfl⟩ := σ.surjective v
    · rw [boundaryModelMap_fst_inl, one_smul]
      obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
      · ext l
        refine Fin.cases ?_ (fun l => ?_) l <;>
          simp [boundaryModelCoordinates, boundaryModelBulk, configurationPosition_inl,
            horizontalPart, Fin.succ_ne_zero]
      · simp [boundaryModelCoordinates, boundaryModelBulk, configurationPosition_inl]
    · simp [boundaryModelMap_fst_inr, boundaryModelCoordinates, configurationPosition_inl]
  · obtain ⟨i | i, rfl⟩ := π.surjective b
    · simp [boundaryModelMap_snd_inl, boundaryModelCoordinates, configurationPosition_inl]
    · simp [boundaryModelMap_snd_inr, boundaryModelCoordinates]

/-- The contraction of the cluster towards the foot of its first point. -/
def boundaryScaling (t : ℝ) : ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m :=
  (boundaryModelMap σ π t).comp (boundaryModelCoordinates σ π)

/-- The configuration with given scale, outer configuration and relative positions. -/
def boundaryBlowup
    (x : ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m')) :
    ConfigurationVector n k m :=
  boundaryModelMap σ π x.1 (x.2.1, boundarySlice x.2.2)

variable (P : PolarisedManifold n) (x₀ : Fin k → P.M) (y₀ : Fin m → P.N) (p₀ : P.N)

/-- The base of the outer bulk points. -/
abbrev outerBulk {l : ℕ} (e : Fin l ⊕ Fin kOut ≃ Fin k) : Fin kOut → P.M :=
  fun i => x₀ (e (Sum.inr i))

/-- The base of the outer boundary points, the point of collapse first. -/
abbrev outerBoundary : Fin (mOut + 1) → P.N :=
  Fin.cons p₀ fun i => y₀ (π (Sum.inr i))

/-- The blown-up coordinates of configurations near the face and on it. -/
def boundaryBlowupRegion :
    Set (ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m')) :=
  {x | 0 ≤ x.1 ∧ x.2.2 ∈ relativeDomain m' ∧
    x.2.1 ∈ straightInterior P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀) ∧
    boundaryBlowup σ π x ∈ straightRegion P x₀ y₀ ∧
    (0 < x.1 → boundaryBlowup σ π x ∈ straightInterior P x₀ y₀)}

/-- The frame of outer configuration and relative positions. -/
def boundaryDensityFrame
    (i : Fin ((kOut * (n + 1) + (mOut + 1) * n) + (k' * (n + 1) + m' * n))) :
    ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m') :=
  Fin.append (fun i => ((0 : ℝ), (configurationBasis n kOut (mOut + 1) i,
      (0 : ConfigurationVector n k' m'))))
    (fun i => ((0 : ℝ), ((0 : ConfigurationVector n kOut (mOut + 1)),
      configurationBasis n k' m' i))) i

/-- The density of the face of the cluster in straight coordinates. -/
def boundaryDensity (G : GaugeData n P.M P.N) (S : List (PointFactor n k m P.M P.N))
    (z : ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m') : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t =>
    wedgeValue (S.map fun j =>
        (⟨j.degree, straightValue P x₀ y₀ G (boundaryBlowup σ π (t, z)) j⟩ :
          HomForm (ConfigurationVector n k m)))
      (fderiv ℝ (boundaryBlowup σ π) (t, z) ∘ boundaryDensityFrame)

end Boundary

section Interior

variable {j kOut : ℕ} (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k)

/-- The outer configuration and relative positions of a configuration. -/
def interiorModelCoordinates : ConfigurationVector n k m →L[ℝ] InteriorModel n j kOut m :=
  ((ContinuousLinearMap.pi (Fin.cases (motive := fun _ =>
        ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (configurationPosition (Sum.inl (σ (Sum.inl 0))))
      fun i => configurationPosition (Sum.inl (σ (Sum.inr i))))).prod
        (ContinuousLinearMap.snd ℝ _ _)).prod
    (ContinuousLinearMap.pi fun i : Fin (j + 1) =>
      configurationPosition (Sum.inl (σ (Sum.inl i.succ))) -
        configurationPosition (Sum.inl (σ (Sum.inl 0))))

/-- The coordinates invert the model map at scale one. -/
theorem interiorModelCoordinates_modelMap (z : InteriorModel n j kOut m) :
    interiorModelCoordinates σ (interiorModelMap σ 1 z) = z := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) ?_) (funext fun i => ?_)
  · refine Fin.cases ?_ (fun i => ?_) i <;>
      simp [interiorModelCoordinates, configurationPosition_inl, interiorModelMap_fst_inl,
        interiorModelMap_fst_inr, interiorModelBulk]
  · rfl
  · simp [interiorModelCoordinates, configurationPosition_inl, interiorModelMap_fst_inl,
      interiorModelBulk]

/-- The model map at scale one inverts the coordinates. -/
theorem interiorModelMap_coordinates (w : ConfigurationVector n k m) :
    interiorModelMap σ 1 (interiorModelCoordinates σ w) = w := by
  refine Prod.ext (funext fun v => ?_) rfl
  obtain ⟨i | i, rfl⟩ := σ.surjective v
  · rw [interiorModelMap_fst_inl, one_smul]
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;>
      simp [interiorModelCoordinates, interiorModelBulk, configurationPosition_inl]
  · simp [interiorModelMap_fst_inr, interiorModelCoordinates, configurationPosition_inl]

/-- The contraction of the cluster towards its first point. -/
def interiorScaling (t : ℝ) : ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m :=
  (interiorModelMap σ t).comp (interiorModelCoordinates σ)

/-- The configuration with given scale, outer configuration and relative positions. -/
def interiorBlowup (x : ℝ × InteriorModel n j kOut m) : ConfigurationVector n k m :=
  interiorModelMap σ x.1 x.2

variable (P : PolarisedManifold n) (x₀ : Fin k → P.M) (y₀ : Fin m → P.N) (z₀ : P.M)

/-- The blown-up coordinates of configurations near the face and on it. -/
def interiorBlowupRegion : Set (ℝ × InteriorModel n j kOut m) :=
  {x | 0 ≤ x.1 ∧ Function.Injective (Fin.cons 0 x.2.2 : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) ∧
    x.2.1 ∈ straightInterior P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀ ∧
    interiorBlowup σ x ∈ straightRegion P x₀ y₀ ∧
    (0 < x.1 → interiorBlowup σ x ∈ straightInterior P x₀ y₀)}

/-- The frame of outer configuration and relative positions on a slice. -/
def interiorDensityFrame
    (i : Fin (((kOut + 1) * (n + 1) + m * n) + (j * (n + 1) + 1 * n))) :
    ℝ × InteriorModel n j kOut m :=
  Fin.append (fun i => ((0 : ℝ), (configurationBasis n (kOut + 1) m i,
      (0 : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))))))
    (fun i => ((0 : ℝ), ((0 : ConfigurationVector n (kOut + 1) m),
      interiorSlice 0 (configurationBasis n j 1 i)))) i

/-- The density of the face of the cluster on the slice `ε` in straight coordinates. -/
def interiorDensity (G : GaugeData n P.M P.N) (S : List (PointFactor n k m P.M P.N)) (ε : ℝ)
    (z : ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t =>
    wedgeValue (S.map fun i =>
        (⟨i.degree, straightValue P x₀ y₀ G (interiorBlowup σ (t, z.1, interiorSlice ε z.2)) i⟩ :
          HomForm (ConfigurationVector n k m)))
      (fderiv ℝ (interiorBlowup σ) (t, z.1, interiorSlice ε z.2) ∘ interiorDensityFrame)

end Interior

end BVBFV
