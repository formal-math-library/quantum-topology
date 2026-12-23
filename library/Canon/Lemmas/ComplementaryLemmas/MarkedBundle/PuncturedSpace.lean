import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.EmptySurface
import Canon.Lemmas.ComplementaryLemmas.OrientationPullback
import Canon.Lemmas.InstantonFloer.ClutchingLoop
import Canon.Lemmas.InstantonFloer.ClutchingSection
import Canon.Lemmas.InstantonFloer.PlaneModel
import Canon.Lemmas.Links2.Rotation.UnitQuaternion

/-!
# The complement of a plane in four-space

The clutching maps define a map from the complement of a plane in four-space to `SO(3)` that does
not lift to the unit quaternions.
-/

open Set MulOpposite Bundle Manifold InstantonFloer Metric Topology Published2.Rotation
open scoped ContDiff Quaternion

noncomputable section

namespace ComplementaryLemmas.PuncturedSpace

/-- The normal coordinate is continuous. -/
theorem continuous_normalCoord : Continuous normalCoord :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((EuclideanSpace.proj (2 : Fin 4)).continuous.prodMk
      (EuclideanSpace.proj (3 : Fin 4)).continuous)

/-- The complement of the plane `q₂ = q₃ = 0`. -/
def space : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨{q | normalCoord q ≠ 0}, isOpen_ne.preimage continuous_normalCoord⟩

/-- The Euclidean metric. -/
@[reducible] def metric : RiemannianBundle fun x : space => TangentSpace (𝓡 4) x :=
  let g := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 4))).toRiemannianMetric
  ⟨⟨fun x => g.inner x, fun x => g.symm x, fun x => g.pos x, fun x => g.continuousAt x,
    fun x => g.isVonNBounded x⟩⟩

attribute [local instance] metric

/-- The differential of the inclusion is the identity. -/
theorem hasMFDerivAt_val (x : space) :
    HasMFDerivAt (𝓡 4) (𝓡 4) (Subtype.val : space → EuclideanSpace ℝ (Fin 4)) x
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) := by
  have h : writtenInExtChartAt (𝓡 4) (𝓡 4) x
      (Subtype.val : space → EuclideanSpace ℝ (Fin 4)) =ᶠ[𝓝 x.1] id := by
    filter_upwards [space.2.mem_nhds x.2] with y hy
    exact congrArg Subtype.val
      ((space.openPartialHomeomorphSubtypeCoe ⟨x⟩).left_inv (x := ⟨y, hy⟩) trivial)
  exact ⟨continuous_subtype_val.continuousAt, (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq
    (h.filter_mono nhdsWithin_le_nhds) h.self_of_nhds⟩

/-- The standard orientation. -/
def orientation : TangentOrientation (𝓡 4) space 4 :=
  (OrientationPullback.existsUnique_isPreservedBy PlaneSurface.orientation contMDiff_subtype_val
    fun x => (hasMFDerivAt_val x).mfderiv ▸ Function.injective_id).choose

/-- The map to `SO(3)` given by the clutching maps. -/
def rotation (x : space) : SO3 := clutchingMap (normalCoord x)

/-- It is continuous. -/
theorem continuous_rotation : Continuous rotation :=
  continuousOn_clutchingMap.comp_continuous
    (continuous_normalCoord.comp continuous_subtype_val) fun x => x.2

/-- It does not lift to the unit quaternions. -/
theorem not_exists_lift : ¬ ∃ c : space → sphere (0 : ℍ[ℝ]) 1, Continuous c ∧
    ∀ x, ofUnitQuaternion (c x) = rotation x := by
  rintro ⟨c, hc, hcx⟩
  let p : ℝ → space := fun θ => ⟨!₂[0, 0, Real.cos θ, Real.sin θ], fun h => by
    have h2 : Real.cos θ = 0 := congrArg Complex.re h
    have h3 : Real.sin θ = 0 := congrArg Complex.im h
    simpa [h2, h3] using Real.sin_sq_add_cos_sq θ⟩
  have hp : Continuous p := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _
    fin_cases j
    exacts [continuous_const, continuous_const, Real.continuous_cos, Real.continuous_sin]
  have hz (θ : ℝ) : normalCoord (p θ) = Complex.exp (θ * Complex.I) := by
    apply Complex.ext
    · exact (Complex.exp_ofReal_mul_I_re θ).symm
    · exact (Complex.exp_ofReal_mul_I_im θ).symm
  have hpair (θ : ℝ) : Quaternion.adPair (c (p θ)) = Quaternion.adPair (clutchingLift θ) := by
    rw [← columns_ofUnitQuaternion, hcx, rotation, hz]
    exact colPair_clutchingMap_exp θ
  have hturn : c (p (2 * Real.pi)) = c (p 0) :=
    congrArg c (Subtype.ext (by simp [p]))
  have h0 : clutchingLift 0 ≠ -clutchingLift 0 := fun h => by
    have : Real.cos (0 / 2) = -Real.cos (0 / 2) :=
      congrArg (fun q : sphere (0 : ℍ[ℝ]) 1 => (q : ℍ[ℝ]).imJ) h
    norm_num at this
  rcases Quaternion.adPair_eq_iff.1 (hpair 0) with h | h
  · have h' := congrFun (Quaternion.isCoveringMap_adPairCover.eq_of_comp_eq (hc.comp hp)
      continuous_clutchingLift (funext fun θ => Subtype.ext (hpair θ)) 0 h.symm) (2 * Real.pi)
    exact h0 (h.trans (hturn.symm.trans (h'.trans clutchingLift_two_pi)))
  · have h' := congrFun (Quaternion.isCoveringMap_adPairCover.eq_of_comp_eq (hc.comp hp)
      (continuous_neg.comp continuous_clutchingLift) (funext fun θ => Subtype.ext
        ((hpair θ).trans (Quaternion.adPair_neg _).symm)) 0 (by simp [h])) (2 * Real.pi)
    simp only [Function.comp_apply, clutchingLift_two_pi, neg_neg, hturn] at h'
    exact h0 (h.trans (congrArg Neg.neg h'))

end ComplementaryLemmas.PuncturedSpace
