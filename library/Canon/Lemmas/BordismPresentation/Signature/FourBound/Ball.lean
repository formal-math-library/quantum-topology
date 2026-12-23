/-
Four-space as a filling of the sphere, and the classes of twisted spheres.
-/
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Bordism.StableInvariance.Radial
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Double
import Canon.Lemmas.Manifold.CircleExp

/-!
# The ball and the twisted spheres

Four-space fills the unit sphere: off the origin it is the line times the sphere by the logarithm
of the norm.  Two balls glued by a diffeomorphism of the sphere make a twisted sphere, and these
generate the subgroup of classes modulo which fillings are compared.

## Main definitions

* `BordismPresentation.Signature.Filling.ball`: the filling of the sphere by four-space.
* `BordismPresentation.Signature.Filling.twistClasses`: the subgroup of the twisted spheres.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB

namespace Filling

/-- The polar map multiplies the unit sphere by the exponential. -/
theorem norm_radial_exp (p : ℝ × (ClosedOrientedManifold.sphere 3).carrier) :
    ‖Manifold.radial (n := 3) (Real.exp p.1 - 1, p.2)‖ = Real.exp p.1 :=
  (Manifold.norm_radial (n := 3) (p := (Real.exp p.1 - 1, p.2))
    (show -1 < Real.exp p.1 - 1 by linarith [Real.exp_pos p.1])).trans (add_sub_cancel _ _)

/-- Four-space as a filling of the sphere, its end `(t, y) ↦ exp t • y`. -/
def ball : Filling (ClosedOrientedManifold.sphere 3) where
  carrier := EuclideanSpace ℝ (Fin 4)
  orientation := Manifold.Orientation.euclidean 4
  endMap p := Manifold.radial (Real.exp p.1 - 1, p.2)
  isLocalDiffeomorph_endMap p := by
    have hpos : -1 < Real.exp p.1 - 1 := by linarith [Real.exp_pos p.1]
    refine IsLocalDiffeomorphAt.comp (𝓡 4) _
      (f := fun q : ℝ × (ClosedOrientedManifold.sphere 3).carrier => (Real.exp q.1 - 1, q.2)) ?_
      (Manifold.isLocalDiffeomorphAt_radial hpos)
    exact IsLocalDiffeomorphAt.prodMap
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.Eventually.of_forall fun y =>
          (Real.contDiff_exp.sub contDiff_const).contMDiff y)
        (by
          rw [mfderiv_eq_fderiv, ((Real.hasDerivAt_exp p.1).sub_const 1).hasFDerivAt.fderiv]
          have hb : Bijective fun u : ℝ => u * Real.exp p.1 :=
            ⟨fun _ _ h => mul_right_cancel₀ (Real.exp_pos p.1).ne' h,
              fun u => ⟨u / _, div_mul_cancel₀ u (Real.exp_pos p.1).ne'⟩⟩
          exact hb))
      ((Diffeomorph.refl (𝓡 3) (ClosedOrientedManifold.sphere 3).carrier ∞).isLocalDiffeomorph _)
  injective_endMap p q h := by
    have hn := congrArg norm h
    rw [Manifold.norm_radial (by linarith [Real.exp_pos p.1]),
      Manifold.norm_radial (by linarith [Real.exp_pos q.1])] at hn
    have ht : p.1 = q.1 := Real.exp_injective (by simpa using hn)
    refine Prod.ext ht (Subtype.ext ?_)
    simp only [Manifold.radial, ht, add_sub_cancel] at h
    exact smul_right_injective _ (Real.exp_pos q.1).ne' h
  preserves_endMap p := by
    have hd : HasDerivAt (fun t => Real.exp t - 1) (Real.exp p.1) p.1 :=
      (Real.hasDerivAt_exp p.1).sub_const 1
    have hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => Real.exp t - 1) p.1 :=
      hd.differentiableAt.mdifferentiableAt
    exact (Manifold.preservesAt_radial (by norm_num) (by linarith [Real.exp_pos p.1])).comp
      (Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd (Real.exp_pos p.1) _)
        (Manifold.Orientation.preservesAt_id _ _) hf mdifferentiableAt_id)
      (Manifold.contMDiff_radial.mdifferentiableAt (by simp))
      (hf.prodMap mdifferentiableAt_id)
  isClosed_image_ge a := by
    suffices h : (fun p : ℝ × (ClosedOrientedManifold.sphere 3).carrier =>
        Manifold.radial (Real.exp p.1 - 1, p.2)) '' {p | a ≤ p.1} = {x | Real.exp a ≤ ‖x‖} by
      rw [h]; exact isClosed_le continuous_const continuous_norm
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (Real.exp_le_exp.2 hp).trans_eq (norm_radial_exp p).symm
    · intro (hx : Real.exp a ≤ ‖x‖)
      have h0 : 0 < ‖x‖ := (Real.exp_pos a).trans_le hx
      refine ⟨(Real.log ‖x‖, Schoenflies.sphereRetraction 3 x),
        (Real.le_log_iff_exp_le h0).2 hx, ?_⟩
      simp only [Real.exp_log h0]
      exact Manifold.radial_sub_one_retraction (norm_pos_iff.1 h0)
  isCompact_compl a := by
    suffices h : ((fun p : ℝ × (ClosedOrientedManifold.sphere 3).carrier =>
        Manifold.radial (Real.exp p.1 - 1, p.2)) '' {p | a < p.1})ᶜ =
        Metric.closedBall 0 (Real.exp a) by
      rw [h]; exact isCompact_closedBall _ _
    ext x
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, ← not_lt, not_iff_not]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (Real.exp_lt_exp.2 hp).trans_eq (norm_radial_exp p).symm
    · intro hx
      have h0 : 0 < ‖x‖ := (Real.exp_pos a).trans hx
      refine ⟨(Real.log ‖x‖, Schoenflies.sphereRetraction 3 x),
        (Real.lt_log_iff_exp_lt h0).2 hx, ?_⟩
      simp only [Real.exp_log h0]
      exact Manifold.radial_sub_one_retraction (norm_pos_iff.1 h0)

/-- The end of the ball. -/
theorem ball_endMap (t : ℝ) (y : (ClosedOrientedManifold.sphere 3).carrier) :
    ball.endMap (t, y) = Real.exp t • y.val := by
  show Manifold.radial (Real.exp t - 1, y) = _
  rw [Manifold.radial, add_sub_cancel]

/-- The subgroup generated by the classes of twisted spheres, the doubles of two balls glued by a
diffeomorphism of the sphere. -/
def twistClasses : AddSubgroup (BordismGroup 4) :=
  AddSubgroup.closure {x | ∃ (φ : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (ClosedOrientedManifold.sphere 3).carrier)
    (hφ : (ClosedOrientedManifold.sphere 3).orientation.Preserves
      (ClosedOrientedManifold.sphere 3).orientation φ), x = ball.delta (ball.map φ hφ)}

/-- A twisted sphere is one of the twist classes. -/
theorem delta_map_mem_twistClasses
    (φ : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (ClosedOrientedManifold.sphere 3).carrier)
    (hφ : (ClosedOrientedManifold.sphere 3).orientation.Preserves
      (ClosedOrientedManifold.sphere 3).orientation φ) :
    ball.delta (ball.map φ hφ) ∈ twistClasses :=
  AddSubgroup.subset_closure ⟨φ, hφ, rfl⟩

end Filling

end BordismPresentation.Signature
