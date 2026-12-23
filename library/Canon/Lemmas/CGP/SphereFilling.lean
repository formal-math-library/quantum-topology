/-
A ball with a ribbon graph as a filling of the sphere without marked points.
-/
import Canon.Lemmas.CGP.HalfFilling
import Canon.Lemmas.CGP.SphereCobordism
import Canon.Lemmas.CGP.UnitBall.Halves
import Canon.Lemmas.SingularCohomology.One

/-!
# A ball with a ribbon graph

A closed ribbon diagram of the cube lies in the half-space `0 < x` of space, which the inverse
stereographic projection carries into an open hemisphere of the 3-sphere.  A rotation carries
this hemisphere into one of the two balls into which the equator cuts the 3-sphere.  So the ball
with this graph is a decorated cobordism to the sphere without marked points, and with the other
ball it glues to the 3-sphere with the graph, whose invariant `Z` is `δ ^ n · η · F'`.

## Main results

* `CGP.DecoratedCobordism.exists_isGluing_sphere_isValue`: the two balls and the value of `Z` on
  their gluing.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Metric

noncomputable section

namespace CGP.UnitBall

/-- The rotation of `ℝ⁴` which carries the first coordinate axis to the last: the reflection
which exchanges the first and last coordinates after that of the second coordinate. -/
def axisRotation : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Submodule.span ℝ {(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4))})ᗮ.reflection.trans
    (Submodule.span ℝ {(EuclideanSpace.single 0 1 - EuclideanSpace.single 3 1 :
      EuclideanSpace ℝ (Fin 4))})ᗮ.reflection

/-- The rotation puts the first coordinate in the last place. -/
theorem axisRotation_apply_three (v : EuclideanSpace ℝ (Fin 4)) : axisRotation v 3 = v 0 := by
  simp only [axisRotation, LinearIsometryEquiv.trans_apply, Submodule.reflection_orthogonal,
    Submodule.reflection_singleton_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq]
  ring

/-- The determinant of the rotation is positive. -/
theorem det_axisRotation_pos :
    0 < LinearMap.det (axisRotation.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have key : ∀ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 →
      LinearMap.det ((Submodule.span ℝ {v})ᗮ.reflection.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = -1 := fun v hv => by
    have h1 := (Submodule.span ℝ {v})ᗮ.det_reflection
    rwa [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
  have e0 : (EuclideanSpace.single 0 1 - EuclideanSpace.single 3 1 :
      EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h => by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) h
  have e1 : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by simp
  rw [axisRotation, LinearIsometryEquiv.toLinearEquiv_trans, LinearEquiv.coe_trans,
    LinearMap.det_comp, key _ e0, key _ e1]
  norm_num

/-- The rotation as a diffeomorphism of the 3-sphere. -/
def sphereRotation : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  have _hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  ⟨Manifold.sphereEquiv axisRotation,
    (Manifold.contMDiff_sphereEquiv (n := 3) axisRotation).of_le le_top,
    (Manifold.contMDiff_sphereEquiv (n := 3) axisRotation.symm).of_le le_top⟩

/-- The rotation preserves the orientation of the 3-sphere. -/
theorem preserves_sphereRotation :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) sphereRotation :=
  (Manifold.preserves_sphereEquiv_iff 3 axisRotation).2 det_axisRotation_pos

end CGP.UnitBall

namespace CGP

variable {r : ℕ} [NeZero r]

/-- The drawing of a closed diagram in the 3-sphere charted over the half-space, rotated into the
upper ball. -/
def ballDrawing (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty) :
    InManifold.Drawing (WeightModuleB r) (BordismB.sphere 2).orientation :=
  (((sphereDrawing Λ).mapDiffeomorph UnitBall.sphereRotation
      UnitBall.preserves_sphereRotation).mapDiffeomorph
    (Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    preserves_diffeomorph_overHalfSpace_sphere).restrict {p | 0 < p.1}
      (isOpen_lt continuous_const continuous_fst)
      (fun _ hp => (Λ.support_subset_openCube hp).1.1.1) (subset_univ _)

/-- The rotated drawing lies on the side of the equator where the last coordinate is
positive. -/
theorem ballg_ballDrawing_neg
    (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ (ballDrawing Λ).nhd) :
    UnitBall.ballg ((ballDrawing Λ).chart p) < 0 := by
  rw [← not_le, UnitBall.ballg_nonneg_iff, not_le]
  show 0 < UnitBall.axisRotation (Knot.stereoInv !₂[p.1, p.2.1, p.2.2] :
    EuclideanSpace ℝ (Fin 4)) 3
  rw [UnitBall.axisRotation_apply_three, Knot.stereoInv_apply]
  have hp' : (0 : ℝ) < p.1 := hp
  simp only [Matrix.cons_val_zero]
  positivity

namespace DecoratedCobordism

set_option maxHeartbeats 800000 in
/-- **A ball with a ribbon graph as a filling of the sphere.**  For `r` not divisible by `4`, a
decorated sphere without marked points and with the zero class, and a closed diagram `Λ` with
colours of degree `0`, one of them projective: there are decorated cobordisms from the empty
surface to the sphere and back with a gluing on which `δ ^ n · η · x` is a value of `Z`, when `x`
is a value of `F'` on `Λ`. -/
theorem exists_isGluing_sphere_isValue (h4 : ¬ 4 ∣ r) {S : DecoratedSurface r}
    (hS : S.surface = ClosedOrientedManifold.sphere 2) (hm : S.marks = ∅)
    (hω : S.cohomologyClass = 0)
    (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) (n : ℤ) {x : ℂ}
    (hx : IsRenormalizedValue r Λ x) :
    ∃ (W : DecoratedCobordism (DecoratedSurface.empty r) S)
      (N : DecoratedCobordism S (DecoratedSurface.empty r))
      (X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)),
      W.IsGluing N X ∧ W.weight = n ∧
        X.IsValue ((lambda r * deltaPlus r) ^ n * (eta r * x)) := by
  obtain ⟨B', j₁, j₂, hB, hside⟩ := UnitBall.exists_isGluing_ball
  obtain ⟨⟨surf, L, hL⟩, k, b, hb, ms, hfin, hinj, hbm, cls, hloop⟩ := S
  simp only at hS
  subst hS
  have : Subsingleton (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have : PreconnectedSpace (ClosedOrientedManifold.sphere 2).carrier := inferInstance
  have : Nonempty (ClosedOrientedManifold.sphere 2).carrier := inferInstance
  have hadm : ∀ y : (BordismB.sphere 2).carrier,
      ∃ (ρ : Fin (ballDrawing Λ).diagram.graph.ribbons) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧
        (ballDrawing Λ).chart ((ballDrawing Λ).diagram.strand ρ s) ∈ connectedComponent y ∧
        Projective ((ballDrawing Λ).diagram.colouring.ribbon ρ) := fun y => by
    obtain ⟨ρ, hρ⟩ := hΛ
    exact ⟨ρ, 1 / 2, ⟨by norm_num, by norm_num⟩,
      by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, hρ⟩
  obtain ⟨W, N, hW, hw⟩ := exists_isGluing_ofClosed (E := DecoratedSurface.empty r)
    (E' := DecoratedSurface.empty r)
    (S := ⟨⟨_, L, hL⟩, k, b, hb, ms, hfin, hinj, hbm, cls, hloop⟩) hm hω hB (ballDrawing Λ)
    (fun p hp hmem => (hside _ hmem).not_gt (ballg_ballDrawing_neg Λ hp)) hdeg hadm n
  refine ⟨W, N, _, hW, hw, ?_⟩
  have hP := ((isSurgeryPresentation_sphereGraph Λ (fun i : Fin 0 => i.elim0)).comp_diffeomorph
    UnitBall.sphereRotation UnitBall.preserves_sphereRotation).comp_diffeomorph
    (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    preserves_diffeomorph_overHalfSpace_sphere
  have hg : (ballDrawing Λ).graph = ((sphereGraph Λ).mapDiffeomorph UnitBall.sphereRotation
      UnitBall.preserves_sphereRotation).mapDiffeomorph
      (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      preserves_diffeomorph_overHalfSpace_sphere := by
    refine (InManifold.Drawing.restrict_graph _ _ _ _ _).trans
      ((InManifold.Drawing.mapDiffeomorph_graph
        ((sphereDrawing Λ).mapDiffeomorph UnitBall.sphereRotation
          UnitBall.preserves_sphereRotation) _ _).trans ?_)
    exact congrArg (fun T => InManifold.mapDiffeomorph T
      (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      preserves_diffeomorph_overHalfSpace_sphere)
      (InManifold.Drawing.mapDiffeomorph_graph (sphereDrawing Λ) _ _)
  rw [← hg] at hP
  have hc : IsCompatible r ((ballDrawing Λ).graph.mapDiffeomorph
      (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier ∞)
      (BordismB.sphere 2).orientation.preserves_diffeomorphOpensTop) 0 :=
    isCompatible_zero_mapDiffeomorph (ballDrawing Λ) hdeg _ _
  have hv := isSurgeryValue_zero_of_emptyTube h4 hc
    (hP.comp_diffeomorph (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier ∞)
      (BordismB.sphere 2).orientation.preserves_diffeomorphOpensTop) hΛ hx
  have h := isValue_ofClosed hx.1 h4 (E := DecoratedSurface.empty r)
    (E' := DecoratedSurface.empty r) (BordismB.sphere 2) (ballDrawing Λ) hdeg hadm n
    (v := x) (Or.inl hv)
  rwa [bettiNumber_one_of_simplyConnectedSpace, map_zero, pow_zero, mul_one] at h

end DecoratedCobordism

end CGP
