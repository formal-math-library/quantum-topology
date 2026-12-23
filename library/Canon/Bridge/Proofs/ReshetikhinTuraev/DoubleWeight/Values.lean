/-
Values on tubes whose exterior receives the complement of a framed link in space.
-/
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Lagrangian
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.PresentedTubes

/-!
# Values on tubes below the complement of a link

The complement of a framed link in space maps to the complement of the cores of tubes.  Some
components are carried onto the tubes, and the longitudes of the others go to loops that bound
discs.  Then the values on the meridians and longitudes of the tubes are among those that the
linking matrix allows.  Inside a composite of bordisms this bounds the preimage under the relation
of the exterior of what extends over the second factor.

## Main results

* `Canon.IsEmbeddedTubeFamily.values_mem_linkingRelation_of_map`
* `Canon.Bordism.relationPreimage_le_linkingRelation_of_map`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff Matrix

namespace Canon

/-- Squeezing multiplies the points of the unit circle by one positive number. -/
theorem squeeze_of_norm_eq_one {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : ‖z‖ = 1) :
    squeeze d z = ((d * (√2)⁻¹ : ℝ) : ℂ) * z := by
  rw [squeeze_eq hd, hz, Complex.real_smul]
  norm_num

section

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {T : SpatialFramedLink}
  (e : κ ⊕ ι ≃ Fin T.numComponents)
  {τT : Fin T.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The values on tubes are allowed by the linking matrix of a link whose complement maps to their
exterior, the components of the tubes going onto them and the other longitudes to boundaries of
discs. -/
theorem IsEmbeddedTubeFamily.values_mem_linkingRelation_of_map {Z : Type} [TopologicalSpace Z]
    {θ : ι → Circle × ℂ → Z} (hθ : IsEmbeddedTubeFamily θ)
    (hτT : T.toLink.HasTubeFramings τT T.framingNumber)
    (hpos : ∀ a, PreservesOrientationAt SolidTorus.coverManifoldOrientation
      (standardOrientation 3) (τT a) 0)
    (f : C(↥(T.toLink.sphereImage)ᶜ, coresExterior θ)) {δ : ℝ} (hδ : 0 < δ)
    (hθT : ∀ j p (q : ↥(T.toLink.sphereImage)ᶜ), q.1 = toSphereThree (τT (e (.inr j)) p) →
      (f q : Z) = θ j (Link.tubeCover (p.1, squeeze δ p.2)))
    (hdisc : ∀ a, ∃ D : C(ℂ, coresExterior θ), ∀ (t : unitInterval)
      (q : ↥(T.toLink.sphereImage)ᶜ), q.1 = toSphereThree (τT (e (.inl a)) (t, 1)) →
        D (unitPoint t) = f q)
    (u : RealFirstCohomology (coresExterior θ)) :
    hθ.values u ∈ linkingRelation (T.linkingMatrix.submatrix e e) := by
  classical
  set v := RealFirstCohomology.map f u
  have hoff : ∀ a (t : ℝ) {z : ℂ}, z ≠ 0 →
      toSphereThree (τT a (t, z)) ∈ T.toLink.sphereImageᶜ := fun a t z hz hm => by
    rw [← hτT.1.tubeCores_toSphereThree] at hm
    exact hz (hτT.1.isTubeSystem_toSphereThree.mem_tubeCores_iff.1 hm)
  have hu1 : unitPoint 1 = unitPoint 0 := by rw [← unitPoint_add_one 0]; simp
  let lm : ∀ a, Path (X := ↥(T.toLink.sphereImage)ᶜ)
      ⟨_, hoff a 0 (z := unitPoint 0) (Circle.coe_ne_zero _)⟩
      ⟨_, hoff a 0 (z := unitPoint 0) (Circle.coe_ne_zero _)⟩ := fun a =>
    { toFun := fun t => ⟨_, hoff a 0 (z := unitPoint t) (Circle.coe_ne_zero _)⟩
      continuous_toFun := ((contMDiff_toSphereThree.continuous.comp
        ((hτT.1.smooth a).continuous.comp (continuous_const.prodMk
          (contDiff_unitPoint.continuous.comp continuous_subtype_val)))).subtype_mk _)
      source' := rfl
      target' := Subtype.ext (by simp only [Set.Icc.coe_one, hu1]) }
  let ll : ∀ a, Path (X := ↥(T.toLink.sphereImage)ᶜ)
      ⟨_, hoff a 0 (z := 1) one_ne_zero⟩ ⟨_, hoff a 0 (z := 1) one_ne_zero⟩ := fun a =>
    { toFun := fun t => ⟨_, hoff a t (z := 1) one_ne_zero⟩
      continuous_toFun := ((contMDiff_toSphereThree.continuous.comp
        ((hτT.1.smooth a).continuous.comp
          (continuous_subtype_val.prodMk continuous_const))).subtype_mk _)
      source' := rfl
      target' := Subtype.ext (by
        simpa using congrArg toSphereThree (hτT.1.periodic a 0 1)) }
  set x : Fin T.numComponents → ℝ := fun a => v (loopCycleClass (lm a)) with hx
  have hrow : ∀ r, (((T.linkingMatrix.submatrix e e).map (Int.cast : ℤ → ℝ)) *ᵥ
      fun k => x (e k)) r = v (loopCycleClass (ll (e r))) := fun r => by
    rw [T.value_longitude_eq_sum hτT hpos v lm (fun _ _ => rfl) (e r) (ll (e r)) fun _ => rfl]
    exact e.sum_comp fun k => (T.linkingMatrix (e r) k : ℝ) * x k
  have hf : ∀ {y : ↥(T.toLink.sphereImage)ᶜ} (p : Path y y),
      v (loopCycleClass p) = u (loopCycleClass (p.map f.continuous)) := fun p =>
    congrArg u (singularHomologyMap_loopCycleClass f p)
  have hexp : ∀ t : ℝ, AddCircle.toCircle ((t : ℝ) : UnitAddCircle) =
      Circle.exp (2 * Real.pi * t) := fun t => by rw [AddCircle.toCircle_apply_mk, div_one]
  have hc : 0 < δ * (√2)⁻¹ := mul_pos hδ (inv_pos.2 (by positivity))
  refine mem_linkingRelation.2 ⟨fun k => x (e k), fun a => ?_, funext fun j => ?_,
    funext fun j => ?_⟩
  · obtain ⟨D, hD⟩ := hdisc a
    rw [hrow, hf, loopCycleClass_eq_zero_of_disc _ D fun t => (hD t _ rfl).symm, map_zero]
  · show v _ = u (hθ.meridianClass j)
    rw [hf]
    refine congrArg u (hθ.loopCycleClass_eq_map_torus j hc (Pi.single 0 1) _ fun t => ?_)
    refine (hθT j (0, unitPoint t) _ rfl).trans ?_
    show θ j (Link.tubeCover (0, squeeze δ (unitPoint t))) = θ j
      (AddCircle.toCircle ((((t : ℝ) * ((Pi.single 0 1 : Fin 2 → ℤ) 1 : ℤ) : ℝ)) : UnitAddCircle),
        _ * (AddCircle.toCircle
          ((((t : ℝ) * ((Pi.single 0 1 : Fin 2 → ℤ) 0 : ℤ) : ℝ)) : UnitAddCircle) : ℂ))
    rw [squeeze_of_norm_eq_one hδ (z := unitPoint t) (Circle.norm_coe _)]
    simp [Link.tubeCover, unitPoint, hexp]
  · rw [hrow, hf]
    refine congrArg u (hθ.loopCycleClass_eq_map_torus j hc (Pi.single 1 1) _ fun t => ?_)
    refine (hθT j (t, 1) _ rfl).trans ?_
    show θ j (Link.tubeCover ((t : ℝ), squeeze δ 1)) = θ j
      (AddCircle.toCircle ((((t : ℝ) * ((Pi.single 1 1 : Fin 2 → ℤ) 1 : ℤ) : ℝ)) : UnitAddCircle),
        _ * (AddCircle.toCircle
          ((((t : ℝ) * ((Pi.single 1 1 : Fin 2 → ℤ) 0 : ℤ) : ℝ)) : UnitAddCircle) : ℂ))
    rw [squeeze_of_norm_eq_one hδ norm_one]
    simp [Link.tubeCover, hexp]

namespace Bordism

variable {Y : ClosedOrientedManifold 2} {W : Bordism ExtendedSurface.empty.surface Y}
  (V : Bordism Y ExtendedSurface.empty.surface) {τ : ι → Circle × ℂ → W.carrier}

/-- What the tubes in the first factor allow to extend over the second is among the values allowed
by a link whose complement maps to their exterior in the composite. -/
theorem relationPreimage_le_linkingRelation_of_map (h : IsFramedLinkTubes W.orientation τ)
    (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior W.carrier)
    (hτT : T.toLink.HasTubeFramings τT T.framingNumber)
    (hpos : ∀ a, PreservesOrientationAt SolidTorus.coverManifoldOrientation
      (standardOrientation 3) (τT a) 0)
    (f : C(↥(T.toLink.sphereImage)ᶜ, coresExterior (W.compTubes V τ))) {δ : ℝ} (hδ : 0 < δ)
    (hτ : ∀ j p (q : ↥(T.toLink.sphereImage)ᶜ), q.1 = toSphereThree (τT (e (.inr j)) p) →
      (f q : (W.comp V).carrier) = (W.gluing V).inl (τ j (Link.tubeCover (p.1, squeeze δ p.2))))
    (hdisc : ∀ a, ∃ D : C(ℂ, coresExterior (W.compTubes V τ)), ∀ (t : unitInterval)
      (q : ↥(T.toLink.sphereImage)ᶜ), q.1 = toSphereThree (τT (e (.inl a)) (t, 1)) →
        D (unitPoint t) = f q) :
    relationPreimage (W.exteriorRelation h.isEmbeddedTubeFamily hint)
        (V.pullLagrangian ExtendedSurface.empty.lagrangian) ≤
      linkingRelation (T.linkingMatrix.submatrix e e) := by
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  rw [← W.relationPreimage_exteriorRelation_comp V h hint ExtendedSurface.empty.isLagrangian]
  intro v hv
  obtain ⟨w, -, hmem⟩ := mem_relationPreimage.1 hv
  obtain ⟨u, rfl, -⟩ := (mem_exteriorRelation _ _ _).1 hmem
  exact (isFramedLinkTubes_compTubes V h hint).isEmbeddedTubeFamily
    |>.values_mem_linkingRelation_of_map e hτT hpos f hδ hτ hdisc u

end Bordism

end

end Canon

end
