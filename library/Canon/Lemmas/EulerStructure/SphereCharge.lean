/-
The Euler structure of the 3-sphere presented by the empty link.
-/
import Canon.EulerStructure.Charge
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.EulerStructure.SphereField
import Canon.Lemmas.EulerStructure.SphereTwist

/-!
# The Euler structure of the 3-sphere presented by the empty link

Turaev presents the smooth Euler structures of the manifold obtained by surgery on a framed link
of the 3-sphere by charges (`Manifold3.IsChargeStructure`).  For the empty link the surgery is
the 3-sphere itself, there is no solid torus and the charge is empty: the condition is that a
field `u` without zeros represents the opposite of its class acted on by the class of a knot.
The field `x ↦ x i` of the unit quaternions does: its opposite `x ↦ -x i` is `-∂/∂θ` on a tube of
a great circle (`Knot.SphereTube.isTwistOn_tube_neg_one`), and all fields without zeros of the
3-sphere are homologous (`Manifold3.IsChargeStructure.homologousOn_univ_quatFrame`).

## Main results

* `Manifold3.IsChargeStructure.isRelativeOn_univ_quatFrame`: a field with continuous coefficients
  without common zero in the quaternion frame is a relative vector field on the sphere.
* `Manifold3.IsChargeStructure.homologousOn_univ_quatFrame`: two such fields are homologous.
* `Knot.SphereTube.isTwistOn_tube_neg_one`: the field with the coefficients
  `Knot.SphereTube.twistCoeff` is the twist of the field `x ↦ -x i` along a great circle.
* `Manifold3.isChargeField_emptyTube`: the field `x ↦ x i` represents the Euler structure of the
  exterior of the empty link for the empty charge.
* `Manifold3.isChargeStructure_emptyTube`: its class is the Euler structure of the 3-sphere
  presented by the empty link.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Manifold3.IsChargeStructure

/-- A vector field of the 3-sphere whose coefficients in the quaternion frame are continuous and
do not vanish together is a relative vector field on the whole sphere, which has no boundary. -/
theorem isRelativeOn_univ_quatFrame {c : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
    EuclideanSpace ℝ (Fin 3)} (hc : Continuous c) (h0 : ∀ x, c x ≠ 0) :
    IsRelativeOn (∅ : Set (ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) univ
      (fun x => Manifold.quatFrame x (c x)) :=
  ⟨(Manifold.continuous_quatFrame.comp (continuous_id.prodMk hc)).continuousOn,
    fun x _ h => h0 x ((Manifold.quatFrame x).map_eq_zero_iff.1 h),
    fun c hc => absurd hc (notMem_empty c)⟩

/-- Two vector fields of the 3-sphere whose coefficients in the quaternion frame are continuous
and do not vanish together are homologous: on the complement of a point, which is contractible,
the coefficients are homotopic as maps to the non-zero vectors of `ℝ³`. -/
theorem homologousOn_univ_quatFrame {c c' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
    EuclideanSpace ℝ (Fin 3)} (hc : Continuous c) (hc' : Continuous c') (h0 : ∀ x, c x ≠ 0)
    (h0' : ∀ x, c' x ≠ 0) :
    HomologousOn (∅ : Set (ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) univ
      (fun x => Manifold.quatFrame x (c x)) (fun x => Manifold.quatFrame x (c' x)) := by
  refine ⟨isRelativeOn_univ_quatFrame hc h0, isRelativeOn_univ_quatFrame hc' h0', fun x _ => ?_⟩
  obtain ⟨F, hF, hne, h01⟩ := SmoothEulerStructure.exists_homotopy_quatFrame hc hc' h0 h0' x
  have hsub :
      connectedComponentIn (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x \ {x} ⊆
        ({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := fun y hy => hy.2
  exact ⟨F, hF.mono (prod_mono (subset_univ _) hsub),
    fun t _ => ⟨fun y hy => hne t y hy.2, fun c hc => absurd hc (notMem_empty c)⟩,
    fun y hy => h01 y hy.2⟩

end Manifold3.IsChargeStructure

namespace Knot.SphereTube

/-- The twist along the great circle, in its tube twisted `-1` times, of the field `x ↦ -x i` of
the 3-sphere is the field with the coefficients `Knot.SphereTube.twistCoeff` in the quaternion
frame: the circles of the tube are orbits of the right multiplication by the quaternions
`e^{it}`, so that the field `x ↦ -x i` is `-∂/∂θ` on the whole tube. -/
theorem isTwistOn_tube_neg_one :
    Manifold3.IsChargeStructure.IsTwistOn univ (tube (-1))
      (fun x => Manifold.quatFrame x (-EuclideanSpace.single 0 1))
      (fun x => Manifold.quatFrame x (twistCoeff x)) :=
  ⟨by rw [interior_univ]; exact subset_univ _,
    fun t w hw => ⟨quatFrame_neg_single_tubeMap t w, quatFrame_twistCoeff_tubeMap t hw⟩,
    fun x _ hx => congrArg (Manifold.quatFrame x) (twistCoeff_of_notMem_closedTube hx)⟩

end Knot.SphereTube

namespace Manifold3

open SmoothEulerStructure IsChargeStructure

/-- The exterior of the tube of the empty link is the whole sphere. -/
theorem exterior_emptyTube : CGP.emptyTube.exterior = univ := by
  unfold Knot.Tube.exterior Knot.Tube.openTube
  rw [iUnion_of_empty, compl_empty]

/-- The field `x ↦ x i` of the 3-sphere represents the Euler structure of the empty link, which
has no charge: its opposite `x ↦ -x i` is `-∂/∂θ` on a tube of a great circle, and the twist of
the opposite along the great circle is homologous to the field, as all fields without zeros of
the 3-sphere are. -/
theorem isChargeField_emptyTube (k : Fin 0 → ℤ) :
    IsChargeField CGP.emptyTube k
      (fun x => Manifold.quatFrame x (EuclideanSpace.single 0 1)) := by
  have he : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ 0 := fun h => by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simp at h2
  have hne : (-EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ 0 := neg_ne_zero.2 he
  refine ⟨Knot.SphereTube.greatCircle, Knot.SphereTube.tube (-1),
    ⟨fun x => Manifold.quatFrame x (-EuclideanSpace.single 0 1), ?_, ?_⟩, fun j => j.elim0⟩
  · rw [range_eq_empty, exterior_emptyTube]
    refine ⟨fun x => Manifold.quatFrame x (EuclideanSpace.single 0 1),
      homologousOn_univ_quatFrame continuous_const continuous_const (fun _ => he) (fun _ => he),
      fun c hc => absurd hc (notMem_empty c), fun x _ _ => ?_⟩
    exact map_neg _ _
  · rw [range_eq_empty, exterior_emptyTube]
    exact ⟨fun x => Manifold.quatFrame x (-EuclideanSpace.single 0 1),
      fun x => Manifold.quatFrame x (Knot.SphereTube.twistCoeff x),
      homologousOn_univ_quatFrame continuous_const continuous_const (fun _ => hne) (fun _ => hne),
      Knot.SphereTube.isTwistOn_tube_neg_one,
      homologousOn_univ_quatFrame
        (Knot.SphereTube.continuous_twistCoeff.comp continuous_subtype_val) continuous_const
        Knot.SphereTube.twistCoeff_ne_zero (fun _ => he)⟩

/-- **The Euler structure of the 3-sphere presented by the empty link.**  The 3-sphere is the
result of the surgery on the empty link, through the identity, and the class of the field
`x ↦ x i` of the unit quaternions is the Euler structure presented by the empty charge. -/
theorem isChargeStructure_emptyTube (k : Fin 0 → ℤ) :
    IsChargeStructure (Manifold.sphereOrientation 3) CGP.emptyTube id k
      (SmoothEulerStructure.mk _ isRelativeVectorField_quatFrame_single) := by
  refine ⟨CGP.isSurgeryMap_id_emptyTube, fun j => j.elim0,
    fun x => Manifold.quatFrame x (EuclideanSpace.single 0 1),
    CGP.emptyLink, CGP.emptyTube,
    fun x => Manifold.quatFrame x (EuclideanSpace.single 0 1),
    fun x => Manifold.quatFrame x (EuclideanSpace.single 0 1),
    fun x => Manifold.quatFrame x (EuclideanSpace.single 0 1),
    isRelativeVectorField_quatFrame_single, isChargeField_emptyTube k,
    ⟨fun i => i.elim0, fun j => j.elim0⟩,
    fun y _ => ?_, fun j => j.elim0,
    ⟨fun i => i.elim0, fun i => i.elim0, fun x _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩, rfl⟩
  rw [mfderiv_id]
  rfl

end Manifold3
