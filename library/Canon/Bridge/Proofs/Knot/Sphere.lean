import Canon.Other.Proofs.Knot.Sphere.Unknot
import Canon.Knot.Ambient
import Canon.Knot.SphereUnknot
import Canon.Knot.Sphere
import Canon.Bridge.Proofs.Knot.Link

/-!
# The 3-sphere, its subsets and the links in it

The two inverse stereographic projections `Canon.toSphereThree` and `Knot.stereoInv` agree, so
`Canon.Link.sphereImage` is the image of `Knot.Link.toSphere`; equivalence and ambient isotopy
of subsets correspond, the latter in a compact Hausdorff space.
-/

noncomputable section

open Set Topology
open scoped Manifold unitInterval

namespace Knot

/-- The two inverse stereographic projections from the pole `(0, 0, 0, 1)` agree. -/
theorem toSphereThree_eq_stereoInv : Canon.toSphereThree = stereoInv := by
  funext x
  refine Subtype.ext ?_
  rw [stereoInv_apply, norm_sq_eq_sum_three]
  rfl

/-- The pole left out by the inverse stereographic projection is `(0, 0, 0, 1)`. -/
theorem coe_northPole :
    (Canon.SphereThree.northPole : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 1 := by
  ext i
  fin_cases i <;> simp [Canon.SphereThree.northPole, Canon.SphereThree.mk']

namespace Link

variable {n : ℕ}

/-- The sphere image of the period-one form of a link is the image of its link in the 3-sphere. -/
theorem sphereImage_toPeriodOne
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toPeriodOne.sphereImage = L.toSphere.carrier := by
  rw [Canon.Link.sphereImage, toSphereThree_eq_stereoInv, image_toPeriodOne]
  exact (carrier_map L _ _ _ _).symm

end Link

variable {X : Type*} [TopologicalSpace X]

/-- Coarse equivalence of subsets is equivalence by a homeomorphism of the space. -/
theorem coarseEquivalent_iff_areHomeoEquivalent {A B : Set X} :
    CoarseEquivalent A B ↔ Canon.AreHomeoEquivalent A B := Iff.rfl

/-- An isotopy given by a level-preserving homeomorphism of the cylinder is an ambient isotopy. -/
theorem ambientIsotopic_of_areAmbientIsotopic {A B : Set X}
    (h : Canon.AreAmbientIsotopic A B) : AmbientIsotopic A B := by
  obtain ⟨g, ⟨F, hF, hF₀, hF₁⟩, rfl⟩ := h
  have hs : ∀ p, (F.symm p).1 = p.1 := fun p => by simpa using (hF (F.symm p)).symm
  let φ : I → X ≃ₜ X := fun t =>
    { toFun := fun x => (F (t, x)).2
      invFun := fun x => (F.symm (t, x)).2
      left_inv := fun x => by
        change (F.symm (t, (F (t, x)).2)).2 = x
        rw [show (t, (F (t, x)).2) = F (t, x) from Prod.ext (hF (t, x)).symm rfl]
        simp
      right_inv := fun x => by
        change (F (t, (F.symm (t, x)).2)).2 = x
        rw [show (t, (F.symm (t, x)).2) = F.symm (t, x) from Prod.ext (hs (t, x)).symm rfl]
        simp
      continuous_toFun := continuous_snd.comp (F.continuous.comp (Continuous.prodMk_right t))
      continuous_invFun :=
        continuous_snd.comp (F.symm.continuous.comp (Continuous.prodMk_right t)) }
  refine ⟨φ, continuous_snd.comp F.continuous, Homeomorph.ext fun x => ?_, ?_⟩
  · change (F (0, x)).2 = x
    rw [hF₀]
    rfl
  · refine image_congr fun x _ => ?_
    change (F (1, x)).2 = g x
    rw [hF₁]

/-- In a compact Hausdorff space an ambient isotopy gives an isotopy by a level-preserving
homeomorphism of the cylinder. -/
theorem areAmbientIsotopic_of_ambientIsotopic [CompactSpace X] [T2Space X] {A B : Set X}
    (h : AmbientIsotopic A B) : Canon.AreAmbientIsotopic A B := by
  obtain ⟨φ, hφ, h₀, rfl⟩ := h
  let e : I × X ≃ I × X :=
    { toFun := fun p => (p.1, φ p.1 p.2)
      invFun := fun p => (p.1, (φ p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨φ 1, ⟨Continuous.homeoOfEquivCompactToT2 (f := e) (continuous_fst.prodMk hφ),
    fun p => rfl, fun x => ?_, fun x => rfl⟩, rfl⟩
  change ((0 : I), φ 0 x) = (0, x)
  rw [h₀]
  rfl

/-- The two notions of ambient isotopy of subsets of a compact Hausdorff space agree. -/
theorem ambientIsotopic_iff_areAmbientIsotopic [CompactSpace X] [T2Space X] {A B : Set X} :
    AmbientIsotopic A B ↔ Canon.AreAmbientIsotopic A B :=
  ⟨areAmbientIsotopic_of_ambientIsotopic, ambientIsotopic_of_areAmbientIsotopic⟩

/-- A subset of the 3-sphere is an unknot of the sphere when it is ambient isotopic to the great
circle `Knot.sphereUnknot`. -/
theorem isUnknotInSphere_iff {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    Canon.IsUnknotInSphere K ↔ AmbientIsotopic sphereUnknot K := by
  rw [ambientIsotopic_iff_areAmbientIsotopic]
  rfl

end Knot
