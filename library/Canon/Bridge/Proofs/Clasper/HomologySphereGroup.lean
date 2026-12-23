/-
The group of Y_n-classes of homology spheres, transferred from the other part of the library.
-/
import Canon.Bridge.Proofs.Manifold.ConnectedSumHomologySphere
import Canon.Bridge.Proofs.Manifold.HomologySphereDegrees
import Canon.Clasper.HomologySphere
import Canon.Manifold.Orientation.Sphere
import Canon.Other.Proofs.FiniteType.ThreeManifold.YEquivalence.Proofs
import Mathlib.Algebra.Group.TransferInstance

/-!
# The group of `Y_n`-classes of homology spheres

If `Y_n`-equivalence of connected manifolds is that of the other part of the library, then so are the classes
of homology spheres,
connected sums and the class of the sphere, and the commutative group of
`Canon.yEquivalenceClasses_commGroup_proved` is one on `Clasper.HomologySphereYClass n`.

## Main results

* `Clasper.HomologySphereYClass.otherEquiv`: the two sets of classes.
* `Clasper.homologySphereYClass_commGroup_of_yEquivalent_iff`: the group.
-/

open scoped Manifold

noncomputable section

namespace Clasper

/-- Homology spheres of this library, as those of the other. -/
def homologySphereEquivOther :
    {M : BordismB.ClosedOrientedManifold 3 //
      AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier} ≃ Canon.OrientedHomologySphere where
  toFun M := ⟨M.1.toOther,
    (BordismB.ClosedOrientedManifold.isIntegralHomologySphere_iff_other M.1).1 M.2⟩
  invFun M := ⟨.ofOther M.toClosedOrientedManifold,
    (BordismB.ClosedOrientedManifold.isIntegralHomologySphere_iff_other _).2
      M.isIntegralHomologySphere⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {n : ℕ} (h : ∀ M N : BordismB.ClosedOrientedManifold 3, ConnectedSpace M.carrier →
  (YEquivalent n M N ↔ Canon.IsYEquivalent n M.toOther N.toOther))

/-- The two sets of classes of homology spheres, when the relations agree. -/
def HomologySphereYClass.otherEquiv : HomologySphereYClass n ≃ Canon.SphereYClass n :=
  Quot.congr homologySphereEquivOther fun M N =>
    h M.1 N.1 (homologySphereEquivOther M).isIntegralHomologySphere.connectedSpace

include h in
/-- The classes form a commutative group under connected sum, when the relations agree. -/
theorem homologySphereYClass_commGroup_of_yEquivalent_iff (hn : 1 ≤ n) :
    (∀ M N : BordismB.ClosedOrientedManifold 3,
      AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier →
      AlgebraicTopology.HasHomologyOfSphere ℤ 3 N.carrier →
      ∃ P : BordismB.ClosedOrientedManifold 3,
        AlgebraicTopology.HasHomologyOfSphere ℤ 3 P.carrier ∧
          Manifold3.IsConnectedSum M.orientation N.orientation P.orientation) ∧
    ∃ _ : CommGroup (HomologySphereYClass n),
      (∀ (M N P : BordismB.ClosedOrientedManifold 3)
        (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier)
        (hN : AlgebraicTopology.HasHomologyOfSphere ℤ 3 N.carrier)
        (hP : AlgebraicTopology.HasHomologyOfSphere ℤ 3 P.carrier),
        Manifold3.IsConnectedSum M.orientation N.orientation P.orientation →
        HomologySphereYClass.mk n M hM * HomologySphereYClass.mk n N hN =
          HomologySphereYClass.mk n P hP) ∧
      ∀ (S : BordismB.ClosedOrientedManifold 3)
        (hS : AlgebraicTopology.HasHomologyOfSphere ℤ 3 S.carrier),
        S.orientation.Diffeomorphic (Manifold.sphereOrientation 3) →
        HomologySphereYClass.mk n S hS = 1 := by
  obtain ⟨hex, -, G, hmul, hone⟩ := Canon.yEquivalenceClasses_commGroup_proved hn
  let : CommGroup (Canon.SphereYClass n) := G
  refine ⟨fun M N hM hN => ?_, (HomologySphereYClass.otherEquiv h).commGroup,
    fun M N P hM hN hP hs => ?_, fun S hS hd => ?_⟩
  · obtain ⟨S, hS⟩ := hex (homologySphereEquivOther ⟨M, hM⟩) (homologySphereEquivOther ⟨N, hN⟩)
    exact ⟨_, (homologySphereEquivOther.symm S).2, hS.isConnectedSum (m := 2)⟩
  · let := (HomologySphereYClass.otherEquiv h).commGroup
    apply (HomologySphereYClass.otherEquiv h).injective
    have := (homologySphereEquivOther ⟨M, hM⟩).isIntegralHomologySphere.connectedSpace
    have := (homologySphereEquivOther ⟨N, hN⟩).isIntegralHomologySphere.connectedSpace
    exact ((HomologySphereYClass.otherEquiv h).mulEquiv.map_mul _ _).trans
      (hmul _ _ (homologySphereEquivOther ⟨P, hP⟩) (hs.toOther (m := 2) two_ne_zero))
  · let := (HomologySphereYClass.otherEquiv h).commGroup
    apply (HomologySphereYClass.otherEquiv h).injective
    obtain ⟨f, -⟩ := hd
    exact (hone (homologySphereEquivOther ⟨S, hS⟩) ⟨f.toHomeomorph⟩).trans
      (HomologySphereYClass.otherEquiv h).mulEquiv.map_one.symm

end Clasper
