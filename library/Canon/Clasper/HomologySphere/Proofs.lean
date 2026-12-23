/-
Proof: the Y_n-equivalence classes of integral homology 3-spheres form a commutative group under
connected sum.
-/
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Bridge.Proofs.Clasper.YModels
import Canon.Clasper.HomologySphere.Statements

/-!
# The group of `Y_n`-classes of homology spheres

`Clasper.homologySphereYClass_commGroup_proved` proves `Clasper.homologySphereYClass_commGroup`.
-/

/-- For `n ≥ 1` connected sum makes the `Y_n`-classes of integral homology spheres a commutative
group with the class of the 3-sphere as unit.

Route: departs from the clasper proof of Goussarov and Habiro, which joins every homology sphere to
the 3-sphere by Borromean surgeries (Matveev) and cancels claspers modulo higher degree.  The group
is that of `Canon.yEquivalenceClasses_commGroup_proved`, for claspers in box charts.  Its product is
`Canon.SphereYClass.exists_commGroup_sphere`.  For inverses every class is the value of surgery on a
closed framed braid (`Canon.BraidGroup.exists_isClosureClass`), and descent along the lower central
series of the pure braid groups makes these values units
(`Canon.BraidGroup.SurgeryValuation.isUnit_val`).  The surgeries agree with those on claspers in
star charts by `Clasper.ForthModel.isYSurgery` and `Clasper.StarModel.isYSurgery`, which carries the
group over (`Clasper.homologySphereYClass_commGroup_of_models`). -/
theorem Clasper.homologySphereYClass_commGroup_proved (n : ℕ) (hn : 1 ≤ n) :
    (∀ M N : BordismB.ClosedOrientedManifold 3,
      AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier →
      AlgebraicTopology.HasHomologyOfSphere ℤ 3 N.carrier →
      ∃ P : BordismB.ClosedOrientedManifold 3,
        AlgebraicTopology.HasHomologyOfSphere ℤ 3 P.carrier ∧
          Manifold3.IsConnectedSum M.orientation N.orientation P.orientation) ∧
    ∃ _ : CommGroup (Clasper.HomologySphereYClass n),
      (∀ (M N P : BordismB.ClosedOrientedManifold 3)
        (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier)
        (hN : AlgebraicTopology.HasHomologyOfSphere ℤ 3 N.carrier)
        (hP : AlgebraicTopology.HasHomologyOfSphere ℤ 3 P.carrier),
        Manifold3.IsConnectedSum M.orientation N.orientation P.orientation →
        Clasper.HomologySphereYClass.mk n M hM * Clasper.HomologySphereYClass.mk n N hN =
          Clasper.HomologySphereYClass.mk n P hP) ∧
      ∀ (S : BordismB.ClosedOrientedManifold 3)
        (hS : AlgebraicTopology.HasHomologyOfSphere ℤ 3 S.carrier),
        S.orientation.Diffeomorphic (Manifold.sphereOrientation 3) →
        Clasper.HomologySphereYClass.mk n S hS = 1 :=
  let ⟨_, hψ⟩ := Clasper.ModelBridge.exists_backModel_isCarrying
  Clasper.homologySphereYClass_commGroup_of_models
    (fun _ _ _ hs => Clasper.ModelBridge.forthModel.isYSurgery hs)
    (fun _ _ _ hs => Clasper.StarModel.isYSurgery hψ hs) n hn
