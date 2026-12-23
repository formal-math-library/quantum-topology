/-
Statement: the Y_n-equivalence classes of integral homology 3-spheres form a commutative group
under connected sum.
-/
import Canon.Clasper.HomologySphere
import Canon.Manifold3.ConnectedSum
import Canon.Manifold.Orientation.Sphere

/-- For `n ≥ 1`, the oriented connected sum induces a well-defined operation on the set of
`Y_n`-equivalence classes of integral homology 3-spheres, which makes it a commutative group with
the class of the 3-sphere as neutral element.

In detail: any two integral homology spheres have a connected sum which is an integral homology
sphere; and the set of classes carries a commutative group structure in which the product of the
classes of `M` and `N` is the class of `P` whenever `P` is a connected sum of `M` and `N`, and
the unit is the class of every manifold diffeomorphic, preserving orientation, to the standard
3-sphere.

Catalogue: qt-thm-newst-054
First proved or stated (we believe): Goussarov (1999), Finite type invariants and n-equivalence of 3-manifolds; Habiro (2000), Claspers and finite type invariants of links. -/
theorem Clasper.homologySphereYClass_commGroup (n : ℕ) (hn : 1 ≤ n) :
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
        Clasper.HomologySphereYClass.mk n S hS = 1 := sorry
