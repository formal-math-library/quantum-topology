/-
Tests for the set of classes of integral homology 3-spheres under `Y_n`-equivalence.
-/
import Canon.Clasper.HomologySphere
import Canon.Lemmas.Clasper.HomologySphere
import Canon.Lemmas.Clasper.TwistedYHomology
import Canon.Clasper.YSurgery.Sanity
import Canon.AlgebraicTopology.HomologySphere.Sanity
import Canon.Manifold3.ConnectedSum.Sanity
import Canon.Manifold3.HomologySphere.Sanity

/-!
# Tests for `HomologySphereYClass`
-/

namespace Clasper.HomologySphereSanity

open scoped Manifold ContDiff

open Clasper.YSurgerySanity

variable {n : ℕ} {M N : BordismB.ClosedOrientedManifold 3}

/-- Property. Two integral homology spheres have the same class exactly when they are
`Y_n`-equivalent. -/
theorem mk_eq_mk_iff {hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier}
    {hN : AlgebraicTopology.HasHomologyOfSphere ℤ 3 N.carrier} :
    HomologySphereYClass.mk n M hM = HomologySphereYClass.mk n N hN ↔ YEquivalent n M N :=
  HomologySphereYClass.mk_eq_mk_iff

/-- Property. A `Y_n`-surgery between integral homology spheres does not change the class: the
classes are coarser than the classes up to orientation-preserving diffeomorphism as soon as some
`Y_n`-surgery relates two homology spheres which are not diffeomorphic. -/
theorem mk_eq_mk_of_isYSurgery {hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier}
    {hN : AlgebraicTopology.HasHomologyOfSphere ℤ 3 N.carrier} (h : IsYSurgery n M N) :
    HomologySphereYClass.mk n M hM = HomologySphereYClass.mk n N hN :=
  HomologySphereYClass.mk_eq_mk_iff.2 (YEquivalent.of_isYSurgery h)

/-- Property. Integral homology spheres related by an orientation-preserving diffeomorphism
have the same class, for every `n`. -/
theorem mk_eq_mk_of_diffeomorphic {hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier}
    {hN : AlgebraicTopology.HasHomologyOfSphere ℤ 3 N.carrier}
    (h : M.orientation.Diffeomorphic N.orientation) :
    HomologySphereYClass.mk n M hM = HomologySphereYClass.mk n N hN :=
  HomologySphereYClass.mk_eq_mk_iff.2 (YEquivalent.of_diffeomorphic n h)

/-- Property. Every class is the class of an integral homology sphere. -/
theorem exists_eq_mk (c : HomologySphereYClass n) : ∃ M h, c = HomologySphereYClass.mk n M h :=
  c.exists_eq_mk

/-- Property. For `n = 0` the classes are the classes of integral homology spheres up to
orientation-preserving diffeomorphism. -/
theorem mk_zero_eq_mk_zero_iff {hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier}
    {hN : AlgebraicTopology.HasHomologyOfSphere ℤ 3 N.carrier} :
    HomologySphereYClass.mk 0 M hM = HomologySphereYClass.mk 0 N hN ↔
      M.orientation.Diffeomorphic N.orientation :=
  HomologySphereYClass.mk_eq_mk_iff.trans yEquivalent_zero_iff

/-- Example. The 3-sphere is an integral homology sphere, so it has a class; the 3-sphere with
the opposite orientation has the same class, for every `n`. -/
theorem mk_unitSphere_eq_mk_reverse (n : ℕ) :
    HomologySphereYClass.mk n (BordismB.unitSphere 3)
        (AlgebraicTopology.hasHomologyOfSphere_sphere ℤ 3) =
      HomologySphereYClass.mk n (BordismB.unitSphere 3).reverse
        (AlgebraicTopology.hasHomologyOfSphere_sphere ℤ 3) :=
  HomologySphereYClass.mk_eq_mk_iff.2 (yEquivalent_unitSphere_reverse n)

/-- Non-example. The empty manifold is not an integral homology sphere, so it has no class. -/
theorem not_hasHomologyOfSphere_empty :
    ¬ AlgebraicTopology.HasHomologyOfSphere ℤ 3
      (BordismB.ClosedOrientedManifold.empty 3).carrier :=
  AlgebraicTopology.not_hasHomologyOfSphere_empty ℤ 3

/-- Example. The set of classes is not empty: it contains the class of the 3-sphere. -/
theorem nonempty_homologySphereYClass (n : ℕ) : Nonempty (HomologySphereYClass n) :=
  ⟨HomologySphereYClass.mk n (BordismB.unitSphere 3)
    (AlgebraicTopology.hasHomologyOfSphere_sphere ℤ 3)⟩

/-- Property. An integral homology sphere is connected: the classes are classes of connected
closed oriented 3-manifolds, the manifolds of the source. -/
theorem connectedSpace_of_hasHomologyOfSphere
    (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier) : ConnectedSpace M.carrier :=
  have := AlgebraicTopology.HasHomologyOfSphere.pathConnectedSpace (R := ℤ) (by norm_num) hM
  inferInstance

/-- Property. Every class is the class of a closed connected 3-manifold with trivial first
homology: the classes are classes of integral homology spheres in the sense of
`Manifold3.IsIntegralHomologySphere` as well. -/
theorem exists_eq_mk_isIntegralHomologySphere (c : HomologySphereYClass n) :
    ∃ M h, c = HomologySphereYClass.mk n M h ∧
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier := by
  obtain ⟨M, h, rfl⟩ := c.exists_eq_mk
  exact ⟨M, h, rfl, Manifold3.isIntegralHomologySphere_of_hasHomologyOfSphere (by simp) h⟩

/-- Property (levels `0` and `1`).  Integral homology spheres with the same class for `n = 0`,
that is, related by an orientation-preserving diffeomorphism, are related by a single
`Y_1`-surgery, the surgery on a Y-clasper in a ball whose leaves are unknotted and unlinked; so
they have the same class for `n = 1`. -/
theorem isYSurgery_one_of_mk_zero_eq {hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier}
    {hN : AlgebraicTopology.HasHomologyOfSphere ℤ 3 N.carrier}
    (h : HomologySphereYClass.mk 0 M hM = HomologySphereYClass.mk 0 N hN) :
    IsYSurgery 1 M N ∧ HomologySphereYClass.mk 1 M hM = HomologySphereYClass.mk 1 N hN := by
  have := (connectedSpace_of_hasHomologyOfSphere hM).toNonempty
  have hs : IsYSurgery 1 M N := isYSurgery_one_of_diffeomorphic (mk_zero_eq_mk_zero_iff.1 h)
  exact ⟨hs, mk_eq_mk_of_isYSurgery hs⟩

/-- Example (two classes).  The surgery with coefficient `1` on the trefoil of the 3-sphere, a
surgery description of the Poincaré homology sphere, is an integral homology sphere which is
not simply connected; so no diffeomorphism relates it to the 3-sphere, and for `n = 0` its
class is different from the class of the 3-sphere. -/
theorem exists_mk_zero_ne_mk_zero_unitSphere :
    ∃ (P : BordismB.ClosedOrientedManifold 3)
      (hP : AlgebraicTopology.HasHomologyOfSphere ℤ 3 P.carrier),
      ¬ SimplyConnectedSpace P.carrier ∧
        HomologySphereYClass.mk 0 P hP ≠
          HomologySphereYClass.mk 0 (BordismB.unitSphere 3)
            (AlgebraicTopology.hasHomologyOfSphere_sphere ℤ 3) := by
  obtain ⟨N, _, _, _, _, oN, -, _, -, hH, hns, hne⟩ :=
    AlgebraicTopology.exists_hasHomologyOfSphere_three_not_simplyConnectedSpace (by decide)
  refine ⟨{ carrier := N, orientation := oN }, hH, hns, fun h => ?_⟩
  obtain ⟨f, -⟩ := mk_zero_eq_mk_zero_iff.1 h
  exact hne.false f.toHomeomorph.toHomotopyEquiv

/-- Property (the chains stay among homology spheres).  A closed oriented 3-manifold which is
`Y_n`-equivalent to an integral homology sphere is connected and has trivial first homology: it
is an integral homology sphere in the sense of `Manifold3.IsIntegralHomologySphere`.  So the
chain of surgeries and diffeomorphisms behind an equality of classes, which by definition may
pass through arbitrary closed oriented 3-manifolds, passes through closed connected
3-manifolds with trivial first homology only. -/
theorem isIntegralHomologySphere_of_yEquivalent
    (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier) (h : YEquivalent n M N) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier :=
  h.isIntegralHomologySphere_iff.1
    (Manifold3.isIntegralHomologySphere_of_hasHomologyOfSphere (by simp) hM)

/-- Property.  On the closed connected 3-manifolds with trivial first homology, `Y_n`-equivalence
is the equivalence relation generated among them by the `Y_n`-surgeries and the
orientation-preserving diffeomorphisms: the relation of the source, which is stated for
integral homology spheres. -/
theorem yEquivalent_iff_eqvGen_isIntegralHomologySphere
    {M N : {P : BordismB.ClosedOrientedManifold 3 //
      Manifold3.IsIntegralHomologySphere (𝓡 3) P.carrier}} :
    YEquivalent n M.1 N.1 ↔
      Relation.EqvGen
        (fun A B : {P : BordismB.ClosedOrientedManifold 3 //
            Manifold3.IsIntegralHomologySphere (𝓡 3) P.carrier} =>
          IsYSurgery n A.1 B.1 ∨ A.1.orientation.Diffeomorphic B.1.orientation) M N :=
  Clasper.yEquivalent_iff_eqvGen_isIntegralHomologySphere

/-- Property (classes among homology spheres only).  Two integral homology spheres have the same
class exactly when they are related by the equivalence relation generated, among the closed
connected 3-manifolds with trivial first homology, by `Y_n`-surgeries and orientation-preserving
diffeomorphisms: allowing arbitrary manifolds in between identifies no further spheres. -/
theorem mk_eq_mk_iff_eqvGen_isIntegralHomologySphere
    {hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier}
    {hN : AlgebraicTopology.HasHomologyOfSphere ℤ 3 N.carrier} :
    HomologySphereYClass.mk n M hM = HomologySphereYClass.mk n N hN ↔
      Relation.EqvGen
        (fun A B : {P : BordismB.ClosedOrientedManifold 3 //
            Manifold3.IsIntegralHomologySphere (𝓡 3) P.carrier} =>
          IsYSurgery n A.1 B.1 ∨ A.1.orientation.Diffeomorphic B.1.orientation)
        ⟨M, Manifold3.isIntegralHomologySphere_of_hasHomologyOfSphere (by simp) hM⟩
        ⟨N, Manifold3.isIntegralHomologySphere_of_hasHomologyOfSphere (by simp) hN⟩ :=
  mk_eq_mk_iff.trans (yEquivalent_iff_eqvGen_isIntegralHomologySphere
    (M := ⟨M, Manifold3.isIntegralHomologySphere_of_hasHomologyOfSphere (by simp) hM⟩)
    (N := ⟨N, Manifold3.isIntegralHomologySphere_of_hasHomologyOfSphere (by simp) hN⟩))

/-- Non-example.  No integral homology sphere is `Y_n`-equivalent to `S¹ × S²`, for any `n`: a
closed oriented 3-manifold homeomorphic to `S¹ × S²` is not related to a manifold which has a
class, so the classes see more than the connectedness of the manifolds. -/
theorem not_yEquivalent_of_homeomorph_circle_prod
    (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier)
    (e : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ N.carrier) :
    ¬ YEquivalent n M N :=
  Clasper.not_yEquivalent_of_homeomorph_circle_prod n
    (Manifold3.isIntegralHomologySphere_of_hasHomologyOfSphere (by simp) hM) e

/-- Property (the unit of the connected sum).  Every integral homology sphere `M` is a connected
sum of itself and the 3-sphere; so the class of `M` is the class of a connected sum of `M` and
the 3-sphere which is an integral homology sphere. -/
theorem exists_isConnectedSum_unitSphere_mk_eq (n : ℕ)
    (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier) :
    ∃ (P : BordismB.ClosedOrientedManifold 3)
      (hP : AlgebraicTopology.HasHomologyOfSphere ℤ 3 P.carrier),
      Manifold3.IsConnectedSum M.orientation (BordismB.unitSphere 3).orientation P.orientation ∧
        HomologySphereYClass.mk n P hP = HomologySphereYClass.mk n M hM := by
  have := (connectedSpace_of_hasHomologyOfSphere hM).toNonempty
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ⟨M, hM, Manifold3.ConnectedSumTest.isConnectedSum_sphere_right M.orientation
    (Manifold.sphereOrientation 3), rfl⟩

/-- Example. The 3-sphere is a connected sum of two 3-spheres. -/
theorem isConnectedSum_unitSphere :
    Manifold3.IsConnectedSum (BordismB.unitSphere 3).orientation (BordismB.unitSphere 3).orientation
      (BordismB.unitSphere 3).orientation :=
  Manifold3.ConnectedSumTest.isConnectedSum_sphere_three _

/-- Example (levels `0` and `1` differ).  Surgery on a Y-clasper of the 3-sphere whose leaves
carry twists gives an integral homology sphere `P` which is not simply connected.  The class of
`P` for `n = 1` is that of the 3-sphere, the neutral element of the source's group, while for
`n = 0` it is not: `Y_1`-equivalence identifies homology spheres that are not homeomorphic, so the
index of the classes is the number of nodes of the claspers. -/
theorem exists_mk_one_eq_mk_one_unitSphere_mk_zero_ne :
    ∃ (P : BordismB.ClosedOrientedManifold 3)
      (hP : AlgebraicTopology.HasHomologyOfSphere ℤ 3 P.carrier),
      ¬ SimplyConnectedSpace P.carrier ∧ IsYSurgery 1 (BordismB.unitSphere 3) P ∧
        HomologySphereYClass.mk 1 P hP =
            HomologySphereYClass.mk 1 (BordismB.unitSphere 3)
              (AlgebraicTopology.hasHomologyOfSphere_sphere ℤ 3) ∧
          HomologySphereYClass.mk 0 P hP ≠
            HomologySphereYClass.mk 0 (BordismB.unitSphere 3)
              (AlgebraicTopology.hasHomologyOfSphere_sphere ℤ 3) := by
  obtain ⟨P, hP, hns, hs⟩ := exists_isYSurgery_one_unitSphere_not_simplyConnectedSpace
  exact ⟨P, hP, hns, hs, (mk_eq_mk_of_isYSurgery hs).symm,
    fun h => not_diffeomorphic_of_not_simplyConnectedSpace hns (mk_zero_eq_mk_zero_iff.1 h)⟩

/-- Property (the leaves count).  A `Y_1`-surgery on the 3-sphere need not give back the 3-sphere,
though the surgery on the standard Y-clasper with untwisted unlinked leaves does. -/
theorem exists_isYSurgery_one_not_diffeomorphic :
    IsYSurgery 1 (BordismB.unitSphere 3) (BordismB.unitSphere 3) ∧
      ∃ P, IsYSurgery 1 (BordismB.unitSphere 3) P ∧
        ¬ P.orientation.Diffeomorphic (BordismB.unitSphere 3).orientation := by
  obtain ⟨P, -, hns, hs⟩ := exists_isYSurgery_one_unitSphere_not_simplyConnectedSpace
  have := BordismB.nonempty_unitSphere 3
  exact ⟨Clasper.isYSurgery_one_self _, P, hs,
    not_diffeomorphic_of_not_simplyConnectedSpace hns⟩

end Clasper.HomologySphereSanity
