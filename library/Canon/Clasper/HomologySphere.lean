/-
Classes of integral homology 3-spheres under Y_n-equivalence.
-/
import Canon.Clasper.YSurgery
import Canon.AlgebraicTopology.HomologySphere

/-!
# `Y_n`-equivalence classes of integral homology 3-spheres

An integral homology 3-sphere is a closed oriented 3-manifold with the integral homology of the
3-sphere.  This file names the set of classes of these manifolds under `Y_n`-equivalence; the
connected sum makes it a commutative group, which is a theorem and not part of the definitions.

## Main definitions

* `Clasper.HomologySphereYClass n`: the set of `Y_n`-equivalence classes of integral homology
  3-spheres.
* `Clasper.HomologySphereYClass.mk n M h`: the class of the homology sphere `M`.
-/

namespace Clasper

/-- The set of classes of integral homology 3-spheres under `Y_n`-equivalence: the quotient of
the collection of closed oriented 3-manifolds with the integral homology of the 3-sphere by the
relation of being `Y_n`-equivalent as closed oriented 3-manifolds.  Since `Y_n`-equivalence
contains orientation-preserving diffeomorphism, the homology spheres are taken up to
orientation-preserving diffeomorphism.

See more: habiro-claspers p.75
Convention: for `n = 0`, outside the source's range `k ≥ 1`, the classes are those up to orientation-preserving diffeomorphism; two homology spheres are identified when they are `Y_n`-equivalent among all closed oriented 3-manifolds, through manifolds which need not be homology spheres. -/
def HomologySphereYClass (n : ℕ) : Type 1 :=
  Quot fun M N : {M : BordismB.ClosedOrientedManifold 3 //
      AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier} => YEquivalent n M.1 N.1

/-- The `Y_n`-equivalence class of the integral homology 3-sphere `M`.

See more: habiro-claspers p.75 -/
def HomologySphereYClass.mk (n : ℕ) (M : BordismB.ClosedOrientedManifold 3)
    (h : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier) : HomologySphereYClass n :=
  Quot.mk _ ⟨M, h⟩

end Clasper
