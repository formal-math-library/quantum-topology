import Canon.ClassicalLanglands.BorelTorus
import Canon.DerivedGeometry.ClassifyingMap
import Canon.DerivedGeometry.DG.SingularityLocus.Kernel
import Canon.DerivedGeometry.SupportCompatibility
import Canon.LanglandsStatement.LocalSystem
import Canon.RingTheory.HopfAlgebra.OppositeBorel

/-!
# The global nilpotent cone

On an affine `Spec R` smooth over the stack of local systems a point of the singularities is a
point `x` of `Spec H₀(R)` with a functional `A` on the classes of degree two, the first cohomology
of the tangent complex at the local system `σ` over `x`; so `A` is a horizontal section of the
coadjoint bundle of `σ`.  A section of the coadjoint bundle annihilates the Lie algebra of a
parabolic subgroup `P` to which `σ` is reduced exactly if it lies in the nilpotent radical, and a
nilpotent horizontal section has such a reduction, to its parabolic of Jacobson and Morozov.  The
nilpotent points are therefore defined by this condition: `A` annihilates the image of the tangent
space of the stack of `P`-local systems at some reduction of `σ`.

## Main definitions

* `HopfAlgebra.IsParabolic π`: a closed subgroup is parabolic;
* `LanglandsStatement.nilpotentSupport X H η`: the global nilpotent cone.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry

noncomputable section

/-- The closed subgroup `Spec H'` of `G = Spec H` given on functions by `π` is *parabolic* if it
contains a Borel subgroup of `G`, a maximal smooth connected subgroup with solvable points.  Here
`G` may be any affine group scheme over `k`, where the literature has linear algebraic groups.  The
subgroup need not be reduced, which makes a difference in positive characteristic alone; in the
literature it is.

See more: standard textbooks
Convention: over an algebraically closed field, where solvability can be read on points; the subgroup is given by a surjection of Hopf algebras, and the whole group counts as parabolic. -/
def HopfAlgebra.IsParabolic {k : Type u} [Field k] [IsAlgClosed k] {H H' : Type u} [CommRing H]
    [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H') : Prop :=
  Function.Surjective π ∧
    ∃ J : Ideal H, Minimal (fun I : Ideal H => IsOppositeBorelPair.IsSmoothConnected k I ∧
      Group.IsSolvable (HopfAlgebra.pointsOn k I)) J ∧
      RingHom.ker (π : H →ₐ[k] H') ≤ J

namespace LanglandsStatement

open DerivedGeometry.Prestack

variable {k : Type u} [Field k]

/-- The map `LocSys(Z') ⟶ LocSys(Z)` of a map `f : Z' ⟶ Z`: composition with it.  Here `X` is any
scheme over a field and `f` any map of prestacks; in the source `X` is a smooth projective curve
over a field of characteristic zero and `f` is the map `pt/P ⟶ pt/G` of a parabolic subgroup.

See more: arinkin-gaitsgory-singular-support p.92
See more: arinkin-gaitsgory-singular-support p.120 -/
def localSystemsMap (X : Over (Spec (CommRingCat.of k))) {Z' Z : Prestack k} (f : Z' ⟶ Z) :
    localSystems X Z' ⟶ localSystems X Z :=
  ObjectProperty.homMk (InfinityCat.mappingFibration.postcomp (schemeDeRham X).obj f.hom)

/-- The global nilpotent cone, in the singularities of the stack of `G`-local systems on `X`, for
the classifying map `η` to `Z = pt/G`: the points given, on an affine `Spec R` smooth over the
stack, by a point `p` such that for some parabolic `P` of `G` an affine `Spec R'` smooth over the
stack of `P`-local systems maps to `Spec R` over the stack of `G`-local systems and some point over
`p` is in the kernel of the singular codifferential of this map.  So `A` at `σ` is asked to vanish
on the deformations of some reduction of `σ` to `P`; that this is nilpotency over fields is part of
`localSystems_geometry`.  The definition takes any scheme `X` over an algebraically closed field and
any affine group scheme `G`; the source has a smooth projective connected curve over a field of
characteristic zero and a reductive group.

See more: arinkin-gaitsgory-singular-support p.103
Convention: η may be any map to Z, the set being the cone when η exhibits Z as pt/G; pt/G, pt/P are any classifying stacks, by universality; nilpotency of A is stated by reductions to parabolics, which agrees with it at field points for reductive G in characteristic 0 on a smooth projective connected curve. -/
def nilpotentSupport [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k))) (H : Type u) [CommRing H]
    [HopfAlgebra k H] {Z : Prestack k} (η : classifyingPoints k H ⟶ Z.obj) :
    SupportCondition (localSystems X Z) := .ofCharts fun y =>
  {p | ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H')
      (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z),
    HopfAlgebra.IsParabolic π ∧ IsClassifyingStack k H' η' ∧
      IsInducedClassifyingMap π η' η f ∧
      ∃ (y' : (smoothPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌)
        (e : SSet.Edge y.1 ((dgPointsMap (localSystemsMap X f)).app _ y'.1))
        (φ : (algebraOf ((smoothPoints.algebra (localSystems X Z)).app _ y)).1 ⟶
          (algebraOf ((smoothPoints.algebra (localSystems X Z')).app _ y')).1)
        (x : PrimeSpectrum (DG.SingularityRingAlong φ)),
        (algebraEdge φ).edge = (dgPoints.algebra (localSystems X Z)).app _ e.edge ∧
          DG.AnnihilatesImage φ x ∧
            PrimeSpectrum.comap (DG.singularityProjection φ) x = p}

end LanglandsStatement

end
