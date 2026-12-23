import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.DerivedGeometry.DGPointRing
import Canon.DerivedGeometry.ModuleDescent
import Canon.DerivedGeometry.SheafMapAlong
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SemilinearLift

/-!
# Degrees of the homology of a sheaf on an atlas

A family of points `u i` of a prestack `Y` stands for the map to `Y` of the disjoint union of
their affines.  The pullback of a quasi-coherent sheaf along it is the family of its modules at
the `u i`, each read at a point that is equivalent to `u i` and has a semifree dg algebra
presenting its algebra, all of which give quasi-isomorphic modules.

## Main definitions

* `DerivedGeometry.Prestack.atlasConnective Y u`: sheaves with connective pullback to the atlas.
* `DerivedGeometry.Prestack.atlasCoconnective Y u`: sheaves with coconnective pullback.
* `DerivedGeometry.Prestack.IsDegreeZeroPullback Y u F D`: the descent datum `D` is the
  degree-zero homology of the pullback of `F`, with its linear structure and its gluing.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k) {ι : Type (u + 1)}
  (u : ι → Y.points _⦋0⦌)

/-- The sheaves whose pullback to the disjoint union of the affines of the `u i` is connective:
at each `u i` the module has no homology in negative degrees.  The ground ring `k` is any
commutative ring that contains `ℚ`; the source has a field of characteristic zero.
Nor need `Y` be an Artin stack or the `u i` a smooth atlas of it, as in the source: any prestack and
any points of it will do.

See more: gaitsgory-rozenblyum-vol1 p.187
Convention: homological degrees; the module at `u i` is read at an equivalent point presented by a semifree dg algebra, and one such point is asked for. -/
def atlasConnective : Set ((QCoh Y : SSet.{u + 1}) _⦋0⦌) :=
  {F | ∀ i, ∃ w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, Nonempty (hoObj w.1.1 ≅ hoObj (u i)) ∧
    ∀ a, ∀ n : ℤ, n < 0 → ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n}

/-- The sheaves whose pullback to the disjoint union of the affines of the `u i` lies in degrees at
most `d`: at each `u i` the module has no homology in degrees above `d`.  For `d = 0`, which is
meant when no bound is given, these are the sheaves with coconnective pullback.  The ground ring `k`
is any commutative ring that contains `ℚ`; the source has a field of characteristic zero.
Nor need `Y` be an Artin stack or the `u i` a smooth atlas of it, as in the source.

See more: gaitsgory-rozenblyum-vol1 p.50
See more: gaitsgory-rozenblyum-vol1 p.187
Convention: homological degrees: `d` is the source's cohomological `≥ -d`; the printed atlas criterion, for `> 0`, is `d = -1`, and coconnective, its `≥ 0` with the heart in it, is `d = 0`, read from it by shifting; the module at `u i` is read at one equivalent point presented by a semifree dg algebra. -/
def atlasCoconnective (d : ℤ := 0) : Set ((QCoh Y : SSet.{u + 1}) _⦋0⦌) :=
  {F | ∀ i, ∃ w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, Nonempty (hoObj w.1.1 ≅ hoObj (u i)) ∧
    ∀ a, ∀ n : ℤ, d < n → ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n}

/-- The descent datum `D` is the natural one on the pullback of the sheaf `F` to the disjoint union
of the affines of the `u i`, read in degree zero.  Write `M v` for the module of `F` at a dg point
`v`, and `f v v' E` for the map from `M v` to `M v'` that `F` gives along a map `E` of dg points.
At every map `x` over `Y` from the affine of `v` to that of `u i`, the pullback along `x` of the
module of `D` on `u i` is identified with `H₀(M v)`: linearly, a cycle of degree zero acting on the
left through its component, and compatibly with the maps that `F` gives, which it suffices to ask of
the `1 ⊗ m`.  The gluing isomorphism of `D` between the pullbacks along two such maps `x` and `y` is
the canonical one, through `H₀(M v)`.  The ground ring `k` is any commutative ring that contains
`ℚ`; the source has a field of characteristic zero.

See more: gaitsgory-rozenblyum-vol1 p.187
See more: gaitsgory-rozenblyum-vol1 p.185
Convention: points are read at their presentations by semifree dg algebras, which every point has up to equivalence; the notion is meant for sheaves with connective pullback to the family, whose homology in degree zero commutes with all base changes, and for others it also asks this; natural descent datum, in degree zero (Poonen, Rational points, 4.2.1); any family of points, not only an atlas; along each map of dg points `F` gives exactly one map of modules, since a family of maps compatible with the forms on all simplices extends a single map without forms. -/
def IsDegreeZeroPullback (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (D : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj u) : Prop :=
  ∃ (M : ∀ v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
        SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ v)).1.obj)
    (f : ∀ v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, SSet.Edge v v' →
        ((⟨algebraOf ((dgPoints.algebra Y).app _ v), M v⟩ : SemifreePair k) ⟶
          ⟨algebraOf ((dgPoints.algebra Y).app _ v'), M v'⟩))
    (φ : ∀ (i : ι) (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
        (x : PointOver u i ((dgPoints.point Y).app _ v)),
        (ModuleCat.extendScalars (projectionMap (animatedAlgebras.piZero k) Y.proj u x)).obj
          (D.obj i) ≃+ (M v).toDGModule.homology 0),
    (∀ v, ((underlyingEvaluation Y v).app _ F).1.1 =
      (moduleObject (algebraOf ((dgPoints.algebra Y).app _ v)) (M v)).1.1) ∧
    (∀ v v' E, IsMapAlong Y F E (f v v' E)) ∧
    (∀ i v x (a : CommDGAlgCat.zeroCycles (algebraOf ((dgPoints.algebra Y).app _ v)).1) m,
      φ i v x (dgPoints.cycleComponent v a • m) =
        CommDGAlgCat.toZeroHomology _ a • φ i v x m) ∧
    (∀ i j v x y m, (D.iso i j ((dgPoints.point Y).app _ v) x y).hom m =
      (φ j v y).symm (φ i v x m)) ∧
    ∀ (i : ι) (v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (E : SSet.Edge v v')
      (x : PointOver u i ((dgPoints.point Y).app _ v))
      (x' : PointOver u i ((dgPoints.point Y).app _ v')) (e : SSet.Edge x.1 x'.1),
      (e.map (atlasMap u i)).edge = (E.map (dgPoints.point Y)).edge → ∀ m : D.obj i,
        φ i v' x' (ModuleCat.oneTmul
            (projectionMap (animatedAlgebras.piZero k) Y.proj u x') (D.obj i) m) =
          DGModule.homologyMapAlong (SemifreePair.algMap (f v v' E))
            (DGModuleOver.Hom.map (f v v' E)) 0 (φ i v x (ModuleCat.oneTmul
              (projectionMap (animatedAlgebras.piZero k) Y.proj u x) (D.obj i) m))

end DerivedGeometry.Prestack
