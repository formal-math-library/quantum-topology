import Canon.DerivedGeometry.Atlas
import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.Prestack

/-!
# Smooth schematic maps and separated maps of prestacks

A map of prestacks is schematic if its base change to every affine is a scheme: it satisfies étale
descent, its diagonal is a closed immersion, and affine Zariski opens cover it.  The map is smooth
if these opens can be taken smooth over the base affine.  As in the source, schemes are separated.

## Main definitions

* `DerivedGeometry.Prestack.IsSeparatedMap f`: `f` is separated.
* `DerivedGeometry.Prestack.IsSmoothSchematic f`: `f` is smooth and schematic.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {V X : Prestack k}

/-- The algebras of the points of the base change of `f` to the affine of a point. -/
noncomputable abbrev baseChangeProj (f : V ⟶ X) (x : X.points _⦋0⦌) :
    (pointFibreProduct (Hom.points f) x : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  (pointFibreProduct (Hom.points f) x).ι ≫ fst _ _ ≫ V.proj

/-- A map of prestacks is *separated* if for its base change to each affine `Spec A` the diagonal
is a closed immersion: affine and surjective on `π₀`.  For a left fibration `f` this says that the
diagonal `V ⟶ V ×_X V` itself is a closed immersion
(`DerivedGeometry.Prestack.isSeparatedMap_iff_diagonal`).  The fibre products of prestacks, the base
change to `Spec A` and the target of the diagonal, are strict pullbacks along left fibrations. The
ground ring `k` is any commutative ring, in the source a field of characteristic zero.

See more: gaitsgory-rozenblyum-vol1 p.158
Convention: the diagonal is that over k; as Spec A is separated over k it is a closed immersion exactly when the diagonal over Spec A is. -/
def IsSeparatedMap (f : V ⟶ X) : Prop :=
  ∀ x : X.points _⦋0⦌,
    IsAffineMorphismWith ((fibreProduct (baseChangeProj f x) (baseChangeProj f x)).ι ≫
        fst _ _ ≫ baseChangeProj f x)
      {e | Function.Surjective (animatedAlgebras.piZeroMap e)}
      (diagonal (baseChangeProj f x))

/-- A map of prestacks is *smooth and schematic* if its base change to each affine `Spec A` is a
scheme smooth over `A`: the diagonal of the base change is a closed immersion, the base change
satisfies étale descent, and affine Zariski opens, each of them smooth over `A`, cover it. Over the
rationals these are the schematic maps, in the sense of `ComplementaryLemmas.DerivedScheme.IsSchematic`,
that are smooth on some Zariski atlas of each base change, or equivalently on every one:
`DerivedGeometry.Prestack.isSmoothSchematic_tfae`.

See more: gaitsgory-rozenblyum-vol1 p.158
See more: gaitsgory-rozenblyum-vol1 p.147
Convention: k is any commutative ring, in the source a field of characteristic zero. Schematic as on p.165: the base change to Spec A, a pullback along a left fibration, is a scheme. Opens cover when every point with values in a field lies in one of them, the same as covering the underlying classical scheme. -/
def IsSmoothSchematic (f : V ⟶ X) : Prop :=
  IsSeparatedMap f ∧ ∀ x : X.points _⦋0⦌,
    IsDerivedStack (Over.mk (baseChangeProj f x)) ∧
      ∃ (ι : Type u) (P : ι → Set ((pointFibreProduct (Hom.points f) x : SSet.{u + 1}) _⦋0⦌)),
        (∀ i, IsZariskiOpen (animatedAlgebras.piZero k) (baseChangeProj f x) (P i) ∧
          ∃ c : (InfinityCat.fullSubcomplex
            (pointFibreProduct (Hom.points f) x : SSet.{u + 1}) (P i) : SSet.{u + 1}) _⦋0⦌,
            InfinityCat.IsStronglyInitial c ∧
              animatedAlgebras.IsSmooth (X.proj.app _ (pointFibreProduct.edge c.1))) ∧
        ∀ v, IsField (pointRing (animatedAlgebras.piZero k) (baseChangeProj f x) v) →
          ∃ i, v ∈ P i

end DerivedGeometry.Prestack
