import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.DeRhamPrestack
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.DerivedGeometry.SchematicMap
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal

/-!
# Separated derived schemes

A derived scheme is a prestack with étale descent, a closed diagonal and a Zariski atlas of affine
schemes.  Schemes are separated here, as in the source.  From this notion come quasi-compact and
quasi-affine schemes and the schematic maps of prestacks, with or without a property of maps of
algebras such as flatness or smoothness.

## Main definitions

* `ComplementaryLemmas.DerivedScheme.IsSeparated Z`: the diagonal of `Z` is a closed embedding.
* `ComplementaryLemmas.DerivedScheme.IsZariskiAtlas Z y`: affine opens that together cover `Z`.
* `ComplementaryLemmas.DerivedScheme.IsScheme Z`: `Z` is a scheme.
* `ComplementaryLemmas.DerivedScheme.IsQuasiCompact Z`: `Z` is a quasi-compact scheme.
* `ComplementaryLemmas.DerivedScheme.baseChange f x`: the base change of `f` to the affine scheme of `x`.
* `ComplementaryLemmas.DerivedScheme.IsSchematic f`, `ComplementaryLemmas.DerivedScheme.IsSchematicWith S f`:
  schematic maps, and those with the property `S`.
* `ComplementaryLemmas.DerivedScheme.IsOpenEmbedding j`: open embeddings.
* `ComplementaryLemmas.DerivedScheme.IsQuasiAffine Z`: `Z` is a quasi-affine scheme.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open DerivedGeometry DerivedGeometry.Prestack

namespace ComplementaryLemmas.DerivedScheme

variable {k : Type u} [CommRing k]

/-- A prestack is *separated* if its diagonal is affine and a closed embedding of the underlying
classical schemes: the locus where two points of `Z` over an algebra `A` agree is an affine scheme
`Spec B`, and `π₀ A → π₀ B` is surjective.

See more: gaitsgory-rozenblyum-vol1 p.158
Convention: the square of a prestack is the strict fibre product of its left fibration with itself, and the locus over a pair of points is affine if it has a strongly initial point. -/
def IsSeparated (Z : Prestack k) : Prop :=
  IsAffineMorphismWith ((DerivedGeometry.fibreProduct Z.proj Z.proj).ι ≫ fst _ _ ≫ Z.proj)
    {e | Function.Surjective (animatedAlgebras.piZeroMap e)} (diagonal Z.proj)

/-- A family of points of a prestack is a *Zariski atlas* if each of them is an affine open and
together they cover: every point with values in a field lies in one of these opens.

See more: gaitsgory-rozenblyum-vol1 p.158
Convention: an open embedding of an affine scheme is given by its point; images of classical schemes cover if every point with values in a field lies in one of them, and it lies in an affine open when an edge leads to it from the point of that open. -/
def IsZariskiAtlas (Z : Prestack k) {ι : Type*} (y : ι → Z.points _⦋0⦌) : Prop :=
  (∀ i, IsAffineOpenPoint Z (y i)) ∧
    ∀ x : Z.points _⦋0⦌, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (SSet.Edge (y i) x)

/-- A prestack is a *scheme* if it satisfies étale descent, is separated and has a Zariski atlas.

See more: gaitsgory-rozenblyum-vol1 p.158
Convention: k is any commutative ring; the atlas is indexed by a set in the universe of k. -/
def IsScheme (Z : Prestack k) : Prop :=
  IsDerivedStack Z.obj ∧ IsSeparated Z ∧
    ∃ (ι : Type u) (y : ι → Z.points _⦋0⦌), IsZariskiAtlas Z y

/-- A scheme is *quasi-compact* if finitely many affine opens cover it.

See more: gaitsgory-rozenblyum-vol1 p.159 -/
def IsQuasiCompact (Z : Prestack k) : Prop :=
  IsScheme Z ∧ Z.IsQuasiCompactScheme

variable {Y Z : Prestack k}

/-- The *base change* of a map of prestacks to the affine scheme of a point `x`: a point of it is a
point of the source with a map from `x` to its image.

See more: gaitsgory-rozenblyum-vol1 p.165
Convention: the fibre product with the affine scheme of x is the strict pullback of the slice under x. -/
noncomputable def baseChange (f : Y ⟶ Z) (x : Z.points _⦋0⦌) : Prestack k :=
  ⟨Over.mk (baseChangeProj f x), by
    have := animatedAlgebras.quasicategory k
    have := quasicategory_of_leftFibrations Z.property
    have h := (isPullback_fibreProduct (Hom.points f)
      (InfinityCat.altSlice.forget (SSet.const x : Δ[0] ⟶ Z.points))).flip
    exact MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ Y.proj
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) h
        (InfinityCat.altSlice.leftFibrations_forget _)) Y.property⟩

/-- A map of prestacks is *schematic* if its base change to every affine scheme is a scheme.

See more: gaitsgory-rozenblyum-vol1 p.165 -/
def IsSchematic (f : Y ⟶ Z) : Prop :=
  ∀ x : Z.points _⦋0⦌, IsScheme (baseChange f x)

/-- A schematic map *has the property* `S` of maps of algebras if each of its base changes
`Y ×_Z Spec A` has a Zariski atlas of affine schemes `Spec B i` with all the maps `A → B i` in `S`.
For `S` the flat, smooth or étale maps of animated algebras these are the flat, smooth or étale
schematic maps.

See more: gaitsgory-rozenblyum-vol1 p.166
Convention: S is any set of edges between animated algebras; the source has flat, ppf, smooth, étale and Zariski maps, properties that can be tested on any atlas. -/
def IsSchematicWith (S : Set ((animatedAlgebras k) _⦋1⦌)) (f : Y ⟶ Z) : Prop :=
  IsSchematic f ∧ ∀ x : Z.points _⦋0⦌,
    ∃ (ι : Type u) (y : ι → (baseChange f x).points _⦋0⦌), IsZariskiAtlas (baseChange f x) y ∧
      ∀ i, Z.proj.app _ (pointFibreProduct.edge (y i)) ∈ S

/-- A map of prestacks is an *open embedding* if it is an equivalence onto a Zariski open
subprestack.

See more: gaitsgory-rozenblyum-vol1 p.197
Convention: a subprestack is the full one on a set of points; an equivalence of prestacks is one of their infinity-categories of points. -/
def IsOpenEmbedding (j : Y ⟶ Z) : Prop :=
  ∃ (P : Set (Z.points _⦋0⦌))
    (e : Y.points ⟶ (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1})),
    IsZariskiOpen (animatedAlgebras.piZero k) Z.proj P ∧ InfinityCat.IsEquivalence e ∧
      e ≫ (InfinityCat.fullSubcomplex Z.points P).ι = Hom.points j

/-- A scheme is *quasi-affine* if it is quasi-compact and has an open embedding into an affine
scheme.

See more: gaitsgory-rozenblyum-vol1 p.197 -/
def IsQuasiAffine (Z : Prestack k) : Prop :=
  IsQuasiCompact Z ∧ ∃ (A : (animatedAlgebras k) _⦋0⦌) (j : Z ⟶ Spec A), IsOpenEmbedding j

end ComplementaryLemmas.DerivedScheme
