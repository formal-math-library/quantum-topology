import Canon.DerivedGeometry.DGCategory
import Canon.DerivedGeometry.QCoh
import Canon.DerivedGeometry.ZariskiOpen

/-!
# Line bundles and ampleness on the classical truncation

A line bundle on a prestack is an invertible quasi-coherent sheaf whose pullback to every affine
is connective, together with an inverse of the same kind.  Its restriction to the classical
truncation is its restriction to the dg points whose algebra has homology in degree zero only;
it is ample there if finitely many sections of positive powers have affine nonvanishing loci
that cover.

## Main definitions

* `InfinityCat.IsPowerOf q n x t`: `t` is the `n`-th tensor power of `x`.
* `DerivedGeometry.Prestack.IsLineBundle Y L`: the sheaf `L` is a line bundle.
* `DerivedGeometry.Prestack.IsAmpleOnClassicalPoints Y L`: `L` is a line bundle whose restriction to
  the classical truncation is ample.
* `DerivedGeometry.Prestack.IsAmpleLinearisation q L`: `L` is a line bundle that pulls back along
  `q` to one that is ample on the classical truncation.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace InfinityCat

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- For `q : V ⟶ N(Fin_*)`, read as a symmetric monoidal infinity-category, `t` is a *tensor
product* of the family `x` if some `w` is the source of coCartesian edges to the `x i` over the
maps `ρ^i` and of one to `t` over the map that folds all points to `1`.  For the empty family
this says that `t` is a unit.

See more: standard textbooks
Convention: it is a relation, the tensor product being determined up to equivalence only. -/
def IsTensorOf {n : ℕ} (x : Fin n → V _⦋0⦌) (t : V _⦋0⦌) : Prop :=
  ∃ w : V _⦋0⦌,
    (∀ i, ∃ e : SSet.Edge w (x i), IsCoCartesianEdge q e.edge ∧
      q.app _ e.edge = (NFin.rho n i).edge) ∧
    ∃ e : SSet.Edge w t, IsCoCartesianEdge q e.edge ∧ q.app _ e.edge = (NFin.fold n).edge

/-- The object `t` is the `n`-th tensor power of `x`. -/
def IsPowerOf (n : ℕ) (x t : V _⦋0⦌) : Prop :=
  IsTensorOf q (fun _ : Fin n => x) t

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k)

/-- The module of a quasi-coherent sheaf at a dg point is connective: its homology vanishes in
negative degrees. -/
def IsConnectiveSheaf (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, ∀ a, ∀ i : ℤ, i < 0 →
    ((tupleOf ((evaluation Y y ≫ (Mod _).ι).app _ x.1)).obj a).toDGModule.HomologyVanishes i

/-- A quasi-coherent sheaf `L` on `Y` is a *line bundle* if it is connective at every point and
has an inverse for the tensor product that is connective too.

See more: standard textbooks
Convention: an invertible object of the modules over a connective algebra is locally a shift of the algebra, so connectivity of both it and an inverse says that it is locally free of rank one. -/
def IsLineBundle (L : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prop :=
  IsConnectiveSheaf Y L ∧ ∃ L' : (QCoh Y : SSet.{u + 1}) _⦋0⦌, IsConnectiveSheaf Y L' ∧
    ∃ t : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌,
      InfinityCat.IsTensorOf (qcohProj Y) ![L.1, L'.1] t ∧
        InfinityCat.IsTensorOf (qcohProj Y) ![] t

/-- The dg points of the classical truncation of `Y`: those whose algebra has homology in degree
zero only, so that they are the points over ordinary algebras. -/
noncomputable def classicalDGPoints : (dgPoints Y : SSet.{u + 1}).Subcomplex :=
  InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
    {y | ∀ i : ℤ, i ≠ 0 →
      (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ y)).1.obj).HomologyVanishes i}

/-- The algebra of a point of the classical truncation. -/
noncomputable abbrev classicalDGPoints.algebra :
    (classicalDGPoints Y : SSet.{u + 1}) ⟶ DGAlgebra k :=
  (classicalDGPoints Y).ι ≫ dgPoints.algebra Y

/-- The restriction of quasi-coherent sheaves to the classical truncation. -/
noncomputable def classicalRestriction :
    (QCohTensor Y : SSet.{u + 1}) ⟶
      InfinityCat.coCartesianSections (moduleFamilyProj k)
        ((classicalDGPoints Y).ι ▷ InfinityCat.NFin.{u + 1} ≫
          dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) :=
  InfinityCat.coCartesianSectionsRestrict _ _ (classicalDGPoints Y).ι

/-- A line bundle `L` on `Y` is *ample on the classical truncation* if there are finitely many
positive integers `n j`, each with a section `s j` of the power `n j` of the restriction of `L`
there, a map to it from the unit, such that the locus of each, the points at which it is an
isomorphism, is affine and every point with values in a field lies in one of the loci. Here `Y` may
be any prestack over a commutative ring that contains `ℚ`; in the source it is a scheme. The
invertible sheaves on a quasi-compact separated scheme give line bundles on its derived stack, and
these are ample in this sense exactly if the sheaves are ample
(`DerivedGeometry.exists_lineBundles`).

See more: Stacks Project, Tag 01PS
Convention: sections are taken on the classical truncation and not on Y; a map out of the unit is an edge over the map from {*} to {*, 1}, and it is an isomorphism at a point exactly when its value there is coCartesian; finiteness of the family is quasi-compactness; Y may be any prestack over a commutative ring that contains ℚ, where the source has a scheme. -/
def IsAmpleOnClassicalPoints (L : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prop :=
  let g := (classicalDGPoints Y).ι ▷ InfinityCat.NFin.{u + 1} ≫
    dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}
  let C : SSet.{u + 1} := InfinityCat.coCartesianSections (moduleFamilyProj k) g
  let q : C ⟶ InfinityCat.NFin.{u + 1} :=
    InfinityCat.coCartesianSectionsProj (moduleFamilyProj k) g
  IsLineBundle Y L ∧ ∃ (m : ℕ) (n : Fin m → ℕ) (s : Fin m → C _⦋1⦌),
    (∀ j, 0 < n j ∧
      InfinityCat.IsPowerOf q (n j) ((classicalRestriction Y).app _ L.1) (C.δ 0 (s j)) ∧
      q.app _ (s j) = (InfinityCat.NFin.fold 0).edge) ∧
    (∀ j, IsAffineSubprestack {y : (classicalDGPoints Y : SSet.{u + 1}) _⦋0⦌ |
      InfinityCat.IsCoCartesianEdge (moduleFamilyProj k)
        ((InfinityCat.coCartesianSectionsEval (moduleFamilyProj k) g y).app _ (s j))}) ∧
    ∀ y : (classicalDGPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsField (algebraOf ((classicalDGPoints.algebra Y).app _ y)).1.zeroHomology →
        ∃ j, InfinityCat.IsCoCartesianEdge (moduleFamilyProj k)
          ((InfinityCat.coCartesianSectionsEval (moduleFamilyProj k) g y).app _ (s j))

variable {Y}

/-- For a projection `q : X ⟶ Y` to the quotient stack of a group action, a sheaf `L` on `Y` is
an *ample linearisation*: it is a line bundle, which is the same as a line bundle on `X` with a
linearisation of the action, and the bundle on `X` restricts to an ample one on the classical
truncation of `X`.

See more: ben-zvi-francis-nadler-integral-transforms p.24
Convention: stated for any map q of prestacks; for the projection to a quotient stack this is the source's equivariant ample line bundle. -/
def IsAmpleLinearisation {X : Prestack k} (q : X ⟶ Y) (L : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prop :=
  IsLineBundle Y L ∧ IsAmpleOnClassicalPoints X ((underlyingPullback q).app _ L)

end DerivedGeometry.Prestack
