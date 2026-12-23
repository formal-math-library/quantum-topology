import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.DG.Coherent
import Canon.DerivedGeometry.DG.FaithfullyFlat
import Canon.DerivedGeometry.SupportedCoherent
import Canon.InfinityCat.LeftOrthogonal
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Smooth.Basic

/-!
# Perverse crystals

Let `k` be an algebraically closed field of characteristic zero.  A crystal on a prestack in
groupoids `X` is a quasi-coherent sheaf on `X_dR`.  Pullback of crystals is the `!`-pullback of
D-modules.  So on a smooth variety of dimension `d` the structure crystal `O` is the dualising
D-module, which sits in perverse degree `-d`, and a crystal is perverse when its underlying complex
of modules is a D-module placed in cohomological degree `d`, as `O[-d]` is.  For an ind-scheme of
ind-finite type, or a finite gerbe over one, a crystal is coconnective for the perverse t-structure
exactly when its `!`-pullbacks to the smooth affines quasi-finite over `X` are.

## Main definitions

* `LanglandsStatement.perverseCoconnective` and `LanglandsStatement.IsPerverse`;
* `LanglandsStatement.IsSimplePerverse`: the simple objects among them;
* `LanglandsStatement.IsSupportedIn`: support in a closed set of rational points;
* `LanglandsStatement.IsDeltaCrystal`: the delta crystal at a rational point.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] (X : ClassicalPrestack k)

/-- The point of `X` over `(π₀ A)_red` of a point of `X_dR` over a dg algebra `A`. -/
abbrev deRhamPointObject (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) : X.obj :=
  (show ComposableArrows X.obj 0 from y.1.1.1.1).obj 0

/-- A commutative dg algebra is *discrete, smooth and integral of dimension `d`* if its homology is
in degree zero alone and there is a smooth domain of dimension `d` over `k`. -/
structure IsSmoothIntegralOfDimension (A : CommDGAlgCat.{u} k) (d : ℕ) : Prop where
  /-- The algebra has homology in degree zero only. -/
  discrete : ∀ n : ℤ, n ≠ 0 → Subsingleton (A.homologyModule n)
  /-- Its homology of degree zero is smooth over `k`. -/
  smooth : Algebra.Smooth k A.zeroHomology
  /-- It is a domain. -/
  isDomain : IsDomain A.zeroHomology
  /-- It has dimension `d`. -/
  dimension : ringKrullDim A.zeroHomology = d

/-- Only finitely many maps to `k` carry a point `a` of `X` to each rational point of `X`. -/
def HasFiniteRationalFibres (a : X.obj) : Prop :=
  ∀ b : X.obj, Nonempty (X.p.obj b ≅ CommAlgCat.of k k) →
    Finite {f : X.p.obj a ⟶ X.p.obj b // ∃ φ : a ⟶ b, X.p.map φ = f}

/-- A point `y` of `X_dR` over an algebra `A` is a *smooth quasi-finite chart of dimension `d`*
if `A` is discrete with `H₀(A)` a smooth domain of dimension `d` over `k`, so that `y` is a map
from a smooth affine variety to `X`, and only finitely many rational points of that variety
map to each rational point of `X`.  Here `k` is any algebraically closed field and `X` any prestack
in groupoids, where a standard treatment has algebraic varieties over the complex numbers.  For the points of
a scheme locally of finite type these are the quasi-finite maps from smooth affine varieties of
dimension `d` (`LanglandsStatement.isSmoothQuasiFiniteChart_iff`).

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: standard notion (Gaitsgory and Rozenblyum, Crystals and D-modules, arXiv:1111.2087, Introduction and
Section 4)
Convention: quasi-finiteness is asked on rational points, which is enough for k algebraically closed and X locally of finite type; for a finite gerbe over an ind-scheme the charts include the lifts of locally closed smooth subvarieties on étale covers. -/
def IsSmoothQuasiFiniteChart [IsAlgClosed k] (d : ℕ)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  IsSmoothIntegralOfDimension (algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y)).1 d ∧
    HasFiniteRationalFibres X (deRhamPointObject X y)

/-- A point `a` of `X` *avoids* a set `Z` of rational points if none of its rational points goes
to a point of `Z`. -/
def AvoidsPoints (a : X.obj) (Z : Set X.obj) : Prop :=
  ∀ b ∈ Z, Nonempty (X.p.obj b ≅ CommAlgCat.of k k) → IsEmpty (a ⟶ b)

variable [CharZero k]

/-- The value of a crystal at a point of `X_dR`, which is its `!`-pullback as a D-module, has
vanishing homology in degree `n`. -/
def ValueVanishes (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) : Prop :=
  let t := tupleOf (Prestack.sectionValue X.deRham F y)
  ∀ a, (t.obj a).toDGModule.HomologyVanishes n

/-- The homological degrees excluded at a smooth chart of dimension `d`: cohomological degrees
below `d`. -/
def excludedDegrees (d : ℕ) : Set ℤ :=
  {n | -(d : ℤ) < n}

/-- The coconnective part of the perverse t-structure on crystals on `X`: the crystals whose
value at every smooth quasi-finite chart of dimension `d` has cohomology in degrees at least `d`
only.  The value is the `!`-pullback of a D-module, and a D-module on a smooth variety of dimension
`d` is the crystal with the same modules placed in degree `d`: so this asks all these
`!`-pullbacks to be D-modules in degrees at least zero.  On a smooth variety of dimension `d` the
shift `O[l]` of the structure crystal belongs to it exactly for `l ≤ -d`.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: standard notion (Gaitsgory and Rozenblyum, Crystals and D-modules, arXiv:1111.2087, Sections 4.2.2,
4.3.2, Lemmas 4.2.6 and 4.3.3)
Convention: crystals are quasi-coherent sheaves on the de Rham prestack, not required to be holonomic; pullback is the `!`-pullback of D-modules: on a smooth variety of dimension `d`, `O[-d]` is perverse; k is algebraically closed, and X is meant to be an ind-scheme of ind-finite type or a finite gerbe over one, where this is the right part of the t-structure of D-modules; the crystal `O` is dualising, in perverse degree `-d`. -/
def perverseCoconnective [IsAlgClosed k] : Set ((Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) :=
  {F | ∀ d y, IsSmoothQuasiFiniteChart X d y → ∀ n ∈ excludedDegrees d, ValueVanishes X F y n}

/-- A crystal on `X` is *perverse* if it lies in the heart of the perverse t-structure: it is
coconnective and has no maps to loops of coconnective crystals.  On a smooth variety of dimension
`d` these are the D-modules, placed in cohomological degree `d`.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: standard notion (Gaitsgory and Rozenblyum, Crystals and D-modules, arXiv:1111.2087, Sections 4.2.2,
4.3.2, Proposition 4.4.2, Section 5.5; Baumann and Riche, Notes on the geometric Satake equivalence,
arXiv:1703.07288)
Convention: the D-module convention: all objects of the heart count, with no holonomicity condition; pullback of crystals is the `!`-pullback of D-modules, so on a smooth variety of dimension `d` the crystal `O` is dualising and `O[-d]` is perverse. -/
def IsPerverse [IsAlgClosed k] (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  F ∈ InfinityCat.coconnectiveHeart _ (perverseCoconnective X)

/-- A perverse crystal is *simple* if it is a simple object among the perverse crystals.

See more: standard textbooks
Convention: in particular a simple object is not zero; no holonomicity is asked; pullback of crystals is the `!`-pullback of D-modules, so on a smooth variety of dimension `d` the crystal `O[-d]` is perverse. -/
def IsSimplePerverse [IsAlgClosed k] (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  InfinityCat.IsSimpleIn _ {G | IsPerverse X G} F

/-- A crystal is *supported in* a closed set `Z` of rational points of `X` if it vanishes on
every smooth quasi-finite chart none of whose rational points goes to a point of `Z`: its
restriction to the complement is zero.

See more: standard textbooks
Convention: X is meant to be an ind-scheme of ind-finite type or a finite gerbe over one; k is algebraically closed, and Z is any set of rational points; for a set that is not closed this says that the restrictions to the smooth subvarieties missing it are zero, so that for a locally closed U to be supported in the complement of U is to vanish on U. -/
def IsSupportedIn [IsAlgClosed k] (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
    (Z : Set X.obj) : Prop :=
  ∀ d y, IsSmoothQuasiFiniteChart X d y → AvoidsPoints X (deRhamPointObject X y) Z →
    ∀ n, ValueVanishes X F y n

/-- The value of a crystal at a point of `X_dR` is a line in degree zero: homology vanishes in
other degrees and in degree zero one class that is not zero generates it over the algebra. -/
def ValueIsLine (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  (∀ n : ℤ, n ≠ 0 → ValueVanishes X F y n) ∧
    let t := tupleOf (Prestack.sectionValue X.deRham F y)
    ∀ a, ∃ x ∈ (t.obj a).toDGModule.cycles 0,
      x ∉ (t.obj a).toDGModule.boundaries 0 ∧
      (t.obj a).toDGModule.cycles 0 ≤
        AddSubgroup.closure {z | ∃ r ∈ t.alg.1.obj.deg 0, t.alg.1.obj.d r = 0 ∧ r • x = z} ⊔
          (t.obj a).toDGModule.boundaries 0

/-- A crystal `F` is the *delta crystal* at the rational point `b` of `X` if it is supported at
`b` and its value at that point, the `!`-fibre, is a line in degree zero.  On an ind-scheme of
ind-finite type these are exactly the push-forwards `i_* k` of the structure crystal of the point
along the rational point `i`, where `i_*` is the left adjoint of the pullback `i^!`:
`LanglandsStatement.isDeltaCrystal_iff_pushForward`.  On the gerbe of square roots of a line on one
they are the direct summands `F` of `i_* k` of rank one, those with `i^! F` the structure crystal
`k`: `LanglandsStatement.isDeltaCrystal_squareRootGerbe_iff`.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: standard notion (Gaitsgory and Rozenblyum, Crystals and D-modules, arXiv:1111.2087, Introduction and
Section 4)
Convention: the delta crystal is the push-forward of the structure crystal of the point (on a finite gerbe a summand of rank one of it), hence its `!`-fibre there is `k`, in degree zero; points isomorphic to `b` over k count as `b`; pullback is the `!`-pullback of D-modules; each rational point of X is a chart of dimension 0, whatever its automorphism group, so the value at `b` is the `!`-fibre, whatever the dimension of X; X is meant to be an ind-scheme of ind-finite type or a finite gerbe over one. -/
def IsDeltaCrystal [IsAlgClosed k] (b : X.obj)
    (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  Nonempty (X.p.obj b ≅ CommAlgCat.of k k) ∧ IsSupportedIn X F {c | Nonempty (b ≅ c)} ∧
    ∀ y, IsSmoothQuasiFiniteChart X 0 y → Nonempty (deRhamPointObject X y ≅ b) →
      ValueIsLine X F y

end LanglandsStatement

end
