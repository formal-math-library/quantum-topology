import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.ClassicalLanglands.DiscreteDModule
import Canon.LanglandsStatement.GradedVec
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The Satake category of a torus

Let `M` be a lattice and `T` the torus over a field `k` with character lattice `M`, so that its
coordinate ring is the group algebra `k[M]` and its cocharacter lattice is `M →+ ℤ`.  A holonomic
D-module with finite support on an ind-scheme comes from a finite reduced closed subscheme, a
finite set of rational points.  So such a D-module, in degree zero, is a module over the
differential operators of the disjoint union of all rational points, with finite-dimensional
fibres, all but finitely many of them zero.

For the affine Grassmannian `Gr_T = LT/L⁺T` the rational points form the abelian group
`T(k((t)))/T(k⟦t⟧)`.  The convolution of two such D-modules is the push-forward of their
twisted exterior product along the multiplication `LT ×^{L⁺T} Gr_T → Gr_T`, which on rational
points is the multiplication of this group.

## Main definitions

* `LanglandsStatement.cocharacterPoint`: the point `t^λ`.
* `LanglandsStatement.TorusSatakeCat`: the Satake category of the torus.
* `LanglandsStatement.TorusSatakeCat.delta`: the delta module at a point.
* `LanglandsStatement.TorusSatakeCat.deRhamCohomology`: de Rham cohomology.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits

namespace LanglandsStatement

open scoped Classical

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M]

/-- The rational points `T(k((t)))/T(k⟦t⟧)` of the affine Grassmannian of the torus with
character lattice `M`, as an additive group. -/
abbrev TorusGrassmannianPoints : Type u :=
  Additive (AffineGrassmannian k (AddMonoidAlgebra k M) k)

variable {M}

/-- The point `t^λ` of the affine Grassmannian of a torus attached to a cocharacter `λ`, a
homomorphism from the character lattice to `ℤ`: the class of the loop on which every character
`χ` takes the value `t^⟨λ, χ⟩`.

See more: zhu-intro-affine-grassmannians p.64 -/
def cocharacterPoint (lam : M →+ ℤ) : TorusGrassmannianPoints k M :=
  Additive.ofMul (AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k
    (AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
      (AddMonoidAlgebra.mapDomainBialgHom k lam)))

variable {k}

/-- The conditions on the fibres of an object of the Satake category of a torus: they are
finite-dimensional and almost all zero, and the arc group fixes every point of the support,
which for finite support is equivariance for the arc group. -/
def IsTorusSatakeFamily :
    ObjectProperty (GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k)) := fun A =>
  (∀ y, Module.Finite k (A y)) ∧ {y | Nontrivial (A y)}.Finite ∧
    ∀ y, Nontrivial (A y) → ∀ g : ArcGroup k (AddMonoidAlgebra k M) k,
      ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) k g • Additive.toMul y = Additive.toMul y

/-- The conditions on the fibres do not change under isomorphisms. -/
theorem IsTorusSatakeFamily.of_iso
    {A B : GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k)} (e : A ≅ B)
    (h : IsTorusSatakeFamily A) : IsTorusSatakeFamily B := by
  have e' : ∀ y, (A y : Type u) ≃ₗ[k] B y := fun y =>
    ((GradedObject.eval y).mapIso e).toLinearEquiv
  refine ⟨fun y => ?_, h.2.1.subset fun y hy => ?_, fun y hy => h.2.2 y ?_⟩
  · have := h.1 y
    exact Module.Finite.equiv (e' y)
  · exact (e' y).toEquiv.nontrivial_congr.2 hy
  · exact (e' y).toEquiv.nontrivial_congr.2 hy

instance : (IsTorusSatakeFamily (k := k) (M := M)).IsClosedUnderIsomorphisms :=
  ⟨IsTorusSatakeFamily.of_iso⟩

variable (k M) in
/-- The property of a sheaf of modules over the differential operators of the rational points of
`Gr_T` to be an `L⁺T`-equivariant holonomic D-module with finite support. -/
def IsTorusSatakeObject :
    ObjectProperty (SheafOfModules.{u} (DerivedGeometry.differentialOperatorSheaf
      (ClassicalLanglands.discretePoints k (TorusGrassmannianPoints k M)))) :=
  (IsTorusSatakeFamily (k := k) (M := M)).inverseImage
    (ClassicalLanglands.fibresEquivalence k (TorusGrassmannianPoints k M)).functor

instance : (IsTorusSatakeObject k M).IsClosedUnderIsomorphisms where
  of_iso e h := (IsTorusSatakeFamily (k := k) (M := M)).prop_of_iso
    ((ClassicalLanglands.fibresEquivalence k (TorusGrassmannianPoints k M)).functor.mapIso e) h

variable (k M) in
/-- The Satake category `Sat_T` of the torus with character lattice `M` over `k`: the
`L⁺T`-equivariant holonomic D-modules in degree zero with finite support on `Gr_T = LT/L⁺T`.
An object is a sheaf of left modules over the differential operators of the disjoint union of
the rational points whose fibres are finite-dimensional and almost all zero, each point of its
support being fixed by the arc group.  Its tensor product is that of the families of fibres,
graded by the group of rational points: the fibre of `A ⊗ B` at `y` is the sum of the
`A a ⊗ B b` over `a + b = y`.  Convolution, the push-forward of the twisted exterior product
along the multiplication, is constructed separately and has the same fibres.

See more: zhu-intro-affine-grassmannians p.64
Convention: a holonomic D-module with finite support is taken on its reduced support, a finite set of rational points, so as finite-dimensional stalks; equivariance for the arc group is the condition that it fixes each point of the support, with no further equivariance datum. -/
def TorusSatakeCat : Type (u + 1) :=
  (IsTorusSatakeObject k M).FullSubcategory

instance : Category (TorusSatakeCat k M) :=
  inferInstanceAs (Category (IsTorusSatakeObject k M).FullSubcategory)

/-- The arc group of a torus fixes every rational point of its affine Grassmannian, as the loop
group is commutative. -/
theorem arc_smul_eq (g : ArcGroup k (AddMonoidAlgebra k M) k)
    (y : TorusGrassmannianPoints k M) :
    ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) k g • Additive.toMul y = Additive.toMul y := by
  induction y using Additive.rec with
  | ofMul y =>
    induction y using QuotientGroup.induction_on with
    | H h =>
      simp only [toMul_ofMul, MulAction.Quotient.smul_mk, smul_eq_mul]
      rw [QuotientGroup.eq]
      rw [mul_comm _ h, mul_inv_rev, mul_inv_cancel_left]
      exact inv_mem ⟨g, rfl⟩

/-- The unit of convolution satisfies the conditions on the fibres. -/
theorem isTorusSatakeFamily_tensorUnit :
    IsTorusSatakeFamily (k := k) (M := M)
      (𝟙_ (GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k))) :=
  have h := isFiniteFamily_tensorUnit (k := k) (Λ := TorusGrassmannianPoints k M)
  ⟨h.1, h.2, fun y _ g => arc_smul_eq g y⟩

/-- A convolution of two families of fibres satisfies the conditions again. -/
theorem IsTorusSatakeFamily.tensor
    {A B : GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k)}
    (hA : IsTorusSatakeFamily A) (hB : IsTorusSatakeFamily B) : IsTorusSatakeFamily (A ⊗ B) :=
  have h := IsFiniteFamily.tensor (A := A) (B := B) ⟨hA.1, hA.2.1⟩ ⟨hB.1, hB.2.1⟩
  ⟨h.1, h.2, fun y _ g => arc_smul_eq g y⟩

instance : (IsTorusSatakeFamily (k := k) (M := M)).IsMonoidal where
  prop_unit := isTorusSatakeFamily_tensorUnit
  prop_tensor _ _ hA hB := IsTorusSatakeFamily.tensor hA hB

variable (k M) in
/-- Taking fibres, from the families to the Satake category of a torus. -/
def familyEquivalence :
    (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory ≌ TorusSatakeCat k M :=
  (ClassicalLanglands.fibresEquivalence k (TorusGrassmannianPoints k M)).symm.congrFullSubcategory
    (Q := IsTorusSatakeObject k M) <| by
    ext F
    exact (IsTorusSatakeFamily (k := k) (M := M)).prop_iff_of_iso
      ((ClassicalLanglands.fibresEquivalence k (TorusGrassmannianPoints k M)).counitIso.app F)

instance : MonoidalCategory (TorusSatakeCat k M) :=
  Monoidal.transport (familyEquivalence k M)

/-- The fibres of an object of the Satake category of a torus at the rational points. -/
def TorusSatakeCat.stalks :
    TorusSatakeCat k M ⥤ GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k) :=
  (familyEquivalence k M).inverse ⋙ (IsTorusSatakeFamily (k := k) (M := M)).ι

/-- The family of stalks of the delta module at `y`: the ground field at `y` and zero at the
other points. -/
theorem TorusSatakeCat.isTorusSatakeFamily_single (y : TorusGrassmannianPoints k M) :
    IsTorusSatakeFamily ((GradedObject.single y).obj (𝟙_ (ModuleCat.{u} k))) :=
  ⟨(isFiniteFamily_single y).1, (isFiniteFamily_single y).2, fun z _ g => arc_smul_eq g z⟩

/-- The delta module at a rational point of the affine Grassmannian of a torus: the ground
field at that point and zero elsewhere.

See more: zhu-intro-affine-grassmannians p.64 -/
def TorusSatakeCat.delta (y : TorusGrassmannianPoints k M) : TorusSatakeCat k M :=
  (familyEquivalence k M).functor.obj
    ⟨(GradedObject.single y).obj (𝟙_ (ModuleCat.{u} k)), isTorusSatakeFamily_single y⟩

/-- De Rham cohomology on the Satake category of a torus: the push-forward to the point of a
D-module with finite support in degree zero, which is the sum of its stalks.

See more: zhu-intro-affine-grassmannians p.64 -/
def TorusSatakeCat.deRhamCohomology : TorusSatakeCat k M ⥤ ModuleCat.{u} k where
  obj A := ∐ ((stalks (k := k) (M := M)).obj A : TorusGrassmannianPoints k M → ModuleCat.{u} k)
  map {A B} f := Limits.Sigma.map fun y => (stalks (k := k) (M := M)).map f y

end LanglandsStatement
