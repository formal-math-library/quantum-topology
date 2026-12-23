import Canon.CategoryTheory.StableSystem
import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.LanglandsStatement.Satake.Category
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth

/-!
# The Satake category

A D-module on the affine Grassmannian supported on finitely many Schubert varieties is a D-module
on the lattice ambient variety of some level, carried to the higher levels by direct image along
the closed inclusions.  The Satake category is the category of the stable systems of D-modules on
the ambient varieties whose members are objects of the Satake category at their levels.

## Main definitions

* `MatrixRealisation.IsSatakeSystem`, `MatrixRealisation.SatakeCategory`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- A system of D-modules on the ambient varieties, stable under direct image from some level
on, is an object of the Satake category, the colimit `P_{L⁺G}(Gr)` of the pieces at the levels,
when from some level on its members lie in those pieces.  The perverse `ℓ`-adic sheaves of the
source are read as holonomic D-modules, so `k` has characteristic zero.

See more: zhu-intro-affine-grassmannians p.58, zhu-intro-affine-grassmannians p.88
Convention: G is connected reductive in the source, as in each theorem here; for other affine groups the same condition, with equivariance read as a property, is a stated default, not claimed to be the equivariant category. -/
def IsSatakeSystem :
    ObjectProperty (StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k)) :=
  fun A => ∃ m, ∀ n, m ≤ n → ρ.IsSatakeModule P n (StableSystem.obj A n)

/-- The **Satake category** `Sat_G` of a connected reductive group `G`: holonomic D-modules in
degree zero on the affine Grassmannian, living on finitely many Schubert varieties and equivariant
for the arc group, as the colimit of the pieces at the levels: the full subcategory of the stable
systems on `IsSatakeSystem`, with the maps of systems.

See more: zhu-intro-affine-grassmannians p.58, zhu-intro-affine-grassmannians p.88
Convention: perverse sheaves are read as holonomic D-modules, a module on the ind-variety as a system on the ambient varieties of a lattice model; G is connected reductive in the source, as in each theorem here, and for other affine groups this is a stated default, not claimed to be the equivariant category. -/
abbrev SatakeCategory :=
  (ρ.IsSatakeSystem P).FullSubcategory

variable {ρ P} in
/-- The underlying system of D-modules on the ambient varieties of an object of the Satake
category. -/
abbrev SatakeCategory.system (A : ρ.SatakeCategory P) :
    StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k) :=
  A.obj

end LanglandsStatement.MatrixRealisation

end
