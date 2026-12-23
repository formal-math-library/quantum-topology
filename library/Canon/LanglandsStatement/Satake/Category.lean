import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.ClassicalLanglands.DModule.InvariantAlong
import Canon.LanglandsStatement.Satake.AmbientMaps
import Canon.LanglandsStatement.Satake.SchubertVariety

/-!
# Equivariant holonomic D-modules on the affine Grassmannian at a level

An object of the Satake category lives on finitely many Schubert varieties, hence at some level
`N` on the lattice ambient variety; there it is a holonomic D-module that vanishes off those
varieties and is equivariant for the jets of order `2N` of `G`, through which the arc group acts
at that level.

## Main definitions

* `MatrixRealisation.IsSatakeModule`: the objects of the Satake category at a level.
* `MatrixRealisation.SatakeModule`: the category they form.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- A D-module `M` on the ambient variety of level `N` is an object of the Satake category
`P_{L⁺G}(Gr)`. This category is the colimit of the categories `P_K(Xᵢ)` along direct image
(`MatrixRealisation.SatakeCategory`), so an object of it is a level with an object of `P_K(Xᵢ)`,
here `N` and `M`. The arc group `K` acts on the part `Xᵢ` of level `N` through the jets of order
`2N`, and `M` is holonomic, vanishes off a union of finitely many Schubert varieties, and has one
inverse image along the action and the projection of those jets. For connected reductive `G` its
simple constituents are the modules `IC_m` of Schubert varieties; so it is regular, as the
Riemann–Hilbert correspondence with perverse sheaves asks, without a further condition.

See more: zhu-intro-affine-grassmannians p.88, zhu-intro-affine-grassmannians p.85, zhu-intro-affine-grassmannians p.58
Convention: an object of the colimit `P_K(Gr)` is a level with an object of `P_K(Xᵢ)`, `N` and `M`: `Xᵢ` in the lattice model, `Kᵢ` jets of order `2N`; holonomic D-modules for perverse sheaves (p.57), regular as equivariant; `act^*M ≅ pr^*M` suffices, `G` being connected (A.1.2); other groups: a stated default. -/
def IsSatakeModule [CharZero k] (N : ℕ) :
    ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :=
  fun M => IsHolonomicDModule M ∧
    (∃ S : Finset (X →+ ℤ), ∀ V : (ρ.latticeAmbient N k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient N k).left) (⋃ l ∈ S, ρ.schubertVariety P N l) →
        IsZeroOn M V) ∧
    IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M

/-- The category `P_K(Xᵢ)` of the equivariant holonomic D-modules on the part `Xᵢ` of level `N` of
the affine Grassmannian, for the arc group `K`: a full subcategory of the D-modules on the ambient
variety. For connected reductive `G`, direct image embeds it fully faithfully in the Satake category
`P_K(Gr)` (`MatrixRealisation.SatakeCategory`), onto the objects that live at level `N`. The
convolution product takes objects of two levels to a higher one, so it is a structure on `P_K(Gr)`
and not on the piece at one level.

See more: zhu-intro-affine-grassmannians p.88, zhu-intro-affine-grassmannians p.58
Convention: this is `P_K(Xᵢ)` of p.88, `X = Gr`, `i = N`; the colimit `P_K(X)` is `SatakeCategory` and its product (5.1.3) `IsConvolutionProduct`, notions apart. `Xᵢ` in the lattice model, `Kᵢ` jets of order `2N`; D-modules for perverse sheaves (p.57); `G` connected reductive, other groups: a stated default. -/
abbrev SatakeModule [CharZero k] (N : ℕ) : Type (u + 1) :=
  (ρ.IsSatakeModule P N).FullSubcategory

variable {ρ P} in
/-- The D-module on the ambient variety underlying an object at a level. -/
abbrev SatakeModule.dModule [CharZero k] {N : ℕ} (M : ρ.SatakeModule P N) :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)) :=
  M.obj

end LanglandsStatement.MatrixRealisation

end
