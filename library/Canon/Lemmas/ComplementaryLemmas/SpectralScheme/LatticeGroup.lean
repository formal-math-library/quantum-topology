import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Basic
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Preadditive.CommGrp_
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The group object of a functor on lattices

The value at `ℤ` of a functor on lattices that turns direct sums into products is a group object,
whose unit comes from the homomorphism from the lattice `ℤ` to the lattice `0`. So a commutative
group scheme over a ring spectrum always has an underlying group scheme.

## Main results

* `ComplementaryLemmas.SpectralScheme.exists_grpObj`
* `ComplementaryLemmas.SpectralScheme.strictEllipticCurves_iff`
-/

universe u

open CategoryTheory Limits Opposite MonObj MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Spectral

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

theorem isLattice_iff (A : Type u) [AddCommGroup A] :
    AddCommGroup.IsLattice A ↔ Module.Free ℤ A ∧ Module.Finite ℤ A :=
  ⟨fun ⟨_, ⟨e⟩⟩ => ⟨.of_equiv e.toIntLinearEquiv.symm, .equiv e.toIntLinearEquiv.symm⟩,
    fun ⟨_, _⟩ => ⟨_, ⟨(Module.finBasis ℤ A).equivFun.toAddEquiv⟩⟩⟩

instance : ObjectProperty.IsClosedUnderFiniteProducts
    fun A : AddCommGrpCat.{u} => AddCommGroup.IsLattice A where
  isClosedUnderLimitsOfShape J _ :=
    { limitsOfShape_le := by
        rintro X ⟨p, hp⟩
        let e : X ≅ .of (∀ j, p.diag.obj ⟨j⟩) := p.isLimit.conePointsIsoOfNatIso
          (AddCommGrpCat.HasLimit.productLimitCone.{0} _).isLimit Discrete.natIsoFunctor
        have h (j : J) := (isLattice_iff _).1 (hp ⟨j⟩)
        have h1 (j : J) := (h j).1
        have h2 (j : J) := (h j).2
        exact (isLattice_iff X).2
          ⟨.of_equiv e.addCommGroupIsoToAddEquiv.symm.toIntLinearEquiv,
            .equiv e.addCommGroupIsoToAddEquiv.symm.toIntLinearEquiv⟩ }

/-- Finite direct sums of lattices are lattices. -/
instance : HasFiniteProducts AbLattice.{u}ᵒᵖ :=
  have : HasFiniteBiproducts AbLattice.{u} := .of_hasFiniteProducts
  inferInstance

variable {D : Type*} [Category* D] [CartesianMonoidalCategory D] (Y : AbLattice.{0}ᵒᵖ ⥤ D)
  [PreservesFiniteProducts Y]

/-- The value at `ℤ` of a functor on lattices that turns direct sums into products is a group
object. -/
theorem exists_grpObj (e : 𝟙_ D ≅ Y.obj (lattice 0)) :
    ∃ g : GrpObj (Y.obj (lattice 1)), g.one = e.hom ≫ Y.map (isInitialLattice.to (lattice 1)) := by
  let _ : CartesianMonoidalCategory AbLattice.{0}ᵒᵖ := .ofHasFiniteProducts
  let _ : Y.Monoidal := .ofChosenFiniteProducts Y
  have h0 : IsZero (𝟙_ AbLattice.{0}ᵒᵖ) :=
    (IsZero.iff_id_eq_zero _).2 (CartesianMonoidalCategory.toUnit_unique _ _)
  refine ⟨Y.grpObjObj, ?_⟩
  rw [← (isTerminalLattice.isTerminalObj Y _).hom_ext
    (Functor.LaxMonoidal.ε Y ≫ Y.map (isTerminalLattice.from _)) e.hom, Category.assoc,
    ← Y.map_comp]
  exact congrArg (_ ≫ Y.map ·) (h0.eq_of_src _ _)

variable {X : AbLattice.{0}ᵒᵖ ⥤ SpectralScheme}

/-- The scheme underlying a commutative group scheme over a ring spectrum is a group scheme. -/
theorem exists_grpObj_pointedScheme (h : commGroups X) :
    ∃ g : GrpObj (pointedScheme h).right, g.one = (pointedScheme h).hom :=
  have := h.2
  exists_grpObj _ (baseIso h)

/-- The strict elliptic curves are the commutative group schemes over ring spectra whose underlying
pointed schemes are elliptic curves. -/
theorem strictEllipticCurves_iff : ClassicalShadow.strictEllipticCurves X ↔
    ∃ h : commGroups X, IsEllipticCurve _ (pointedScheme h) :=
  ⟨fun ⟨⟨h, g, hg, a⟩, d⟩ => ⟨h, a.toIsProper, d, a.toGeometricallyConnected, g, hg⟩,
    fun ⟨h, p, d, c, g, hg⟩ => ⟨⟨h, g, hg,
      { toSmooth := d.smooth, toIsProper := p, toGeometricallyConnected := c }⟩, d⟩⟩

end ComplementaryLemmas.SpectralScheme
