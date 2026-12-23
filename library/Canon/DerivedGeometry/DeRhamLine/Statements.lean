import Canon.DerivedGeometry.DeRham
import Canon.InfinityCat.UnitAndTensor
import Canon.SatakeTheory.ForgetfulFunctor
import Canon.SatakeTheory.GroundLinear

/-!
# D-modules on the affine line and the Weyl algebra

The step of geometric Langlands that computes D-modules, as sheaves on de Rham prestacks, on the
point and on the affine line.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory

/-- De Rham prestacks and the Weyl algebra.  Let `k` be a field of characteristic zero, the dg
algebras being a model of the animated algebras.  Every prestack has a natural map to its de Rham
prestack, and pullback along it is a symmetric monoidal functor from D-modules to quasi-coherent
sheaves.  For the point its composite with evaluation at the identity point is an equivalence with
the modules over `k`.  For the affine line there is a `k`-linear equivalence `E` from the derived
infinity-category of left modules over the Weyl algebra to the D-modules.  It carries the forgetful
functor to `k[x]`-modules to the pullback, read as modules over `k[x]` by evaluation at the identity
point, and `k[x]` with `∂` acting as `d/dx` to the structure sheaf, the unit of the tensor product.

Catalogue: qt-thm-w-gl-de-rham-prestack-of-the-line
First proved or stated (we believe): Grothendieck (1968), Crystals and the de Rham cohomology of schemes; Gaitsgory–Rozenblyum (2014), Crystals and D-modules. -/
theorem dmod_line_equiv_weylModules (k : Type u) [Field k] [CharZero k] :
    let ground := algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
    let pt : Prestack k := Spec ((toAnimated k).app _ ground)
    let polynomials := algebraVertex (polynomialDGAlgebra k 1)
    let line : Prestack k := Spec ((toAnimated k).app _ polynomials)
    let W := WeylAlgebra k (Fin 1)
    (∀ Y : Prestack k, (∃ q, IsToDeRham (Y := Y) q) ∧ ∀ q, IsToDeRham (Y := Y) q →
      IsSymMonFunctor (qcohProj (deRham Y)) (qcohProj Y) (pullback q)) ∧
    (∀ q, IsToDeRham (Y := pt) q →
      IsEquivalence (pullback q ≫ evaluation pt (Spec.dgIdentityPoint ground))) ∧
    ∀ q, IsToDeRham (Y := line) q →
      ∃ E : derivedInfinityCategory (ModuleCat.{u} W) ⟶ DMod line,
        IsEquivalence E ∧ IsGroundLinear E ∧
        IsForgetfulFunctor
          (E ≫ underlyingPullback q ≫
            underlyingEvaluation line (Spec.dgIdentityPoint polynomials)) ∧
        ∀ (M : (IsFibrantComplex (ModuleCat.{u} W)).FullSubcategory)
          (f : (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
            (AffineDModule.structureSheaf k (Fin 1)) ⟶ M.obj),
          QuasiIso f → ∃ h, SymmetricMonoidalInfinityCategory.IsUnitObject
            ⟨_, qcohProj (deRham line), h⟩
            ((derivedOfFibrant _ ≫ E).app _ (ComposableArrows.mk₀ M)) := by
  sorry

end SatakeTheory
