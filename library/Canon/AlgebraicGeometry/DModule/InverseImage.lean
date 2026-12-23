import Canon.AlgebraicGeometry.DModule.DirectImage
import Canon.AlgebraicGeometry.DModule.Quasicoherent
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section

open CategoryTheory MulOpposite TensorProduct

universe u

namespace Algebra

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- The inverse image `φ⁺ M = D_{X→Y} ⊗_{D_Y} M` of a left `D_Y`-module along `φ : X → Y`, a left
`D_X`-module through `D_{X→Y}`; a right exact functor `M^L(D_Y) ⥤ M^L(D_X)`. Locally this is
Bernstein's `φ^* M = O_X ⊗_{O_Y} M` with the chain-rule action of vector fields.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §2, unnumbered, prose (before
Proposition 2.1).
See more: Bernstein, *Algebraic theory of D-modules*, §1.5, unnumbered.
See more: Mebkhout, *Une autre équivalence de catégories*, §2.2, unnumbered.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, unnumbered (functor definition).
Catalogue: rt-con-inverse-image-functor-d-modules, rt-con-d-module-pullback. -/
abbrev inverseImage (φ : B →ₐ[k] A) : ModuleCat.{u} (diffOp k B) ⥤ ModuleCat.{u} (diffOp k A) :=
  ModuleCat.balancedTensor (diffOpAlong φ)

end Algebra

namespace HomotopyCategory

variable (C : Type*) [Category C] [Preadditive C]

/-- The bounded above objects of `K(C)`: those whose underlying complex is strictly `≤ n` for
some `n`; the full subcategory is `K⁻(C)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, unnumbered (follows Lemma 3.2).
Catalogue: rt-con-left-derived-inverse-image-functor. -/
def minus : ObjectProperty (HomotopyCategory C (.up ℤ)) := fun K =>
  ∃ n : ℤ, CochainComplex.IsStrictlyLE K.as n

/-- The quasi-isomorphisms of `K⁻(C)`; `D⁻(C)` is the localisation `(minusQuasiIso C).Localization`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, unnumbered (follows Lemma 3.2).
Catalogue: rt-con-left-derived-inverse-image-functor. -/
abbrev minusQuasiIso [CategoryWithHomology C] : MorphismProperty (minus C).FullSubcategory :=
  (quasiIso C (.up ℤ)).inverseImage (minus C).ι

end HomotopyCategory

namespace Algebra

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (φ : B →ₐ[k] A) [HasDerivedCategory.{u} (ModuleCat.{u} (diffOp k A))]

/-- The left derived functor `Lφ⁺ : D⁻(M_L(D_Y)) ⥤ D(M_L(D_X))` (with values in `D⁻`): the total
left derived functor of `K⁻(φ⁺)`, the right Kan extension along the localisation, taken to exist
(flat `D_Y`-modules are `φ⁺`-adapted).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, unnumbered (follows Lemma 3.2).
Catalogue: rt-con-left-derived-inverse-image-functor. -/
def leftDerivedInverseImageMinus
    [((HomotopyCategory.minus _).ι ⋙ (inverseImage φ).mapHomotopyCategory (.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.minusQuasiIso (ModuleCat.{u} (diffOp k B)))] :
    (HomotopyCategory.minusQuasiIso (ModuleCat.{u} (diffOp k B))).Localization ⥤
      DerivedCategory (ModuleCat.{u} (diffOp k A)) :=
  ((HomotopyCategory.minus _).ι ⋙ (inverseImage φ).mapHomotopyCategory (.up ℤ) ⋙
    DerivedCategory.Qh).totalLeftDerived (HomotopyCategory.minusQuasiIso _).Q
      (HomotopyCategory.minusQuasiIso _)

/-- The unbounded left derived functor `Lφ⁺ : D(M_L(D_Y)) ⥤ D(M_L(D_X))`: the total left derived
functor of `K(φ⁺)` along `D_Y`'s `Qh`, taken to exist (`Lφ⁺` has finite cohomological dimension).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, unnumbered (follows Lemma 3.3).
Catalogue: rt-con-unbounded-left-derived-inverse-image-functor. -/
def leftDerivedInverseImage [HasDerivedCategory.{u} (ModuleCat.{u} (diffOp k B))]
    [((inverseImage φ).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{u} (diffOp k B)) (.up ℤ))] :
    DerivedCategory (ModuleCat.{u} (diffOp k B)) ⥤ DerivedCategory (ModuleCat.{u} (diffOp k A)) :=
  ((inverseImage φ).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalLeftDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso _ _)

end Algebra

namespace MvPolynomial

variable {k σ τ : Type u} [CommRing k]

/-- The inverse image `F* N = R(X) ⊗_{R(Y)} N` of `R(Y)`-modules along a polynomial map
`F = (F_j) : X = k^σ → Y = k^τ`, `R(Y)` acting on `R(X)` through `φ_F(P) = P ∘ F`; right exact.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §10, unnumbered, p. 40, prose.
Catalogue: rt-def-inverse-image-functor-modules-polynomial-map. -/
def moduleInverseImage (F : τ → MvPolynomial σ k) :
    ModuleCat.{u} (MvPolynomial τ k) ⥤ ModuleCat.{u} (MvPolynomial σ k) :=
  ModuleCat.extendScalars (aeval F).toRingHom

/-- The transfer bimodule `D_{X→Y} = F*(D_Y) = R(X) ⊗_{R(Y)} D_Y` of a polynomial map `F`, as the
differential operators `R(Y) → R(X)` along `φ_F`: a `(D_X, D_Y)`-bimodule.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §10, unnumbered, p. 41, prose (before
10.1).
Catalogue: rt-def-transfer-bimodule-inverse-image-d-modules. -/
abbrev transferBimodule (F : τ → MvPolynomial σ k) :
    Submodule (MvPolynomial σ k) (MvPolynomial τ k →ₗ[k] MvPolynomial σ k) :=
  Algebra.diffOpAlong (aeval F)

/-- The generator `1 ⊗ 1` of `D_{X→Y}`: the operator `P ↦ P ∘ F` of order `0`; `D_{X→Y}` is
`R(X) · (1 ⊗ 1) · D_Y`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §10, unnumbered, p. 41, prose (before
10.1).
Catalogue: rt-def-transfer-bimodule-inverse-image-d-modules. -/
def transferBimoduleOne (F : τ → MvPolynomial σ k) : transferBimodule F :=
  ⟨(aeval F).toLinearMap, Submodule.mem_iSup_of_mem 1 <|
    (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => by
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
      refine LinearMap.ext fun x => ?_
      simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul,
        sub_self, LinearMap.zero_apply]⟩

/-- The inverse image `F⁺ N = D_{X→Y} ⊗_{D_Y} N` of a left `D_Y`-module along a polynomial map `F`:
`F* N = R(X) ⊗_{R(Y)} N` with `∂/∂x_i (P ⊗ v) = ∂P/∂x_i ⊗ v + Σ_j P ∂F_j/∂x_i ⊗ ∂/∂y_j v`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §10, unnumbered, p. 40-41, prose.
Catalogue: rt-def-inverse-image-functor-d-modules. -/
abbrev dModuleInverseImage (F : τ → MvPolynomial σ k) :
    ModuleCat.{u} (Algebra.diffOp k (MvPolynomial τ k)) ⥤
      ModuleCat.{u} (Algebra.diffOp k (MvPolynomial σ k)) :=
  Algebra.inverseImage (aeval F)

end MvPolynomial
