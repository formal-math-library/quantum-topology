/-
Quasitriangularity, factorizability, the centre and ribbon elements of the Drinfeld double.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad
import Canon.Hopf.DrinfeldDoubleInclusion
import Canon.Hopf.Modulus
import Canon.Hopf.Ribbon
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Statements on the Drinfeld double

For a finite-dimensional Hopf algebra `H` over a field, the structure maps on `H* ⊗ H` give a
quasitriangular Hopf algebra, which is factorizable; its category of finite-dimensional
representations is the centre of that of `H`; and the criterion of Kauffman and Radford says when
it has a ribbon element.
-/

universe u

open TensorProduct

namespace Hopf.DrinfeldDouble

open CategoryTheory MonoidalCategory MonoidalOpposite

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The product with unit `ε ⊗ 1`, the coproduct, the counit and the antipode on `H* ⊗ H` are
those of a Hopf algebra, of which `R = ∑ (ε ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` is a universal R-matrix.

Catalogue: qt-thm-w-the-drinfeld-double-of-a-finite-dimensional-hopf

First proved or stated (we believe): Drinfeld (1986), Quantum groups, ICM Berkeley.
See more: egno-tensor-categories p.216 -/
theorem exists_hopfAlgebra_isUniversalRMatrix :
    let μ : DrinfeldDouble k H →ₗ[k] DrinfeldDouble k H →ₗ[k] DrinfeldDouble k H := mul k H
    let Δ : DrinfeldDouble k H →ₗ[k] DrinfeldDouble k H ⊗[k] DrinfeldDouble k H :=
      DrinfeldDouble.comul k H
    let η : DrinfeldDouble k H →ₗ[k] k := DrinfeldDouble.counit k H
    let S : DrinfeldDouble k H →ₗ[k] DrinfeldDouble k H := DrinfeldDouble.antipode k H
    ∃ (D : HopfAlgCat.{u} k) (e : D ≃ₗ[k] DrinfeldDouble k H),
      (∀ x y : D, e (x * y) = μ (e x) (e y)) ∧
      e 1 = dualInclusion k H (Coalgebra.counit (R := k) (A := H)) ∧
      (∀ x : D, TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (R := k) x) =
        Δ (e x)) ∧
      (∀ x : D, Coalgebra.counit (R := k) x = η (e x)) ∧
      (∀ x : D, e (HopfAlgebra.antipode k x) = S (e x)) ∧
      IsUniversalRMatrix k
        (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap (rMatrix k H)) := sorry

/-- The quasitriangular Hopf algebra `(D(H), R)` is factorizable, and read in any Hopf algebra
isomorphic to `D(H)` the map `φ ↦ (φ ⊗ id) (R₂₁ R)`, which applies `φ` to the first leg, is
bijective.

Catalogue: qt-thm-w-factorizability-of-the-drinfeld-double

First proved or stated (we believe): Reshetikhin, Semenov-Tian-Shansky (1988), Quantum R-matrices and factorization problems.
See more: egno-tensor-categories p.216 -/
theorem isFactorizable_and_bijective :
    IsFactorizable k (rMatrix k H) ∧
      ∀ (D : HopfAlgCat.{u} k) (e : DrinfeldDouble k H ≅ D) (R : D ⊗[k] D),
        R = TensorProduct.map (e.hom.toBialgHom : DrinfeldDouble k H →ₗ[k] D)
            (e.hom.toBialgHom : DrinfeldDouble k H →ₗ[k] D) (rMatrix k H) →
        Function.Bijective fun φ : Module.Dual k D =>
          TensorProduct.lid k D (φ.rTensor D (TensorProduct.comm k D D R * R)) := sorry

/-- The representations of `D(H)` are, as a braided category, the centre of those of `H` formed
by right half-braidings: `V ↦ (V|_H, γ)` with `γ_X (x ⊗ v) = ∑ eⁱ v ⊗ eᵢ x` is a braided
equivalence.

Catalogue: qt-thm-w-modules-over-the-drinfeld-double-form-the-drinfe

First proved or stated (we believe): Majid (1991), Representations, duals and quantum doubles of monoidal categories (reports Drinfeld's unpublished result); Joyal, Street (1991), Tortile Yang-Baxter operators in tensor categories (centre construction).
See more: egno-tensor-categories p.225 -/
theorem exists_braided_equivalence_center :
    letI := fdRepBraidedCategory k H
    ∃ (γ : ∀ V, HalfBraiding ((FDRep.restrict
        (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _).obj V))
      (hγ : ∀ {V W : FDRep k (DrinfeldDouble k H)} (f : V ⟶ W) (Y : (FDRep k H)ᴹᵒᵖ),
        (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙
            mopFunctor _).map f ▷ Y ≫ ((γ W).β Y).hom =
          ((γ V).β Y).hom ≫ Y ◁ (FDRep.restrict
            (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _).map f),
      (∀ (n : ℕ) (b : Module.Basis (Fin n) k H) (V : FDRep k (DrinfeldDouble k H))
          (X : (FDRep k H)ᴹᵒᵖ) (x : X.unmop.V) (v : V.V),
        FDRep.underlyingMap ((γ V).β X).hom.unmop (x ⊗ₜ[k] v) =
          ∑ i, V.ρ (dualInclusion k H (b.coord i)) v ⊗ₜ[k] X.unmop.ρ (b i) x) ∧
      let F := MonoidalOpposite.liftToRightCenter
        (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H)) γ hγ
      F.IsEquivalence ∧ Nonempty F.Braided := sorry

/-- **Kauffman–Radford criterion.** The distinguished group-likes `α ∈ H*`, from left integrals
in `H`, and `g ∈ H`, from right integrals on `H`, exist, are unique and satisfy
`S⁴ h = g (α ⇀ h ↼ α⁻¹) g⁻¹`; and `(D(H), R)` has a ribbon element exactly when there are
group-likes `l ∈ H` and `β ∈ H*` (algebra maps `H → k`, with inverse `β ∘ S`) with `l² = g`,
`β² = α` and `S² h = l (β ⇀ h ↼ β⁻¹) l⁻¹` for all `h`.

Catalogue: qt-thm-w-kauffmanradford-criterion-for-the-drinfeld-doubl

First proved or stated (we believe): Kauffman, Radford (1993), A necessary and sufficient condition for a finite-dimensional Drinfel'd double to be a ribbon Hopf algebra; Radford (1976), The order of the antipode of a finite dimensional Hopf algebra is finite (formula for S^4).
See more: szl-ribbon-elements-drinfeld p.7 -/
theorem exists_isRibbonElement_iff :
    ∃ (α : H →ₐ[k] k) (g : Hˣ),
      IsDistinguishedCharacter k α ∧
      (∀ α' : H →ₐ[k] k, IsDistinguishedCharacter k α' → α' = α) ∧
      IsRightDistinguishedGroupLike k (g : H) ∧
      (∀ a : H, IsRightDistinguishedGroupLike k a → a = g) ∧
      (∀ h : H, (HopfAlgebra.antipode k)^[4] h =
        g * hitRight k (α.toLinearMap ∘ₗ HopfAlgebra.antipode k)
          (hitLeft k α.toLinearMap h) * (↑g⁻¹ : H)) ∧
      ((∃ v : DrinfeldDouble k H, IsRibbonElement k (rMatrix k H) v) ↔
        ∃ (l : Hˣ) (β : H →ₐ[k] k),
          IsGroupLikeElem k (l : H) ∧ (l : H) * l = g ∧
          WithConv.toConv β.toLinearMap * WithConv.toConv β.toLinearMap =
            WithConv.toConv α.toLinearMap ∧
          ∀ h : H, HopfAlgebra.antipode k (HopfAlgebra.antipode k h) =
            l * hitRight k (β.toLinearMap ∘ₗ HopfAlgebra.antipode k)
              (hitLeft k β.toLinearMap h) * (↑l⁻¹ : H)) := sorry

end Hopf.DrinfeldDouble
