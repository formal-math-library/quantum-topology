/-
Lyubashenko's 3-modular Hopf algebras: finite-dimensional ribbon Hopf algebras whose category of
finite-dimensional modules is 3-modular.
-/
import Canon.Hopf.FDRep.Braided
import Canon.Hopf.FDRep.LeftDual
import Canon.Hopf.QuantumTrace
import Canon.Hopf.Quasitriangular
import Canon.TensorCat.ThreeModular
import Mathlib.RingTheory.Finiteness.Defs

/-!
# 3-modular Hopf algebras

Let `A` be a finite-dimensional Hopf algebra over a field `k`, with a two-tensor
`R = ∑ R' ⊗ R''` and an element `κ`, such that `(A, R, κ)` is a ribbon Hopf algebra, and let `C`
be the category of finite-dimensional `A`-modules, braided by `R`, with the dual `X∨` the dual
space on which `a` acts by the transpose of `S⁻¹ a`.  As `A` is finite-dimensional, the coend
`F = ∫ X ⊗ X∨` and its quotient by the annihilator of its pairing are objects of `C` itself.

* `Hopf.monodromy k R`: the two-tensor `R₁₂ R₂₁`.
* `Hopf.twistElement k R κ`: the element `ν = ∑ R'' κ R'`, by which the ribbon twist acts.
* `Hopf.IsThreeModular k R κ`: `C` with this twist satisfies, on its coend, the axioms (M2) and
  (M3) of a 3-modular category.

That the coend is the dual space of `A` and that the axioms amount to `ν ∈ u`, for the span `u`
of the first leg of the monodromy, together with conditions on a left integral of `A`
(Theorem 3.7.3 of the cited paper) is proved in `Canon.Lemmas.Hopf.ThreeModular`.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace Hopf

variable (k : Type*) {A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- The monodromy two-tensor `R₁₂ R₂₁ = ∑ R'ᵢ R''ⱼ ⊗ R''ᵢ R'ⱼ` of a two-tensor `R`, where `R₂₁`
is the flip of `R`. -/
def monodromy (R : A ⊗[k] A) : A ⊗[k] A :=
  R * TensorProduct.comm k A A R

/-- The element `ν = ∑ R'' κ R'` attached to a two-tensor `R = ∑ R' ⊗ R''` and an element `κ`,
as in Theorem 3.2.1 of the cited paper (p. 13). For a ribbon Hopf algebra `(A, R, κ)` in
Lyubashenko's sense it is central and acts on every module as the ribbon twist. -/
def twistElement (R : A ⊗[k] A) (κ : A) : A :=
  LinearMap.mul' k A (TensorProduct.comm k A A R * κ ⊗ₜ[k] (1 : A))

attribute [local instance] FDRep.rigidCategory in
/-- A finite-dimensional Hopf algebra `A` over a field `k`, with a two-tensor `R` and an element
`κ`, is *3-modular* when `(A, R, κ)` is a ribbon Hopf algebra and the category `C` of
finite-dimensional `A`-modules is a 3-modular category:

* `R` is a universal R-matrix, `κ` is group-like with `κ x κ⁻¹ = S² x`, and `κ² = u S(u)⁻¹`
  for the Drinfeld element `u = ∑ S(R'') R'`;
* `C` has the coend `F = ∫ X ⊗ X∨` with the legs `i_X`, the pairing `ω : F ⊗ F ⟶ 𝟙` and the
  inclusion `incl : Ann ω ⟶ F` of the annihilator of `ω`;
* the endomorphism `N = ν ⊗ 1` of `F`, the one with `N ∘ i_X = i_X ∘ (ν_X ⊗ X∨)`, carries
  `Ann ω` into itself; here `ν_X` is the action of `ν = Hopf.twistElement k R κ` on `X`;
* `F` has a two-sided integral `σ : 𝟙 ⟶ F`, for its multiplication and counit, that does
  not vanish in `f = F / Ann ω`, that is, does not factor through `incl`.

Convention: `Ĉ` is `C`, as `F` and `f` are finite-dimensional; so and `F ∈ C` hold and are not repeated, as do the hypotheses on a noetherian abelian ribbon category for modules of a ribbon Hopf algebra. `πσ ≠ 0` stands for `πσ = μ`: two-sided integrals form a line, so `σ` rescales.

See more: lyubashenko-invariants-mcg p.11
See more: lyubashenko-invariants-mcg p.7
See more: lyubashenko-invariants-mcg p.18 -/
structure IsThreeModular [Module.Finite k A] (R : A ⊗[k] A) (κ : A) : Prop
    extends IsUniversalRMatrix k R, IsPivotalElem k κ where
  /-- `κ² = u S(u)⁻¹`, written `κ² S(u) = u`. -/
  sq_mul_antipode : κ * κ * HopfAlgebra.antipode k (drinfeldElement k R) = drinfeldElement k R
  /-- The axioms (M2) and (M3) in the category of modules braided by `R`. -/
  exists_coend :
    letI := FDRep.braidedCategory toIsUniversalRMatrix
    ∃ (F K : FDRep k A) (i : ∀ X : FDRep k A, X ⊗ (ᘁX : FDRep k A) ⟶ F)
      (hF : TensorCat.IsDualCoend (𝟭 (FDRep k A)) F i) (ω : F ⊗ F ⟶ 𝟙_ (FDRep k A))
      (incl : K ⟶ F),
      TensorCat.IsPairingOfCoend (𝟭 (FDRep k A)) F i ω ∧
      TensorCat.IsPairingAnnihilator ω incl ∧
      (∃ (N : F ⟶ F) (T : K ⟶ K),
        (∀ X, (i X ≫ N).1 = (i X).1 ∘ₗ (X.ρ (twistElement k R κ)).rTensor _) ∧
        incl ≫ N = T ≫ incl) ∧
      ∃ (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ (FDRep k A)) (σ : 𝟙_ (FDRep k A) ⟶ F),
        TensorCat.IsDualCoendMul (𝟭 (FDRep k A)) hF m ∧
        TensorCat.IsCoendCounit (𝟭 (FDRep k A)) F i ε ∧
        TensorCat.IsTwoSidedIntegral m ε σ ∧ ¬ ∃ l : 𝟙_ (FDRep k A) ⟶ K, l ≫ incl = σ

end Hopf
