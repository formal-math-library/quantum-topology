import Canon.CategoryTheory.Abelian.LocallyFinite.ProjectiveCover
import Canon.ModifiedTrace
import Canon.TensorCat.CoendHopfPairing.HopfCoend
import Canon.TensorCat.ThreeModular

/-!
# The normalised trace on the projective objects

The traces on the projective objects of a unimodular finite ribbon category are the multiples of one
of them.  An integral of the coend fixes the factor.

## Main definitions

* `DGGPR.IsNormalisedTrace θ hF Λ t`: `t` is the trace that the integral `Λ` normalises.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace DGGPR

/-- The family `t` is **the normalised trace** on the projective objects of a ribbon category with
coend `F` and integral `Λ`: it is a modified trace with `t_P(η ∘ ε) = 1`. Here `ε : P ⟶ 𝟙` is a
projective cover of the unit, `η : 𝟙 ⟶ P` is the morphism with `l ∘ i_P = ev ∘ ((η ∘ ε) ⊗ P∨)`, and
`l` is the cointegral of `F` with `l ∘ Λ = id`.

See more: rggpr-3-dimensional-tqfts p.23
See more: rggpr-3-dimensional-tqfts p.15
Convention: coend of `X ⊗ X∨`, `X∨ = ᘁX`; every projective cover of the unit is taken. -/
structure IsNormalisedTrace {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {F : C}
    [HopfObj F] {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (_hF : TensorCat.IsHopfCoend F i) (Λ : 𝟙_ C ⟶ F)
    (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) : Prop where
  /-- `Λ` is an integral. -/
  isTwoSidedIntegral : TensorCat.IsTwoSidedIntegral MonObj.mul ComonObj.counit Λ
  /-- The family is a modified trace. -/
  isRightTrace : ModifiedTrace.IsRightTrace θ (isProjective C) t
  /-- It is one on the endomorphism `η ∘ ε` of every projective cover of the unit. -/
  exists_cointegral : ∃ l : F ⟶ 𝟙_ C,
    TensorCat.IsTwoSidedCointegral ComonObj.comul MonObj.one l ∧ Λ ≫ l = 𝟙 (𝟙_ C) ∧
    ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p), ∃ η : 𝟙_ C ⟶ P,
      i P ≫ l = (p ≫ η) ▷ (ᘁP : C) ≫ ε_ (ᘁP : C) P ∧ t ⟨P, hp.projective⟩ (p ≫ η) = 1

end DGGPR
