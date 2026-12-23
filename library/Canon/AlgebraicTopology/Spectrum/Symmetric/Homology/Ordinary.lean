import Canon.AlgebraicTopology.Spectrum.Symmetric.Kronecker
import Canon.AlgebraicTopology.Spectrum.Symmetric.Postnikov
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

universe w v v' u u'

open CategoryTheory MonoidalCategory Opposite Limits Pretriangulated

namespace ComplementaryLemmas.MultiplicativeTheory

variable {T : Type w} [Category.{v} T] [Preadditive T] [MonoidalCategory T]
  [MonoidalPreadditive T] [SymmetricCategory T] {A : Type u} [Ring A] (S : MultiplicativeTheory T A)

/-- The Hurewicz homomorphism `h : πₖX → Hₖ(X)`, natural in `X`: the unit `ι : 𝕊 → H` smashed with
`X` gives `X ≅ 𝕊 ∧ᴸ X → H ∧ᴸ X`, and `h` is the induced map on `πₖ = [Sᵏ, −]`,
`x ↦ (ι ∧ X) ∘ λ⁻¹ ∘ x`. Schwede's `h` is the case `H = Hℤ`.
See more: Schwede, Symmetric spectra, p. 282, prose (before Proposition 6.30).
Catalogue: ht-def-hurewicz-homomorphism-3. -/
noncomputable def hurewicz (k : ℤ) : preadditiveCoyoneda.obj (op (S.sphere k)) ⟶
    tensorLeft S.coeffSpectrum ⋙ preadditiveCoyoneda.obj (op (S.sphere k)) :=
  Functor.whiskerRight ((leftUnitorNatIso T).inv ≫ (tensoringLeft T).map S.ι)
    (preadditiveCoyoneda.obj (op (S.sphere k)))

/-- The Hurewicz homomorphism on a class `x : Sᵏ → X` is `Sᵏ → X ≅ 𝕊 ∧ᴸ X → H ∧ᴸ X`.
See more: Schwede, Symmetric spectra, p. 282, prose (before Proposition 6.30).
Catalogue: ht-def-hurewicz-homomorphism-3. -/
@[simp]
theorem hurewicz_app_hom_apply (k : ℤ) (X : T) (x : S.sphere k ⟶ X) :
    ((S.hurewicz k).app X).hom x = x ≫ (λ_ X).inv ≫ (S.ι ▷ X) :=
  rfl

end ComplementaryLemmas.MultiplicativeTheory

namespace CategoryTheory.Pretriangulated

variable {C : Type u'} [Category.{v'} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `δ : HC → Σ HA` is the Bockstein morphism `δᵢⱼ` of the sequence `s : A --i--> B --j--> C` of
abelian groups, for a functor `H : Ab ⥤ C` into a pretriangulated category (`SHC` with the
Eilenberg–MacLane functor): `δ` is the unique morphism `HC → (HA)⟦1⟧` for which
`HA --Hi--> HB --Hj--> HC --δ--> (HA)⟦1⟧` is distinguished, i.e. a morphism `δ'` completes
`Hi`, `Hj` to a distinguished triangle exactly when `δ' = δ`. Schwede takes `s` an extension
(short exact) and `H` Eilenberg–MacLane; Lemma 5.27 (with `n = 0`) then provides a (unique)
such `δ`. For other `s` or `H` the predicate is still meaningful, and holds for no `δ` when the
completion is not unique.
See more: Schwede, Symmetric spectra, Proposition 5.28(i) (statement).
Catalogue: ht-def-bockstein-homomorphism-3. -/
def IsBocksteinMorphism (H : AddCommGrpCat.{w} ⥤ C) (s : ShortComplex AddCommGrpCat.{w})
    (δ : H.obj s.X₃ ⟶ (H.obj s.X₁)⟦(1 : ℤ)⟧) : Prop :=
  ∀ δ' : H.obj s.X₃ ⟶ (H.obj s.X₁)⟦(1 : ℤ)⟧,
    δ' = δ ↔ Triangle.mk (H.map s.f) (H.map s.g) δ' ∈ distTriang C

end CategoryTheory.Pretriangulated
