/-
The composite of symmetric monoidal homomorphisms, and equivalences of symmetric monoidal
bicategories.
-/
import Canon.CategoryTheory.Bicategory.Basic
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomBicategory
import Canon.Lemmas.Bicategory.CompositeHomomorphismBHA2
import Canon.Lemmas.Bicategory.CompositeHomomorphismHTA1
import Canon.Lemmas.Bicategory.CompositeHomomorphismHTA2
import Canon.Lemmas.Bicategory.IdentitySymmetricHomomorphism
import Canon.Lemmas.Bicategory.SymmetricHomomorphismExchange

/-!
# Symmetric monoidal homomorphisms: composition and equivalences

`SymmetricMonoidalHomomorphism.comp H K` is the composite `KH` of Schommer-Pries's thesis,
Definition 2.12, with all five axioms of a symmetric monoidal homomorphism proved: its tensor
transformation is `SymBicatComp.compChi`, and its other cells are pasted as in Figures 2.18–2.21.
`SymmetricMonoidalTransformation.IsEquivalence θ` says that `θ` is an equivalence in the
bicategory `SymBicat(M, M′)` of symmetric monoidal homomorphisms, transformations and
modifications, and `SymmetricMonoidalHomomorphism.IsEquivalentTo` that two objects of that
bicategory are equivalent. Two freedoms in drawing the figures do not affect `comp`: a braiding
cell may be read at the exchanged pair (`SymmetricMonoidalHomomorphism.u_eq_exchanged`), and
an image under `K` may be split with either bracketing (`Pseudofunctor.mapComp₃_hom_split`,
`Pseudofunctor.mapComp₃_inv_split`). `SymmetricMonoidalHomomorphism.IsEquivalence H` is the thesis's
Definition 2.14: some homomorphism back composes with `H` to the two identities, up to
equivalence.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}
  {M'' : SymMonBicat.{w₃, v₃, u₃}}

/-- A symmetric monoidal transformation `θ : H₁ → H₂` is a *symmetric monoidal pseudonatural
equivalence* if it is an equivalence in the bicategory `SymBicat(M, M′)`: some symmetric
monoidal transformation `ψ : H₂ → H₁` has composites with `θ` isomorphic, by invertible
symmetric monoidal modifications, to the two identity transformations.

See more: bdsv-modular-categories-bordism p.8
See more: schommer-pries-thesis-2d-extended-tqft p.125 -/
def SymmetricMonoidalTransformation.IsEquivalence {H₁ H₂ : SymmetricMonoidalHomomorphism M M'}
    (θ : SymmetricMonoidalTransformation H₁ H₂) : Prop :=
  Bicategory.IsEquivalence (B := SymmetricMonoidalHomomorphism M M') (a := H₁) (b := H₂) θ

namespace SymmetricMonoidalHomomorphism

/-- Two symmetric monoidal homomorphisms `H₁, H₂ : M → M′` are *equivalent*, as objects of
the bicategory `SymBicat(M, M′)`, if some equivalence of that bicategory runs from `H₁` to
`H₂`.

See more: schommer-pries-thesis-2d-extended-tqft p.176
See more: schommer-pries-thesis-2d-extended-tqft p.125
See more: schommer-pries-thesis-2d-extended-tqft p.124 -/
def IsEquivalentTo (H₁ H₂ : SymmetricMonoidalHomomorphism M M') : Prop :=
  ∃ θ : SymmetricMonoidalTransformation H₁ H₂, θ.IsEquivalence

/-- The *composite* `KH : M → M″` of symmetric monoidal homomorphisms `H : M → M′` and
`K : M′ → M″`. Its homomorphism is `KH`, its tensor transformation `χ_K` followed by `K(χ_H)`,
its unit comparison `ι_K` followed by `K(ι_H)`, and its cells `ω`, `γ`, `δ`, `u` are pasted
from those of `K`, the images under `K` of those of `H`, naturality cells of `χ_K` and coherence
cells of `M″`. It satisfies the axioms (HTA1), (HTA2), (BHA1), (BHA2) and (SHA1).

See more: schommer-pries-thesis-2d-extended-tqft p.125
Convention: composition is written in diagrammatic order, so `H.comp K` applies `H` first; the cells of the composite have the directions in which this library stores the cells of a homomorphism. -/
def comp (H : SymmetricMonoidalHomomorphism M M') (K : SymmetricMonoidalHomomorphism M' M'') :
    SymmetricMonoidalHomomorphism M M'' :=
  let H₁ := H.toBraidedMonoidalHomomorphism
  let K₁ := K.toBraidedMonoidalHomomorphism
  let H₀ := H₁.toMonoidalHomomorphism
  let K₀ := K₁.toMonoidalHomomorphism
  { toPseudofunctor := H₀.toPseudofunctor.comp K₀.toPseudofunctor
    χ := SymBicatComp.compChi H₀.χ K₀.χ
    ι := SymBicatComp.compIota (K := K₀.toPseudofunctor) H₀.ι K₀.ι
    ω := SymBicatComp.compOmega H₀.χ K₀.χ H₀.ω K₀.ω
    ω_naturality := SymBicatComp.law_ω_naturality H.toMonoidalHomomorphismData
      K.toMonoidalHomomorphismData
    γ := SymBicatComp.compGamma H₀.χ K₀.χ H₀.γ K₀.γ
    γ_naturality := SymBicatComp.law_γ_naturality H.toMonoidalHomomorphismData
      K.toMonoidalHomomorphismData
    δ := SymBicatComp.compDelta H₀.χ K₀.χ H₀.δ K₀.δ
    δ_naturality := SymBicatComp.law_δ_naturality H.toMonoidalHomomorphismData
      K.toMonoidalHomomorphismData
    u := SymBicatComp.compBraidCell H₀.χ K₀.χ H₁.u K₁.u
    u_naturality := SymBicatComp.law_u_naturality (Sm := M.symmetric) (Sm' := M'.symmetric)
      (Sm'' := M''.symmetric) H.toSyllepticMonoidalHomomorphismData
      K.toSyllepticMonoidalHomomorphismData
    sha1 := SymBicatComp.law_sha1 (Sm := M.symmetric) (Sm' := M'.symmetric)
      (Sm'' := M''.symmetric) H.toSyllepticMonoidalHomomorphismData
      K.toSyllepticMonoidalHomomorphismData
    hta1 := MonoidalHomomorphismData.compMonoidal_hta1 H.toMonoidalHomomorphismData
      K.toMonoidalHomomorphismData H.hta1 K.hta1
    hta2 := MonoidalHomomorphismData.compMonoidal_hta2 H.toMonoidalHomomorphismData
      K.toMonoidalHomomorphismData H.hta2 K.hta2
    bha1 := SymBicatComp.compBraided_bha1 (Sm := M.symmetric) (Sm' := M'.symmetric)
      (Sm'' := M''.symmetric) H.toSyllepticMonoidalHomomorphismData
      K.toSyllepticMonoidalHomomorphismData H.bha1 K.bha1
    bha2 := SymBicatComp.compBraided_bha2 (Sm := M.symmetric) (Sm' := M'.symmetric)
      (Sm'' := M''.symmetric) H.toSyllepticMonoidalHomomorphismData
      K.toSyllepticMonoidalHomomorphismData H.bha2 K.bha2 }

/-- An *equivalence of symmetric monoidal bicategories* is a symmetric monoidal homomorphism
`H : M → M′` admitting a symmetric monoidal homomorphism `F : M′ → M` back, for which the
composite `F ∘ H` and the identity of `M` are equivalent objects of `SymBicat(M, M)`, and the
composite `H ∘ F` and the identity of `M′` are equivalent objects of `SymBicat(M′, M′)`. The
composites are those of `comp`; the identity is `SymMonBicat.idHom`, with identity 1-cells for
`χ` and `ι` and unit constraints for cells.

See more: schommer-pries-thesis-2d-extended-tqft p.125
See more: schommer-pries-thesis-2d-extended-tqft p.124 -/
def IsEquivalence (H : SymmetricMonoidalHomomorphism M M') : Prop :=
  ∃ F : SymmetricMonoidalHomomorphism M' M,
    (H.comp F).IsEquivalentTo (SymMonBicat.idHom M) ∧
      (F.comp H).IsEquivalentTo (SymMonBicat.idHom M')

end SymmetricMonoidalHomomorphism

end CategoryTheory.Bicategory
