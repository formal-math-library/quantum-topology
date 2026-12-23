import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity
import Canon.CategoryTheory.Monoidal.Graphical.Pivotal

namespace CategoryTheory.MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Dual bases `{φ_α} ⊂ Hom(A, B)`, `{φ^α} ⊂ Hom(A*, B*)` for the pairing `(1.6)` of the pivotal
structure of `C` (`homPairing` at the pivotal component): `(φ_α, φ^β) = δ_{αβ} · 1`. It is `HomDualBases` at the
pivotal component `PivotalCategory.pivot A`. For `A = 𝟙` these are dual bases of `⟨V₁, …, Vₙ⟩` and
`Hom(𝟙*, (V₁ ⊗ ⋯ ⊗ Vₙ)*)`; the isomorphism of the latter with the source's `⟨Vₙ*, …, V₁*⟩` is
not declared. Not claimed: that dual bases exist (this needs non-degeneracy of the pairing and
`End(𝟙) = k`). `A` and `B` are implicit and are given by name.
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.8), §1, p. 4.
Catalogue: qt-not-dual-basis-summation-convention. -/
abbrev pivotalHomDualBases [LeftRigidCategory C] [PivotalCategory C] {A B : C} (ι : Type*)
    [Fintype ι] [DecidableEq ι] : Type _ :=
  HomDualBases k (B := B) (PivotalCategory.pivot A) ι

/-- The dual-basis summation convention for dual bases of the pairing of the pivotal structure: a
picture with a pair of coupons labelled `φ, φ*` stands for `∑_α D(φ_α, φ^α)`, where `D` is the
(bilinear) rest of the picture; it is `HomDualBases.sum` of `d`.
Not claimed: independence of the choice `d` of dual bases (a statement), or that `D` comes from a
picture: `D` is any `k`-bilinear map.
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.8), §1, p. 4.
Catalogue: qt-not-dual-basis-summation-convention. -/
noncomputable def pivotalHomDualBases.pivotalSum [LeftRigidCategory C] [PivotalCategory C]
    {A B : C} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : pivotalHomDualBases k (A := A) (B := B) ι) {M : Type*} [AddCommMonoid M] [Module k M]
    (D : (A ⟶ B) →ₗ[k] ((ᘁA : C) ⟶ (ᘁB : C)) →ₗ[k] M) : M :=
  HomDualBases.sum k d D

end CategoryTheory.MonoidalCategory
