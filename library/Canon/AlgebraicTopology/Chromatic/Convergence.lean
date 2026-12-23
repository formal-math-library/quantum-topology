import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {n : ℕ}

/-- The *smash product over a subset*: for spectra `X₁, …, Xₙ` and a subset
`S = {i₁ < ⋯ < iⱼ}` of the indices, `X_{i₁} ∧ ⋯ ∧ X_{iⱼ}`, the factors in increasing order of
index, bracketed to the right and closed by the unit, `X_{i₁} ⊗ (⋯ ⊗ (X_{iⱼ} ⊗ 𝟙))`. For the
empty subset it is the unit `𝟙 = S⁰`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §6.1, unnumbered (notation
introduced before Conjecture 6.3).
Catalogue: ht-not-the-wedge-l-n-1-s-p-0-x1-xn-and-the-inclusion. -/
def subsetTensor (X : Fin n → C) (S : Finset (Fin n)) : C :=
  List.foldr (fun A B => A ⊗ B) (𝟙_ C) (((List.finRange n).filter fun i => decide (i ∈ S)).map X)

variable [HasZeroMorphisms C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]

/-- The wedge `Λ_R(X₁, …, Xₙ)`: for spectra `X₁, …, Xₙ` and a spectrum `R`, the wedge of `R`
together with `X_{i₁} ∧ ⋯ ∧ X_{iⱼ}` for all `1 ≤ i₁ < ⋯ < iⱼ ≤ n` (`j ≥ 1`), i.e. the wedge, over
all subsets `S` of `{1, …, n}`, of the smash product over `S` (`subsetTensor`), the empty subset
contributing `R`. The source's `Λ_{L_{n-1}S_p^0}(X₁, …, Xₙ)` is the case `R = L_{n-1}S_p^0`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §6.1, unnumbered (notation
introduced before Conjecture 6.3).
Catalogue: ht-not-the-wedge-l-n-1-s-p-0-x1-xn-and-the-inclusion. -/
def exteriorWedge (R : C) (X : Fin n → C) : C :=
  R ⊞ ⨁ fun S : {S : Finset (Fin n) // S.Nonempty} => subsetTensor X S.1

/-- The inclusion `ι : R → Λ_R(X₁, …, Xₙ)` of the `R` summand of the wedge (for the source,
`ι : L_{n-1}S_p^0 → Λ_{L_{n-1}S_p^0}(X₁, …, Xₙ)`).
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §6.1, unnumbered (notation
introduced before Conjecture 6.3).
Catalogue: ht-not-the-wedge-l-n-1-s-p-0-x1-xn-and-the-inclusion. -/
def exteriorWedge.ι (R : C) (X : Fin n → C) : R ⟶ exteriorWedge R X :=
  biprod.inl

end CategoryTheory.MonoidalCategory
