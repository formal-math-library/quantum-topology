import Canon.AlgebraicGeometry.SheafTheory.Renormalized
import Mathlib.NumberTheory.Padics.PadicNumbers

universe w v u

open ComplementaryLemmas CategoryTheory Limits

namespace AlgebraicGeometry

namespace MicrolocalSheafTheory

variable {k : Type u} [Field k] (P : MicrolocalSheafTheory.{w, v, u} k)

/-- `Perv^lisse(X) ⊆ Perv(X)`: the constructible (compact) perverse `F` whose singular support
lies in the zero section `{0} ⊆ T*X`; for `X` smooth of dimension `n` this is
`Lisse(X)^♥[n]`.
See more: Arinkin et al., *The stack of local systems with restricted variation*, §1.2.4, unnumbered.
Catalogue: rt-def-lisse-perverse-sheaf. -/
def perverseLisse (X : Over (Spec (.of k))) : ObjectProperty (P.Shv X) := fun F =>
  IsHomCoproductCompact F ∧ P.perverseLE X 0 F ∧ P.perverseGE X 0 F ∧
    P.singSupp F ⊆ CotangentVector.zeroSection X

namespace SheavesOnStack

variable {P} [SheafFamily P] {𝒳 : ArtinStack (Spec (.of k))}

/-- `Shv(Y)_constr ⊆ Shv(Y)`: the objects whose `!`-pullback to every affine scheme of finite
type over `Y` (a chart `f : S → U → Y`, not necessarily smooth) is constructible, i.e. compact
in `Shv(S)`.
See more: Arinkin et al., *The stack of local systems with restricted variation*, §F.2.1.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §4, unnumbered (Notation).
Catalogue: rt-def-constructible-subcategory-shv-constr-algebraic-stack. -/
def constr : ObjectProperty (P.SheavesOnStack 𝒳) := fun F =>
  ∀ (S : Over (Spec (.of k))) [IsAffine S.left] (f : S ⟶ ArtinStack.atlas 𝒳),
    LocallyOfFiniteType f.left → IsHomCoproductCompact ((upperShriek f).obj F)

/-- A perverse sheaf on `Y = [U/R]`: a constructible `F` with `f^!F[-d]` perverse for every
smooth chart `f : S → U → Y` of relative dimension `d` over `Y`. For `Y = Y'/G` with the
atlas `Y'`, this is a `G`-equivariant perverse sheaf on `Y'` shifted by `dim G`.
See more: Frenkel–Gaitsgory–Kazhdan–Vilonen, *Geometric realization of Whittaker functions and the
Langlands conjecture*, §1.7, prose.
Catalogue: rt-def-perverse-sheaf-7. -/
def perverse : ObjectProperty (P.SheavesOnStack 𝒳) :=
  constr ⊓ fun F => ∀ (S : Over (Spec (.of k))) [IsAffine S.left] (f : S ⟶ ArtinStack.atlas 𝒳)
    (d : ℕ), Smooth f.left → SmoothOfRelativeDimension d (pullback.snd f.left 𝒳.tgt ≫ 𝒳.src) →
      (P.perverseLE S 0 ⊓ P.perverseGE S 0) (((upperShriek f).obj F)⟦-(d : ℤ)⟧)

end SheavesOnStack

end MicrolocalSheafTheory

end AlgebraicGeometry
