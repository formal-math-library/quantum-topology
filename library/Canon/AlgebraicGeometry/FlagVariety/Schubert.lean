import Canon.AlgebraicGeometry.FlagVariety.Bruhat
import Canon.GroupTheory.Coxeter.SymmetricGroup
import Canon.GroupTheory.SpecificGroups.SLTwo.Semigroup
import Canon.RingTheory.NilHecke.Polynomial
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

open MvPolynomial Equiv

namespace MvPolynomial

variable {n : ℕ}

variable (n) in
/-- The coinvariant ring `C = ℤ[x_0, …, x_n] / I⁺`, `I⁺ = intCoinvariantIdeal` the ideal generated
by the symmetric polynomials with zero constant term.
See more: Williamson, *Schubert calculus and torsion explosion*, §1.2, unnumbered, p. 4.
Catalogue: rt-def-schubert-classes. -/
abbrev CoinvariantRing : Type :=
  MvPolynomial (Fin (n + 1)) ℤ ⧸ intCoinvariantIdeal (Fin (n + 1))

/-- The Schubert class `X_w ∈ C` in Williamson's labelling, `X_w = ∂_{w w₀} X_{w₀}` with
`X_{w₀} = x_0^n x_1^{n-1} ⋯ x_{n-1}`: the image of the Lascoux–Schützenberger polynomial
`𝔖_{w⁻¹} = schubertPolynomial ℤ w⁻¹ = divDiffOfPerm ℤ (w * w₀) x^δ`. The `X_w`, `w ∈ S_{n+1}`,
form a graded `ℤ`-basis of the coinvariant ring (a result).
See more: Williamson, *Schubert calculus and torsion explosion*, §1.2, unnumbered, p. 4.
Catalogue: rt-def-schubert-classes. -/
noncomputable def schubertClass (w : Perm (Fin (n + 1))) : CoinvariantRing n :=
  Ideal.Quotient.mk _ (schubertPolynomial ℤ w⁻¹)

end MvPolynomial

namespace FlagVariety

variable {k 𝔤 G : Type*} [Field k] [AddCommGroup 𝔤] [Module k 𝔤] [Group G]

/-- The Grothendieck–Springer space `g̃* = T̃*B = {(x, b) | x|_{rad(b)} = 0}` on points: the pairs
`(x, gB) ∈ g* × G/B` with `x` vanishing on `rad(g·𝔟) = g·𝔫`, `𝔫` the radical of the Borel `𝔟`.
See more: Bezrukavnikov–Mirković–Rumynin, *Localization of modules for a semisimple Lie algebra in
  prime characteristic*, §3.1.3, unnumbered, p. 13.
Catalogue: rt-con-grothendieck-springer-simultaneous-resolution. -/
def grothendieckSpringer (ρ : Representation k G 𝔤) (𝔫 : Submodule k 𝔤) (B : Subgroup G) :
    Set (Module.Dual k 𝔤 × FlagVariety B) :=
  {p | ∃ g : G, (g : FlagVariety B) = p.2 ∧ ∀ y ∈ 𝔫, p.1 (ρ g y) = 0}

/-- The projection `pr = pr₁ × pr₂ : g̃* → g* × h*`, `pr₁(x, b) = x`, `pr₂(x, b) = x|_b ∈ (b/rad b)*
= h*`: at `gB`, `x|_{g𝔟}` is read on `𝔥 ≅ 𝔟/𝔫` through `g`.
See more: Bezrukavnikov–Mirković–Rumynin, *Localization of modules for a semisimple Lie algebra in
  prime characteristic*, §3.1.3, unnumbered, p. 13.
Catalogue: rt-con-grothendieck-springer-simultaneous-resolution. -/
noncomputable def grothendieckSpringerPr (ρ : Representation k G 𝔤) (𝔫 𝔥 : Submodule k 𝔤)
    {B : Subgroup G} (p : grothendieckSpringer ρ 𝔫 B) : Module.Dual k 𝔤 × Module.Dual k 𝔥 :=
  (p.1.1, p.1.1 ∘ₗ ρ (Quotient.out p.1.2) ∘ₗ 𝔥.subtype)

end FlagVariety
