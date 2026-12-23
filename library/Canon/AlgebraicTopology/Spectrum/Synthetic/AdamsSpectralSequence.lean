import Canon.AlgebraicTopology.AdamsSpectralSequence.Extension
import Canon.AlgebraicTopology.Spectrum.Synthetic.Basic
import Canon.AlgebraicTopology.SpectralSequence.FilteredSpectrum
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.Sphere
import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.Algebra.DirectSum.Basic

universe w u

open CategoryTheory MonoidalCategory Limits Pretriangulated

noncomputable section

namespace SSet.SyntheticSpectra

variable {Sp : SSet.{u}} [Preadditive (hoFunctor.obj Sp)] [HasZeroObject (hoFunctor.obj Sp)]
  [HasShift (hoFunctor.obj Sp) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj Sp) n).Additive]
  [Pretriangulated (hoFunctor.obj Sp)] [MonoidalCategory (hoFunctor.obj Sp)]
  [SymmetricCategory (hoFunctor.obj Sp)] [MonoidalPreadditive (hoFunctor.obj Sp)]
  [(curriedTensor (hoFunctor.obj Sp)).CommShift₂Int]
  [NatTrans.CommShift (leftUnitorNatIso (hoFunctor.obj Sp)).hom ℤ]
  {H : hoFunctor.obj Sp} (S : SyntheticSpectra.{w} Sp H)

/-- The triangle `Σ^{0,-k}X →λ^k X → X/λ^k → Σ^{1,-k}X` on a chosen cofibre of `λ^k`; for `k = n`
it is the `m = ∞` case `Σ^{0,-n}νX →λ_n νX →ρ νX/λ^n →δ Σ^{1,-n}νX` of the maps `λ_n, ρ, δ`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 4.1.
Catalogue: ht-not-the-maps-n-n-m-n-m-between-mod-cofibers-of-synthetic-spectra. -/
def modLambdaPowTriangle (k : ℕ) (X : hoFunctor.obj S.carrier) :
    Triangle (hoFunctor.obj S.carrier) :=
  Triangle.mk (S.lambdaPowBigraded k X)
    (distinguished_cocone_triangle (S.lambdaPowBigraded k X)).choose_spec.choose
    (distinguished_cocone_triangle (S.lambdaPowBigraded k X)).choose_spec.choose_spec.choose

/-- The mod-`λ^k` cofibre `X/λ^k`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 4.1.
Catalogue: ht-not-the-maps-n-n-m-n-m-between-mod-cofibers-of-synthetic-spectra. -/
abbrev modLambdaPow (k : ℕ) (X : hoFunctor.obj S.carrier) : hoFunctor.obj S.carrier :=
  (S.modLambdaPowTriangle k X).obj₃

/-- `λ^{n+k} = λ^n ∘ Σ^{0,-n}λ^k : Σ^{0,-n}Σ^{0,-k}X ⟶ X`, with `Σ^{0,-n}` applied to the first map
of the `λ^k` triangle.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 4.1.
Catalogue: ht-not-the-maps-n-n-m-n-m-between-mod-cofibers-of-synthetic-spectra. -/
def lambdaPowComp (n k : ℕ) (X : hoFunctor.obj S.carrier) :
    (S.nu.obj ((𝟙_ _)⟦-(n : ℤ)⟧))⟦(n : ℤ)⟧ ⊗ ((S.nu.obj ((𝟙_ _)⟦-(k : ℤ)⟧))⟦(k : ℤ)⟧ ⊗ X) ⟶ X :=
  (tensorLeft _).map (S.modLambdaPowTriangle k X).mor₁ ≫ (S.modLambdaPowTriangle n X).mor₁

/-- The triangle `Σ^{0,-n}Σ^{0,-k}X →λ^{n+k} X → X/λ^{n+k} → ⋯` on a chosen cofibre.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 4.1.
Catalogue: ht-not-the-maps-n-n-m-n-m-between-mod-cofibers-of-synthetic-spectra. -/
def modLambdaPowCompTriangle (n k : ℕ) (X : hoFunctor.obj S.carrier) :
    Triangle (hoFunctor.obj S.carrier) :=
  Triangle.mk (S.lambdaPowComp n k X)
    (distinguished_cocone_triangle (S.lambdaPowComp n k X)).choose_spec.choose
    (distinguished_cocone_triangle (S.lambdaPowComp n k X)).choose_spec.choose_spec.choose

/-- The maps `λ_n : Σ^{0,-n}νX/λ^k → νX/λ^m`, `ρ_{n,m} : νX/λ^m → νX/λ^n` and
`δ_{n,m} : νX/λ^n → Σ^{1,-n}νX/λ^k` (`m = n + k`): an octahedron on `λ^m = λ^n ∘ Σ^{0,-n}λ^k`,
whose triangle `Σ^{0,-n}νX/λ^k → νX/λ^m → νX/λ^n → Σ^{1,-n}νX/λ^k` is distinguished.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 4.1.
Catalogue: ht-not-the-maps-n-n-m-n-m-between-mod-cofibers-of-synthetic-spectra. -/
abbrev ModLambdaOctahedron (n k : ℕ) (X : hoFunctor.obj S.carrier) : Type _ :=
  Triangulated.Octahedron (u₁₃ := S.lambdaPowComp n k X) rfl
    ((tensorLeft _).map_distinguished _ (distinguished_cocone_triangle
      (S.modLambdaPowTriangle k X).mor₁).choose_spec.choose_spec.choose_spec)
    (distinguished_cocone_triangle
      (S.modLambdaPowTriangle n X).mor₁).choose_spec.choose_spec.choose_spec
    (distinguished_cocone_triangle (S.lambdaPowComp n k X)).choose_spec.choose_spec.choose_spec

namespace ModLambdaOctahedron

variable {S} {n k : ℕ} {X : hoFunctor.obj S.carrier} (o : S.ModLambdaOctahedron n k X)

/-- `λ_n : Σ^{0,-n}νX/λ^{m-n} ⟶ νX/λ^m`, induced by `λ^n`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 4.1.
Catalogue: ht-not-the-maps-n-n-m-n-m-between-mod-cofibers-of-synthetic-spectra. -/
def lambdaN : (tensorLeft ((S.nu.obj ((𝟙_ _)⟦-(n : ℤ)⟧))⟦(n : ℤ)⟧)).obj (S.modLambdaPow k X) ⟶
    (S.modLambdaPowCompTriangle n k X).obj₃ :=
  o.m₁

/-- `ρ = ρ_{n,m} : νX/λ^m ⟶ νX/λ^n`, the reduction.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 4.1.
Catalogue: ht-not-the-maps-n-n-m-n-m-between-mod-cofibers-of-synthetic-spectra. -/
def rho : (S.modLambdaPowCompTriangle n k X).obj₃ ⟶ S.modLambdaPow n X :=
  o.m₃

end ModLambdaOctahedron

/-- `δ = δ_{n,m} : νX/λ^n ⟶ Σ^{1,-n}νX/λ^{m-n}`: the boundary `νX/λ^n → Σ^{1,-n}νX` of the `λ^n`
triangle followed by `Σ^{1,-n}` of the reduction `νX → νX/λ^{m-n}`; the third map of every
`ModLambdaOctahedron n k X`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 4.1.
Catalogue: ht-not-the-maps-n-n-m-n-m-between-mod-cofibers-of-synthetic-spectra. -/
def modLambdaDelta (n k : ℕ) (X : hoFunctor.obj S.carrier) : S.modLambdaPow n X ⟶
    ((tensorLeft ((S.nu.obj ((𝟙_ _)⟦-(n : ℤ)⟧))⟦(n : ℤ)⟧)).obj (S.modLambdaPow k X))⟦(1 : ℤ)⟧ :=
  (S.modLambdaPowTriangle n X).mor₃ ≫
    ((tensorLeft _).map (S.modLambdaPowTriangle k X).mor₂)⟦(1 : ℤ)⟧'

end SSet.SyntheticSpectra

namespace CategoryTheory.ExactCouple

variable (X : ExactCouple.{w})

/-- The synthetic Adams `E₂`-page in the `(s, t, t)` convention, `(E₂(X) ⊗ F₂[λ])^{s,t,w}`:
`⨁_{j ≥ 0, t - j = w} E₂^{s,t}(X)·λ^j`, so `x ∈ E₂^{s,t}` sits in `(s, t, t)`, `λ` in `(0, 0, -1)`,
and the piece is `E₂^{s,t}` for `w ≤ t`, `0` for `w > t` (`E₂` an `F₂`-vector space for `HF₂`).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Remark 3.7.
Catalogue: ht-not-third-grading-convention-for-the-synthetic-adams-e2-page. -/
abbrev syntheticE2 (s t w : ℤ) : Type w :=
  DirectSum {j : ℕ // t - j = w} fun _ => X.page 2 s (s - t)

/-- Multiplication by `λ`, of tridegree `(0, 0, -1)`: `λ^j x ↦ λ^{j+1} x`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Remark 3.7.
Catalogue: ht-not-third-grading-convention-for-the-synthetic-adams-e2-page. -/
def syntheticE2LambdaMul (s t w : ℤ) : X.syntheticE2 s t w →+ X.syntheticE2 s t (w - 1) :=
  DirectSum.toAddMonoid fun j => (DirectSum.of (fun _ => X.page 2 s (s - t))
    ⟨j.1 + 1, by have := j.2; push_cast at this ⊢; omega⟩ :
      X.page 2 s (s - t) →+ X.syntheticE2 s t (w - 1))

/-- `Z_n^{s,k} ⊆ E₂^{s,k}` (`n ∈ ℤ ∪ {∞}`, `Z_⊤ = Z_∞`), replaced by `0` when `n ≤ 0` or
`m ≤ 0` (the degenerate-subscript convention for `Z_n/B_m`).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 3.13.
Catalogue: ht-not-degenerate-subscript-convention-for-z-n-b-m. -/
def truncCyclesE2 (n : WithTop ℤ) (m s k : ℤ) : AddSubgroup (X.page 2 s k) :=
  if 0 < n ∧ 0 < m then WithTop.recTopCoe (X.cyclesE2Infty s k) (fun n => X.cyclesE2 n.toNat s k) n
  else ⊥

/-- `Z_n^{s,k}/B_m^{s,k}` (`n ∈ ℤ ∪ {∞}`, `m ∈ ℤ`), the trivial group whenever `n ≤ 0` or `m ≤ 0`
(a convention, not a consequence of the definitions of `Z_n`, `B_m`).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 3.13.
Catalogue: ht-not-degenerate-subscript-convention-for-z-n-b-m. -/
abbrev cyclesModBoundariesE2 (n : WithTop ℤ) (m s k : ℤ) : Type w :=
  X.truncCyclesE2 n m s k ⧸ (X.boundariesE2 m.toNat s k).addSubgroupOf (X.truncCyclesE2 n m s k)

end CategoryTheory.ExactCouple
