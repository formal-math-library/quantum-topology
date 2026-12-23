import Canon.AlgebraicTopology.AdamsSpectralSequence.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Data.ENat.Lattice

universe v u

open CategoryTheory Limits Opposite MonoidalCategory MonObj

noncomputable section

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- A map `f : X → Y` is *zero on `E`-homology*: `E_k(f) : E_k X → E_k Y` vanishes for every
`k ∈ ℤ`, i.e. `x ≫ (E ◁ f) = 0` for every `x : 𝕊⟦k⟧ → E ⊗ X`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §3.4, unnumbered, p. 289.
Catalogue: ht-def-adams-novikov-filtration. -/
def IsZeroOnHomology (E : C) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ (k : ℤ) (x : (𝟙_ C)⟦k⟧ ⟶ E ⊗ X), x ≫ E ◁ f = 0

/-- A map `f : X → Y` has *`E`-Adams filtration `≥ s`*: it factors as
`X = X₀ → X₁ → ⋯ → X_s = Y` with each map zero on `E_*`. Every map has filtration `≥ 0` (the
source's factorization of length `0` read as no condition). For `E = MU` and `f : 𝕊⟦k⟧ → 𝕊` this
is the Adams–Novikov (`MU`-Adams) filtration.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §3.4, unnumbered, p. 289.
Catalogue: ht-def-adams-novikov-filtration. -/
def HasAdamsFiltrationGE (E : C) (s : ℕ) {X Y : C} (f : X ⟶ Y) : Prop :=
  match s with
  | 0 => True
  | s + 1 => ∃ (Z : C) (g : X ⟶ Z) (h : Z ⟶ Y),
      HasAdamsFiltrationGE E s g ∧ IsZeroOnHomology E h ∧ g ≫ h = f

/-- The *`E`-Adams filtration* of `f`: the supremum in `ℕ∞` of the `s` with `f` of filtration
`≥ s`; it is `⊤` exactly when `f` has every filtration (for example `f = 0`).
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §3.4, unnumbered, p. 289.
Catalogue: ht-def-adams-novikov-filtration. -/
def adamsFiltration (E : C) {X Y : C} (f : X ⟶ Y) : ℕ∞ :=
  ⨆ (s : ℕ) (_ : HasAdamsFiltrationGE E s f), (s : ℕ∞)

/-- The *`E`-vanishing curve* `g(k)`: the largest `s` such that `π_k 𝕊 = [𝕊⟦k⟧, 𝕊]` has a
non-zero element of `E`-Adams filtration `s`, i.e. the supremum of the filtrations of the non-zero
elements. It is `⊥` when `π_k 𝕊 = 0` (where the source leaves `g(k)` undefined) and `⊤` when
non-zero elements of unbounded or infinite filtration exist. For `E = MU` it is the
`MU`-vanishing curve.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §3.5, unnumbered, p. 289.
Catalogue: ht-def-mu-vanishing-curve. -/
def vanishingCurve (E : C) (k : ℤ) : WithBot ℕ∞ :=
  ⨆ (f : (𝟙_ C)⟦k⟧ ⟶ 𝟙_ C) (_ : f ≠ 0), ((adamsFiltration E f : ℕ∞) : WithBot ℕ∞)

/-- An *`E`-Adams resolution* of `X`, for a ring spectrum `E` (a monoid `(E, μ, η)` in `C`): a
tower of distinguished triangles `Y_{s+1} → Y_s → K_s → Y_{s+1}⟦1⟧` with `Y₀ ≅ X`, `Y_s = X` for
`s ≤ 0`, each `K_s` (`s ≥ 0`) `E`-injective (a retract of `E ⊗ K_s` through `η ▷ K_s`) and each
`Y_s → K_s` (`s ≥ 0`) injective on `E_*`. For `E = MU` it is an Adams–Novikov resolution.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §3.4, unnumbered, p. 288.
Catalogue: ht-con-adams-novikov-spectral-sequence. -/
structure EAdamsResolution (E X : C) [MonObj E] extends TriangleTower C where
  /-- `Y₀ ≅ X`. -/ base : Y 0 ≅ X
  isIso_of_neg : ∀ s₀ s₁ (h : s₀ + 1 = s₁), s₀ < 0 → IsIso (a s₀ s₁ h)
  injective : ∀ s, 0 ≤ s → ∃ q : E ⊗ K s ⟶ K s, (λ_ (K s)).inv ≫ η[E] ▷ K s ≫ q = 𝟙 _
  monic : ∀ s, 0 ≤ s → ∀ (k : ℤ) (x : (𝟙_ C)⟦k⟧ ⟶ E ⊗ Y s), x ≫ E ◁ b s = 0 → x = 0

/-- The *`E`-Adams spectral sequence* of `X` (for `E = MU`, `X = 𝕊`: the *Adams–Novikov spectral
sequence*): `E_r^{s,t}`, the page of the exact couple of an `E`-Adams resolution under
`π_0 = [𝕊, -]`, with `E_1^{s,t} = π_{t-s}(K_s)`, contributing to `π_{t-s} X` in filtration `s`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §3.4, unnumbered, p. 288.
Catalogue: ht-con-adams-novikov-spectral-sequence. -/
def EAdamsResolution.page {E X : C} [MonObj E] (A : EAdamsResolution E X) (r : ℕ+) (s t : ℤ) :
    AddCommGrpCat.{v} :=
  (A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).page r s (s - t)

end CategoryTheory.Pretriangulated
