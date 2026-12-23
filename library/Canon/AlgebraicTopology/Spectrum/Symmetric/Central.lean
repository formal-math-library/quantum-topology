import Canon.AlgebraicTopology.Spectrum.Symmetric.Module
import Canon.AlgebraicTopology.Spectrum.Symmetric.Ring
import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups
import Mathlib.CategoryTheory.Monoidal.Mod

open CategoryTheory MonoidalCategory MonObj Simplicial OnePoint

universe w v u

noncomputable section

namespace SSet.SymmetricSpectrum.Bimorphism

variable {X Y Z : SSet.SymmetricSpectrum.{u}}

/-- Left multiplication by an unstable class `x : S^d → Xₙ` (`d = k + n`) through a bimorphism
`b : (X, Y) → Z`: the composite `iₙ,ₘ ∘ (x × Yₘ) : S^d × Yₘ → Z_{n+m} = (shₙZ)ₘ`. `x` need not
be based; for based `x` it sends `{∗} × Yₘ` to the basepoint (`leftMul_base`), so it is the
level-`m` component `S^d ∧ Yₘ → Z_{n+m}` of `λ_x : S^d ∧ Y → shₙZ`. For the universal
bimorphism `(X, Y) → X ∧ Y` this is Schwede's `λ_x : S^{k+n} ∧ Y → shₙ(X ∧ Y)`.
See more: Schwede, Symmetric spectra, p. 124-125, unnumbered, equation (6.31).
Catalogue: ht-con-left-multiplication-by-an-unstable-class. -/
def leftMul (b : Bimorphism X Y Z) {d n : ℕ} (x : sphereLevel.{u} d ⟶ X.X n) (m : ℕ) :
    sphereLevel.{u} d ⊗ Y.X m ⟶ Z.X (n + m) :=
  (x ▷ Y.X m) ≫ b.b n m (n + m) rfl

end SSet.SymmetricSpectrum.Bimorphism

namespace SymmetricRingSpectrum

variable (R : SymmetricRingSpectrum.{u})

/-- A based map `x : K → Rₙ` into a symmetric ring spectrum is central if for every `m ≥ 0` the
square of Definition 6.37 commutes: `χ_{m,n} ∘ µₘ,ₙ ∘ (Rₘ ∧ x) = µₙ,ₘ ∘ (x ∧ Rₘ) ∘ twist`, i.e.
`χ_{m,n} · µₘ,ₙ(y, x a) = µₙ,ₘ(x a, y)` (equivalently `µₙ,ₘ ∘ (x ∧ Rₘ) = χ_{n,m} ∘ µₘ,ₙ ∘
(Rₘ ∧ x) ∘ twist`, the inverse shuffle on the other side). It is the form of the centrality
law `µ_central` of `ι₁`. The condition holds at the basepoint of `K`, so it is stated for every
continuous `x`.
See more: Schwede, Symmetric spectra, Definition 6.37.
Catalogue: ht-def-central-element-of-a-ring. -/
def IsCentral {K : Type*} [TopologicalSpace K] {n : ℕ} (x : C(K, R.R n)) : Prop :=
  ∀ (m : ℕ) (a : K) (y : R.R m),
    R.act (m + n) (Equiv.Perm.blockShuffle m n) (R.μ m n (m + n) rfl y (x a)) =
      R.μ n m (m + n) (Nat.add_comm n m) (x a) y

/-- Left multiplication by `x : S^d → Rₙ` (`d = k + n`) on a left `R`-module `M` (a right
`R^op`-module), internal form: the function `(t, y) ↦ aₙ,ₘ(x t, y) : S^d × Mₘ → M_{n+m}`
with `aₙ,ₘ(r, y) = χ_{m,n} · αₘ,ₙ(y, r)` the left action (`LeftModule.smul`); indexed by `k`
with `n + m = k`, as `µ` is. `x` need not be based; for based `x` it is the level-`m` component
`S^d ∧ Mₘ → M_{n+m} = (shₙM)ₘ` of `λ_x : S^d ∧ M → shₙM`, that is `shₙ(a) ∘ λ_x` for the
`λ_x : S^d ∧ M → shₙ(R ∧ M)` of (6.31).
See more: Schwede, Symmetric spectra, p. 125-126, unnumbered, equations (6.34)-(6.36).
Catalogue: ht-con-left-multiplication-by-a-ring-element-on-a-module-internal-a. -/
def leftMulLevel (M : R.op.RightModule) {d n : ℕ} (x : C(sphere d, R.R n)) (m k : ℕ)
    (h : n + m = k) (t : sphere d) (y : M.M m) : M.M k :=
  M.act k (Equiv.Perm.blockShuffleTo m n k ((Nat.add_comm m n).trans h))
    (M.α m n k ((Nat.add_comm m n).trans h) y (x t))

end SymmetricRingSpectrum

namespace CategoryTheory.ModObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R : C} [MonObj R]

/-- Left multiplication by a map `x : F → R` on a left module object `M`, external form:
`λ̂_x = a ∘ (x ∧ M) : F ∧ M → R ∧ M → M`. For `x̃ : FₙS^{k+n} → R` adjoint to
`x : S^{k+n} → Rₙ` this is Schwede's `λ̂_x`; for a map `g : Z → R` it is the `g̃` of Remark 6.40.
See more: Schwede, Symmetric spectra, p. 125-126, unnumbered, equations (6.34)-(6.36).
Catalogue: ht-con-left-multiplication-by-a-ring-element-on-a-module-internal-a. -/
def leftMul (M : C) [ModObj R M] {F : C} (x : F ⟶ R) : F ⊗ M ⟶ M :=
  (x ▷ M) ≫ (ModObj.smul (M := R) (X := M) : R ⊗ M ⟶ M)

end CategoryTheory.ModObj

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (S : HomotopySetting.{w} C)
  {R : C} [MonObj R]

/-- `M/x`, killing `x` on a left module `M`: the mapping cone `C(λ̂_x)` of
`λ̂_x : F ∧ M → M`, `F = FₙS^{k+n}`, `x̃ : F → R` adjoint to a (central) `x : S^{k+n} → Rₙ`.
No centrality is assumed: the cone exists for every `x`; centrality gives its `R`-action.
See more: Schwede, Symmetric spectra, Example 6.39.
Catalogue: ht-con-killing-a-homotopy-class-on-a-module-mapping-cone-of-left-mu. -/
abbrev quotientByMul (M : C) [ModObj R M] {F : C} (x : F ⟶ R) : C :=
  S.cone.obj (Arrow.mk (ModObj.leftMul M x))

/-- The mapping cone inclusion `M → M/x`.
See more: Schwede, Symmetric spectra, Example 6.39.
Catalogue: ht-con-killing-a-homotopy-class-on-a-module-mapping-cone-of-left-mu. -/
def quotientByMulIncl (M : C) [ModObj R M] {F : C} (x : F ⟶ R) : M ⟶ S.quotientByMul M x :=
  S.coneIncl.app (Arrow.mk (ModObj.leftMul M x))

/-- A flat replacement of the unit carrying a map to `R` (Remark 6.40): a flat `Z`, a stable
equivalence `f : Z → S` to the unit (`S ∧ M = M`) and a map `g : Z → R`; it represents the true
class `x = g_*(f_*⁻¹(1)) ∈ π₀R` (`Represents`). Flatness is the predicate `IsFlat`
(Definition 5.41 lives in the simplicial model, `FlatObject`, outside this module's imports).
See more: Schwede, Symmetric spectra, Remark 6.40.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
structure FlatUnitReplacement (IsFlat : C → Prop) (R : C) where
  /-- The flat spectrum `Z`. -/
  Z : C
  /-- `Z` is flat. -/
  isFlat : IsFlat Z
  /-- The map `f : Z → S`. -/
  f : Z ⟶ 𝟙_ C
  /-- `f` is a stable equivalence. -/
  stableEquivalence_f : S.stableEquivalence f
  /-- The map `g : Z → R`. -/
  g : Z ⟶ R

namespace FlatUnitReplacement

variable {S} {IsFlat : C → Prop} (r : S.FlatUnitReplacement IsFlat R) (M : C) [ModObj R M]

/-- Killing the true class of `r` on `M`: the mapping cone of `g̃ = a ∘ (g ∧ M) : Z ∧ M → M`.
See more: Schwede, Symmetric spectra, Remark 6.40.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
def killing : C := S.quotientByMul M r.g

/-- The mapping cone inclusion `M → C(g̃)`.
See more: Schwede, Symmetric spectra, Remark 6.40.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
def killingIncl : M ⟶ r.killing M := S.quotientByMulIncl M r.g

/-- The replacement `r` represents the true class `x ∈ π₀R`: `g_*(f_*⁻¹(1)) = x`, i.e. some
`z ∈ π₀Z` has `f_* z = 1` and `g_* z = x`. The setting is not monoidal, so the identification
`e : 𝕊 ≅ 𝟙` of the sphere spectrum with the monoidal unit, along which `1 ∈ π₀𝕊` is carried to
`π₀𝟙`, is an argument.
See more: Schwede, Symmetric spectra, Remark 6.40.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
def Represents (e : S.sphere ≅ 𝟙_ C) (x : (S.trueHomotopy 0).obj R) : Prop :=
  ∃ z, (S.trueHomotopy 0).map r.f z = (S.trueHomotopy 0).map e.hom S.sphereFundamentalClass ∧
    (S.trueHomotopy 0).map r.g z = x

end FlatUnitReplacement

end SymmetricSpectrum.HomotopySetting
