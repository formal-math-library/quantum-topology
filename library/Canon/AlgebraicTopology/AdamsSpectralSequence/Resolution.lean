import Canon.AlgebraicTopology.Spectrum.Symmetric.Kronecker
import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups
import Canon.CategoryTheory.Monoidal.Cartesian.Grp
import Canon.AlgebraicTopology.AdamsSpectralSequence.Basic
import Canon.AlgebraicTopology.SimplicialSet.BousfieldKanCompletion
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Examples

universe w v u

open CategoryTheory Limits Opposite MonoidalCategory Simplicial

noncomputable section

namespace SSet.SymmetricSpectrum.OrdinarySetting

variable {T : Type w} [Category.{v} T] [Preadditive T] [MonoidalCategory T]
  [MonoidalPreadditive T] [SymmetricCategory T]

/-- `HA` is a monoid in `T` under `μ : HA ∧ᴸ HA → HA` and `ι : 𝕊 → HA`; for `A = F_p` this is the
symmetric ring spectrum `H = HF_p` whose triple `H ∧ −` gives the cobar resolution.
See more: Schwede, Symmetric spectra, Construction 10.29.
Catalogue: ht-con-adams-resolution-cobar-triple-resolution-by-hfp. -/
instance coeffMonObj {A : Type u} [Ring A] (S : OrdinarySetting T A) : MonObj S.coeffSpectrum where
  one := S.ι
  mul := S.μ
  one_mul := S.ι_μ
  mul_one := S.μ_ι
  mul_assoc := S.μ_assoc

/-- The *cobar (triple) resolution* `X → H•X` by `H = HF_p`: an augmented cosimplicial object with
`(H•X)ⁿ ≅ H ∧ ⋯ ∧ H ∧ X` (`n + 1` factors of `H`), coface `dⁱ` inserting `ι : 𝕊 → H` in slot `i`,
codegeneracy `sⁱ` multiplying slots `i` and `i + 1` by `μ`; the triple `H ∧ −` of the monoid `H`
is `MonObj.tensorLeftMonad`.
See more: Schwede, Symmetric spectra, Construction 10.29.
Catalogue: ht-con-adams-resolution-cobar-triple-resolution-by-hfp. -/
abbrev CobarResolution {p : ℕ} [Fact p.Prime] (S : OrdinarySetting T (ZMod p)) (X : T) :=
  (MonObj.tensorLeftMonad S.coeffSpectrum).CosimplicialResolution X

/-- The `E₁`-term of the cobar resolution in internal degree `t`: the cochain complex
`s ↦ E₁^{s,t} = π_t(H^{(s+1)}X) = [Sᵗ, (H•X)ˢ]` with `d₁ = Σᵢ (−1)ⁱ dⁱ`.
See more: Schwede, Symmetric spectra, Construction 10.29.
Catalogue: ht-con-adams-resolution-cobar-triple-resolution-by-hfp. -/
def CobarResolution.e1 {p : ℕ} [Fact p.Prime] {S : OrdinarySetting T (ZMod p)} {X : T}
    (Y : S.CobarResolution X) (t : ℤ) : CochainComplex AddCommGrpCat.{v} ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj
    (Y.toAugmented.right ⋙ preadditiveCoyoneda.obj (op (S.sphere t)))

end SSet.SymmetricSpectrum.OrdinarySetting

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- A mod `p` Adams resolution is *minimal* when `d₁ = j ∘ k : E₁^{s,*} → E₁^{s+1,*}` vanishes for
`s ≥ 0` in the exact couple of `π_* = [𝕊, -]` (`E₁ = E₂`: a minimal free `A`-resolution).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.2, unnumbered
(p. 128, diagram preceding Definition 3.12).
Catalogue: ht-con-adams-resolution-adams-tower. -/
def AdamsResolution.IsMinimal {p : ℕ} [Fact p.Prime] {H X : C} (A : AdamsResolution p H X) :
    Prop :=
  ∀ s n : ℤ, 0 ≤ s →
    (A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).k s (s + 1) rfl n (n + 1) rfl ≫
      (A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).j (s + 1) (n + 1) = 0

end CategoryTheory.Pretriangulated

namespace ConnectiveKTheory

open CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- The *Adams tower* `⋯ → ku₂ → ku₁ → ku₀ = ku` of `ku` (`H = HF₂`): a minimal mod-2 Adams
resolution of `γ ku`, where `γ` is a localization of orthogonal spectra at the stable equivalences
of `S` with `γ 𝕊 ≅ 𝟙` and `γ ∘ Σ ≅ [1] ∘ γ`, so that `γ ku` is `ku` in the stable category.
Only the unit and the shift of `C` are tied to `γ`: the tensor product of `C` (hence `H ∧ −` and
the retract and injectivity fields of `AdamsResolution`) and its distinguished triangles are
parameters not tied to `γ` or to a smash product (the library has none for orthogonal spectra).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.2, unnumbered
(p. 128, diagram preceding Definition 3.12).
Catalogue: ht-con-adams-resolution-adams-tower. -/
structure AdamsTower (K : ConnectiveKTheory)
    (S : SymmetricSpectrum.HomotopySetting.{w} OrthogonalSpectrum.{0})
    (γ : OrthogonalSpectrum.{0} ⥤ C) [γ.IsLocalization S.stableEquivalence]
    (_sphereIso : γ.obj S.sphere ≅ 𝟙_ C) (_suspIso : S.susp ⋙ γ ≅ γ ⋙ shiftFunctor C (1 : ℤ))
    (H : C) where
  /-- The underlying mod-2 Adams resolution of `γ ku`. -/
  resolution : AdamsResolution 2 H (γ.obj K.toMatrixGroupRingSpectrum.toMatrixGroupSpectrum)
  /-- The resolution is minimal: `d₁ = 0` on `E₁^{s,*}` for `s ≥ 0`. -/
  isMinimal : resolution.IsMinimal

variable {K : ConnectiveKTheory} {S : SymmetricSpectrum.HomotopySetting.{w} OrthogonalSpectrum.{0}}
  {γ : OrthogonalSpectrum.{0} ⥤ C} [γ.IsLocalization S.stableEquivalence]
  {sphereIso : γ.obj S.sphere ≅ 𝟙_ C} {suspIso : S.susp ⋙ γ ≅ γ ⋙ shiftFunctor C (1 : ℤ)} {H : C}

/-- The *`σ`-th Adams cover* `ku_σ` of `ku`: stage `σ` of its Adams tower.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.12.
Catalogue: ht-def-the-adams-cover-ku-sigma-of-ku. -/
def AdamsTower.cover (A : K.AdamsTower S γ sphereIso suspIso H) (σ : ℕ) : C :=
  A.resolution.Y σ

end ConnectiveKTheory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] {H : C}

/-- The conjugate `χ(Sqⁿ) : H → H[n]` of given maps `Sqⁿ : H → H[n]`: `χ(Sq⁰) = 1` and
`χ(Sqⁿ) = −Σ_{1 ≤ j ≤ n} Sqʲ χ(Sqⁿ⁻ʲ)` (the antipode of `ΔSqⁿ = Σ Sqʲ ⊗ Sqⁿ⁻ʲ`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, pp. 429–430, prose.
Catalogue: ht-con-the-map-p-ko-wedge-of-shifted-integral-eilenberg-maclane-spe. -/
def conjugateOfSq (sq : ∀ n : ℕ, H ⟶ H⟦(n : ℤ)⟧) : ∀ n : ℕ, H ⟶ H⟦(n : ℤ)⟧
  | 0 => (shiftFunctorZero C ℤ).inv.app H
  | n + 1 => -∑ i : Fin (n + 1), conjugateOfSq sq (n - i) ≫ (sq ((i : ℕ) + 1))⟦((n - i : ℕ) : ℤ)⟧' ≫
      (shiftFunctorAdd' C (((i : ℕ) + 1 : ℕ) : ℤ) ((n - i : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ)
        (by have := i.isLt; omega)).inv.app H
termination_by n => n
decreasing_by omega

end CategoryTheory
