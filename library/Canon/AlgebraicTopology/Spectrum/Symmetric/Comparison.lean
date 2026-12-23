import Canon.AlgebraicTopology.Spectrum.Symmetric.Shift
import Canon.AlgebraicTopology.Spectrum.Symmetric.Connective
import Canon.AlgebraicTopology.Spectrum.Symmetric.TopologicalModel
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableHomotopyCategory

open CategoryTheory Limits OnePoint Topology

noncomputable section

universe w v v' u u'

namespace SymmetricSpectrum

variable (X : SymmetricSpectrum.{u})

/-- The level components `λ∞_X : Xₙ → (Ω∞sh∞X)ₙ` of the canonical morphism from `X` to
`Ω∞sh∞X = hocolimₑ Ωᵉ shᵉ X`: the embedding of the initial term `Xₙ = Ω⁰ X_{0+n}` of the mapping
telescope of `Xₙ → Ω X_{1+n} → Ω² X_{2+n} → ⋯` (the maps `Ωᵉ λ̃_{shᵉX}`), at time `0` of its
cylinder, `x ↦ [0, x, 0]`. It is continuous for the quotient topology of the telescope.
See more: Schwede, Symmetric spectra, p. 67-68, unnumbered (introducing (4.18)).
Catalogue: ht-con-canonical-embedding-x-x-sh-x. -/
def lambdaInfty (n : ℕ) : C(X.X n, X.OmegaShiftInfty n) where
  toFun x := Quot.mk _ ⟨0, ((genLoopHomeoOfIsEmpty (Fin 0) (X.base (0 + n))).symm
    (X.levelCast (Nat.zero_add n).symm x), 0)⟩
  continuous_toFun := continuous_quot_mk.comp <| continuous_sigmaMk.comp <|
    ((genLoopHomeoOfIsEmpty (Fin 0) (X.base (0 + n))).symm.continuous.comp
      (X.levelCast (Nat.zero_add n).symm).continuous).prodMk continuous_const

end SymmetricSpectrum

namespace SymmetricRingSpectrum

/-- The monoid homomorphisms that are stable equivalences of the underlying topological symmetric
spectra: the ring maps `f` with `forgetToSpectrum.map f` an HSS stable equivalence (`Sing f` a
stable equivalence of simplicial symmetric spectra). This is the class inverted in
`Ho M(Sp^Σ_{T*})`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 76, prose (embedded in the statement of
Theorem 6.4.6).
Catalogue: ht-def-category-of-monoids-and-its-homotopy-category-for-topologica. -/
def stableEquivalences : MorphismProperty SymmetricRingSpectrum.{u} :=
  SymmetricSpectrum.stableEquivalences.inverseImage forgetToSpectrum

/-- The homotopy category of monoids `Ho M(Sp^Σ_{T*})`: the category `M(Sp^Σ_{T*})` of symmetric
ring spectra of compactly generated weak Hausdorff spaces (monoids in bimorphism form, with ring
maps) with every ring map inverted whose underlying map is an HSS stable equivalence.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 76, prose (embedded in the statement of
Theorem 6.4.6).
Catalogue: ht-def-category-of-monoids-and-its-homotopy-category-for-topologica. -/
abbrev HomotopyCategory : Type (u + 1) := stableEquivalences.{u}.Localization

end SymmetricRingSpectrum

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)

/-- The stable homotopy category `SHC`, in its constructed form: symmetric spectra with the stable
equivalences of the setting formally inverted (the instance `L = Q` of the localisations below).
See more: Schwede, Symmetric spectra, §8, unnumbered.
Catalogue: ht-not-full-subcategories-shc-n-and-shc-n-of-connective-and-coconne. -/
abbrev StableHomotopyCategory := S.stableEquivalence.Localization

variable {D : Type u'} [Category.{v'} D] (L : C ⥤ D) [L.IsLocalization S.stableEquivalence]

/-- The objects of `SHC^{≥n}` in a localisation `L : C ⥤ D` at the stable equivalences: the
`(n-1)`-connected spectra, `π_k X = 0` for every `k < n`, with `π_k` on `D` the lift
`trueHomotopyLift L k` of the true homotopy group.
See more: Schwede, Symmetric spectra, §8, unnumbered.
Catalogue: ht-not-full-subcategories-shc-n-and-shc-n-of-connective-and-coconne. -/
def homotopyGE (n : ℤ) : ObjectProperty D := fun X =>
  ∀ k < n, IsZero ((S.trueHomotopyLift L k).obj X)

/-- The objects of `SHC^{≤n}` in a localisation `L : C ⥤ D` at the stable equivalences: the
`(n+1)`-coconnected spectra, `π_k X = 0` for every `k > n`.
See more: Schwede, Symmetric spectra, §8, unnumbered.
Catalogue: ht-not-full-subcategories-shc-n-and-shc-n-of-connective-and-coconne. -/
def homotopyLE (n : ℤ) : ObjectProperty D := fun X =>
  ∀ k, n < k → IsZero ((S.trueHomotopyLift L k).obj X)

/-- The full subcategory `SHC^{≥n}` of `(n-1)`-connected spectra of `D`.
See more: Schwede, Symmetric spectra, §8, unnumbered.
Catalogue: ht-not-full-subcategories-shc-n-and-shc-n-of-connective-and-coconne. -/
abbrev StableHomotopyCategoryGE (n : ℤ) := (S.homotopyGE L n).FullSubcategory

/-- The full subcategory `SHC^{≤n}` of `(n+1)`-coconnected spectra of `D`.
See more: Schwede, Symmetric spectra, §8, unnumbered.
Catalogue: ht-not-full-subcategories-shc-n-and-shc-n-of-connective-and-coconne. -/
abbrev StableHomotopyCategoryLE (n : ℤ) := (S.homotopyLE L n).FullSubcategory

end SymmetricSpectrum.HomotopySetting
