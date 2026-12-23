import Canon.AlgebraicTopology.Spectrum.Symmetric.StableModel

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.SymmetricSpectrum

variable [toSymmetricSequence.{u}.IsRightAdjoint]

/-- `R^∞X = colimₙ RⁿX`, `R = Hom_S(F₁S¹, −)`: function spectra `RY`, the map
`λ* : Y → RY` (induced by `λ`; its adjoint `Yₚ ∧ S¹ → (F₁S¹)₁ ∧ (RY)ₚ → Yₚ₊₁` is `σₚ`), and a
colimit cocone `ι` of the bonding maps `Rⁿ(λ*)` with the universal property.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 24, prose (inside the proof of
Theorem 3.1.11).
Catalogue: ht-con-the-shift-construction-rx-and-its-colimit-r-x. -/
structure RInfinity (X : SymmetricSpectrum.{u}) where
  /-- A chosen function spectrum `RY = Hom_S(F₁S¹, Y)` for every `Y`. -/
  R (Y : SymmetricSpectrum.{u}) : FunctionSpectrum ((free 1).obj PointedSSet.circle.{u}) Y
  /-- The map `λ*_Y : Y → RY` induced by `λ : F₁S¹ → S`. -/
  lambdaStar (Y : SymmetricSpectrum.{u}) : Y ⟶ (R Y).obj
  /-- `λ*_Y` is pinned by its adjoint: `Yₚ ∧ S¹ → (RY)ₚ ∧ (F₁S¹)₁ → Yₚ₊₁` is `σₚ`. -/
  lambdaStar_adj (Y : SymmetricSpectrum.{u}) (p : ℕ) :
    (Hom.app (lambdaStar Y) p ⊗ₘ circleUnit) ≫ (R Y).ev.b p 1 (p + 1) rfl = Y.σ p
  /-- The colimit object `R^∞X`. -/
  obj : SymmetricSpectrum.{u}
  /-- The cocone maps `ιₙ : RⁿX → R^∞X`. -/
  ι (n : ℕ) : shiftIter R X n ⟶ obj
  /-- The cocone is compatible with the bonding maps `Rⁿ(λ*)`. -/
  ι_comp (n : ℕ) : shiftBond R lambdaStar X n ≫ ι (n + 1) = ι n
  /-- The cocone is a colimit: every compatible cocone factors uniquely through it. -/
  isColimit (Z : SymmetricSpectrum.{u}) (g : ∀ n, shiftIter R X n ⟶ Z)
    (hg : ∀ n, shiftBond R lambdaStar X n ≫ g (n + 1) = g n) :
    ∃! m : obj ⟶ Z, ∀ n, ι n ≫ m = g n

/-- The natural map `r_X : X = R⁰X → R^∞X` to the colimit.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 24, prose (inside the proof of
Theorem 3.1.11).
Catalogue: ht-con-the-shift-construction-rx-and-its-colimit-r-x. -/
def RInfinity.r {X : SymmetricSpectrum.{u}} (C : RInfinity X) : X ⟶ C.obj := C.ι 0

/-- The `S` model structure: a model structure on `Sp^Σ` whose cofibrations are the
`S`-cofibrations and whose weak equivalences are the stable equivalences (its fibrations are then
the `S`-fibrations).
See more: Hovey–Shipley–Smith, Symmetric spectra, §5.3, unnumbered (paragraph following
Definition 5.3.6).
Catalogue: ht-con-the-s-model-structure-on-sp. -/
structure SModelStructure where
  /-- The underlying model category structure on `Sp^Σ`. -/
  model : HomotopicalAlgebra.ModelCategory SymmetricSpectrum.{u}
  /-- Its cofibrations are exactly the `S`-cofibrations. -/
  cofibrations_eq :
    @HomotopicalAlgebra.cofibrations _ _ model.categoryWithCofibrations = sCofibrations
  /-- Its weak equivalences are exactly the stable equivalences. -/
  weakEquivalences_eq : @HomotopicalAlgebra.weakEquivalences _ _
    model.categoryWithWeakEquivalences = fun _ _ f => IsStableEquivalence f

end SSet.SymmetricSpectrum
