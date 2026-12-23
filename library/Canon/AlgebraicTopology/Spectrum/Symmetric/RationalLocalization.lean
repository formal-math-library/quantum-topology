import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Symmetric.SmashProduct
import Canon.AlgebraicTopology.Spectrum.Symmetric.Triangulated
import Canon.AlgebraicTopology.Spectrum.Symmetric.Localization
import Canon.AlgebraicTopology.Spectrum.Completion
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Topology.Algebra.Order.Floor

open CategoryTheory Limits MonoidalCategory OnePoint

noncomputable section

namespace OnePoint

/-- The circle coordinate made `1`-periodic, `x ↦ c(fract x)` (`c(0) = c(1) = ∞`).
See more: Schwede, Symmetric spectra, Example 3.47.
Catalogue: ht-con-sphere-spectrum-with-an-integer-inverted. -/
def periodicCircleCoord : C(ℝ, sphere 1) :=
  ⟨fun x => SymmetricSpectrum.circleCoord.1 (Set.projIcc 0 1 zero_le_one (Int.fract x)),
    ContinuousOn.comp_fract''
      (f := fun x => SymmetricSpectrum.circleCoord.1 (Set.projIcc 0 1 zero_le_one x))
      (SymmetricSpectrum.circleCoord.1.continuous.comp continuous_projIcc).continuousOn (by
        simp only [Set.projIcc_left, Set.projIcc_right]
        exact SymmetricSpectrum.circleCoord.2.1.trans SymmetricSpectrum.circleCoord.2.2.symm)⟩

/-- The degree `m` self-map `φₘ : S¹ → S¹`, based at `∞`: on `t(p) ∈ S¹`, `p ∈ Δ¹`, it is
`c(fract(m p₀))`, winding the circle `m` times around itself (`m < 0`: reversed).
See more: Schwede, Symmetric spectra, Example 3.47.
Catalogue: ht-con-sphere-spectrum-with-an-integer-inverted. -/
def circleDegreeMap (m : ℤ) : C(sphere 1, sphere 1) :=
  have hZ (z : ℤ) : periodicCircleCoord z = ∞ := by
    show SymmetricSpectrum.circleCoord.1 (Set.projIcc 0 1 zero_le_one (Int.fract (z : ℝ))) = ∞
    rw [Int.fract_intCast, Set.projIcc_left]
    exact SymmetricSpectrum.circleCoord.2.1
  have hB (p : stdSimplex ℝ (Fin 2)) (hp : ¬(0 < p.1 0 ∧ 0 < p.1 1)) :
      periodicCircleCoord (m * p.1 0) = ∞ := by
    have hs : p.1 0 + p.1 1 = 1 := by simpa [Fin.sum_univ_two] using p.2.2
    have h0 := p.2.1 0
    have h1 := p.2.1 1
    rcases le_or_gt (p.1 0) 0 with h | h
    · rw [le_antisymm h h0, mul_zero]; exact_mod_cast hZ 0
    · rw [show p.1 0 = 1 by
        have : p.1 1 ≤ 0 := le_of_not_gt fun h' => hp ⟨h, h'⟩
        linarith, mul_one]
      exact hZ m
  have hq (p q : stdSimplex ℝ (Fin 2))
      (h : (Setoid.collapse {p : stdSimplex ℝ (Fin 2) | ¬(0 < p.1 0 ∧ 0 < p.1 1)}).r p q) :
      periodicCircleCoord (m * p.1 0) = periodicCircleCoord (m * q.1 0) := by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · exact (hB p hp).trans (hB q hq).symm
  (ContinuousMap.mk (Quotient.lift (fun p : stdSimplex ℝ (Fin 2) => periodicCircleCoord (m * p.1 0))
    hq) ((show Continuous fun p : stdSimplex ℝ (Fin 2) => periodicCircleCoord (m * p.1 0) from
      periodicCircleCoord.continuous.comp (continuous_const.mul
        ((continuous_apply 0).comp continuous_subtype_val))).quotient_lift hq)).comp
    ⟨circleHomeomorph.symm, circleHomeomorph.symm.continuous⟩

end OnePoint

namespace SymmetricRingSpectrum

/-- The sphere spectrum with `m` inverted, `S[1/m]`: the spaces `Sⁿ`, `Σₙ`-actions and
multiplication of the sphere ring spectrum `S`, but with unit `ι₁ = φₘ` of degree `m` (so `ιₙ`
is the `n`-fold smash power `φₘ^∧n`, of degree `mⁿ`); `ι₁` is central as `S` is commutative.
See more: Schwede, Symmetric spectra, Example 3.47.
Catalogue: ht-con-sphere-spectrum-with-an-integer-inverted. -/
def sphereInvert (m : ℤ) : SymmetricRingSpectrum.{0} :=
  { sphereSpectrum with
    ι₁ := circleDegreeMap m
    ι₁_infty := by
      have hv : ¬(0 < (stdSimplex.vertex (S := ℝ) (0 : Fin 2)).1 0 ∧
          0 < (stdSimplex.vertex (S := ℝ) (0 : Fin 2)).1 1) := by
        simp only [Fin.isValue, Pi.single_eq_same, zero_lt_one, ne_eq,
          one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, lt_self_iff_false, and_false]
      have h : circleHomeomorph.symm ∞ = Quotient.mk _ (stdSimplex.vertex 0) :=
        circleHomeomorph.symm_apply_eq.2
          (by refine dif_neg ?_; exact hv : circleHomeomorph ⟦stdSimplex.vertex 0⟧ = ∞).symm
      show Quotient.lift _ _ (circleHomeomorph.symm ∞) = ∞
      rw [h]
      show periodicCircleCoord (m * (stdSimplex.vertex (S := ℝ) (0 : Fin 2)).1 0) = ∞
      simp only [Fin.isValue, Pi.single_eq_same, mul_one]
      show SymmetricSpectrum.circleCoord.1 (Set.projIcc 0 1 zero_le_one (Int.fract (m : ℝ))) = ∞
      rw [Int.fract_intCast, Set.projIcc_left]
      exact SymmetricSpectrum.circleCoord.2.1
    μ_central := fun n x t => sphereSpectrum.μ_central n x (circleDegreeMap m t) }

end SymmetricRingSpectrum

namespace CategoryTheory.Pretriangulated

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]

/-- A morphism `f : A → B` is an `R`-equivalence if `R ⊗ π_k f : R ⊗ π_k A → R ⊗ π_k B` is an
isomorphism for every `k ∈ ℤ` (`R = ℤ_(p)`: `p`-local equivalence; `R = ℚ`: rational).
Here `π_k X` is read as `[𝕊⟦k⟧, X] = ((𝟙_ C)⟦k⟧ ⟶ X)`, the true homotopy groups; the source's
case is `C = SHC` with `𝟙_ C = 𝕊`. Not claimed: that a morphism `g` of symmetric spectra is an
`R`-equivalence in the source's sense iff `γ g` is one here (it rests on `π_k X ≅ SHC(𝕊[k], X)`).
See more: Schwede, Symmetric spectra, p. 300, prose.
Catalogue: ht-def-r-equivalence. -/
def IsREquivalence (R : Subring ℚ) {A B : C} (f : A ⟶ B) : Prop :=
  ∀ k : ℤ, Function.Bijective
    (LinearMap.lTensor R (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f).toIntLinearMap)

/-- A spectrum `X` is `R`-acyclic if `R ⊗ π_k X = 0` for every `k ∈ ℤ`; `π_k X` is rendered as
`Hom((𝟙_ C)⟦k⟧, X)` in an abstract `C`. The source's case is `C = SHC`, `⊗ = ∧^L`, `𝟙_ C = 𝕊`,
`⟦1⟧` the suspension, and the reading rests on `π_k X ≅ SHC(𝕊[k], X)`. The source's equivalent
form, `S_R ∧^L C` stably contractible for its spectrum `C` (printed `S_R ∧^L X`, which we read as a likely misprint),
is its Theorem 9.2(i). Not claimed: that equivalence, nor `π_k X ≅ SHC(𝕊[k], X)`.
See more: Schwede, Symmetric spectra, p. 300, prose.
Catalogue: ht-def-r-acyclic-spectrum. -/
def IsRAcyclic (R : Subring ℚ) (X : C) : Prop :=
  ∀ k : ℤ, Subsingleton (TensorProduct ℤ R ((𝟙_ C)⟦k⟧ ⟶ X))

/-- A spectrum `X` is rational if every homotopy group `π_k X` is rational, i.e. uniquely
divisible: `a ↦ n • a` is bijective on `π_k X` for every `n > 0`.
See more: Schwede, Symmetric spectra, p. 301, prose.
Catalogue: ht-def-rational-spectrum. -/
def IsRational (X : C) : Prop :=
  ∀ (k : ℤ) (n : ℕ), n ≠ 0 → Function.Bijective fun a : (𝟙_ C)⟦k⟧ ⟶ X => n • a

variable (C) in
/-- A Moore spectrum `S_R` for a subring `R ⊆ ℚ` with its unit `ι : 𝕊 → S_R`, pinned by its
homotopy groups: each `π_k ι : π_k 𝕊 → π_k S_R` is the localization `π_k 𝕊 → R ⊗ π_k 𝕊` at the
integers invertible in `R`.
See more: Schwede, Symmetric spectra, p. 300-301, prose.
Catalogue: ht-con-localization-of-a-spectrum-at-a-subring-of-the-rationals. -/
structure SubringMooreSpectrum (R : Subring ℚ) where
  /-- The spectrum `S_R`. -/
  obj : C
  /-- The unit `ι : 𝕊 → S_R`. -/
  unit : 𝟙_ C ⟶ obj
  /-- `π_k ι` inverts exactly the integers invertible in `R`. -/
  isLocalizedModule (k : ℤ) : IsLocalizedModule ((IsUnit.submonoid R).comap (Int.castRingHom R))
    (Preadditive.rightComp ((𝟙_ C)⟦k⟧) unit).toIntLinearMap

/-- The `R`-localization `X_R = S_R ∧^L X` of a spectrum `X` (`X_(p)`, `X_ℚ` for `ℤ_(p)`, `ℚ`).
See more: Schwede, Symmetric spectra, p. 300-301, prose.
Catalogue: ht-con-localization-of-a-spectrum-at-a-subring-of-the-rationals. -/
abbrev SubringMooreSpectrum.localization {R : Subring ℚ} (M : SubringMooreSpectrum C R) (X : C) :
    C :=
  M.obj ⊗ X

/-- The Hurewicz map `X ≅ 𝕊 ∧ X --ι ∧ X--> S_R ∧ X = X_R`.
See more: Schwede, Symmetric spectra, p. 300-301, prose.
Catalogue: ht-con-localization-of-a-spectrum-at-a-subring-of-the-rationals. -/
def SubringMooreSpectrum.hurewicz {R : Subring ℚ} (M : SubringMooreSpectrum C R) (X : C) :
    X ⟶ M.localization X :=
  (λ_ X).inv ≫ M.unit ▷ X

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The mod `p` spectrum `X/p`, a mapping cone of `p · 𝟙_X`: an object with maps
`i : X → X/p`, `∂ : X/p → X⟦1⟧` making `X --p--> X --i--> X/p --∂--> X⟦1⟧` distinguished.
See more: Schwede, Symmetric spectra, Example 9.4.
Catalogue: ht-con-mod-p-moore-spectrum-relative-version-x-p. -/
structure ModPCofiber (p : ℕ) [Fact p.Prime] (X : C) where
  /-- The spectrum `X/p`. -/
  obj : C
  /-- `i : X → X/p`. -/
  incl : X ⟶ obj
  /-- `∂ : X/p → X⟦1⟧`. -/
  bdry : obj ⟶ X⟦(1 : ℤ)⟧
  /-- `X --p--> X --i--> X/p --∂--> X⟦1⟧` is distinguished. -/
  distinguished : Triangle.mk (p • 𝟙 X) incl bdry ∈ distTriang C

end CategoryTheory.Pretriangulated
