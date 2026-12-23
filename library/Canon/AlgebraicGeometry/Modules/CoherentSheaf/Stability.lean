import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Slope
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

set_option hygiene false in
/-- Shorthand for an `𝒪_X`-module being coherent, in the sense of finitely presented. -/
local notation "Coh" =>
  SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf)

namespace HilbertPolynomialData

/-- μ-semistability of a coherent sheaf `F`: it is pure, and no nonzero coherent subsheaf has
slope exceeding `μ(F)`.
See more: simpson-moduli-i, §1, unnumbered (p. 55).
Catalogue: rt-def-slope-semistability. -/
def IsSlopeSemistable (P : X.HilbertPolynomialData) (F : X.Modules) : Prop :=
  Coh F ∧ F.IsPure ∧
    ∀ T : Subobject F,
      Coh (T : X.Modules) → ¬ IsZero (T : X.Modules) → P.slope T ≤ P.slope F

/-- μ-stability of `F`: it is a nonzero μ-semistable sheaf, and each nonzero coherent subsheaf
whose rank is less than that of `F` has slope strictly below `μ(F)`.
See more: simpson-moduli-i, §1, unnumbered (p. 55).
Catalogue: rt-def-slope-semistability. -/
def IsSlopeStable (P : X.HilbertPolynomialData) (F : X.Modules) : Prop :=
  P.IsSlopeSemistable F ∧ ¬ IsZero F ∧
    ∀ T : Subobject F,
      Coh (T : X.Modules) → ¬ IsZero (T : X.Modules) →
        P.rank T < P.rank F → P.slope T < P.slope F

/-- p-semistability of a coherent sheaf `F`: it is pure, and any nonzero coherent subsheaf `T`
satisfies `p(T, n) / r(T) ≤ p(F, n) / r(F)` once `n` is large enough (depending on `T`).
See more: simpson-moduli-i, §1, unnumbered (p. 55).
Catalogue: rt-def-gieseker-semistability. -/
def IsGiesekerSemistable (P : X.HilbertPolynomialData) (F : X.Modules) : Prop :=
  Coh F ∧ F.IsPure ∧
    ∀ T : Subobject F,
      Coh (T : X.Modules) → ¬ IsZero (T : X.Modules) →
        ∃ N : ℕ, ∀ n ≥ N,
          (P.normalizedHilbertPoly T).eval (n : ℚ) ≤
            (P.normalizedHilbertPoly F).eval (n : ℚ)

/-- p-stability of `F`: it is a nonzero p-semistable sheaf, and for nonzero coherent subsheaves
other than `F` itself the comparison of normalized Hilbert polynomials is strict for large
arguments.
See more: simpson-moduli-i, §1, unnumbered (p. 55).
Catalogue: rt-def-gieseker-semistability. -/
def IsGiesekerStable (P : X.HilbertPolynomialData) (F : X.Modules) : Prop :=
  P.IsGiesekerSemistable F ∧ ¬ IsZero F ∧
    ∀ T : Subobject F,
      Coh (T : X.Modules) → ¬ IsZero (T : X.Modules) → T ≠ ⊤ →
        ∃ N : ℕ, ∀ n ≥ N,
          (P.normalizedHilbertPoly T).eval (n : ℚ) <
            (P.normalizedHilbertPoly F).eval (n : ℚ)

/-- Polystability (semisimplicity, `gr(F) ≅ F`) of a p-semistable sheaf `F`: it decomposes as a
finite direct sum of p-stable sheaves, each sharing the normalized Hilbert polynomial of `F`. The
summands are then the Jordan–Hölder factors.
See more: simpson-moduli-i, Theorem 4.7(3), p. 104, prose within the theorem statement.
Catalogue: rt-def-semisimple-object. -/
def IsPolystable (P : X.HilbertPolynomialData) (F : X.Modules) : Prop :=
  P.IsGiesekerSemistable F ∧
    ∃ (r : ℕ) (Q : Fin r → X.Modules),
      (∀ i, P.IsGiesekerStable (Q i) ∧
        P.normalizedHilbertPoly (Q i) = P.normalizedHilbertPoly F) ∧
      Nonempty (F ≅ ∐ Q)

/-- The map to `𝒪_X` from the constant presheaf of rings with value the base field `k`. It is
induced by the structure morphism `X ⟶ Spec k`: over an open `U` it is the composite
`k → Γ(X, 𝒪_X) → Γ(U, 𝒪_X)` of pullback and restriction.
See more: simpson-1992-higgs-local-systems, §0, p.6, prose.
Catalogue: rt-def-stability-condition. -/
noncomputable def baseFieldToPresheaf (P : X.HilbertPolynomialData) :
    (Functor.const (TopologicalSpace.Opens X)ᵒᵖ).obj
      (CommRingCat.of P.baseField) ⟶ X.presheaf where
  app U :=
    (Scheme.ΓSpecIso (.of P.baseField)).inv ≫
      P.structureMorphism.appTop ≫ X.presheaf.map (homOfLE le_top).op
  naturality U V f := by
    -- Both sides become pullback followed by one restriction; inclusions of opens are unique.
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
      Category.assoc, ← Functor.map_comp]
    exact Eq.refl _

/-- Twisting by differentials, `F ↦ F ⊗ Ω¹_{X/k}`. One tensors the presheaf underlying `F` with
the presheaf of relative differentials of `k → 𝒪_X`, then sheafifies along the identity of `𝒪_X`.
See more: simpson-1992-higgs-local-systems, §0, p.6, prose.
Catalogue: rt-def-stability-condition. -/
noncomputable def kaehlerTwist (P : X.HilbertPolynomialData) :
    X.Modules ⥤ X.Modules :=
  SheafOfModules.forget.{u} X.ringCatSheaf ⋙ (MonoidalCategory.tensorRight
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) <|
    _root_.PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
      P.baseFieldToPresheaf) ⋙
    @_root_.PresheafOfModules.sheafification.{u} _ _ _ _ _
      (𝟙 X.ringCatSheaf.obj)
      (Presheaf.isLocallyInjective_of_injective _ _ (fun _ ↦ Function.injective_id))
      (Presheaf.isLocallySurjective_of_surjective _ _ (fun _ ↦ Function.surjective_id))
      _ _

end HilbertPolynomialData

end AlgebraicGeometry.Scheme
