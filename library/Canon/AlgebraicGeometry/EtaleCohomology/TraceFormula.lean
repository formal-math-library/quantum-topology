import Canon.Algebra.Homology.DerivedCategory.Perfect
import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage
import Canon.AlgebraicGeometry.EtaleCohomology.LAdicCoefficients
import Canon.LinearAlgebra.Trace.Noncommutative
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.NumberTheory.Padics.RingHoms

universe v u

open CategoryTheory Limits Opposite

noncomputable section

namespace CochainComplex

variable {R : Type*} [Ring R]

/-- The trace `Tr(φ|K) = Σ_r (−1)ʳ Tr(φʳ|Kʳ) ∈ R♮` of an endomorphism `φ` of a perfect complex `K`
of `R`-modules: the alternating sum of the Hattori–Stallings traces of its components on the
finitely generated projective modules `Kʳ`, of which only finitely many are nonzero.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 171.
See more: Stacks Project, Tags 03TH and 03TI; Berrick, Chatterji, Mislin, Homotopy idempotents on
manifolds and Bass' conjectures, Definition 10.1.
Catalogue: nt-def-definition-of-1-r-tr-f-h-c-r-u-e-via-the-perfect-complex-p-u. -/
def perfectTrace {K : CochainComplex (ModuleCat.{v} R) ℤ} (hK : K.IsPerfect) (φ : K ⟶ K) :
    Ring.CommutatorQuotient R :=
  ∑ᶠ r : ℤ, (r.negOnePow : ℤ) •
    haveI := (hK.2 r).1
    haveI := (hK.2 r).2
    LinearMap.hattoriStallingsTrace R (K.X r) (φ.f r).hom

/-- A perfect model of a complex `M` of `R`-modules: a perfect complex `P` with a
quasi-isomorphism `P ⟶ M`. For `M = Γ(X, I•)` (`Scheme.Hom.compactSupportSectionsComplex`) these
are Milne's `P•(U, E)`, with `Hʳ(P•(U, E)) = Hʳ_c(U, E)`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 171.
See more: Bhatt, Abelian varieties.
Catalogue: nt-con-the-perfect-complex-p-u-e-representing-compact-support-cohom. -/
structure PerfectModel (M : CochainComplex (ModuleCat.{v} R) ℤ) where
  /-- The perfect complex `P`. -/
  complex : CochainComplex (ModuleCat.{v} R) ℤ
  /-- `P` is perfect. -/
  isPerfect : complex.IsPerfect
  /-- The map `P ⟶ M`. -/
  hom : complex ⟶ M
  /-- It is a quasi-isomorphism. -/
  quasiIso : QuasiIso hom := by infer_instance

/-- An endomorphism of the perfect model `p` lying over `φ : M ⟶ M`: a map `ψ : P ⟶ P` with
`ψ ≫ π` homotopic to `π ≫ φ`, `π : P ⟶ M` the quasi-isomorphism.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 171.
See more: Stacks Project, Tags 03TH and 03TI; Berrick, Chatterji, Mislin, Homotopy idempotents on
manifolds and Bass' conjectures, Definition 10.1.
Catalogue: nt-def-definition-of-1-r-tr-f-h-c-r-u-e-via-the-perfect-complex-p-u. -/
structure PerfectModel.Lift {M : CochainComplex (ModuleCat.{v} R) ℤ} (p : M.PerfectModel)
    (φ : M ⟶ M) where
  /-- The endomorphism `ψ` of `P`. -/
  endo : p.complex ⟶ p.complex
  /-- `ψ` lies over `φ` up to homotopy. -/
  homotopy : Homotopy (endo ≫ p.hom) (p.hom ≫ φ)

/-- `Σ_r (−1)ʳ Tr(φ|Hʳ(M)) := Tr(ψ|P)` for a lift `ψ` of `φ` to a perfect model `P` of `M`; for
`M = Γ(X, I•)` and `φ` the endomorphism `F` of Theorem 29.15, this is Milne's
`Σ_r (−1)ʳ Tr(F|Hʳ_c(U, E)) := Tr(F|P•(U, E))`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 171.
See more: Bhatt, Abelian varieties.
Catalogue: nt-def-definition-of-1-r-tr-f-h-c-r-u-e-via-the-perfect-complex-p-u. -/
def PerfectModel.Lift.trace {M : CochainComplex (ModuleCat.{v} R) ℤ} {p : M.PerfectModel}
    {φ : M ⟶ M} (L : p.Lift φ) : Ring.CommutatorQuotient R :=
  perfectTrace p.isPerfect L.endo

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Complexes over `ℤ/ℓⁿ` read over `ℤ_ℓ`, through `ℤ_ℓ → ℤ/ℓⁿ`. -/
local notation "res[" ℓ ", " n "]" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars (PadicInt.toZModPow (p := ℓ) n))
    (ComplexShape.up ℤ)

/-- A projective system of perfect models `P_n → M_n` over `ℤ/ℓ^{n+1}`, read over `ℤ_ℓ`: the
transitions `P_{n+1} → P_n` are surjective in each degree with kernel `ℓ^{n+1} P_{n+1}` (so
`P_{n+1}/ℓ^{n+1} ≅ P_n`) and lie over the given `τ_n : M_{n+1} → M_n` up to homotopy. For
`M_n = Γ(X, I•_n)` these are Milne's `P•(U, ℤ/ℓ^{n+1})`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 171.
See more: Bhatt, Abelian varieties.
Catalogue: nt-con-the-perfect-complex-p-u-z-representing-adic-compact-support. -/
structure AdicPerfectSystem (M : ∀ n : ℕ, CochainComplex (ModuleCat.{v} (ZMod (ℓ ^ (n + 1)))) ℤ)
    (τ : ∀ n : ℕ, (res[ℓ, n + 1 + 1]).obj (M (n + 1)) ⟶ (res[ℓ, n + 1]).obj (M n)) where
  /-- The perfect model `P_n → M_n`. -/
  model (n : ℕ) : (M n).PerfectModel
  /-- The transition `P_{n+1} → P_n`. -/
  transition (n : ℕ) :
    (res[ℓ, n + 1 + 1]).obj (model (n + 1)).complex ⟶ (res[ℓ, n + 1]).obj (model n).complex
  /-- It is surjective in each degree. -/
  surjective (n : ℕ) (r : ℤ) : Function.Surjective ((transition n).f r).hom
  /-- Its kernel in degree `r` is `ℓ^{n+1} P^r_{n+1}`. -/
  ker_eq (n : ℕ) (r : ℤ) :
    LinearMap.ker ((transition n).f r).hom = LinearMap.range ((ℓ : ℤ_[ℓ]) ^ (n + 1) • LinearMap.id)
  /-- It lies over `τ_n` up to homotopy. -/
  compat (n : ℕ) : Homotopy (transition n ≫ (res[ℓ, n + 1]).map (model n).hom)
    ((res[ℓ, n + 1 + 1]).map (model (n + 1)).hom ≫ τ n)

/-- `P•(U, ℤ_ℓ) = lim_n P•(U, ℤ/ℓ^{n+1})`: the limit over `ℕᵒᵖ` of the complexes of an
`AdicPerfectSystem` along its transitions, a complex of `ℤ_ℓ`-modules.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 171.
See more: Bhatt, Abelian varieties.
Catalogue: nt-con-the-perfect-complex-p-u-z-representing-adic-compact-support. -/
def AdicPerfectSystem.limit {M : ∀ n : ℕ, CochainComplex (ModuleCat.{v} (ZMod (ℓ ^ (n + 1)))) ℤ}
    {τ : ∀ n : ℕ, (res[ℓ, n + 1 + 1]).obj (M (n + 1)) ⟶ (res[ℓ, n + 1]).obj (M n)}
    (S : AdicPerfectSystem ℓ M τ) : CochainComplex (ModuleCat.{v} ℤ_[ℓ]) ℤ :=
  Limits.limit (Functor.ofOpSequence (X := fun n => (res[ℓ, n + 1]).obj (S.model n).complex)
    S.transition)

end CochainComplex

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {U X : Scheme.{u}} {Λ : Type*} [Ring Λ]

/-- The complex `Γ(X, I•)` of `Λ`-modules, for a completion `j : U ↪ X` over `k` and an injective
resolution `j_!E → I•` of the extension by zero of a sheaf `E` of `Λ`-modules on `U_et`: the
global sections over `X` of `I•`, placed in degrees `≥ 0`. Its cohomology is `Hʳ_c(U, E)`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 171.
See more: Bhatt, Abelian varieties.
Catalogue: nt-con-the-perfect-complex-p-u-e-representing-compact-support-cohom. -/
def Hom.compactSupportSectionsComplex (j : U ⟶ X) (g : X ⟶ Spec (.of k)) [IsOpenImmersion j]
    [IsCompletion j g] [HasSheafify (smallEtaleTopology X) (ModuleCat.{u} Λ)]
    [∀ P : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ, j.etaleCompose.op.HasLeftKanExtension P]
    {E : Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)}
    (I : InjectiveResolution ((j.etaleExtensionByZero (ModuleCat.{u} Λ)).obj E)) :
    CochainComplex (ModuleCat.{u} Λ) ℤ :=
  ((sheafToPresheaf _ _ ⋙ (CategoryTheory.evaluation _ _).obj (op (Etale.mk (𝟙 X))))
    |>.mapHomologicalComplex _).obj I.cochainComplex

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

variable {U V : Scheme.{u}}

/-- The set `G¹` of lifts of `F : U → U` (Milne: the Frobenius map) to the covering `σ : V → U`:
the morphisms `α : V → V` with `F ∘ σ = σ ∘ α`. For `σ` Galois with group `G` and `F_V ∈ G¹`,
`G¹ = {F_V ∘ g : g ∈ G}`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 171.
See more: Stacks Project, Tags 03U4 and 03UF.
Catalogue: nt-def-the-set-g-of-lifts-of-frobenius-to-a-galois-covering-and-z. -/
def frobeniusLifts (σ : V ⟶ U) (F : U ⟶ U) : Set (V ⟶ V) :=
  {α | α ≫ σ = σ ≫ F}

/-- `z(α)`: the order of the centralizer `Z(α) = {g ∈ G : g α = α g}` of `α : V → V` in the
Galois group `G` of the covering `σ : V → U`, which acts on `V` over `U` through
`ρ : G →* Aut_U(V)` (`0` if `Z(α)` is infinite).
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 171.
See more: Stacks Project, Tags 03U4 and 03UF.
Catalogue: nt-def-the-set-g-of-lifts-of-frobenius-to-a-galois-covering-and-z. -/
def frobeniusLiftCentralizerCard {G : Type*} [Group G] (σ : V ⟶ U) (ρ : G →* Aut (Over.mk σ))
    (α : V ⟶ V) : ℕ :=
  Nat.card {g : G // (ρ g).hom.left ≫ α = α ≫ (ρ g).hom.left}

end AlgebraicGeometry
