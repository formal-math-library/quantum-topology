import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable
import Canon.AlgebraicTopology.Spectrum.LSpectrum.Realization

open CategoryTheory OnePoint Topology

noncomputable section

universe u v

namespace SymmetricSpectrum

/-- The adjoint `σ̃ₙ : Xₙ → ΩXₙ₊₁ = Map_*(S¹, Xₙ₊₁)`, `x ↦ (v ↦ σₙ(x ∧ v))`, of the structure map
`σₙ : Xₙ ∧ S¹ → Xₙ₊₁` of a symmetric spectrum of spaces (continuous: `Xₙ` is compactly generated
and `σₙ` is continuous on compact subsets of `Xₙ × S¹`).
See more: Schwede, Symmetric spectra, Definition 1.15.
Catalogue: ht-def-spectrum-15. -/
def adjointStructureMap (X : SymmetricSpectrum.{u}) (n : ℕ) :
    C(X.X n, SphereLoopSpace 1 (X.base (n + 1))) where
  toFun x := ⟨⟨X.σ n x, (X.kcont_σ n (i := CompHaus.of (ULift.{u} (sphere 1)))
    ⟨fun z => (x, z.down), by fun_prop⟩).comp continuous_uliftUp⟩, X.σ_infty n x⟩
  continuous_toFun := by
    have := X.cg n
    apply Continuous.subtype_mk
    apply continuous_from_compactlyGeneratedSpace
    intro K _ _ _ g hg
    exact (ContinuousMap.curry ⟨fun p : K × sphere 1 => X.σ n (g p.1) p.2,
      (X.kcont_σ n (i := CompHaus.of (ULift.{u} (K × sphere 1)))
        ⟨fun z => (g z.down.1, z.down.2), by fun_prop⟩).comp continuous_uliftUp⟩).continuous

/-- A symmetric spectrum of spaces `X` is an Ω-spectrum if for every `n ≥ 0` the adjoint
`σ̃ₙ : Xₙ → ΩXₙ₊₁` of its structure map is a weak homotopy equivalence.
See more: Schwede, Symmetric spectra, Definition 1.15.
Catalogue: ht-def-spectrum-15. -/
def IsOmegaSpectrum (X : SymmetricSpectrum.{u}) : Prop :=
  ∀ n, (X.adjointStructureMap n).IsWeakHomotopyEquiv

/-- A symmetric spectrum of spaces `X` is a positive Ω-spectrum if `σ̃ₙ : Xₙ → ΩXₙ₊₁` is a weak
homotopy equivalence for every `n > 0`; nothing is asked of `σ̃₀`.
See more: Schwede, Symmetric spectra, p. 20, unnumbered, prose.
Catalogue: ht-def-positive-spectrum-2. -/
def IsPositiveOmegaSpectrum (X : SymmetricSpectrum.{u}) : Prop :=
  ∀ n, 0 < n → (X.adjointStructureMap n).IsWeakHomotopyEquiv

end SymmetricSpectrum

namespace SSet.SymmetricSpectrum

/-- A symmetric spectrum of simplicial sets `Y` is an Ω-spectrum if its geometric realization
`|Y|` is an Ω-spectrum of spaces (asked of every realization; they are all isomorphic).
See more: Schwede, Symmetric spectra, §3.1, prose.
Catalogue: ht-def-spectrum-16. -/
def IsRealizationOmegaSpectrum (Y : SSet.SymmetricSpectrum.{u}) : Prop :=
  ∀ R : Y.Realization, R.spectrum.IsOmegaSpectrum

/-- A symmetric spectrum of simplicial sets `Y` is a positive Ω-spectrum if its geometric
realization `|Y|` is a positive Ω-spectrum of spaces (asked of every realization).
See more: Schwede, Symmetric spectra, §3.1, prose.
Catalogue: ht-def-spectrum-16. -/
def IsRealizationPositiveOmegaSpectrum (Y : SSet.SymmetricSpectrum.{u}) : Prop :=
  ∀ R : Y.Realization, R.spectrum.IsPositiveOmegaSpectrum

end SSet.SymmetricSpectrum

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A map of `𝕃`-spectra `f : M → N` is a weak equivalence if its underlying map of spectra is a
weak equivalence (levelwise; see below).
The weak equivalence of spectra is levelwise, as in EKMM I §1: every `f_V` is bijective on
every `πₖ`, `k ≥ 0`, at every basepoint; it then induces isomorphisms on all `πₙ`, `n ∈ ℤ`.
Not claimed: the converse, which is also standard.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §4.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, §3, after Theorem
3.2, and §1 (levelwise criterion).
Catalogue: ht-def-weak-equivalence-2. -/
def LSpectrum.IsWeakEquivalence {𝕃 : LinearIsometriesMonad.{u, v} U} {M N : LSpectrum 𝕃}
    (f : M ⟶ N) : Prop :=
  Spectrum.IsWeakEquivalence f.f

end CoordinateFree

namespace PointedTop

/-- A continuous functor `X` on based spaces (a W-space when the domain is `W`) is a homotopy
functor if it preserves weak equivalences: `X(f)` is a weak homotopy equivalence whenever
`f : A → B` is.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4.
Catalogue: ht-def-homotopy-functor-2. -/
def ContinuousFunctorOn.IsHomotopyFunctor {P : ObjectProperty PointedTop.{u}}
    (X : ContinuousFunctorOn.{u, v} P) : Prop :=
  ∀ (A B : P.FullSubcategory) (f : A.obj ⟶ B.obj), f.1.IsWeakHomotopyEquiv →
    (X.map (ObjectProperty.homMk f)).1.IsWeakHomotopyEquiv

end PointedTop
