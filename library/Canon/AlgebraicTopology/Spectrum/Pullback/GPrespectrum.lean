import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic

universe u

open OnePoint Topology

noncomputable section

namespace SymmetricSpectrum

/-- The spectrum `E(T)` of a symmetric spectrum `T` with `Eₙ = colimₘ ΩᵐTₙ₊ₘ` (Mandell–May's
`E(X) = E(T(X))`): spaces `Eₙ` with basepoints, continuous cocone maps `ι_{n,m} : ΩᵐTₖ → Eₙ`
(`n + m = k`) compatible with the transitions `Ωᵐσ̃ : ΩᵐTₖ → Ωᵐ⁺¹Tₖ₊₁` and exhibiting `Eₙ` as
their colimit in spaces, with homeomorphisms `Eₙ ≅ ΩEₙ₊₁`, `[γ] ↦ (s ↦ [γ(s, –)])`, making `E`
a spectrum.

As in the source, a space is a compactly generated weak Hausdorff space. So the colimit is formed
among these spaces, and a loop space has the compactly generated topology that belongs to its
compact-open topology: a map into it or out of it is continuous when it is `KContinuous`, that is,
continuous on compact Hausdorff spaces.

The source has structure maps `σ̃ : Tₖ → ΩTₖ₊₁` that are inclusions, and then `E(T)` exists. The
structure does not ask for this; `E(T)` is unique for every `T`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §I.8, unnumbered (prose, p. 27).
Catalogue: ht-con-the-spectrum-e-x. -/
structure LoopColimitSpectrum (T : SymmetricSpectrum.{u}) where
  /-- The space `Eₙ`. -/
  space : ℕ → Type u
  /-- The topology of `Eₙ`. -/
  [top : ∀ n, TopologicalSpace (space n)]
  /-- `Eₙ` is compactly generated. -/
  cg : ∀ n, CompactlyGeneratedSpace (space n)
  /-- `Eₙ` is weak Hausdorff. -/
  wh : ∀ n, WeakHausdorffSpace.{u} (space n)
  /-- The basepoint of `Eₙ`. -/
  base : ∀ n, space n
  /-- The cocone map `ι_{n,m} : ΩᵐTₖ → Eₙ`, `n + m = k`. -/
  ι : ∀ n m k, n + m = k → ContinuousMap.BasedMap (∞ : sphere m) (T.base k) → space n
  /-- `ι_{n,m}` is continuous. -/
  continuous_ι : ∀ n m k h, KContinuous.{u} (ι n m k h)
  /-- `ι_{n,m}` is based: the constant loop goes to the basepoint. -/
  ι_base : ∀ n m k h, ι n m k h ⟨ContinuousMap.const _ (T.base k), rfl⟩ = base n
  /-- Compatibility with the transitions: `ι_{n,m+1}(Ωᵐσ̃ γ) = ι_{n,m}(γ)`, where `γ' = Ωᵐσ̃ γ`
  means `γ'(v) = σ(γ(v₁, …, vₘ), vₘ₊₁)`. -/
  ι_suspend : ∀ n m k (h : n + m = k) (γ : ContinuousMap.BasedMap (∞ : sphere m) (T.base k))
    (γ' : ContinuousMap.BasedMap (∞ : sphere (m + 1)) (T.base (k + 1))),
    (∀ v : Fin (m + 1) → ℝ, γ'.1 (v : sphere (m + 1)) =
      T.σ k (γ.1 (Fin.init v : sphere m)) ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1)) →
    ι n (m + 1) (k + 1) (by omega) γ' = ι n m k h γ
  /-- `Eₙ` is the colimit in spaces: a family of continuous maps `φ_m : ΩᵐTₖ → Z` compatible
  with the transitions factors through the `ι_{n,m}` by exactly one continuous map. -/
  isColimit : ∀ n (Z : Type u) [TopologicalSpace Z] [CompactlyGeneratedSpace Z]
    [WeakHausdorffSpace.{u} Z]
    (φ : ∀ m k, n + m = k → ContinuousMap.BasedMap (∞ : sphere m) (T.base k) → Z),
    (∀ m k h, KContinuous.{u} (φ m k h)) →
    (∀ m k (h : n + m = k) (γ : ContinuousMap.BasedMap (∞ : sphere m) (T.base k))
      (γ' : ContinuousMap.BasedMap (∞ : sphere (m + 1)) (T.base (k + 1))),
      (∀ v : Fin (m + 1) → ℝ, γ'.1 (v : sphere (m + 1)) =
        T.σ k (γ.1 (Fin.init v : sphere m)) ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1)) →
      φ (m + 1) (k + 1) (by omega) γ' = φ m k h γ) →
    ∃! e : C(space n, Z), ∀ m k h γ, e (ι n m k h γ) = φ m k h γ
  /-- The structure map `Eₙ → ΩEₙ₊₁` of the spectrum `E`, a bijection. -/
  loopEquiv : ∀ n, space n ≃ ContinuousMap.BasedMap (∞ : sphere 1) (base (n + 1))
  /-- `Eₙ → ΩEₙ₊₁` is continuous. -/
  continuous_loopEquiv : ∀ n, KContinuous.{u} (loopEquiv n)
  /-- The inverse `ΩEₙ₊₁ → Eₙ` is continuous, so that `Eₙ ≅ ΩEₙ₊₁`. -/
  continuous_loopEquiv_symm : ∀ n, KContinuous.{u} (loopEquiv n).symm
  /-- `Eₙ ≅ ΩEₙ₊₁` splits off the first loop coordinate: `[γ] ↦ (s ↦ [γ(s, –)])`. -/
  loopEquiv_ι : ∀ n m k (h : n + (m + 1) = k)
    (γ : ContinuousMap.BasedMap (∞ : sphere (m + 1)) (T.base k)) (s : ℝ)
    (δ : ContinuousMap.BasedMap (∞ : sphere m) (T.base k)),
    (∀ w : Fin m → ℝ, δ.1 (w : sphere m) =
      γ.1 ((Fin.cons s w : Fin (m + 1) → ℝ) : sphere (m + 1))) →
    (loopEquiv n (ι n (m + 1) k h γ)).1 ((fun _ => s : Fin 1 → ℝ) : sphere 1) =
      ι (n + 1) m k (by omega) δ

attribute [instance] LoopColimitSpectrum.top

end SymmetricSpectrum
