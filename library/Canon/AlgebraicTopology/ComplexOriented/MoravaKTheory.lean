import Canon.AlgebraicTopology.ComplexOriented.Cobordism
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Away.Basic

open MvPolynomial CategoryTheory

universe u

/-- The iterated suspension isomorphism `π_k X ≅ π_{m+k}(Σᵐ X)`, `Σᵐ = iterPost susp m`, the
composite of `m` suspension isomorphisms `suspIso`.
See more: Schwede, Symmetric spectra, §6.1, unnumbered (prose preceding Proposition 6.7).
Catalogue: ht-con-morava-k-theory-k-n. -/
noncomputable def SymmetricSpectrum.HomotopySetting.iterSuspIso {C : Type*} [Category C]
    (T : SymmetricSpectrum.HomotopySetting C) : (m : ℕ) → (k : ℤ) → (X : C) →
      ((T.trueHomotopy k).obj X ≅ (T.trueHomotopy ((m : ℤ) + k)).obj
        ((SymmetricSpectrum.iterPost T.susp m).obj X))
  | 0, k, X => eqToIso (by simp [SymmetricSpectrum.iterPost])
  | m + 1, k, X => iterSuspIso T m k X ≪≫ T.suspIso _ _ ≪≫
      eqToIso (by
        simp only [SymmetricSpectrum.iterPost, Functor.comp_obj]; congr 2; push_cast; ring)

/-- The grading of `f⁻¹ R[σ]` for the weights `w` and `f` of degree `e`: degree `k` is spanned by
the `a · f⁻ᵐ` with `a` weighted homogeneous of degree `k + m e`.
See more: Schwede, Symmetric spectra, Example 6.63.
See more: Barthel et al., Chromatic structures in stable homotopy theory, §2.3, unnumbered, prose.
See more: Behrens, Topological modular and automorphic forms, p. 28, unnumbered.
Catalogue: ht-con-johnson-wilson-spectrum-e-n. -/
noncomputable def MvPolynomial.awayGrading {σ R : Type*} [CommRing R] (w : σ → ℤ)
    (f : MvPolynomial σ R) (e : ℤ) (k : ℤ) : AddSubgroup (Localization.Away f) :=
  AddSubgroup.closure {x | ∃ m : ℕ, ∃ a ∈ weightedHomogeneousSubmodule R w (k + m * e),
    x = algebraMap _ (Localization.Away f) a * IsLocalization.Away.invSelf f ^ m}

namespace UnitarySpectrum

/-- The generator `v_n ∈ π_* BP⟨n⟩ = ℤ_(p)[v₁, …, v_n]` (`X i = v_{i+1}`), with `v₀ = p`.
See more: Schwede, Symmetric spectra, Example 6.63.
See more: Barthel et al., Chromatic structures in stable homotopy theory, §2.3, unnumbered, prose.
See more: Behrens, Topological modular and automorphic forms, p. 28, unnumbered.
Catalogue: ht-con-johnson-wilson-spectrum-e-n. -/
noncomputable def JohnsonWilson.gen (p : ℕ) [Fact p.Prime] :
    (n : ℕ) → MvPolynomial (Fin n) (Localization.AtPrime (Ideal.span {(p : ℤ)}))
  | 0 => C (p : Localization.AtPrime (Ideal.span {(p : ℤ)}))
  | n + 1 => X (Fin.last n)

variable (S : SymmetricSpectrum.HomotopySetting.{u} UnitarySpectrum.{u})
  (MU : UnitaryRingSpectrum.{u})
  (eMU : ∀ k : ℤ, (S.trueHomotopy k).obj MU.toMatrixGroupSpectrum ≃+
    MvPolynomial.weightedHomogeneousSubmodule ℤ (fun i : ℕ => 2 * ((i : ℤ) + 1)) k)
  (p : ℕ) [Fact p.Prime]

/-- A `v`-periodic `MUQuotient`, for `v ∈ A` of degree `d`: an `MUQuotient` together with a
self-map `g : Σᵈ E → E` (`Σᵈ = iterPost S.susp d`) that, under `coeff` and the iterated
suspension isomorphism `π_k E ≅ π_{d+k}(Σᵈ E)`, is multiplication by `v` on `π_*`. When `v` is a
unit of `A` this says `v` acts invertibly on `π_* E`; `g` is not required to be `MU`-linear.
See more: Schwede, Symmetric spectra, Example 6.63.
See more: Barthel et al., Chromatic structures in stable homotopy theory, §2.3, unnumbered, prose.
Catalogue: ht-con-morava-k-theory-k-n. -/
structure PeriodicMUQuotient {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A)
    (q : MvPolynomial ℕ ℤ →+* A) (d : ℕ) (v : A) extends MUQuotient S MU eMU 𝒜 q where
  /-- The periodicity self-map `g : Σᵈ E → E`. -/
  selfMap : (SymmetricSpectrum.iterPost S.susp d).obj spectrum ⟶ spectrum
  /-- On `π_*`, `g` is multiplication by `v`. -/
  coeff_selfMap : ∀ (k : ℤ) (y : (S.trueHomotopy k).obj spectrum),
    (coeff _ (((S.trueHomotopy _).map selfMap).hom ((S.iterSuspIso d k spectrum).hom.hom y)) :
      A) = v * coeff k y

/-- Periodic Morava K-theory `K(n)` at `p`: `k(n)` with `v_n` inverted. For `n ≥ 1` it is the
semistable `MU`-module with `π_* K(n) = 𝔽_p[v_n^{±1}]` (`T j = v_nʲ`, `|v_n| = 2pⁿ - 2`), where
`x_{pⁿ-1} ↦ v_n` and the other `x_i ↦ 0`, with a self-map `Σ^{|v_n|} K(n) → K(n)` acting as
`v_n = T 1` on `π_*` (`PeriodicMUQuotient`), so `v_n` acts invertibly on `π_* K(n)`. Since `v₀ = p`
is inverted rather than killed, `K(0) = HQ`: its `π_*` is `ℚ` in degree `0`.
See more: Schwede, Symmetric spectra, Example 6.63.
See more: Behrens, Topological modular and automorphic forms, p. 28, unnumbered.
See more: Barthel et al., Chromatic structures in stable homotopy theory, §2.3, unnumbered, prose.
See more: Hazewinkel, Formal Groups and Applications, (B.4.1), unnumbered.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §3.5, unnumbered.
Catalogue: ht-con-morava-k-theory-k-n. -/
abbrev MoravaK (n : ℕ) : Type (u + 1) :=
  match n with
  | 0 => MUQuotient S MU eMU (A := ℚ) (fun k => if k = 0 then ⊤ else ⊥)
      (eval₂Hom (Int.castRingHom ℚ) 0)
  | m + 1 => PeriodicMUQuotient S MU eMU (A := LaurentPolynomial (ZMod p))
      (fun k => (Submodule.span (ZMod p) ((fun j : ℤ => (LaurentPolynomial.T j :
        LaurentPolynomial (ZMod p))) '' {j | 2 * ((p : ℤ) ^ (m + 1) - 1) * j = k})).toAddSubgroup)
      (eval₂Hom (Int.castRingHom _) fun i =>
        if i + 2 = p ^ (m + 1) then LaurentPolynomial.T 1 else 0)
      (2 * (p ^ (m + 1) - 1)) (LaurentPolynomial.T 1)

/-- The Johnson–Wilson spectrum `E(n)` at `p`: `BP⟨n⟩` with `v_n` inverted, i.e. the semistable
`MU`-module with `π_* E(n) = ℤ_(p)[v₁, …, v_n, v_n⁻¹]` (`X i = v_{i+1}`), where `x_{pⁱ-1} ↦ v_i`
for `1 ≤ i ≤ n` and the other `x_j ↦ 0`, with a self-map `Σ^{|v_n|} E(n) → E(n)` acting as `v_n`
on `π_*` (`PeriodicMUQuotient`), so `v_n` acts invertibly on `π_* E(n)`. Since `v₀ = p`, `E(0)` has
`π_* = ℤ_(p)[p⁻¹] = ℚ` in degree `0`: it is `HQ`, and its self-map (of degree `0`) acts as `p`.
See more: Schwede, Symmetric spectra, Example 6.63.
See more: Barthel et al., Chromatic structures in stable homotopy theory, §2.3, unnumbered, prose.
See more: Behrens, Topological modular and automorphic forms, p. 28, unnumbered.
Catalogue: ht-con-johnson-wilson-spectrum-e-n. -/
abbrev JohnsonWilson (n : ℕ) :=
  PeriodicMUQuotient S MU eMU
    (MvPolynomial.awayGrading (fun i : Fin n => 2 * ((p : ℤ) ^ ((i : ℕ) + 1) - 1))
      (JohnsonWilson.gen p n) (2 * ((p : ℤ) ^ n - 1)))
    (eval₂Hom (Int.castRingHom _) fun i =>
      if h : p ^ Nat.log p (i + 2) = i + 2 ∧ 0 < Nat.log p (i + 2) ∧ Nat.log p (i + 2) ≤ n then
        algebraMap (MvPolynomial (Fin n) (Localization.AtPrime (Ideal.span {(p : ℤ)})))
          (Localization.Away (JohnsonWilson.gen p n))
          (X ⟨Nat.log p (i + 2) - 1, by omega⟩)
      else 0)
    (2 * (p ^ n - 1)) (algebraMap _ _ (JohnsonWilson.gen p n))

/-- The spectrum `P(n)` at `p`: `BP` with `v₀ = p, v₁, …, v_{n-1}` killed. For `n ≥ 1` it is the
semistable `MU`-module with `π_* P(n) = 𝔽_p[v_n, v_{n+1}, …]` (`X j = v_{n+j}`), where
`x_{pⁱ-1} ↦ v_i` for `i ≥ n` and the other `x_j ↦ 0`. The ideal killed at `n = 0` is empty,
so `P(0) = BP`.
See more: Schwede, Symmetric spectra, Example 6.63.
Catalogue: ht-con-the-spectrum-p-n. -/
abbrev BrownPetersonQuotient (n : ℕ) : Type (u + 1) :=
  match n with
  | 0 => BrownPeterson S MU eMU p
  | m + 1 => MUQuotient S MU eMU
      (fun k => (weightedHomogeneousSubmodule (ZMod p)
        (fun j : ℕ => 2 * ((p : ℤ) ^ (m + 1 + j) - 1)) k).toAddSubgroup)
      (eval₂Hom (Int.castRingHom (MvPolynomial ℕ (ZMod p))) fun i =>
        if p ^ Nat.log p (i + 2) = i + 2 ∧ m + 1 ≤ Nat.log p (i + 2) then
          X (Nat.log p (i + 2) - (m + 1))
        else 0)

/-- The spectrum `B(n)` at `p`: `P(n)` with `v_n` inverted. For `n ≥ 1` it is the semistable
`MU`-module with `π_* B(n) = 𝔽_p[v_n^{±1}, v_{n+1}, …]` (`X j = v_{n+j}`, `X 0` inverted), the
unit of `P(n)`, and a self-map `Σ^{|v_n|} B(n) → B(n)` acting as `v_n = X 0` on `π_*`
(`PeriodicMUQuotient`), so `v_n` acts invertibly on `π_* B(n)`. `B(0) = BP[1/p]` has
`π_* = ℚ[v₁, v₂, …]` (`X i = v_{i+1}`).
See more: Schwede, Symmetric spectra, Example 6.63.
Catalogue: ht-con-the-spectrum-b-n. -/
abbrev PeriodicBrownPetersonQuotient (n : ℕ) : Type (u + 1) :=
  match n with
  | 0 => MUQuotient S MU eMU
      (fun k => (weightedHomogeneousSubmodule ℚ
        (fun i : ℕ => 2 * ((p : ℤ) ^ (i + 1) - 1)) k).toAddSubgroup)
      (eval₂Hom (Int.castRingHom (MvPolynomial ℕ ℚ)) fun i =>
        if p ^ Nat.log p (i + 2) = i + 2 then X (Nat.log p (i + 2) - 1) else 0)
  | m + 1 => PeriodicMUQuotient S MU eMU
      (MvPolynomial.awayGrading (fun j : ℕ => 2 * ((p : ℤ) ^ (m + 1 + j) - 1))
        (X 0 : MvPolynomial ℕ (ZMod p)) (2 * ((p : ℤ) ^ (m + 1) - 1)))
      (eval₂Hom (Int.castRingHom _) fun i =>
        if p ^ Nat.log p (i + 2) = i + 2 ∧ m + 1 ≤ Nat.log p (i + 2) then
          algebraMap (MvPolynomial ℕ (ZMod p)) (Localization.Away (X 0 : MvPolynomial ℕ (ZMod p)))
            (X (Nat.log p (i + 2) - (m + 1)))
        else 0)
      (2 * (p ^ (m + 1) - 1))
      (algebraMap (MvPolynomial ℕ (ZMod p)) (Localization.Away (X 0 : MvPolynomial ℕ (ZMod p)))
        (X 0))

end UnitarySpectrum
