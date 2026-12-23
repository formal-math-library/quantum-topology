import Canon.AlgebraicTopology.AdamsSpectralSequence.Resolution
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.Sphere
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

universe w v u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace AdamsChart

/-- *Adams indexing*: the entry of a bigraded family `E^{s,t}` in chart slot `(n, s)`, horizontal
coordinate the topological degree `n = t - s`, vertical the homological degree `s`: `E^{s,s+n}`.
All groups contributing to the `n`-th stem lie in column `n`.
See more: Schwede, Symmetric spectra, Example 10.35, unnumbered.
Catalogue: ht-not-adams-indexing. -/
def slot {X : Sort*} (E : ℤ → ℤ → X) (p : ℤ × ℤ) : X :=
  E p.2 (p.2 + p.1)

end AdamsChart

namespace CategoryTheory

/-- A spectral sequence in `C` from `E₂` with Adams-graded differentials
`d_r : E_r^{s,t} → E_r^{s+r,t+r-1}`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 5.5.
Catalogue: ht-not-the-d-a-b1-b2-notation-for-an-ambiguous-differential-target. -/
abbrev AdamsE₂SpectralSequence (C : Type*) [Category C] [Abelian C] :=
  SpectralSequence C (fun r ↦ ComplexShape.up' ((r, r - 1) : ℤ × ℤ)) 2

namespace AdamsE₂SpectralSequence

variable {R : Type u} [Ring R] (E : AdamsE₂SpectralSequence (ModuleCat.{v} R))

/-- `x ∈ E₂^{pq}` survives to `E_{k+2}` with class `y`: `y = x` for `k = 0`; for `k + 1`, the class
`z ∈ E_{k+2}` of `x` is a `d_{k+2}`-cycle `c` and `y ∈ E_{k+3}` is the image of `[c]`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 5.5.
Catalogue: ht-not-the-d-a-b1-b2-notation-for-an-ambiguous-differential-target. -/
def Survives {pq : ℤ × ℤ} : (k : ℕ) → (E.page 2).X pq → (E.page (k + 2)).X pq → Prop
  | 0, x, y => y = x
  | k + 1, x, y => ∃ z, Survives k x z ∧ ∃ c : (E.page (k + 2)).cycles pq,
      ((E.page (k + 2)).iCycles pq).hom c = z ∧
      (E.iso (k + 2) ((k + 1 : ℕ) + 2) pq).hom.hom (((E.page (k + 2)).homologyπ pq).hom c) = y

/-- `d_r(A) = B` for `A ∈ E₂^{pq}`, `B ∈ E₂^{pq'}`, `r = k + 2`: both survive to `E_r` and `d_r`
sends the class of `A` to the class of `B`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 5.5.
Catalogue: ht-not-the-d-a-b1-b2-notation-for-an-ambiguous-differential-target. -/
def DifferentialEq {pq pq' : ℤ × ℤ} (k : ℕ) (A : (E.page 2).X pq) (B : (E.page 2).X pq') : Prop :=
  ∃ a b, E.Survives k A a ∧ E.Survives k B b ∧ ((E.page (k + 2)).d pq pq').hom a = b

/-- `d*(A) = B₁ ⋈ B₂` for `A ∈ E₂^{s,t}`, `B_i ∈ E₂^{s+r_i,t+r_i-1}`, `r_i ≥ 2`: `d_r(A) = 0` for
`2 ≤ r < min{r₁, r₂}`, then `d_{r₁}(A) = B₁` if `r₁ < r₂`, `d_r(A) = B₁ + B₂` if `r₁ = r = r₂`,
and `d_{r₂}(A) = B₂` if `r₁ > r₂`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 5.5.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 11.21.
Catalogue: ht-not-the-d-a-b1-b2-notation-for-an-ambiguous-differential-target. -/
def Bowtie {s t : ℤ} (r₁ r₂ : ℕ) (A : (E.page 2).X (s, t)) (B₁ : (E.page 2).X (s + r₁, t + r₁ - 1))
    (B₂ : (E.page 2).X (s + r₂, t + r₂ - 1)) : Prop :=
  2 ≤ r₁ ∧ 2 ≤ r₂ ∧ (r₁ < r₂ → E.DifferentialEq (r₁ - 2) A B₁) ∧
    (r₂ < r₁ → E.DifferentialEq (r₂ - 2) A B₂) ∧
    ∀ h : r₁ = r₂,
      E.DifferentialEq (r₁ - 2) A (B₁ + ((E.page 2 le_rfl).XIsoOfEq (by rw [h])).hom.hom B₂)

end AdamsE₂SpectralSequence

end CategoryTheory

/-- The family indexed from `i₀` by iterating `f` on `a`: `a_{i₀} = a`, `a_{i+1} = f(a_i)` for
`i ≥ i₀`, and no member (`none`) of index `i < i₀`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 58, prose (proof of Proposition 1.4).
Catalogue: ht-def-sq-0-indexing-scheme-for-families-of-classes-in-ext-a-f2-f2. -/
def Function.iterateFrom {α : Type*} (f : α → α) (i₀ : ℕ) (a : α) (i : ℕ) : Option α :=
  if i₀ ≤ i then some (f^[i - i₀] a) else none

/-- The `Sq⁰`-indexed family of a cocycle `a : C_s → 𝔽₂` with base index `i₀`: `a_{i₀} = a`,
`a_{i+1} = Sq⁰(a_i)`, no member below `i₀` (`i₀ = 0` for `h_i`, `c_i`, …; `i₀ = 1` for `g = g₁`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 58, prose (proof of Proposition 1.4).
Catalogue: ht-def-sq-0-indexing-scheme-for-families-of-classes-in-ext-a-f2-f2. -/
def Bialgebra.ExtSquaring.sqZeroFamily {Γ : Type u} [Ring Γ] [Bialgebra (ZMod 2) Γ]
    [Coalgebra.IsCocomm (ZMod 2) Γ] {𝒜 : ℕ → Submodule (ZMod 2) Γ} {C : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, Module Γ (C n)] [∀ n, Module (ZMod 2) (C n)]
    [∀ n, IsScalarTower (ZMod 2) Γ (C n)] (S : ExtSquaring 𝒜 C) {s : ℕ} (i₀ : ℕ)
    (a : C s →ₗ[ZMod 2] ZMod 2) : ℕ → Option (C s →ₗ[ZMod 2] ZMod 2) :=
  Function.iterateFrom (fun x => (S.diagonal.sq 0 x : C s →ₗ[ZMod 2] ZMod 2)) i₀ a

/-- `𝔽₂[v₀, v₁]` in bidegree `(s, t)`, `v₀` in `(1, 1)` and `v₁` in `(1, 3)`. -/
local notation "𝔽₂[v₀,v₁]" => MvPolynomial.weightedHomogeneousSubmodule (ZMod 2)
  ![((1 : ℤ), (1 : ℤ)), (1, 3)]

namespace ConnectiveKTheory.AdamsTower

open CategoryTheory.Pretriangulated MvPolynomial

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {K : ConnectiveKTheory} {S : SymmetricSpectrum.HomotopySetting.{w} OrthogonalSpectrum.{0}}
  {γ : OrthogonalSpectrum.{0} ⥤ C} [γ.IsLocalization S.stableEquivalence]
  {sphereIso : γ.obj S.sphere ≅ 𝟙_ C} {suspIso : S.susp ⋙ γ ≅ γ ⋙ shiftFunctor C (1 : ℤ)} {H : C}

/-- The generator `a_{k,s} ∈ E₂^{s,s+2k}(ku_σ)`, `s ≥ 0`, `0 ≤ k ≤ s + σ`, in `(t-s, s)`-bidegree
`(2k, s)`: the class corresponding to `v₀^{s+σ-k} v₁^k ∈ E₂^{s+σ,s+2k+σ}(ku)` under `shiftIso`
(`E₂^{s,t}(ku_σ) ≅ E₂^{s+σ,t+σ}(ku)` for `s ≥ 0`, the preceding lemma) and `polyIso`
(`E₂^{s,t}(ku) ≅ 𝔽₂[v₀, v₁]_{(s,t)}`), `ku = γ ku` with Adams tower `A`, `ku_σ = A.cover σ`, and
`E₂(ku_σ)` the page `R.page 2` of an Adams resolution `R` of `ku_σ`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.13.
Catalogue: ht-def-the-generators-a-k-s-of-ku-sigma. -/
def coverGenerator (A : K.AdamsTower S γ sphereIso suspIso H) (σ : ℕ)
    (R : AdamsResolution 2 H (A.cover σ))
    (shiftIso : ∀ (s : ℕ) (t : ℤ), R.page 2 s t ≃+ A.resolution.page 2 (s + σ) (t + σ))
    (polyIso : ∀ s t : ℤ, A.resolution.page 2 s t ≃+ 𝔽₂[v₀,v₁] (s, t)) (k s : ℕ)
    (hk : k ≤ s + σ) : R.page 2 s (s + 2 * k) :=
  (shiftIso _ _).symm <| (polyIso _ _).symm ⟨X 0 ^ (s + σ - k) * X 1 ^ k, by
    have h := ((isWeightedHomogeneous_X (ZMod 2) ![((1 : ℤ), (1 : ℤ)), (1, 3)] 0).pow
      (s + σ - k)).mul ((isWeightedHomogeneous_X (ZMod 2) ![((1 : ℤ), (1 : ℤ)), (1, 3)] 1).pow k)
    rw [mem_weightedHomogeneousSubmodule]
    convert h using 1
    ext <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
      Prod.smul_mk, Int.nsmul_eq_mul, mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Prod.mk_add_mk] <;> omega⟩

end ConnectiveKTheory.AdamsTower
