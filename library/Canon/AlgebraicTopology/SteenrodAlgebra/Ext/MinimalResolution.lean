import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Canon.AlgebraicTopology.SteenrodAlgebra.Subalgebra

universe u v

open Finsupp

/-- `C[R, r]`: the free left `R`-module on generators `s*_g` indexed by the natural numbers
`g < r` (all `g` when `r = ⊤`), the `C_s` of a minimal resolution with `r = rank s`. -/
local notation "C[" R ", " r "]" => {g : ℕ // (g : ℕ∞) < r} →₀ R

/-- A minimal free resolution `⋯ → C_1 → C_0 → 𝔽 → 0` of the trivial module `𝔽 = R ⧸ R·ker ε`
over an augmented `k`-algebra `ε : R → k` graded by `𝒜`, with chosen bases `{s*_g}` of the `C_s`
indexed by `g = 0, 1, …` in non-decreasing internal degree.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §1.1, unnumbered.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §1.2, unnumbered.
Catalogue: ht-con-minimal-free-resolution-2, ht-con-minimal-free-resolution. -/
structure MinimalFreeResolution (k : Type u) [CommRing k] (R : Type v) [Ring R] [Algebra k R]
    (ε : R →ₐ[k] k) (𝒜 : ℕ → Submodule k R) where
  /-- The number of generators of `C_s`, possibly infinite. -/
  rank : ℕ → ℕ∞
  /-- The internal degree `t` of the generator `s*_g` of `C_s`. -/
  deg : (s : ℕ) → {g : ℕ // (g : ℕ∞) < rank s} → ℕ
  deg_mono : ∀ s, Monotone (deg s)
  /-- The boundary `∂ : C_{s+1} → C_s`. -/
  d : (s : ℕ) → C[R, rank (s + 1)] →ₗ[R] C[R, rank s]
  /-- The augmentation `C_0 → 𝔽`. -/
  aug : C[R, rank 0] →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε
  aug_surjective : Function.Surjective aug
  ker_aug : LinearMap.ker aug = LinearMap.range (d 0)
  exact : ∀ s, LinearMap.ker (d s) = LinearMap.range (d (s + 1))
  homogeneous : ∀ s x y, d s (single x 1) y = 0 ∨
    (deg s y ≤ deg (s + 1) x ∧ d s (single x 1) y ∈ 𝒜 (deg (s + 1) x - deg s y))
  aug_homogeneous : ∀ x, aug (single x 1) = 0 ∨ deg 0 x = 0
  minimal : ∀ s (φ : C[R, rank s] →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε),
    φ ∘ₗ d s = 0

namespace MinimalFreeResolution

variable {k : Type u} [CommRing k] {R : Type v} [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
  {𝒜 : ℕ → Submodule k R} (P : MinimalFreeResolution k R ε 𝒜)

open scoped Classical in
/-- The cocycle `s_g ∈ Hom_R(C_s, 𝔽)` dual to the `g`-th generator `s*_g` of `C_s`: value `1` on
`s*_g`, `0` on every other basis element; its internal degree is `deg s g`. Over `A` this is
Definition 1.1, over `A(2)` Definition 1.8; `0_0` is the unit of `Ext^{0,0}`. Zero if `g ≥ rank s`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 1.1.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 1.8.
Catalogue: ht-def-the-cocycle-s-g-dual-to-a-resolution-generator, ht-def-the-cocycle-s-g. -/
noncomputable def dualCocycle (s g : ℕ) :
    C[R, P.rank s] →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε :=
  if h : (g : ℕ∞) < P.rank s then Submodule.mkQ _ ∘ₗ Finsupp.lapply ⟨g, h⟩ else 0

/-- A lift of a cocycle `y : C_{s'} → 𝔽` to a chain map `ỹ : C_{s'+*} → C_*` covering the
identity of `𝔽`: `ε ∘ ỹ_0 = y` and `∂ ∘ ỹ_{n+1} = ỹ_n ∘ ∂`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 54, prose (§1.1 opening).
Catalogue: ht-con-yoneda-product-on-ext. -/
structure CocycleLift (s' : ℕ)
    (y : C[R, P.rank s'] →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε) where
  /-- The component `ỹ_n : C_{s'+n} → C_n`. -/
  f : (n : ℕ) → C[R, P.rank (s' + n)] →ₗ[R] C[R, P.rank n]
  aug_comp : P.aug ∘ₗ f 0 = y
  comm : ∀ n, P.d n ∘ₗ f (n + 1) = f n ∘ₗ P.d (s' + n)

/-- The Yoneda product `x·y = x ∘ ỹ_s : C_{s'+s} → 𝔽` of cocycles `x : C_s → 𝔽` and
`y : C_{s'} → 𝔽`, computed from a chain-map lift `ỹ` (`yl`) of `y`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 54, prose (§1.1 opening).
Catalogue: ht-con-yoneda-product-on-ext. -/
noncomputable def yonedaProduct {s s' : ℕ}
    (x : C[R, P.rank s] →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε)
    {y : C[R, P.rank s'] →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε}
    (yl : P.CocycleLift s' y) :
    C[R, P.rank (s' + s)] →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε :=
  x ∘ₗ yl.f s

end MinimalFreeResolution

/-- The Koszul-type boundary over an exterior algebra on `q : σ → R`:
`∂ γ_e = Σ_{i, eᵢ > 0} qᵢ γ_{e - δᵢ}` on `⊕_e R·γ_e`, `γ_e` dual to `v^e` and of homological
degree `∑ e`; for `E(2)`, `∂γ_{i,j,k} = Q₀γ_{i-1,j,k} + Q₁γ_{i,j-1,k} + Q₂γ_{i,j,k-1}`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 73, prose.
Catalogue: ht-con-koszul-type-minimal-free-resolution-over-an-exterior-algebra. -/
noncomputable def koszulDifferential {R : Type v} [Ring R] {σ : Type u} (q : σ → R) :
    ((σ →₀ ℕ) →₀ R) →ₗ[R] ((σ →₀ ℕ) →₀ R) :=
  Finsupp.linearCombination R fun e => ∑ i ∈ e.support, single (e - single i 1) (q i)

namespace SteenrodAlgebra

/-- A minimal free `A`-module resolution of `𝔽₂` with its chosen bases `{s*_g}`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §1.1, unnumbered.
Catalogue: ht-con-minimal-free-resolution-2. -/
abbrev MinimalResolution :=
  MinimalFreeResolution (ZMod 2) (SteenrodAlgebra 2) (augmentation 2) (homogeneous 2)

/-- A minimal free `B`-module resolution of `𝔽₂` over a subalgebra `B ⊂ A`, with the restricted
augmentation and grading; `B = finiteSubalgebra 2 2` is the `A(2)` resolution of §1.2.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §1.2, unnumbered.
Catalogue: ht-con-minimal-free-resolution. -/
abbrev SubalgebraMinimalResolution (B : Subalgebra (ZMod 2) (SteenrodAlgebra 2)) :=
  MinimalFreeResolution (ZMod 2) B ((augmentation 2).comp B.val)
    fun n => (homogeneous 2 n).comap B.val.toLinearMap

/-- The Koszul boundary over `E(n) = E(Q₀, …, Qₙ)`, `qᵢ = Qᵢ`; `n = 2` at `p = 2` is the minimal
free `E(2)`-resolution of `𝔽₂` with `E_s = E(2){γ_{i,j,k} | i+j+k = s}`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 73, prose.
Catalogue: ht-con-koszul-type-minimal-free-resolution-over-an-exterior-algebra. -/
noncomputable def exteriorKoszulDifferential (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((Fin (n + 1) →₀ ℕ) →₀ exteriorSubalgebra p n) →ₗ[exteriorSubalgebra p n]
      ((Fin (n + 1) →₀ ℕ) →₀ exteriorSubalgebra p n) :=
  koszulDifferential (R := exteriorSubalgebra p n) (σ := Fin (n + 1)) fun i =>
    ⟨milnorPrimitive p i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

end SteenrodAlgebra
