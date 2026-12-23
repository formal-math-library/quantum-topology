import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.MinimalResolution
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.SteenrodOperation

universe u v

open Finsupp

/-- `C[R, r]`: the free module on the generators `s*_g`, `g < r`, as in `MinimalResolution`. -/
local notation "C[" R ", " r "]" => {g : ℕ // (g : ℕ∞) < r} →₀ R

/-- The boundary `∂ : C_s → C_{s-1}` that leaves `C_s`; it is zero for `s = 0`. -/
noncomputable def ComplementaryLemmas.boundaryFrom {k : Type u} [CommRing k] {R : Type v} [Ring R]
    [Algebra k R] {ε : R →ₐ[k] k} {𝒜 : ℕ → Submodule k R} (P : MinimalFreeResolution k R ε 𝒜) :
    (s : ℕ) → C[R, P.rank s] →ₗ[R] C[R, P.rank (s - 1)]
  | 0 => 0
  | s + 1 => P.d s

namespace MinimalFreeResolution

variable {k : Type u} [CommRing k] {R : Type v} [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
  {𝒜 : ℕ → Submodule k R} (P : MinimalFreeResolution k R ε 𝒜)

local notation "𝔽" => Subalgebra.HopfQuotient (⊤ : Subalgebra k R) ε

/-- The sum of the dual cocycles `s_g` over the generators `s*_g` of `C_s` of internal degree `t`:
value `1` on those generators and `0` on the others. Where `Ext^{s,t}` is one-dimensional and
spanned by a single generator, this is the class named by that generator.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem (dimension 126), §1, unnumbered prose.
See more: Schwede, Symmetric spectra, p. 331, unnumbered (following Proposition 10.33).
Catalogue: ht-not-adams-element-h-i-2, ht-not-adams-element-h-i. -/
noncomputable def degreeClass (s t : ℕ) : C[R, P.rank s] →ₗ[R] 𝔽 :=
  Finsupp.linearCombination R fun g => if P.deg s g = t then Submodule.Quotient.mk 1 else 0

/-- The internal-degree-`t` component of a cochain `φ : C_s → 𝔽`: `φ` on the generators `s*_g` of
internal degree `t`, `0` on the others.
See more: Schwede, Symmetric spectra, Remark 10.36.
See more: Schwede, Symmetric spectra, p. 334, unnumbered.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line,
ht-con-the-massey-product-class-d0-and-the-family-d-i-on-the-4-line. -/
noncomputable def degreePart (s t : ℕ) (φ : C[R, P.rank s] →ₗ[R] 𝔽) : C[R, P.rank s] →ₗ[R] 𝔽 :=
  Finsupp.linearCombination R fun g => if P.deg s g = t then φ (single g 1) else 0

/-- A null-homotopy of the composite `ỹ ∘ z̃ : C_{s₂+s₁+*} → C_*` of the lifts of two cocycles:
maps `V_n : C_{s₂+s₁+n} → C_{n+1}`, `n ≥ -1`, with `∂V_n + V_{n-1}∂ = ỹ_n z̃_{s₁+n}` for `n ≥ 0`.
It witnesses `y · z = 0`.
See more: Schwede, Symmetric spectra, Remark 10.36.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
structure LiftNullHomotopy {s₁ : ℕ} {y : C[R, P.rank s₁] →ₗ[R] 𝔽} (yl : P.CocycleLift s₁ y)
    {s₂ : ℕ} {z : C[R, P.rank s₂] →ₗ[R] 𝔽} (zl : P.CocycleLift s₂ z) where
  /-- The component `V_n : C_{s₂+s₁+n} → C_{n+1}`, `n ≥ 0`. -/
  V : (n : ℕ) → C[R, P.rank (s₂ + (s₁ + n))] →ₗ[R] C[R, P.rank (n + 1)]
  /-- The component `V_{-1} : C_{s₂+s₁-1} → C_0`. For `s₁ = s₂ = 0` there is none, and this map,
  then from `C_0`, is used nowhere. -/
  base : C[R, P.rank (s₂ + (s₁ + 0) - 1)] →ₗ[R] C[R, P.rank 0]
  zero : P.d 0 ∘ₗ V 0 + base ∘ₗ ComplementaryLemmas.boundaryFrom P (s₂ + (s₁ + 0)) =
    yl.f 0 ∘ₗ zl.f s₁
  succ (n : ℕ) : P.d (n + 1) ∘ₗ V (n + 1) + V n ∘ₗ P.d (s₂ + (s₁ + n)) =
    yl.f (n + 1) ∘ₗ zl.f (s₁ + (n + 1))

/-- A defining system for the Massey product `⟨x, y, z⟩`, `x` of degree `r + 1`, on the lifts `ỹ`
and `z̃`: a null-homotopy `V` of `ỹ ∘ z̃`, by which `y · z = 0`, and a cochain `u` whose coboundary
is `x · y`. As the resolution is minimal, all coboundaries vanish: `x · y = 0`, and `u` is any
class of `Ext^{s₁+r}`.
See more: Schwede, Symmetric spectra, Remark 10.36.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
structure MasseyTriple {r : ℕ} (x : C[R, P.rank (r + 1)] →ₗ[R] 𝔽) {s₁ : ℕ}
    {y : C[R, P.rank s₁] →ₗ[R] 𝔽} (yl : P.CocycleLift s₁ y) {s₂ : ℕ}
    {z : C[R, P.rank s₂] →ₗ[R] 𝔽} (zl : P.CocycleLift s₂ z) extends P.LiftNullHomotopy yl zl where
  /-- The cochain `u : C_{s₁+r} → 𝔽` with `δu = x · y`. -/
  u : C[R, P.rank (s₁ + r)] →ₗ[R] 𝔽
  left : x ∘ₗ yl.f (r + 1) = u ∘ₗ P.d (s₁ + r)

/-- The value `x ∘ V_r - u · z ∈ Ext^{r+s₁+s₂}` of a Massey triple product on a defining system.
The product `⟨x, y, z⟩` is the set of these values, a coset of `x · Ext + Ext · z`.
See more: Schwede, Symmetric spectra, Remark 10.36.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
noncomputable def MasseyTriple.value {r : ℕ} {x : C[R, P.rank (r + 1)] →ₗ[R] 𝔽} {s₁ : ℕ}
    {y : C[R, P.rank s₁] →ₗ[R] 𝔽} {yl : P.CocycleLift s₁ y} {s₂ : ℕ}
    {z : C[R, P.rank s₂] →ₗ[R] 𝔽} {zl : P.CocycleLift s₂ z} (M : P.MasseyTriple x yl zl) :
    C[R, P.rank (s₂ + (s₁ + r))] →ₗ[R] 𝔽 :=
  x ∘ₗ M.V r - M.u ∘ₗ zl.f (s₁ + r)

/-- A defining system for the fourfold Massey product `⟨w, x, y, z⟩`, `w` and `x` of degree `1`
and `a + 1`, on the lifts `x̃`, `ỹ`, `z̃`: null-homotopies `U` of `x̃ỹ` and `V` of `ỹz̃`, a cochain
`u` with `δu = w · x`, a cochain `t` with `δt = w ∘ U_0 - u · y` (so `⟨w, x, y⟩ ∋ 0`), and maps `W`
and `W'` into `C_1` and `C_0` with `∂W - W'∂ = x̃_0 V_a - U_{-1} z̃` (so `⟨x, y, z⟩ ∋ 0`). As the
resolution is minimal, all coboundaries `δ` vanish.
See more: Schwede, Symmetric spectra, p. 334, unnumbered.
Catalogue: ht-con-the-massey-product-class-d0-and-the-family-d-i-on-the-4-line. -/
structure MasseyQuadruple (w : C[R, P.rank 1] →ₗ[R] 𝔽) {a : ℕ} {x : C[R, P.rank (a + 1)] →ₗ[R] 𝔽}
    (xl : P.CocycleLift (a + 1) x) {s₁ : ℕ} {y : C[R, P.rank s₁] →ₗ[R] 𝔽}
    (yl : P.CocycleLift s₁ y) {s₂ : ℕ} {z : C[R, P.rank s₂] →ₗ[R] 𝔽} (zl : P.CocycleLift s₂ z) where
  /-- The null-homotopy of `x̃ ∘ ỹ`. -/
  U : P.LiftNullHomotopy xl yl
  /-- The null-homotopy of `ỹ ∘ z̃`. -/
  V : P.LiftNullHomotopy yl zl
  /-- The cochain `u : C_{a+1} → 𝔽` with `δu = w · x`. -/
  u : C[R, P.rank (a + 1)] →ₗ[R] 𝔽
  left : w ∘ₗ xl.f 1 = u ∘ₗ P.d (a + 1)
  /-- The cochain `t : C_{s₁+a} → 𝔽` with `δt = w ∘ U_0 - u · y`. -/
  t : C[R, P.rank (s₁ + a)] →ₗ[R] 𝔽
  left_massey : w ∘ₗ U.V 0 - u ∘ₗ yl.f (a + 1) = t ∘ₗ P.d (s₁ + a)
  /-- The component `W : C_{s₂+s₁+a} → C_1` of a null-homotopy of `x̃V - Uz̃`. -/
  W : C[R, P.rank (s₂ + (s₁ + a))] →ₗ[R] C[R, P.rank 1]
  /-- The component `W' : C_{s₂+s₁+a-1} → C_0` of the same null-homotopy; for `a = s₁ = s₂ = 0`
  there is none, and this map is used nowhere. -/
  base : C[R, P.rank (s₂ + (s₁ + a) - 1)] →ₗ[R] C[R, P.rank 0]
  W_zero : P.d 0 ∘ₗ W - base ∘ₗ ComplementaryLemmas.boundaryFrom P (s₂ + (s₁ + a)) =
    xl.f 0 ∘ₗ V.V a - U.base ∘ₗ zl.f (s₁ + a)

/-- The value `w ∘ W - u ∘ V_a - t · z ∈ Ext^{1+a+s₁+s₂}` of a fourfold Massey product on a
defining system; the product `⟨w, x, y, z⟩` is the set of these values.
See more: Schwede, Symmetric spectra, p. 334, unnumbered.
Catalogue: ht-con-the-massey-product-class-d0-and-the-family-d-i-on-the-4-line. -/
noncomputable def MasseyQuadruple.value {w : C[R, P.rank 1] →ₗ[R] 𝔽} {a : ℕ}
    {x : C[R, P.rank (a + 1)] →ₗ[R] 𝔽} {xl : P.CocycleLift (a + 1) x} {s₁ : ℕ}
    {y : C[R, P.rank s₁] →ₗ[R] 𝔽} {yl : P.CocycleLift s₁ y} {s₂ : ℕ}
    {z : C[R, P.rank s₂] →ₗ[R] 𝔽} {zl : P.CocycleLift s₂ z} (M : P.MasseyQuadruple w xl yl zl) :
    C[R, P.rank (s₂ + (s₁ + a))] →ₗ[R] 𝔽 :=
  w ∘ₗ M.W - M.u ∘ₗ M.V.V a - M.t ∘ₗ zl.f (s₁ + a)

end MinimalFreeResolution

namespace SteenrodAlgebra

local notation "𝔽[" p "]" =>
  Subalgebra.HopfQuotient (⊤ : Subalgebra (ZMod p) (SteenrodAlgebra p)) (augmentation p)

/-- The augmentation ideal `I = ker ε` of `A`, an `𝔽_p`-submodule; `I²` are the decomposables. -/
local notation "I[" p "]" => LinearMap.ker (AlgHom.toLinearMap (augmentation p))

namespace MinimalResolution

variable (P : MinimalResolution)

/-- The Adams element `h_j ∈ Ext_A^{1,2^j}(𝔽₂, 𝔽₂)`, `j ≥ 0`: the generator of this `𝔽₂`, dual to
`Sq^{2^j}`, the class of `[ξ₁^{2^j}]`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem (dimension 126), §1, unnumbered prose.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem (dimension 126), §1, unnumbered (p. 2).
See more: Schwede, Symmetric spectra, p. 331, unnumbered (following Proposition 10.33).
Catalogue: ht-not-adams-element-h-i-2. -/
noncomputable def adamsH (j : ℕ) : C[SteenrodAlgebra 2, P.rank 1] →ₗ[SteenrodAlgebra 2] 𝔽[2] :=
  P.degreeClass 1 (2 ^ j)

/-- The class `c_i = ⟨h_{i+1}, h_i, h_{i+2}²⟩ ∈ Ext^{3,11·2^i}` on a defining system, with
`h_{i+2}² = h_{i+2} · h_{i+2}` the Yoneda product: the internal-degree-`11·2^i` component of the
value of the Massey product. The indeterminacy `h_{i+1} · Ext^{2,9·2^i} + Ext^{1,3·2^i} · h_{i+2}²`
is zero over `A`; this is not proved here.
See more: Schwede, Symmetric spectra, Remark 10.36.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
noncomputable def adamsC (i : ℕ) {yl : P.CocycleLift 1 (P.adamsH i)}
    {l : P.CocycleLift 1 (P.adamsH (i + 2))}
    {zl : P.CocycleLift (1 + 1) (P.yonedaProduct (P.adamsH (i + 2)) l)}
    (M : P.MasseyTriple (P.adamsH (i + 1)) yl zl) :
    C[SteenrodAlgebra 2, P.rank 3] →ₗ[SteenrodAlgebra 2] 𝔽[2] :=
  P.degreePart 3 (11 * 2 ^ i) M.value

/-- The class `d_i = ⟨h_i, h_{i+1}, h_{i+2}, c_i⟩ ∈ Ext^{4,18·2^i}` on a defining system, the
internal-degree-`18·2^i` component of the value; `d_0` is `⟨h_0, h_1, h_2, c_0⟩ ∈ Ext^{4,18}`.
See more: Schwede, Symmetric spectra, p. 334, unnumbered.
Catalogue: ht-con-the-massey-product-class-d0-and-the-family-d-i-on-the-4-line. -/
noncomputable def adamsD (i : ℕ) {yl : P.CocycleLift 1 (P.adamsH i)}
    {l : P.CocycleLift 1 (P.adamsH (i + 2))}
    {zl : P.CocycleLift (1 + 1) (P.yonedaProduct (P.adamsH (i + 2)) l)}
    {Mc : P.MasseyTriple (P.adamsH (i + 1)) yl zl} {xl : P.CocycleLift 1 (P.adamsH (i + 1))}
    {yl' : P.CocycleLift 1 (P.adamsH (i + 2))} {cl : P.CocycleLift 3 (P.adamsC i Mc)}
    (M : P.MasseyQuadruple (P.adamsH i) xl yl' cl) :
    C[SteenrodAlgebra 2, P.rank 4] →ₗ[SteenrodAlgebra 2] 𝔽[2] :=
  P.degreePart 4 (18 * 2 ^ i) M.value

end MinimalResolution

variable {p : ℕ} [Fact p.Prime]
  (P : MinimalFreeResolution (ZMod p) (SteenrodAlgebra p) (augmentation p) (homogeneous p))

/-- Bruner's normalisation of a minimal resolution of `𝔽_p` over `A`, `p` odd, `q = 2p - 2`,
`I = ker ε`: the augmentation takes the generator `s*_0` of `C_0` to `1 ∈ 𝔽_p`; a generator `s*_g`
of `C_1` of internal degree `1` has `∂s*_g ≡ β s*_0`, one of degree `pⁱq` has
`∂s*_g ≡ P^{pⁱ} s*_0`, modulo `I²C_0` (coefficientwise); a generator of `C_2` of degree
`p^{i+1}q` has coefficient `≡ P^{pⁱ(p-1)}` modulo `I^p` on each generator of `C_1` of degree `pⁱq`.
The dual classes are then `[τ₀]`, `[ξ₁^{pⁱ}]` and the cobar class `b_i`, not unit multiples.
See more: Schwede, Symmetric spectra, p. 331, unnumbered (following Proposition 10.33).
See more: Schwede, Symmetric spectra, p. 334, unnumbered.
Catalogue: ht-not-adams-element-h-i,
ht-con-the-class-b-i-on-the-2-line-of-the-odd-primary-adams-e2-page. -/
def IsNormalized : Prop :=
  (∀ g₀ : {g : ℕ // (g : ℕ∞) < P.rank 0}, (g₀ : ℕ) = 0 →
    P.aug (single g₀ 1) = Submodule.Quotient.mk 1) ∧
  (∀ (g : {g : ℕ // (g : ℕ∞) < P.rank 1}), P.deg 1 g = 1 → ∀ g₀,
    P.d 0 (single g 1) g₀ - (if (g₀ : ℕ) = 0 then bockstein p else 0) ∈ I[p] ^ 2) ∧
  (∀ (i : ℕ) (g : {g : ℕ // (g : ℕ∞) < P.rank 1}), P.deg 1 g = p ^ i * (2 * p - 2) → ∀ g₀,
    P.d 0 (single g 1) g₀ - (if (g₀ : ℕ) = 0 then power p (p ^ i) else 0) ∈ I[p] ^ 2) ∧
  (∀ (i : ℕ) (g : {g : ℕ // (g : ℕ∞) < P.rank 2}), P.deg 2 g = p ^ (i + 1) * (2 * p - 2) →
    ∀ g' : {g : ℕ // (g : ℕ∞) < P.rank 1}, P.deg 1 g' = p ^ i * (2 * p - 2) →
      P.d 1 (single g 1) g' - power p (p ^ i * (p - 1)) ∈ I[p] ^ p)

/-- For odd `p`, the Adams class `a = [τ₀] ∈ Ext^{1,1}_A(𝔽_p, 𝔽_p)`, dual to `β`, on a normalised
resolution.
See more: Schwede, Symmetric spectra, p. 331, unnumbered (following Proposition 10.33).
Catalogue: ht-not-adams-element-h-i. -/
noncomputable def adamsA (_hp : p ≠ 2) (_hP : IsNormalized P) :
    C[SteenrodAlgebra p, P.rank 1] →ₗ[SteenrodAlgebra p] 𝔽[p] :=
  P.degreeClass 1 1

/-- For odd `p`, the Adams class `h_i = [ξ₁^{pⁱ}] ∈ Ext^{1,pⁱq}_A(𝔽_p, 𝔽_p)`, `q = 2p - 2`,
`i ≥ 0`, dual to `P^{pⁱ}`, on a normalised resolution.
See more: Schwede, Symmetric spectra, p. 331, unnumbered (following Proposition 10.33).
Catalogue: ht-not-adams-element-h-i. -/
noncomputable def adamsHOdd (_hp : p ≠ 2) (_hP : IsNormalized P) (i : ℕ) :
    C[SteenrodAlgebra p, P.rank 1] →ₗ[SteenrodAlgebra p] 𝔽[p] :=
  P.degreeClass 1 (p ^ i * (2 * p - 2))

/-- For odd `p`, the class `b_i ∈ Ext^{2,qp^{i+1}}_A(𝔽_p, 𝔽_p)`, `i ≥ 0`, of the cobar cocycle
`Σ_{0<k<p} p⁻¹(p choose k) [ξ₁^{pⁱk} | ξ₁^{pⁱ(p-k)}]`, on a normalised resolution.
See more: Schwede, Symmetric spectra, p. 334, unnumbered.
Catalogue: ht-con-the-class-b-i-on-the-2-line-of-the-odd-primary-adams-e2-page. -/
noncomputable def adamsB (_hp : p ≠ 2) (_hP : IsNormalized P) (i : ℕ) :
    C[SteenrodAlgebra p, P.rank 2] →ₗ[SteenrodAlgebra p] 𝔽[p] :=
  P.degreeClass 2 (p ^ (i + 1) * (2 * p - 2))

end SteenrodAlgebra

namespace Bialgebra

/-- The `Sq⁰`-translates of a cocycle `a : C_s → 𝔽₂`: `a_0 = a`, `a_{i+1} = Sq⁰(a_i)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Corollary 11.31, unnumbered clause.
Catalogue: ht-def-sq-0-translated-classes-a-i-for-a-in-r-m-t-x-y. -/
noncomputable def ExtSquaring.sqZeroTranslate {Γ : Type u} [Ring Γ] [Bialgebra (ZMod 2) Γ]
    [Coalgebra.IsCocomm (ZMod 2) Γ] {𝒜 : ℕ → Submodule (ZMod 2) Γ} {C : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, Module Γ (C n)] [∀ n, Module (ZMod 2) (C n)]
    [∀ n, IsScalarTower (ZMod 2) Γ (C n)] (S : ExtSquaring 𝒜 C) {s : ℕ}
    (a : C s →ₗ[ZMod 2] ZMod 2) (i : ℕ) : C s →ₗ[ZMod 2] ZMod 2 :=
  (fun x : C s →ₗ[ZMod 2] ZMod 2 => (S.diagonal.sq 0 x : C s →ₗ[ZMod 2] ZMod 2))^[i] a

end Bialgebra
