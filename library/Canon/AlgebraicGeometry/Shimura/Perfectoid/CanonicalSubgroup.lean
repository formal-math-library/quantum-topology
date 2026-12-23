import Canon.AlgebraicGeometry.Shimura.Siegel
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic

noncomputable section
open CategoryTheory TensorProduct

namespace Module.Basis
variable {ι R M : Type*} [CommRing R] (p : ℕ) [ExpChar R p] [AddCommGroup M] [Module R M]

/-- A Frobenius twist of a basis `b` of `M`: an `R`-module `N` with a basis and an `F`-semilinear
map `M → N` (`F = frobenius R p`) sending `bᵢ` to the `i`-th basis vector; then `N ≅ F^*M`,
`1 ⊗ m ↦ φ m`. This is how `ω^(p) = ω_{A^(p)/S}` is trivialised by a trivialisation `b` of `ω`.
Auxiliary: this supplies the trivialised data used by `hasseInvariant` below.
See more: scholze-torsion-locally-symmetric, p. 33, prose.
Catalogue: nt-def-hasse-invariant-4. -/
structure FrobeniusTwist [Fact p.Prime] (b : Basis ι R M) (N : Type*) [AddCommGroup N]
    [Module R N] where
  /-- The basis `1 ⊗ bᵢ` of `F^*M`. -/
  basis : Basis ι R N
  /-- The `F`-semilinear map `m ↦ 1 ⊗ m`. -/
  toSemilinear : M →ₛₗ[frobenius R p] N
  /-- `1 ⊗ bᵢ` is the image of `bᵢ`. -/
  map_basis : ∀ i, toSemilinear (b i) = basis i
end Module.Basis

namespace LinearMap
variable {ι R M N : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {p : ℕ} [ExpChar R p]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {b : Module.Basis ι R M}

/-- The Hasse invariant `Ha(A/S)` in a trivialisation: for `V^* : ω → ω^(p)` the map induced by
the Verschiebung on invariant differentials (`ω` free with basis `b`, `ω^(p)` with basis
`1 ⊗ b`), `Ha = det V^*`, the coordinate of the section `∧^g V^*` of `ω_{A/S}^{⊗(p-1)}` in the
basis `(b₁ ∧ ⋯ ∧ b_g)^{⊗(p-1)}`. For `g = 0` it is `1`. This is stated only for the
linear-algebra data `(b, T, V)`, since the construction `A ↦ (ω_A, V^*)` is not available.
See more: scholze-torsion-locally-symmetric, p. 33, prose.
Catalogue: nt-def-hasse-invariant-4. -/
def hasseInvariant [Fact p.Prime] (T : b.FrobeniusTwist p N) (V : M →ₗ[R] N) : R :=
  (LinearMap.toMatrix b T.basis V).det
end LinearMap

namespace HopfAlgebra
variable (p m : ℕ) (R H : Type*) [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The ideal `(x^{p^m} | ε(x) = 0)` of `H`; modulo `p` it cuts out `ker F^m ⊆ G` for
`G = Spec H` (`F` the relative Frobenius of `G ⊗ 𝔽_p`). Auxiliary.
See more: scholze-torsion-locally-symmetric, Definition III.2.7.
Catalogue: nt-def-weak-canonical-subgroup-of-level-m. -/
def frobeniusKernelIdeal [Fact p.Prime] : Ideal H :=
  Ideal.span ((· ^ p ^ m) '' {x : H | Coalgebra.counit (R := R) x = 0})

variable {R H}

/-- `C = Spec(H/J) ⊆ A[p^m] = Spec H` is a weak canonical subgroup of level `m`: with `ϖ = p^ε`,
`ϖ' = p^{1-ε}` (`ϖϖ' = p`, `ε < 1/2` as `ϖ' = ϖ c` with `c` a nonunit) and `ha` a lift of the
Hasse invariant of `A₁ / Spec(R/p)` in a trivialisation of `ω`: `Ha^{(p^m-1)/(p-1)} ∣ p^ε` in
`R/p`, `J` is a Hopf ideal with `H/J` flat over `R`, and `C = ker F^m` modulo `p^{1-ε}`. `p` is a
non-zero-divisor of `R` (as for `R` flat over `ℤ_p^cycl`), so `ϖ`, `ϖ'` are too.
See more: scholze-torsion-locally-symmetric, Definition III.2.7.
Catalogue: nt-def-weak-canonical-subgroup-of-level-m. -/
structure IsWeakCanonicalSubgroup [Fact p.Prime] (ha ϖ ϖ' : R) (J : Ideal H) : Prop where
  /-- `p^ε p^{1-ε} = p`. -/
  mul_eq : ϖ * ϖ' = p
  /-- `p` is a non-zero-divisor of `R` (this excludes `ϖ = ϖ' = 0` when `p = 0` in `R`). -/
  p_mem_nonZeroDivisors : (p : R) ∈ nonZeroDivisors R
  /-- `ε < 1/2`: `p^{1-ε} = p^ε p^{1-2ε}` with `p^{1-2ε}` a nonunit. -/
  lt_half : ∃ c ∈ nonunits R, ϖ' = ϖ * c
  /-- `Ha^{(p^m-1)/(p-1)} ∣ p^ε` in `R/p`. -/
  hasse_dvd : ϖ ∈ Ideal.span {ha ^ ∑ i ∈ Finset.range m, p ^ i, (p : R)}
  /-- `C` contains the unit section. -/
  counit_eq_zero : ∀ x ∈ J, Coalgebra.counit (R := R) x = 0
  /-- `C` is stable under the group law. -/
  comul_mem : ∀ x ∈ J, TensorProduct.map (Ideal.Quotient.mkₐ R J).toLinearMap
    (Ideal.Quotient.mkₐ R J).toLinearMap (Coalgebra.comul (R := R) x) = 0
  /-- `C` is stable under inversion. -/
  antipode_mem : ∀ x ∈ J, antipode R x ∈ J
  /-- `C` is flat over `R`. -/
  flat : Module.Flat R (H ⧸ J)
  /-- `C = ker F^m` modulo `p^{1-ε}`. -/
  congr : J ⊔ Ideal.span {algebraMap R H ϖ'} =
    frobeniusKernelIdeal p m R H ⊔ Ideal.span {algebraMap R H ϖ'}

/-- A (strong) canonical subgroup of level `m`: a weak canonical subgroup for which moreover
`Ha^{p^m} ∣ p^ε` in `R/p` (same `ε`).
See more: scholze-torsion-locally-symmetric, Definition III.2.7.
Catalogue: nt-def-canonical-subgroup. -/
structure IsCanonicalSubgroup [Fact p.Prime] (ha ϖ ϖ' : R) (J : Ideal H) : Prop
    extends IsWeakCanonicalSubgroup p m ha ϖ ϖ' J where
  /-- `Ha^{p^m} ∣ p^ε` in `R/p`. -/
  hasse_dvd_strong : ϖ ∈ Ideal.span {ha ^ p ^ m, (p : R)}
end HopfAlgebra

namespace AddSubgroup
variable {D : Type*} [AddCommGroup D] (p : ℕ)

/-- A `Γ₀(p^∞)`-structure on `D = E[p^∞](C)` for an elliptic curve `E` (`g = 1`, the source's toy
case): subgroups `H_m ⊆ D[p^m]` of order `p^m` with `H_{m+1} ∩ D[p^m] = H_m` (so `H_m ≅ ℤ/p^m`,
cyclic, hence totally isotropic for the Weil pairing; `p` is prime).
See more: scholze-torsion-locally-symmetric, §III.1, unnumbered.
Catalogue: nt-def-canonical-and-anticanonical-towers. -/
structure IsGammaZeroTower [Fact p.Prime] (H : ℕ → AddSubgroup D) : Prop where
  /-- `H_m ⊆ D[p^m]`. -/
  le_torsionBy : ∀ m, H m ≤ torsionBy D ((p : ℤ) ^ m)
  /-- `H_{m+1} ∩ D[p^m] = H_m`. -/
  inf_torsionBy : ∀ m, H (m + 1) ⊓ torsionBy D ((p : ℤ) ^ m) = H m
  /-- `|H_m| = p^m`. -/
  card_eq : ∀ m, Nat.card (H m) = p ^ m

/-- The fibre of the canonical tower (`g = 1`) over an ordinary point with canonical subgroups
`C_m`: the `Γ₀(p^∞)`-structures with `H_m = C_m` for all `m` (the component mapping down
isomorphically).
See more: scholze-torsion-locally-symmetric, §III.1, unnumbered.
Catalogue: nt-def-canonical-and-anticanonical-towers. -/
def canonicalTower [Fact p.Prime] (C : ℕ → AddSubgroup D) : Set (ℕ → AddSubgroup D) :=
  {H | IsGammaZeroTower p H ∧ H = C}

/-- The fibre of the anticanonical tower (`g = 1`): the `Γ₀(p^∞)`-structures disjoint from the
canonical subgroup, `H_1 ∩ C_1 = 0` (hence `H_m ∩ C_m = 0` for all `m`).
See more: scholze-torsion-locally-symmetric, §III.1, unnumbered.
Catalogue: nt-def-canonical-and-anticanonical-towers. -/
def anticanonicalTower [Fact p.Prime] (C : ℕ → AddSubgroup D) : Set (ℕ → AddSubgroup D) :=
  {H | IsGammaZeroTower p H ∧ H 1 ⊓ C 1 = ⊥}
end AddSubgroup
