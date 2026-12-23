import Canon.AlgebraicTopology.TQFT.OpenClosed.TotalBoundary
import Mathlib.Algebra.DirectSum.Decomposition

open DirectSum

noncomputable section

universe v w

namespace DirectSum

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The fermion number operator `F` of a `ℤ`-graded module: `F x = n x` for `x` of degree `n`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.7, p. 23, prose
(around eq. 64).
Catalogue: qt-def-fermion-number-operator. -/
def fermionNumber (𝒱 : ℤ → Submodule R V) [Decomposition 𝒱] : Module.End R V :=
  toModule R ℤ V (fun n => (n : R) • (𝒱 n).subtype) ∘ₗ (decomposeLinearEquiv 𝒱).toLinearMap

variable (𝒱 : ZMod 2 → Submodule R V) [Decomposition 𝒱]

/-- The grading involution `(-1)^F` of a super vector space `V = V₀ ⊕ V₁`: `1` on `V₀`, `-1` on
`V₁`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.7, p. 23, prose
(around eq. 64).
Catalogue: qt-not-fermion-number-operator. -/
def fermionParity : Module.End R V :=
  toModule R (ZMod 2) V (fun i => ((-1 : R) ^ i.val) • (𝒱 i).subtype) ∘ₗ
    (decomposeLinearEquiv 𝒱).toLinearMap

/-- The Witten index `tr_V (-1)^F` of a super vector space (of a boundary sector `H_ab`); Mathlib's
trace, so `0` when `V` has no finite basis.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.7, 'On boundary states
as D-branes', p. 26, prose.
Catalogue: qt-def-witten-index. -/
def wittenIndex : R :=
  LinearMap.trace R V (fermionParity 𝒱)

end DirectSum

namespace OpenClosedTFT

variable {L : Type w} {M : Type v} [AddCommGroup M] [Module ℂ M] {H : L → L → Type v}
  [∀ a b, AddCommGroup (H a b)] [∀ a b, Module ℂ (H a b)]

/-- The endomorphism `Φ_ab(ψ₁, ψ₂) : H_ab → H_ab`, `ψ ↦ B(abb)(B(aab)(ψ₁, ψ), ψ₂)`, for
`ψ₁ ∈ H_aa`, `ψ₂ ∈ H_bb`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.7, eq. (65), p. 23.
Catalogue: qt-def-the-endomorphism-ab-1-2-of-a-boundary-sector. -/
def cardyEndomorphism (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (a b : L) (ψ₁ : H a a)
    (ψ₂ : H b b) : Module.End ℂ (H a b) :=
  (B a b b).flip ψ₂ ∘ₗ B a a b ψ₁

/-- The endomorphism `Φ(ψ₁, ψ₂) : ψ ↦ B(B(ψ₁, ψ), ψ₂)` of the total boundary space `H_o`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.7, eq. (74)-(75), p. 24.
Catalogue: qt-def-cardy-constraint-2. -/
def totalCardyEndomorphism [DecidableEq L] (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (ψ₁ ψ₂ : TotalBoundarySpace H) : Module.End ℂ (TotalBoundarySpace H) :=
  (totalBoundaryProduct B).flip ψ₂ ∘ₗ totalBoundaryProduct B ψ₁

variable (𝒢 : ∀ a b, ZMod 2 → Submodule ℂ (H a b)) [∀ a b, Decomposition (𝒢 a b)]

/-- The grading involution `(-1)^F` of `H_o`: `(-1)^F` of `H_ab` on each summand.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.7, eq. (74)-(75), p. 24.
Catalogue: qt-def-cardy-constraint-2. -/
def totalFermionParity [DecidableEq L] : Module.End ℂ (TotalBoundarySpace H) :=
  toModule ℂ (L × L) _ fun p => lof ℂ (L × L) (fun p => H p.1 p.2) p ∘ₗ fermionParity (𝒢 p.1 p.2)

/-- The topological Cardy constraint on the total boundary space (74):
`η(f(ψ₁), f(ψ₂)) = tr_{H_o}((-1)^F Φ(ψ₁, ψ₂))` for all diagonal `ψ₁, ψ₂ ∈ H_od`, `f = Σ_a f(a)`.
Finitely many labels, as in the source (else `H_o` has no finite basis and Mathlib's trace is `0`).
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.7, eq. (74)-(75), p. 24.
Catalogue: qt-def-cardy-constraint-2. -/
def SatisfiesTotalCardyConstraint [DecidableEq L] [Finite L]
    (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ)
    (f : ∀ a, H a a →ₗ[ℂ] M) : Prop :=
  ∀ ψ₁ ψ₂ : diagonalSubspace H, η (totalBoundaryBulkMap f ψ₁) (totalBoundaryBulkMap f ψ₂) =
    LinearMap.trace ℂ _ (totalFermionParity 𝒢 ∘ₗ totalCardyEndomorphism B ψ₁ ψ₂)

variable (𝒱 : ZMod 2 → Submodule ℂ M) [Decomposition 𝒱]

/-- Abstract boundary data `(H_o, B, ρ, e)` over bulk data `(H, C)` with unit `|0⟩`, sector-wise:
degree-zero associative products `B(abc)` with units `|0_a⟩` (2.1)-(2.2), non-degenerate,
graded-commutative, graded-cyclic metrics `ρ(ab)` of definite degree (2.3), and degree-zero
bulk-boundary maps `e(a)` with (3.1)-(3.3): a non-commutative Frobenius superalgebra over `(H, C)`.
The sectors `H_ab` and the bulk space `H` are super vector spaces: the gradings `𝒢 a b` and `𝒱` are
`ZMod 2`-decompositions.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.7, p. 28.
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
structure BoundaryData [∀ a b, Decomposition (𝒢 a b)] [Decomposition 𝒱] (C : M →ₗ[ℂ] M →ₗ[ℂ] M)
    (one : M) where
  /-- The boundary products `B(abc) : H_ab × H_bc → H_ac` (written `B c b a` on `H_cb × H_ba`). -/
  B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a
  /-- The boundary metrics `ρ(ab) : H_ab × H_ba → ℂ` (2.3). -/
  ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ
  /-- The bulk-boundary maps `e(a) : H → H_aa` (3). -/
  e : ∀ a, M →ₗ[ℂ] H a a
  /-- The boundary units `|0_a⟩ ∈ H_aa` (2.2). -/
  vacuum : ∀ a, H a a
  /-- The degree `deg ρ(ab)` of the boundary metric `ρ(ab)` (2.3). -/
  ρDeg : L → L → ZMod 2
  /-- (2) `B(abc)` has degree zero: `|B(ψ₁, ψ₂)| = |ψ₁| + |ψ₂|`. -/
  B_mem : ∀ a b c i j (ψ₁ : H a b) (ψ₂ : H b c), ψ₁ ∈ 𝒢 a b i → ψ₂ ∈ 𝒢 b c j →
    B a b c ψ₁ ψ₂ ∈ 𝒢 a c (i + j)
  /-- (2.1) Associativity: `B(abc)(B(adb)(ψ₁, ψ₂), ψ₃) = B(adc)(ψ₁, B(dbc)(ψ₂, ψ₃))`. -/
  B_assoc : ∀ a b c d (ψ₁ : H a d) (ψ₂ : H d b) (ψ₃ : H b c),
    B a b c (B a d b ψ₁ ψ₂) ψ₃ = B a d c ψ₁ (B d b c ψ₂ ψ₃)
  /-- (2.2) `|0_a⟩` is a left unit: `B(aab)(|0_a⟩, ψ) = ψ`. -/
  vacuum_mul : ∀ a b (ψ : H a b), B a a b (vacuum a) ψ = ψ
  /-- (2.2) `|0_b⟩` is a right unit: `B(abb)(ψ, |0_b⟩) = ψ`. -/
  mul_vacuum : ∀ a b (ψ : H a b), B a b b ψ (vacuum b) = ψ
  /-- (2.3) `ρ(ab)` is non-degenerate. -/
  ρ_nondegenerate : ∀ a b, (ρ a b).Nondegenerate
  /-- (2.3) `ρ(ab)` has definite degree: `ρ(ab)(ψ₁, ψ₂) = 0` unless `|ψ₁| + |ψ₂| = deg ρ(ab)`. -/
  ρ_eq_zero : ∀ a b i j (ψ₁ : H a b) (ψ₂ : H b a), ψ₁ ∈ 𝒢 a b i → ψ₂ ∈ 𝒢 b a j →
    i + j ≠ ρDeg a b → ρ a b ψ₁ ψ₂ = 0
  /-- (2.3) Graded commutativity: `ρ(ab)(ψ₁, ψ₂) = (-1)^{|ψ₁||ψ₂|} ρ(ba)(ψ₂, ψ₁)`. -/
  ρ_comm : ∀ a b i j (ψ₁ : H a b) (ψ₂ : H b a), ψ₁ ∈ 𝒢 a b i → ψ₂ ∈ 𝒢 b a j →
    ρ a b ψ₁ ψ₂ = (-1) ^ (i.val * j.val) * ρ b a ψ₂ ψ₁
  /-- (2.3) Graded cyclicity:
  `ρ(ψ₁, B(ψ₂, ψ₃)) = (-1)^{|ψ₁|(|ψ₂|+|ψ₃|)} ρ(ψ₂, B(ψ₃, ψ₁))`. -/
  ρ_cyclic : ∀ a b c i j k (ψ₁ : H a b) (ψ₂ : H b c) (ψ₃ : H c a), ψ₁ ∈ 𝒢 a b i →
    ψ₂ ∈ 𝒢 b c j → ψ₃ ∈ 𝒢 c a k →
    ρ a b ψ₁ (B b c a ψ₂ ψ₃) = (-1) ^ (i.val * (j + k).val) * ρ b c ψ₂ (B c a b ψ₃ ψ₁)
  /-- (3) `e(a)` has degree zero. -/
  e_mem : ∀ a i (φ : M), φ ∈ 𝒱 i → e a φ ∈ 𝒢 a a i
  /-- (3.1) `e(a)|0⟩ = |0_a⟩`. -/
  e_one : ∀ a, e a one = vacuum a
  /-- (3.2) `B(aaa)(e(a)φ₁, e(a)φ₂) = e(a)(C(φ₁, φ₂))`. -/
  e_mul : ∀ a (φ₁ φ₂ : M), B a a a (e a φ₁) (e a φ₂) = e a (C φ₁ φ₂)
  /-- (3.3) `B(abb)(ψ, e(b)φ) = (-1)^{|φ||ψ|} B(aab)(e(a)φ, ψ)`. -/
  e_comm : ∀ a b i j (φ : M) (ψ : H a b), φ ∈ 𝒱 i → ψ ∈ 𝒢 a b j →
    B a b b ψ (e b φ) = (-1 : ℂ) ^ (i.val * j.val) • B a a b (e a φ) ψ

/-- A two-dimensional topological open-closed field theory as algebraic data (§4.8): a
finite-dimensional Frobenius superalgebra `(H, C, η)` with unit `|0⟩` (1), boundary data over it
with finite-dimensional sectors (2)-(3), the boundary-bulk maps `f(a)`, adjoint to `e(a)` (63), and
the Cardy constraint (64) (4). The gradings `𝒢 a b` and `𝒱` are `ZMod 2`-decompositions. Labels
are not required to be finite.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.8 Summary, p. 28-29.
Catalogue: qt-def-open-closed-topological-quantum-field-theory-2. -/
structure AlgebraicData [∀ a b, Decomposition (𝒢 a b)] [Decomposition 𝒱] (C : M →ₗ[ℂ] M →ₗ[ℂ] M)
    (one : M) (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ) extends BoundaryData 𝒢 𝒱 C one where
  /-- The degree `deg η` of the bulk metric (1). -/
  ηDeg : ZMod 2
  /-- (1) `C` has degree zero: `|C(φ₁, φ₂)| = |φ₁| + |φ₂|`. -/
  C_mem : ∀ i j (φ₁ φ₂ : M), φ₁ ∈ 𝒱 i → φ₂ ∈ 𝒱 j → C φ₁ φ₂ ∈ 𝒱 (i + j)
  /-- (1) `C` is associative. -/
  C_assoc : ∀ φ₁ φ₂ φ₃ : M, C (C φ₁ φ₂) φ₃ = C φ₁ (C φ₂ φ₃)
  /-- (1) `|0⟩` is a left unit of `C`. -/
  one_mul : ∀ φ : M, C one φ = φ
  /-- (1) `|0⟩` is a right unit of `C`. -/
  mul_one : ∀ φ : M, C φ one = φ
  /-- (1) `C` is supercommutative: `C(φ₁, φ₂) = (-1)^{|φ₁||φ₂|} C(φ₂, φ₁)`. -/
  C_comm : ∀ i j (φ₁ φ₂ : M), φ₁ ∈ 𝒱 i → φ₂ ∈ 𝒱 j → C φ₁ φ₂ = (-1 : ℂ) ^ (i.val * j.val) • C φ₂ φ₁
  /-- (1) `η` is non-degenerate. -/
  η_nondegenerate : η.Nondegenerate
  /-- (1) `η` has definite degree: `η(φ₁, φ₂) = 0` unless `|φ₁| + |φ₂| = deg η`. -/
  η_eq_zero : ∀ i j (φ₁ φ₂ : M), φ₁ ∈ 𝒱 i → φ₂ ∈ 𝒱 j → i + j ≠ ηDeg → η φ₁ φ₂ = 0
  /-- (1) `η` is graded-symmetric: `η(φ₁, φ₂) = (-1)^{|φ₁||φ₂|} η(φ₂, φ₁)`. -/
  η_comm : ∀ i j (φ₁ φ₂ : M), φ₁ ∈ 𝒱 i → φ₂ ∈ 𝒱 j → η φ₁ φ₂ = (-1) ^ (i.val * j.val) * η φ₂ φ₁
  /-- (1) `η` is invariant: `η(C(φ₁, φ₂), φ₃) = η(φ₁, C(φ₂, φ₃))`. -/
  η_invariant : ∀ φ₁ φ₂ φ₃ : M, η (C φ₁ φ₂) φ₃ = η φ₁ (C φ₂ φ₃)
  /-- (1) The bulk space `H` is finite-dimensional, as a Frobenius superalgebra is. -/
  finiteDimensionalBulk : FiniteDimensional ℂ M
  /-- (2) The sectors `H_ab` are finite-dimensional. -/
  finiteDimensional : ∀ a b, FiniteDimensional ℂ (H a b)
  /-- The boundary-bulk maps `f(a) : H_aa → H` (63). -/
  f : ∀ a, H a a →ₗ[ℂ] M
  /-- (63) `f(a)` is adjoint to `e(a)`: `η(φ, f(a)ψ) = ρ(aa)(e(a)φ, ψ)`. -/
  f_adjoint : ∀ a (φ : M) (ψ : H a a), η φ (f a ψ) = ρ a a (e a φ) ψ
  /-- (4) The topological Cardy constraint (64), with `(-1)^F` the grading involution of `H_ab`. -/
  cardy : SatisfiesCardyConstraint B (fun a b => fermionParity (𝒢 a b)) η f

section StructureConstants

variable {ι : Type*} {κ : L → L → Type*}

/-- The lowered bulk structure constants `C_ijk := C^l_ij η_lk` in a basis `φ_i` of `H` (80).
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.8, eq. (80)-(87), p. 29.
Catalogue: qt-con-structure-constants-of-the-bulk-and-boundary-algebras-in-a-h. -/
def bulkLoweredStructureConst (C : M →ₗ[ℂ] M →ₗ[ℂ] M) (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ)
    (φ : Module.Basis ι ℂ M) (i j k : ι) : ℂ :=
  (φ.repr (C (φ i) (φ j))).sum fun l x => x * η (φ l) (φ k)

/-- The lowered boundary structure constants `B_αβγ(abc) := B^δ_αβ(abc) ρ_δγ(ac)` in bases
`ψ^ab_α` of the sectors (81).
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.8, eq. (80)-(87), p. 29.
Catalogue: qt-con-structure-constants-of-the-bulk-and-boundary-algebras-in-a-h. -/
def boundaryLoweredStructureConst (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) (ψ : ∀ a b, Module.Basis (κ a b) ℂ (H a b)) (a b c : L)
    (α : κ a b) (β : κ b c) (γ : κ c a) : ℂ :=
  ((ψ a c).repr (B a b c (ψ a b α) (ψ b c β))).sum fun δ x => x * ρ a c (ψ a c δ) (ψ c a γ)

/-- The lowered bulk-boundary coefficients `e_iα(a) := e^β_i(a) ρ_βα(a)` (82).
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.8, eq. (80)-(87), p. 29.
Catalogue: qt-con-structure-constants-of-the-bulk-and-boundary-algebras-in-a-h. -/
def bulkBoundaryLoweredCoeff (e : ∀ a, M →ₗ[ℂ] H a a) (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ)
    (φ : Module.Basis ι ℂ M) (ψ : ∀ a b, Module.Basis (κ a b) ℂ (H a b)) (a : L) (i : ι)
    (α : κ a a) : ℂ :=
  ((ψ a a).repr (e a (φ i))).sum fun β x => x * ρ a a (ψ a a β) (ψ a a α)

/-- The lowered boundary-bulk coefficients `f_iα(a) := η_ij f^j_α(a)` (83).
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.8, eq. (80)-(87), p. 29.
Catalogue: qt-con-structure-constants-of-the-bulk-and-boundary-algebras-in-a-h. -/
def boundaryBulkLoweredCoeff (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (f : ∀ a, H a a →ₗ[ℂ] M)
    (φ : Module.Basis ι ℂ M) (ψ : ∀ a b, Module.Basis (κ a b) ℂ (H a b)) (a : L) (i : ι)
    (α : κ a a) : ℂ :=
  (φ.repr (f a (ψ a a α))).sum fun j x => η (φ i) (φ j) * x

end StructureConstants

end OpenClosedTFT
