import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.RingTheory.HopfAlgebra.Modular
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

universe u v w

open CategoryTheory MonoidalCategory Matrix
open scoped TensorProduct

/-- A rank-`n` label set on the finite type `L`: a label `0` and an involution `i ↦ î`, `0̂ = 0`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(1).
Catalogue: qt-def-rank-n-label-set. -/
structure LabelSet (L : Type w) [Finite L] where
  /-- The distinguished label `0`. -/
  unit : L
  /-- The involution `i ↦ î`. -/
  dual : L → L
  dual_involutive : Function.Involutive dual
  dual_unit : dual unit = unit

namespace LabelSet

variable {L : Type w} [Finite L] (Λ : LabelSet L)

/-- A label `i` is self-dual if `î = i`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(1).
Catalogue: qt-def-rank-n-label-set. -/
def IsSelfDual (i : L) : Prop := Λ.dual i = i

/-- The charge conjugation matrix `C = (δ_{i,ĵ})`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(1).
Catalogue: qt-def-rank-n-label-set. -/
def chargeConjugation [DecidableEq L] (R : Type*) [Zero R] [One R] : Matrix L L R :=
  Matrix.of fun i j => if i = Λ.dual j then 1 else 0

/-- The relations of the fusion ring: `X_0 = 1` and `X_i X_j = ∑_k n^k_{i,j} X_k`.
See more: rowell-stong-wang-classification-mtc, p.7, prose, unnumbered.
Catalogue: qt-def-fusion-ring-2. -/
def fusionRelations [Fintype L] (N : L → Matrix L L ℤ) : Set (MvPolynomial L ℤ) :=
  insert (MvPolynomial.X Λ.unit - 1) (Set.range fun p : L × L =>
    MvPolynomial.X p.1 * MvPolynomial.X p.2 - ∑ k, MvPolynomial.C (N p.1 p.2 k) * MvPolynomial.X k)

/-- The fusion ring `R = ℤ[X_0, …, X_{n-1}] / (fusion rules)` of integral structure constants `N`.
See more: rowell-stong-wang-classification-mtc, p.7, prose, unnumbered.
Catalogue: qt-def-fusion-ring-2. -/
abbrev FusionRing [Fintype L] (N : L → Matrix L L ℤ) : Type w :=
  MvPolynomial L ℤ ⧸ Ideal.span (Λ.fusionRelations N)

/-- Auxiliary: the base change `K ⊗_ℤ R` of the fusion ring to any commutative ring `K`, a
`K`-algebra through the left factor (`Algebra.TensorProduct.leftAlgebra`). RSW write `R ⊗_ℤ K`;
the two are isomorphic by `Algebra.TensorProduct.comm`, and Mathlib's base-change order is the one
used here. RSW's fusion algebra is this at their `K`: see `ModularFusionRule.galoisFusionAlgebra`
(Galois module); at `ℂ`, `ModularFusionRule.complexFusionAlgebra`.
See more: rowell-stong-wang-classification-mtc, p.7, prose, unnumbered (auxiliary; the printed notion
is the fusion algebra `F = R ⊗_ℤ K` at the Galois field `K` of the rule, or at `ℂ`).
Catalogue: qt-def-fusion-ring-2. -/
abbrev FusionAlgebra [Fintype L] (N : L → Matrix L L ℤ) (K : Type*) [CommRing K] : Type _ :=
  K ⊗[ℤ] Λ.FusionRing N

end LabelSet

/-- A rank-`n` modular fusion rule `(N; S̃)` on `Λ`: `n^k_{i,j} ∈ ℚ`, `s̃₀₀ = 1`,
`s̃_{i,ĵ} = conj s̃_{i,j}`, `s̃_{i0} ≠ 0`, `S̃` symmetric, `S̃ / D` unitary
(`D = (∑ s̃_{i0}²)^{1/2}`) and `N_i S̃ = S̃ Λ_i`, `Λ_i = diag(s̃_{ia} / s̃_{0a})`.
`D` is the positive root, `Real.sqrt` of the real part of the sum; the sum is real and at least
`1` (`ModularDataAbstractAgreement.ModularFusionRule.sum_sq_im_eq_zero_and_one_le_re`).
The bar in (a) is read from the printed page.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(2).
Catalogue: qt-def-modular-fusion-rule. -/
structure ModularFusionRule {L : Type w} [Fintype L] [DecidableEq L] (Λ : LabelSet L) where
  /-- The fusion matrices, `N i j k = n^k_{i,j}`. -/
  N : L → Matrix L L ℚ
  /-- The unnormalised `S`-matrix `S̃`. -/
  sTilde : Matrix L L ℂ
  sTilde_unit_unit : sTilde Λ.unit Λ.unit = 1
  sTilde_dual (i j : L) : sTilde i (Λ.dual j) = star (sTilde i j)
  sTilde_ne_zero (i : L) : sTilde i Λ.unit ≠ 0
  isSymm : sTilde.IsSymm
  unitary : ((Real.sqrt (∑ i, sTilde i Λ.unit ^ 2).re : ℂ)⁻¹ • sTilde) ∈ unitaryGroup L ℂ
  verlinde (i : L) :
    (N i).map (↑) * sTilde = sTilde * diagonal fun a => sTilde i a / sTilde Λ.unit a

namespace ModularFusionRule

variable {L : Type w} [Fintype L] [DecidableEq L] {Λ : LabelSet L} (F : ModularFusionRule Λ)

/-- The quantum dimension `d_i = s̃_{i0}` of the label `i`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(2), continued.
Catalogue: qt-def-quantum-dimension-6. -/
def quantumDim (i : L) : ℂ := F.sTilde i Λ.unit

/-- The global quantum dimension `D² = ∑_i d_i²`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(2), continued.
Catalogue: qt-def-quantum-dimension-6. -/
def globalQuantumDim : ℂ := ∑ i, F.quantumDim i ^ 2

/-- The total quantum order `D = (∑_i d_i²)^{1/2}`, the nonnegative root.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(2), continued.
Catalogue: qt-def-quantum-dimension-6. -/
def totalQuantumOrder : ℝ := Real.sqrt F.globalQuantumDim.re

/-- The fusion algebra `F = ℂ ⊗_ℤ R` of the rule, with RSW's `K` replaced by `ℂ` as they allow;
`N` are integral fusion matrices equal to those of the rule. Not claimed: that `F` is the function
algebra of `n` points (RSW p. 8, for modular data).
See more: rowell-stong-wang-classification-mtc, p.7, prose, unnumbered.
Catalogue: qt-def-fusion-ring-2. -/
abbrev complexFusionAlgebra (N : L → Matrix L L ℤ) (_hN : ∀ i j k, (N i j k : ℚ) = F.N i j k) :
    Type w :=
  Λ.FusionAlgebra N ℂ

end ModularFusionRule

/-- A rank-`n` modular symbol `(N; S, T)`: `(N; S/s₀₀)` a modular fusion rule with `n^k_{i,j} ∈ ℕ`,
`T` diagonal with `θ₀ = 1`, `(ST)³ = (D₊ s₀₀) S²` (`D₊ = ∑ θ_i d_i²`), `S² = C`, `|θ_i| = 1`,
`θ_î = θ_i`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(3).
Catalogue: qt-def-modular-symbol. -/
structure ModularSymbol {L : Type w} [Fintype L] [DecidableEq L] (Λ : LabelSet L)
    extends ModularFusionRule Λ where
  /-- The `S`-matrix. -/
  S : Matrix L L ℂ
  /-- The `T`-matrix. -/
  T : Matrix L L ℂ
  sTilde_eq : sTilde = (S Λ.unit Λ.unit)⁻¹ • S
  N_nat (i j k : L) : ∃ n : ℕ, N i j k = n
  isDiag_T : T.IsDiag
  T_unit : T Λ.unit Λ.unit = 1
  modular_rel : (S * T) ^ 3 = ((∑ i, T i i * sTilde i Λ.unit ^ 2) * S Λ.unit Λ.unit) • S ^ 2
  S_sq : S ^ 2 = Λ.chargeConjugation ℂ
  norm_T (i : L) : ‖T i i‖ = 1
  T_dual (i : L) : T (Λ.dual i) (Λ.dual i) = T i i

namespace ModularSymbol

variable {L : Type w} [Fintype L] [DecidableEq L] {Λ : LabelSet L} (M : ModularSymbol Λ)

/-- The twist `θ_i = T_ii` of the label `i`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(3), continued.
Catalogue: qt-def-topological-twist. -/
def twist (i : L) : ℂ := M.T i i

/-- A modular symbol is unitary if each `d_i` is the Frobenius–Perron eigenvalue of `N_i`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(3), final clause.
Catalogue: qt-def-unitary-modular-data. -/
def IsUnitary : Prop :=
  ∀ i, M.quantumDim i = ((M.N i).map ((↑) : ℚ → ℝ)).perronRoot

end ModularSymbol

namespace CategoryTheory.MonoidalCategory

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]
/-- The fusion graph of `C`: the fusion graph of `γ = ⊕_k ρ_k ⊠ ρ_k^op` in `C ⊠ C^op`. Its
vertices are pairs `(i, j)`, with `(i, j) — (i', j')` when `N^{i'}_{ik} N^{j'}_{jk} ≠ 0` for
some `k`. Müger mentions this graph only in prose, without defining it. The definition here is
our reconstruction, and only its connectedness is meaningful.
See more: muger-subfactors-categories-ii, §8.3, p. 53, prose.
Catalogue: qt-def-fusion-graph. -/
def fusionGraph : SimpleGraph (SimpleClass C × SimpleClass C) :=
  SimpleGraph.fromRel fun p q =>
    ∃ m, fusionCoeff k p.1 m q.1 ≠ 0 ∧ fusionCoeff k p.2 m q.2 ≠ 0

end CategoryTheory.MonoidalCategory

namespace HopfAlgebra

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
/-- Auxiliary: the formula `S_{ij} = (Tr_q^{π_i} ⊗ Tr_q^{π_j})(R₂₁ R₁₂)`, `Tr_q^π(x) = Tr π(g x)`,
at any `R ∈ H ⊗ H`, any pivotal `g` and any family `π` of representations.
See more: muger-subfactors-categories-ii, §A, p. 58, equation (A.7) (auxiliary; the printed notion is
`ribbonSMatrix`, at the ribbon data and the classes of irreducibles).
Catalogue: qt-con-s-matrix-of-a-ribbon-modular-category. -/
def sMatrix (R : H ⊗[k] H) (g : PivotalElement k H) {ι : Type*} (π : ι → FDRep k H) :
    Matrix ι ι k :=
  Matrix.of fun i j => TensorProduct.lid k k (TensorProduct.map
    (LinearMap.trace k (π i) ∘ₗ (π i).ρ.toLinearMap ∘ₗ LinearMap.mulLeft k g.val)
    (LinearMap.trace k (π j) ∘ₗ (π j).ρ.toLinearMap ∘ₗ LinearMap.mulLeft k g.val)
    (Algebra.TensorProduct.comm k H H R * R))

/-- The family `π` is a complete set of representatives of the isomorphism classes of simple
representations of `H`: each `π i` is simple, no two are isomorphic, and every simple
representation is isomorphic to some `π i`.
See more: muger-subfactors-categories-ii, §A, p. 58, equation (A.7).
Catalogue: qt-con-s-matrix-of-a-ribbon-modular-category. -/
def IsIrrepClasses {ι : Type*} (π : ι → FDRep k H) : Prop :=
  (∀ i, letI := Module.compHom (π i) (π i).ρ.toRingHom; IsSimpleModule H (π i)) ∧
    (∀ i j, Nonempty (π i ≅ π j) → i = j) ∧
    ∀ X : FDRep k H, (letI := Module.compHom X X.ρ.toRingHom; IsSimpleModule H X) →
      ∃ i, Nonempty (X ≅ π i)

/-- The modularity matrix `S_{ij} = (Tr_q^{π_i} ⊗ Tr_q^{π_j})(R₂₁ R₁₂)` of a ribbon Hopf algebra,
`Tr_q^π(x) = Tr π(u θ⁻¹ x)`: `R` and the pivotal `g` with `g v = u` are those of `r`, and `π`
runs over the classes of irreducibles. Not claimed: that the matrix is invertible (the modularity
condition).
See more: muger-subfactors-categories-ii, §A, p. 58, equation (A.7).
See more: muger-subfactors-categories-ii, §A, p. 56, Remark A.5.
Catalogue: qt-con-s-matrix-of-a-ribbon-modular-category. -/
def ribbonSMatrix (r : RibbonStructure k H) {ι : Type*} (π : ι → FDRep k H)
    (_hπ : IsIrrepClasses π) : Matrix ι ι k :=
  sMatrix r.rMatrix r.pivotal π

end HopfAlgebra
