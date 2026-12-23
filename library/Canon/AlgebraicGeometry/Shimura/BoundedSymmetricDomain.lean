import Canon.Geometry.Manifold.Complex.SymmetricDomain
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Topology.Instances.Matrix

open Matrix Set
open scoped Manifold Pointwise ComplexOrder

namespace Matrix

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The *Siegel upper half space* `𝔥_n`: symmetric complex `n × n` matrices `Z = X + iY` with `Y`
positive definite. For `n = 1` it is the upper half plane; for `n = 0` a point.
See more: clay-harmonic-analysis-trace-formula, §2.5, prose.
See more: clay-harmonic-analysis-trace-formula, Example 1.2.
See more: clay-harmonic-analysis-trace-formula, Example 1.2.
See more: milne-intro-shimura-varieties, Example 1.2, prose.
See more: milne-intro-shimura-varieties, Example 1.2 (Siegel upper half space).
Catalogue: nt-def-siegel-upper-half-space. -/
def siegelUpperHalfSpace : Set (Matrix n n ℂ) :=
  {Z | Z.IsSymm ∧ (Z.map Complex.im).PosDef}

variable {n} in
/-- The action of `g = (A B; C D) ∈ Sp(2n, ℝ)` on `𝔥_n` by fractional linear transformations,
`g·Z = (AZ + B)(CZ + D)⁻¹` (defined for every real `2n × 2n` matrix, with Mathlib's inverse).
See more: clay-harmonic-analysis-trace-formula, §2.5, prose.
See more: clay-harmonic-analysis-trace-formula, Example 1.2.
See more: clay-harmonic-analysis-trace-formula, Example 1.2.
See more: milne-intro-shimura-varieties, Example 1.2, prose.
See more: milne-intro-shimura-varieties, Example 1.2 (Siegel upper half space).
Catalogue: nt-def-siegel-upper-half-space. -/
noncomputable def siegelSMul (g : Matrix (n ⊕ n) (n ⊕ n) ℝ) (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  let h := g.map ((↑) : ℝ → ℂ)
  (h.toBlocks₁₁ * Z + h.toBlocks₁₂) * (h.toBlocks₂₁ * Z + h.toBlocks₂₂)⁻¹

variable {n} in
/-- The *Cayley transform* `φ(Z) = (Z - iI)(Z + iI)⁻¹`, the Harish-Chandra embedding `𝔥_n → D_n`.
See more: clay-harmonic-analysis-trace-formula, §2.5, prose.
Catalogue: nt-con-cayley-transform. -/
noncomputable def cayleyTransform (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  (Z - Complex.I • 1) * (Z + Complex.I • 1)⁻¹

/-- The *bounded domain* `D_n = {W symmetric : I - W W̄ > 0}`, the Harish-Chandra realisation of
`𝔥_n`; `D_1` is the unit disc.
See more: clay-harmonic-analysis-trace-formula, §2.5, prose.
Catalogue: nt-def-bounded-domain-d-n-and-its-closure. -/
def siegelDisc : Set (Matrix n n ℂ) :=
  {W | W.IsSymm ∧ (1 - W * W.map (starRingEnd ℂ)).PosDef}

/-- See more: clay-harmonic-analysis-trace-formula, §2.5, prose.
Catalogue: nt-def-bounded-domain-d-n-and-its-closure. -/
def closedSiegelDisc : Set (Matrix n n ℂ) :=
  {W | W.IsSymm ∧ (1 - W * W.map (starRingEnd ℂ)).PosSemidef}

variable (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The *standard boundary component* `D_{n,r} = {(w 0; 0 I_{n-r}) : w ∈ D_r}` of `D_n`, with
`|ι| = r`, `|κ| = n - r`; a boundary component when `κ` is nonempty.
See more: clay-harmonic-analysis-trace-formula, §2.5, prose.
Catalogue: nt-def-standard-boundary-components-d-n-r-of-d-n. -/
def standardBoundaryComponent : Set (Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :=
  (fun w ↦ fromBlocks w 0 0 1) '' siegelDisc ι

/-- The level of a coordinate of `ℝ^{2n} = ℝ^{ι ⊕ κ} ⊕ ℝ^{ι ⊕ κ}` in the flag `W ⊂ W^⊥ ⊂ ℝ^{2n}`
(`W` spanned by the first-copy `κ`-vectors): `0` on `W`, `1` on `ι`-vectors, `2` on the rest.
See more: clay-harmonic-analysis-trace-formula, §2.5, prose, cf. [Kl] §5.
Catalogue: nt-def-normalizer-p-n-r-of-the-boundary-component-d-n-r. -/
def isotropicFlagLevel : (ι ⊕ κ) ⊕ (ι ⊕ κ) → ℕ
  | .inl (.inr _) => 0
  | .inl (.inl _) => 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- The maximal parabolic `P_{n,r} ⊆ Sp(2n, ℝ)`, normaliser of `D_{n,r}`: the `(A B; C D)` with
`A = (* 0; * *)`, `C = (* 0; 0 0)`, `D = (* *; 0 *)` (upper-left blocks `r × r`), that is, the
matrices block upper triangular for `isotropicFlagLevel`; it is the stabiliser of `W`.
See more: clay-harmonic-analysis-trace-formula, §2.5, prose, cf. [Kl] §5.
Catalogue: nt-def-normalizer-p-n-r-of-the-boundary-component-d-n-r. -/
def standardParabolic : Subgroup (symplecticGroup (ι ⊕ κ) ℝ) where
  carrier := {g | ∀ x y, isotropicFlagLevel ι κ y < isotropicFlagLevel ι κ x →
    (g : Matrix _ _ ℝ) x y = 0}
  mul_mem' {g h} hg hh x y hxy := by
    simp only [Set.mem_ofPred_eq, Submonoid.coe_mul, Matrix.mul_apply] at *
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rcases lt_or_ge (isotropicFlagLevel ι κ z) (isotropicFlagLevel ι κ x) with h | h
    · rw [hg x z h, zero_mul]
    · rw [hh z y (lt_of_lt_of_le hxy h), mul_zero]
  one_mem' x y hxy := Matrix.one_apply_ne (by rintro rfl; exact lt_irrefl _ hxy)
  inv_mem' {g} hg x y hxy := by
    have h : (g : Matrix _ _ ℝ) (Sum.swap y) (Sum.swap x) = 0 := hg _ _ (by
      rcases x with (_ | _) | (_ | _) <;> rcases y with (_ | _) | (_ | _) <;>
        simp [isotropicFlagLevel] at hxy ⊢)
    show ((g⁻¹ : symplecticGroup (ι ⊕ κ) ℝ) : Matrix _ _ ℝ) x y = 0
    rw [SymplecticGroup.coe_inv]
    rcases x with x | x <;> rcases y with y | y <;> simp only [Sum.swap_inl, Sum.swap_inr] at h <;>
      simp [Matrix.mul_apply, J, Fintype.sum_sum_type, Matrix.one_apply, h]

/-- The Levi factor `L = P_{n,r} ∩ J P_{n,r} J⁻¹`, the block-diagonal `diag(A, B, A°)`, `A ∈ GL(κ)`
on `W`, `B ∈ Sp(2r, ℝ)` on `ι`-coordinates, `A° = (Aᵀ)⁻¹`: `L ≅ GL(n - r, ℝ) × Sp(2r, ℝ)`.
See more: clay-harmonic-analysis-trace-formula, §2.5, prose.
Catalogue: nt-def-explicit-levi-decomposition-p-n-r-lu. -/
def leviSubgroup : Subgroup (symplecticGroup (ι ⊕ κ) ℝ) :=
  standardParabolic ι κ ⊓
    (standardParabolic ι κ).map (MulAut.conj (⟨J (ι ⊕ κ) ℝ, SymplecticGroup.J_mem _ _⟩ :
      symplecticGroup (ι ⊕ κ) ℝ)).toMonoidHom

/-- The unipotent radical `U` of `P_{n,r}`: the kernel of `g ↦ (block-diagonal part of g)`, the
`g ∈ P_{n,r}` with identity diagonal blocks; its centre `≅ S_{n-r}(ℝ)`, and `P_{n,r} = L ⋉ U`.
See more: clay-harmonic-analysis-trace-formula, §2.5, prose.
Catalogue: nt-def-explicit-levi-decomposition-p-n-r-lu. -/
def unipotentRadical : Subgroup (symplecticGroup (ι ⊕ κ) ℝ) :=
  (MonoidHom.ker
    { toFun := fun g : standardParabolic ι κ ↦ Matrix.of fun x y ↦
        if isotropicFlagLevel ι κ x = isotropicFlagLevel ι κ y then
          ((g : symplecticGroup (ι ⊕ κ) ℝ) : Matrix _ _ ℝ) x y else 0
      map_one' := by ext x y; by_cases h : x = y <;> simp [h, Matrix.one_apply]
      map_mul' := fun g h ↦ by
        ext x y
        have hg := g.2; have hh := h.2
        simp only [standardParabolic, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk,
          Set.mem_ofPred_eq] at hg hh
        simp only [Matrix.of_apply, Subgroup.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
        split_ifs with hxy
        · refine Finset.sum_congr rfl fun z _ ↦ ?_
          rcases lt_trichotomy (isotropicFlagLevel ι κ z) (isotropicFlagLevel ι κ x) with h1|h1|h1
          · simp [hg x z h1, (ne_of_lt h1).symm]
          · simp [h1, hxy]
          · simp [hh z y (hxy ▸ h1)]
        · refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm
          split_ifs with h1 h2 <;> simp_all } :
    Subgroup (standardParabolic ι κ)).map (standardParabolic ι κ).subtype

end Matrix

/-- A *Harish-Chandra embedding* of a complex manifold `X` modelled on `E ≅ ℂ^m`, basepoint `o`:
a holomorphic open embedding onto a bounded symmetric domain, `o ↦ 0`, with circled image (stable
under `|z| = 1`); by H. Cartan this determines it up to `ℂ`-linear isomorphism.
See more: clay-harmonic-analysis-trace-formula, §2.3, prose.
Catalogue: nt-con-harish-chandra-embedding. -/
structure HarishChandraEmbedding (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (X : Type*) [TopologicalSpace X] [ChartedSpace E X] where
  /-- The embedding `X → E`. -/
  toFun : X → E
  /-- The basepoint `o` (the coset `K`). -/
  basepoint : X
  /-- The embedding is holomorphic. -/
  mdifferentiable : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) toFun
  /-- The embedding is an open embedding. -/
  isOpenEmbedding : Topology.IsOpenEmbedding toFun
  /-- The image is a bounded symmetric domain. -/
  isBoundedSymmetricDomain_range : IsBoundedSymmetricDomain (Set.range toFun)
  /-- The basepoint goes to the origin. -/
  map_basepoint : toFun basepoint = 0
  /-- The image is circled. -/
  smul_mem_range : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, z • toFun x ∈ Set.range toFun

/-- `F` is a *boundary component* of `D ⊆ E`: for a supporting real hyperplane `H = {ℓ = c}`
(meeting `D̄`, missing `D`), `F` is the interior of `F̄ = H ∩ D̄` in its affine span.
See more: clay-harmonic-analysis-trace-formula, §2.3, prose, citing [Sa1] III.8.11.
Catalogue: nt-def-boundary-component-of-a-bounded-symmetric-domain. -/
def IsBoundaryComponent {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (D F : Set E) : Prop :=
  ∃ (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), ℓ ≠ 0 ∧ Disjoint (ℓ ⁻¹' {c}) D ∧
    (ℓ ⁻¹' {c} ∩ closure D).Nonempty ∧ F = intrinsicInterior ℝ (ℓ ⁻¹' {c} ∩ closure D)

/-- `H ∩ GL_m(ℚ)` is Zariski dense in `H ⊆ GL_m(ℝ)`: a real polynomial in the matrix entries
that vanishes at every element of `H` with rational entries vanishes on all of `H`. For connected
algebraic `H` this density is discussed in Borel, AG.14.4.
See more: Clay notes on harmonic analysis and the trace formula, §2.3, prose.
Catalogue: nt-def-rational-boundary-component-2. -/
def Matrix.HasDenseRationalPoints {m : Type*} [Fintype m] [DecidableEq m]
    (H : Subgroup (GL m ℝ)) : Prop :=
  ∀ f : MvPolynomial (m × m) ℝ,
    (∀ h ∈ H, (∀ i j, (h : Matrix m m ℝ) i j ∈ Set.range ((↑) : ℚ → ℝ)) →
      MvPolynomial.eval (fun p ↦ (h : Matrix m m ℝ) p.1 p.2) f = 0) →
    ∀ h ∈ H, MvPolynomial.eval (fun p ↦ (h : Matrix m m ℝ) p.1 p.2) f = 0

/-- A *rational boundary component* of `D` for `G ⊆ GL_m(ℝ)` acting on `D̄`: a boundary component
`F` whose normaliser `N_G(F) = {g : g • F = F}` (`MulAction.stabilizer`) is rationally defined.
See more: clay-harmonic-analysis-trace-formula, §2.3, prose.
Catalogue: nt-def-rational-boundary-component-2. -/
def IsRationalBoundaryComponent {m : Type*} [Fintype m] [DecidableEq m] (G : Subgroup (GL m ℝ))
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (D : Set E)
    [MulAction G (closure D)] (F : Set E) : Prop :=
  IsBoundaryComponent D F ∧ Matrix.HasDenseRationalPoints
    ((MulAction.stabilizer G (((↑) : closure D → E) ⁻¹' F)).map G.subtype)
