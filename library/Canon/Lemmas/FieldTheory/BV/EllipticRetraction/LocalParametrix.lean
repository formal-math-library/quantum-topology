/-
Transposed maps of fields, smoothing maps and local parametrices of an operator on fields.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ProperFieldMap
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Integral

/-!
# Local parametrices of operators on fields

Two proper maps of fields are transposes of each other for a density when they are so on test
maps.  A smoothing map is the integral operator of a smooth kernel with compact support.  A local
parametrix of an operator `Q` over an open set `W` is a map `H` of degree `-1` with compact
support and a transpose, such that the remainder `1 - Q H - H Q` of the identity of the fields is
smoothing on arguments supported in `W` and off the diagonal everywhere.

## Main definitions

* `BVTheory.mulField`: multiplication of fields by a function.
* `BVTheory.IsTransposePair`: transposed proper maps.
* `BVTheory.IsSmoothingMap`: smoothing maps with compact support.
* `BVTheory.homotopyRemainder`: the remainder `1 - Q H - H Q`.
* `BVTheory.IsLocalParametrix`: local parametrices.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- Multiplication of the fields by a function, extended by zero on the complement of the
bundle. -/
def mulField (E : FieldBundle n M) (θ : M → ℝ) : FieldOp E :=
  fun u => θ • E.projectField u

/-- The value of the multiplication. -/
theorem mulField_apply (θ : M → ℝ) (u : M → Fin E.size → ℝ) (x : M) :
    mulField E θ u x = θ x • E.projectField u x := rfl

/-- What remains of the identity of the fields when the commutator of `Q` and `H` is taken
away. -/
def homotopyRemainder (Q H : FieldOp E) : FieldOp E :=
  fun u => E.projectField u - Q (H u) - H (Q u)

variable [MeasurableSpace M]

/-- Two proper maps that are transposes of each other on test maps, for the density `μ` and the
standard inner product. -/
structure IsTransposePair (μ : Measure M) (A B : FieldOp E) : Prop where
  /-- The first map is proper. -/
  left : IsProperFieldMap A
  /-- The second map is proper. -/
  right : IsProperFieldMap B
  /-- They are transposes on test maps. -/
  integral_eq : ∀ u v : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
    HasCompactSupport u → ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v → HasCompactSupport v →
      ∫ x, ∑ a, A u x a * v x a ∂μ = ∫ x, ∑ a, u x a * B v x a ∂μ

/-- A **smoothing map with compact support**: the integral operator for `μ` of a smooth kernel
with compact support and values in the endomorphisms of the bundle. -/
def IsSmoothingMap (μ : Measure M) (R : FieldOp E) : Prop :=
  ∃ K : M → M → Matrix (Fin E.size) (Fin E.size) ℝ,
    (∀ a b, ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun p : M × M => K p.1 p.2 a b) ∧
    (∃ C, IsCompact C ∧ ∀ x y, x ∉ C ∨ y ∉ C → K x y = 0) ∧
    (∀ x y, E.proj x * K x y * E.proj y = K x y) ∧
    ∀ u : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x a,
      R u x a = ∫ y, ∑ b, K x y a b * u y b ∂μ

/-- `H` is a **local parametrix** of `Q` over `W` with support in `U`: a map of degree `-1` with
a transpose and with inputs and values in a compact subset of `U`, whose remainder is smoothing
on arguments supported in `W` and between disjoint supports. -/
structure IsLocalParametrix (μ : Measure M) (Q : FieldOp E) (U W : Set M) (H : FieldOp E) :
    Prop where
  /-- It has a transpose. -/
  exists_transpose : ∃ H', IsTransposePair μ H H'
  /-- It lowers the degree by one. -/
  isHomogeneous : IsHomogeneousFieldMap (-1) H
  /-- It lives over a compact subset of `U`. -/
  exists_support : ∃ C ⊆ U, IsCompact C ∧
    (∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → (∀ y ∈ C, u =ᶠ[𝓝 y] 0) → H u = 0) ∧
    ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x ∉ C, H u x = 0
  /-- The remainder is smoothing on arguments supported in `W`. -/
  isSmoothingMap_mulField : ∀ θ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ →
    HasCompactSupport θ → tsupport θ ⊆ W →
      IsSmoothingMap μ (homotopyRemainder Q H ∘ mulField E θ : FieldOp E)
  /-- The remainder is smoothing between disjoint supports. -/
  isSmoothingMap_of_disjoint : ∀ θ₁ θ₂ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ₁ →
    HasCompactSupport θ₁ → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ₂ → HasCompactSupport θ₂ →
      Disjoint (tsupport θ₁) (tsupport θ₂) →
        IsSmoothingMap μ
          (mulField E θ₁ ∘ homotopyRemainder Q H ∘ mulField E θ₂ : FieldOp E)

/-- The transpose of a transpose. -/
theorem IsTransposePair.symm {μ : Measure M} {A B : FieldOp E} (h : IsTransposePair μ A B) :
    IsTransposePair μ B A :=
  ⟨h.right, h.left, fun u v hu huc hv hvc => by
    rw [integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => mul_comm _ _),
      ← h.integral_eq v u hv hvc hu huc]
    exact integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => mul_comm _ _)⟩

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]

omit [IsManifold (𝓡 n) ∞ M] [BorelSpace M] in
/-- The composites of transposed maps are transposed. -/
theorem IsTransposePair.comp {μ : Measure M} {A A' B B' : FieldOp E} (h : IsTransposePair μ A B)
    (h' : IsTransposePair μ A' B') : IsTransposePair μ (A ∘ A' : FieldOp E) (B' ∘ B : FieldOp E) :=
  ⟨h.left.comp h'.left, h'.right.comp h.right, fun u v hu huc hv hvc => by
    obtain ⟨C, hC, hout⟩ := h'.left.exists_output _ huc
    obtain ⟨C', hC', hout'⟩ := h.right.exists_output _ hvc
    exact (h.integral_eq _ v (h'.left.contMDiff_apply hu)
      (HasCompactSupport.intro hC fun x hx => hout u hu subset_rfl x hx) hv hvc).trans
        (h'.integral_eq u _ hu huc (h.right.contMDiff_apply hv)
          (HasCompactSupport.intro hC' fun x hx => hout' v hv subset_rfl x hx))⟩

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] [MeasurableSpace M] in
/-- A matrix product in components. -/
theorem matrix_mul_mul_apply {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N) :
    (A * B * C) a b = ∑ e, (∑ c, A a c * B c e) * C e b := by
  simp only [Matrix.mul_apply]

end BVTheory
