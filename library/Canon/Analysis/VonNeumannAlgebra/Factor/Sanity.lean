import Canon.Analysis.VonNeumannAlgebra.Factor
import Canon.Analysis.VonNeumannAlgebra.Factor.Widening.Agreement
import Canon.Lemmas.GroupTheory.FreeGroup.InfiniteConjugates
import Canon.Lemmas.VonNeumann.FactorTypes
import Canon.Lemmas.VonNeumann.Bicommutant
import Canon.Lemmas.VonNeumann.Separability
import Canon.Lemmas.VonNeumann.TypeIIOneTrace
import Canon.Subfactor.Factor.Sanity
import Canon.VonNeumann.Witnesses.FinitaryPermutations
import Mathlib.Algebra.Central.Defs

/-!
# Tests for factors, their types, and tracial states

Examples: all bounded operators on a Hilbert space (a factor of type I; on `ℂ²` with the
normalised trace), the scalar operators, finite-dimensional factors (type I), and the von Neumann
algebras of the free group on two letters and of the group of finitary permutations of `ℕ`, each on
the separable `ℓ²` space of the group (factors of type II₁, with the vector state at the identity as
tracial state).

Off the separable spaces: the algebra of the finitary permutations acting on `ℓ²` of the group
of all permutations of `ℕ`, a space that is not separable, is an infinite-dimensional factor with
a tracial state and is not of type II₁ in the sense of this file, although it is one in the sense
of `VonNeumannAlgebra.IsIIOneFactor`; no von Neumann algebra on `ℓ²(ι)` with `ι` uncountable is of
type II₁.

Non-examples: the diagonal operators on `ℂ²` (not a factor, hence of no type), all operators on
`ℂ²` and the scalars (neither of type II nor of type III), all operators on an
infinite-dimensional space (no tracial state), a functional on the diagonal operators that
vanishes on a nonzero projection (not a tracial state).

Properties: the centre in Mathlib's sense, and Mathlib's central algebras; the form of the
definition of a factor with closure under pointwise convergence; the agreement with
`VonNeumannAlgebra.IsFactorB`; the three types exclude each other and exhaust the factors on a
separable space; uniqueness of the tracial state of all operators on `ℂ²`; a tracial state is
faithful and makes every isometry unitary; the tracial states of a factor are the restrictions of
its traces in the sense of `VonNeumannAlgebra.IsTrace`; the factors of type II₁ are the
infinite-dimensional factors with a tracial state on a separable space, and they are the factors
on a separable space that satisfy `VonNeumannAlgebra.IsIIOneFactor`.

No factor of type III is exhibited: that one exists is a theorem of von Neumann which these
tests do not reach.
-/

namespace VonNeumannAlgebra

namespace FactorTypeSanity

universe u

open scoped InnerProductSpace ComplexOrder

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Factors -/

/-- The algebra of all bounded operators on a Hilbert space is a factor. -/
theorem isFactor_allOperators : (allOperators H).IsFactor :=
  ⟨inter_commutant_allOperators⟩

/-- The algebra `B(ℂ²)` of all `2 × 2` matrices is a factor. -/
theorem isFactor_allOperators_two : (allOperators (EuclideanSpace ℂ (Fin 2))).IsFactor :=
  isFactor_allOperators

/-- The scalar operators on `ℂ²` form a factor, although their commutant is not the scalars. -/
theorem isFactor_scalarOperators_two : (scalarOperators (EuclideanSpace ℂ (Fin 2))).IsFactor :=
  ⟨inter_commutant_scalarOperators⟩

/-- The diagonal `2 × 2` matrices do not form a factor: they are commutative and not scalar. -/
theorem not_isFactor_diagonal_two : ¬ (DiagonalOperators.diagonal (Fin 2)).IsFactor := fun h =>
  DiagonalOperators.inter_commutant_diagonal_ne (i := (0 : Fin 2)) (j := 1) (by decide)
    h.inter_commutant

/-- The notion agrees with `VonNeumannAlgebra.IsFactorB`: every central element is a scalar. -/
theorem isFactor_iff_isFactorB (M : VonNeumannAlgebra H) : M.IsFactor ↔ M.IsFactorB :=
  VonNeumannAlgebra.isFactor_iff_isFactorB

/-- A von Neumann algebra is a factor exactly when the centre of the algebra, in Mathlib's sense,
consists of the scalars only. -/
theorem isFactor_iff_center_eq_bot (M : VonNeumannAlgebra H) :
    M.IsFactor ↔ Subalgebra.center ℂ M.toStarSubalgebra = ⊥ :=
  VonNeumannAlgebra.isFactor_iff_isFactorB.trans (FactorSanity.isFactor_iff_center_eq_bot M)

/-- A von Neumann algebra is a factor exactly when it is, in Mathlib's sense, a central algebra
over the complex numbers. -/
theorem isFactor_iff_isCentral (M : VonNeumannAlgebra H) :
    M.IsFactor ↔ Algebra.IsCentral ℂ M.toStarSubalgebra :=
  (isFactor_iff_center_eq_bot M).trans ⟨fun h => ⟨h.le⟩, fun h => eq_bot_iff.2 h.out⟩

/-- A von Neumann algebra is a factor exactly when its commutant is. -/
theorem isFactor_commutant_iff (M : VonNeumannAlgebra H) : M.commutant.IsFactor ↔ M.IsFactor :=
  VonNeumannAlgebra.isFactor_commutant_iff

/-- The definition in the form of the source. A unital `*`-subalgebra `S` of the bounded
operators is the algebra of a factor exactly when it is closed for pointwise convergence (an
operator that elements of `S` approximate on every finite set of vectors lies in `S`) and its
centre consists of the scalar operators. -/
theorem exists_isFactor_iff (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (∃ M : VonNeumannAlgebra H, M.toStarSubalgebra = S ∧ M.IsFactor) ↔
      (∀ x : H →L[ℂ] H, (∀ (s : Finset H) (ε : ℝ), 0 < ε → ∃ a ∈ S, ∀ ξ ∈ s, ‖x ξ - a ξ‖ < ε) →
        x ∈ S) ∧
      ∀ z ∈ S, (∀ a ∈ S, a * z = z * a) → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H) := by
  classical
  constructor
  · rintro ⟨M, rfl, hM⟩
    refine ⟨fun x hx => ?_, fun z hz hc => ?_⟩
    · have h1 : x ∈ Set.centralizer (Set.centralizer (M.toStarSubalgebra : Set (H →L[ℂ] H))) := by
        rw [Bicommutant.mem_centralizer_centralizer_iff_forall_exists]
        intro ξ₁ ξ₂ ε hε
        obtain ⟨a, ha, h⟩ := hx {ξ₁, ξ₂} ε hε
        exact ⟨a, ha, h ξ₁ (by simp), h ξ₂ (by simp)⟩
      have h2 : x ∈ (M : Set (H →L[ℂ] H)) := by
        rw [← M.centralizer_centralizer]
        exact h1
      exact h2
    · exact VonNeumannAlgebra.isFactor_iff_isFactorB.1 hM z hz
        (mem_commutant_iff.2 fun a ha => hc a ha)
  · rintro ⟨hcl, hcen⟩
    have hS : Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) = S := by
      refine Set.Subset.antisymm (fun x hx => hcl x fun s ε hε => ?_)
        Set.subset_centralizer_centralizer
      obtain ⟨a, ha, h⟩ := Bicommutant.exists_forall_norm_apply_sub_lt s S hx
        (fun ξ : s => (ξ : H)) hε
      exact ⟨a, ha, fun ξ hξ => h ⟨ξ, hξ⟩⟩
    refine ⟨⟨S, hS⟩, rfl, VonNeumannAlgebra.isFactor_iff_isFactorB.2 fun z hz hz' => ?_⟩
    exact hcen z hz fun a ha => mem_commutant_iff.1 hz' a ha

/-- In a factor a projection that commutes with the whole algebra is `0` or `1`. -/
theorem IsFactor.eq_zero_or_eq_one {M : VonNeumannAlgebra H} (hM : M.IsFactor)
    {p : H →L[ℂ] H} (hp : p ∈ M) (hp' : p ∈ M.commutant) (hpp : p * p = p) : p = 0 ∨ p = 1 :=
  FactorSanity.IsFactorB.eq_zero_or_eq_one (VonNeumannAlgebra.isFactor_iff_isFactorB.1 hM) hp
    hp' hpp

/-- The group von Neumann algebra of a nontrivial commutative group is not a factor. -/
theorem not_isFactor_groupVN_of_comm {A : Type u} [CommGroup A] [Nontrivial A] :
    ¬ (GroupVonNeumann.groupVN (⊤ : Subgroup A)).IsFactor := fun h =>
  GroupVonNeumann.not_isFactor_groupVN_top_of_comm (VonNeumannAlgebra.isFactor_iff_isFactorB.1 h)

/-! ### Factors of type I -/

/-- The algebra of all bounded operators on a Hilbert space is a factor of type I. -/
theorem isTypeI_allOperators : (allOperators H).IsTypeI :=
  VonNeumannAlgebra.isTypeI_allOperators

/-- The algebra of all bounded operators on `ℓ²` is a factor of type I: the space `K` of the
definition may be infinite-dimensional. -/
theorem isTypeI_allOperators_l2 : (allOperators (lp (fun _ : ℕ => ℂ) 2)).IsTypeI :=
  VonNeumannAlgebra.isTypeI_allOperators

/-- A finite-dimensional factor is of type I. -/
theorem isTypeI_of_finiteDimensional (M : VonNeumannAlgebra H)
    [FiniteDimensional ℂ M.toStarSubalgebra] (hM : M.IsFactor) : M.IsTypeI :=
  VonNeumannAlgebra.isTypeI_of_finiteDimensional hM

/-- The scalar operators on `ℂ²` form a factor of type I: they are isomorphic to the operators
on a line, although they are not all the operators on `ℂ²`. -/
theorem isTypeI_scalarOperators_two : (scalarOperators (EuclideanSpace ℂ (Fin 2))).IsTypeI :=
  VonNeumannAlgebra.isTypeI_of_coe_eq_range_algebraMap coe_scalarOperators

/-- The Hilbert space `K` of the definition may be taken in any universe. -/
theorem isTypeI_iff_exists_starAlgEquiv (M : VonNeumannAlgebra H) :
    M.IsTypeI ↔ M.IsFactor ∧ ∃ (K : Type (max u 1)) (_ : NormedAddCommGroup K)
      (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K),
        Nonempty (M.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :=
  VonNeumannAlgebra.isTypeI_iff_exists_starAlgEquiv.{u, 1} M

/-- The diagonal `2 × 2` matrices are not of type I: they are not a factor. -/
theorem not_isTypeI_diagonal_two : ¬ (DiagonalOperators.diagonal (Fin 2)).IsTypeI := fun h =>
  not_isFactor_diagonal_two h.1

/-! ### Factors of type III -/

/-- A factor of type I is not of type III. -/
theorem IsTypeI.not_isTypeIII [TopologicalSpace.SeparableSpace H] {M : VonNeumannAlgebra H}
    (h : M.IsTypeI) : ¬ M.IsTypeIII :=
  VonNeumannAlgebra.IsTypeI.not_isTypeIII h

/-- The algebra of all bounded operators on a Hilbert space is not of type III. -/
theorem not_isTypeIII_allOperators [TopologicalSpace.SeparableSpace H] :
    ¬ (allOperators H).IsTypeIII :=
  VonNeumannAlgebra.isTypeI_allOperators.not_isTypeIII

/-- The algebra `B(ℂ²)` is not of type III: the projection onto a line is not the range
projection of an isometry. -/
theorem not_isTypeIII_allOperators_two :
    ¬ (allOperators (EuclideanSpace ℂ (Fin 2))).IsTypeIII :=
  not_isTypeIII_allOperators

/-- The scalar operators on `ℂ²` are not of type III, although their only nonzero projection
is the identity. -/
theorem not_isTypeIII_scalarOperators_two :
    ¬ (scalarOperators (EuclideanSpace ℂ (Fin 2))).IsTypeIII :=
  isTypeI_scalarOperators_two.not_isTypeIII

/-- A factor of type III contains an isometry that is not unitary. -/
theorem IsTypeIII.exists_isometry [TopologicalSpace.SeparableSpace H] {M : VonNeumannAlgebra H}
    (h : M.IsTypeIII) : ∃ v ∈ M, star v * v = 1 ∧ v * star v ≠ 1 :=
  VonNeumannAlgebra.IsTypeIII.exists_isometry h

/-- A factor of type III has no tracial state. -/
theorem IsTypeIII.not_isTracialState [TopologicalSpace.SeparableSpace H]
    {M : VonNeumannAlgebra H} (h : M.IsTypeIII) (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) :
    ¬ M.IsTracialState τ :=
  VonNeumannAlgebra.IsTypeIII.not_isTracialState h τ

/-- A factor of type III is infinite-dimensional. -/
theorem IsTypeIII.not_finiteDimensional [TopologicalSpace.SeparableSpace H]
    {M : VonNeumannAlgebra H} (h : M.IsTypeIII) : ¬ FiniteDimensional ℂ M.toStarSubalgebra :=
  VonNeumannAlgebra.IsTypeIII.not_finiteDimensional h

/-! ### Factors of type II -/

/-- Every factor on a separable Hilbert space is of exactly one of the types I, II and III. -/
theorem isTypeI_or_isTypeII_or_isTypeIII [TopologicalSpace.SeparableSpace H]
    {M : VonNeumannAlgebra H} (hM : M.IsFactor) :
    (M.IsTypeI ∧ ¬ M.IsTypeII ∧ ¬ M.IsTypeIII) ∨ (¬ M.IsTypeI ∧ M.IsTypeII ∧ ¬ M.IsTypeIII) ∨
      (¬ M.IsTypeI ∧ ¬ M.IsTypeII ∧ M.IsTypeIII) := by
  by_cases hI : M.IsTypeI
  · exact Or.inl ⟨hI, fun h => h.2.1 hI, hI.not_isTypeIII⟩
  · by_cases hIII : M.IsTypeIII
    · exact Or.inr (Or.inr ⟨hI, fun h => h.2.2 hIII, hIII⟩)
    · exact Or.inr (Or.inl ⟨hI, ⟨hM, hI, hIII⟩, hIII⟩)

/-- The definition of type II with the condition on the projections spelled out, as in the
source: a factor not isomorphic to all operators on a Hilbert space in which some nonzero
projection is not the range projection of an isometry. -/
theorem isTypeII_iff [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H) :
    M.IsTypeII ↔ M.IsFactor ∧ ¬ M.IsTypeI ∧
      ¬ ∀ e ∈ M, IsStarProjection e → e ≠ 0 → ∃ v ∈ M, star v * v = 1 ∧ v * star v = e :=
  VonNeumannAlgebra.isTypeII_iff

/-- The algebra of all bounded operators on a Hilbert space is not of type II. -/
theorem not_isTypeII_allOperators [TopologicalSpace.SeparableSpace H] :
    ¬ (allOperators H).IsTypeII := fun h =>
  h.2.1 VonNeumannAlgebra.isTypeI_allOperators

/-- The algebra `B(ℂ²)` is not of type II. -/
theorem not_isTypeII_allOperators_two :
    ¬ (allOperators (EuclideanSpace ℂ (Fin 2))).IsTypeII :=
  not_isTypeII_allOperators

/-- The diagonal `2 × 2` matrices are not of type II: they are not a factor. -/
theorem not_isTypeII_diagonal_two : ¬ (DiagonalOperators.diagonal (Fin 2)).IsTypeII := fun h =>
  not_isFactor_diagonal_two h.1

/-- A finite-dimensional von Neumann algebra is not of type II. -/
theorem not_isTypeII_of_finiteDimensional [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) [FiniteDimensional ℂ M.toStarSubalgebra] : ¬ M.IsTypeII := fun h =>
  h.2.1 (VonNeumannAlgebra.isTypeI_of_finiteDimensional h.1)

/-! ### Tracial states -/

/-- The normalised trace `T ↦ (T₁₁ + T₂₂) / 2` is a tracial state on `B(ℂ²)`. -/
theorem exists_isTracialState_allOperators_two :
    ∃ τ : (allOperators (EuclideanSpace ℂ (Fin 2))).toStarSubalgebra →ₗ[ℂ] ℂ,
      (allOperators (EuclideanSpace ℂ (Fin 2))).IsTracialState τ ∧
      ∀ T : (allOperators (EuclideanSpace ℂ (Fin 2))).toStarSubalgebra,
        τ T = (⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
            (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
              (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))⟫_ℂ +
          ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ),
            (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
              (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))⟫_ℂ) / 2 := by
  obtain ⟨τ, hτ, hval⟩ := exists_isTracialState_orthonormalBasis
    (EuclideanSpace.basisFun (Fin 2) ℂ) (allOperators (EuclideanSpace ℂ (Fin 2)))
  refine ⟨τ, hτ, fun T => ?_⟩
  rw [hval, Fin.sum_univ_two, Fintype.card_fin, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_apply]
  norm_num

/-- The normalised trace is the only tracial state on `B(ℂ²)`: every tracial state takes the
value `(T₁₁ + T₂₂) / 2` at `T`. -/
theorem IsTracialState.apply_allOperators_two
    {τ : (allOperators (EuclideanSpace ℂ (Fin 2))).toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : (allOperators (EuclideanSpace ℂ (Fin 2))).IsTracialState τ)
    (T : (allOperators (EuclideanSpace ℂ (Fin 2))).toStarSubalgebra) :
    τ T = (⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
        (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))⟫_ℂ +
      ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ),
        (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))⟫_ℂ) / 2 := by
  rw [hτ.apply_eq_sum_inner_div_card (EuclideanSpace.basisFun (Fin 2) ℂ) T, Fin.sum_univ_two,
    Fintype.card_fin, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
  norm_num

/-- On a finite-dimensional Hilbert space of positive dimension the average of the diagonal
coefficients in an orthonormal basis is a tracial state on every von Neumann algebra. -/
theorem exists_isTracialState_of_orthonormalBasis {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℂ H) (M : VonNeumannAlgebra H) :
    ∃ τ : M.toStarSubalgebra →ₗ[ℂ] ℂ, M.IsTracialState τ ∧ ∀ x : M.toStarSubalgebra,
      τ x = (∑ i, ⟪b i, (x : H →L[ℂ] H) (b i)⟫_ℂ) / (Fintype.card ι : ℂ) :=
  exists_isTracialState_orthonormalBasis b M

/-- A tracial state on the diagonal `2 × 2` matrices does not vanish on the projection onto the
first coordinate: a functional such as `x ↦ x₂₂`, which does, is not a tracial state. -/
theorem IsTracialState.apply_coordProj_ne_zero
    {τ : (DiagonalOperators.diagonal (Fin 2)).toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : (DiagonalOperators.diagonal (Fin 2)).IsTracialState τ) :
    τ ⟨DiagonalOperators.coordProj (Fin 2) 0, DiagonalOperators.coordProj_mem_diagonal 0⟩ ≠ 0 := by
  have hp : 0 < DiagonalOperators.coordProj (Fin 2) 0 :=
    DiagonalOperators.coordProj_pos (0 : Fin 2)
  exact (hτ.pos ⟨DiagonalOperators.coordProj (Fin 2) 0,
    DiagonalOperators.coordProj_mem_diagonal 0⟩ hp).ne'

/-- The algebra of all bounded operators on an infinite-dimensional Hilbert space has no
tracial state. -/
theorem not_isTracialState_allOperators (hH : ¬ FiniteDimensional ℂ H)
    (τ : (allOperators H).toStarSubalgebra →ₗ[ℂ] ℂ) : ¬ (allOperators H).IsTracialState τ :=
  VonNeumannAlgebra.not_isTracialState_allOperators hH τ

/-- A tracial state takes the same value on `a * b` and on `b * a`. -/
theorem IsTracialState.map_mul_comm {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : M.IsTracialState τ) (a b : M.toStarSubalgebra) : τ (a * b) = τ (b * a) :=
  VonNeumannAlgebra.IsTracialState.map_mul_comm hτ a b

/-- A tracial state is nonnegative on positive operators. -/
theorem IsTracialState.nonneg {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : M.IsTracialState τ) {a : M.toStarSubalgebra} (ha : 0 ≤ (a : H →L[ℂ] H)) : 0 ≤ τ a :=
  VonNeumannAlgebra.IsTracialState.nonneg hτ ha

/-- A tracial state is faithful: it vanishes on `star x * x` only for `x = 0`. -/
theorem IsTracialState.eq_zero_of_star_mul_self {M : VonNeumannAlgebra H}
    {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ} (hτ : M.IsTracialState τ) {x : M.toStarSubalgebra}
    (h : τ (star x * x) = 0) : x = 0 :=
  VonNeumannAlgebra.IsTracialState.eq_zero_of_star_mul_self hτ h

/-- With a tracial state every isometry of the algebra is unitary. -/
theorem IsTracialState.mul_star_eq_one {M : VonNeumannAlgebra H}
    {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ} (hτ : M.IsTracialState τ) {v : M.toStarSubalgebra}
    (hv : star v * v = 1) : v * star v = 1 :=
  VonNeumannAlgebra.IsTracialState.mul_star_eq_one hτ hv

/-- A tracial state is continuous for the weak operator topology: if the matrix coefficients
`⟪η, x i ξ⟫` of a family `x i` of elements of `M` converge to those of `y`, then `τ (x i)`
converges to `τ y`. -/
theorem IsTracialState.tendsto {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : M.IsTracialState τ) {ι : Type*} {l : Filter ι} {x : ι → M.toStarSubalgebra}
    {y : M.toStarSubalgebra}
    (h : ∀ ξ η : H, Filter.Tendsto (fun i => ⟪η, (x i : H →L[ℂ] H) ξ⟫_ℂ) l
      (nhds ⟪η, (y : H →L[ℂ] H) ξ⟫_ℂ)) :
    Filter.Tendsto (fun i => τ (x i)) l (nhds (τ y)) :=
  VonNeumannAlgebra.IsTracialState.tendsto hτ h

/-- A tracial state on the diagonal operators of `ℓ²` is countably additive on the coordinate
projections: its values on them add up to `1`. A state that vanishes on all of them, such as a
limit of the diagonal entries along a free ultrafilter, is therefore excluded by the continuity
clause. -/
theorem IsTracialState.hasSum_coordProj
    {τ : (DiagonalOperators.diagonal ℕ).toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : (DiagonalOperators.diagonal ℕ).IsTracialState τ) :
    HasSum (fun n : ℕ => τ ⟨DiagonalOperators.coordProj ℕ n,
      DiagonalOperators.coordProj_mem_diagonal n⟩) 1 := by
  have h1 := hτ.tendsto (l := Filter.atTop)
    (x := fun s : Finset ℕ => ∑ n ∈ s, (⟨DiagonalOperators.coordProj ℕ n,
      DiagonalOperators.coordProj_mem_diagonal n⟩ :
        (DiagonalOperators.diagonal ℕ).toStarSubalgebra))
    (y := 1) (fun ξ η => by
      have h2 : HasSum (fun n : ℕ => ⟪η n, ξ n⟫_ℂ) ⟪η, ξ⟫_ℂ := lp.hasSum_inner η ξ
      have h3 : ∀ s : Finset ℕ, ⟪η, ((∑ n ∈ s, (⟨DiagonalOperators.coordProj ℕ n,
          DiagonalOperators.coordProj_mem_diagonal n⟩ :
            (DiagonalOperators.diagonal ℕ).toStarSubalgebra) :
            (DiagonalOperators.diagonal ℕ).toStarSubalgebra) :
            lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) ξ⟫_ℂ =
          ∑ n ∈ s, ⟪η n, ξ n⟫_ℂ := by
        intro s
        rw [AddSubmonoidClass.coe_finsetSum, sum_apply, inner_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [DiagonalOperators.coordProj_apply, inner_smul_right, lp.inner_single_right]
        simp
      simp only [h3]
      exact h2)
  rw [hτ.map_one] at h1
  simp only [map_sum] at h1
  exact h1

/-- For a functional given by finitely many vectors, the notion agrees with
`VonNeumannAlgebra.IsTrace`. -/
theorem isTracialState_vectorFunctional_iff_isTrace (M : VonNeumannAlgebra H) (n : ℕ)
    (ξ : ℕ → H) :
    M.IsTracialState (vectorFunctional M (Finset.range n) ξ) ↔
      M.IsTrace fun x => ∑ i ∈ Finset.range n, ⟪ξ i, x (ξ i)⟫_ℂ :=
  isTracialState_vectorFunctional_range_iff n ξ

/-- Every tracial state is the restriction of a trace in the sense of
`VonNeumannAlgebra.IsTrace`. -/
theorem IsTracialState.exists_isTrace {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : M.IsTracialState τ) :
    ∃ τ' : (H →L[ℂ] H) → ℂ, M.IsTrace τ' ∧ ∀ x : M.toStarSubalgebra, τ' x = τ x :=
  VonNeumannAlgebra.IsTracialState.exists_isTrace hτ

/-- On a factor every trace in the sense of `VonNeumannAlgebra.IsTrace` restricts to a tracial
state. -/
theorem IsFactor.exists_isTracialState_of_isTrace {M : VonNeumannAlgebra H} (hM : M.IsFactor)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) :
    ∃ τ' : M.toStarSubalgebra →ₗ[ℂ] ℂ, M.IsTracialState τ' ∧
      ∀ x : M.toStarSubalgebra, τ' x = τ x :=
  (VonNeumannAlgebra.isFactor_iff_isFactorB.1 hM).exists_isTracialState_of_isTrace hτ

/-! ### Factors of type II₁ -/

/-- The factors of type II₁ are the infinite-dimensional factors with a tracial state on a
separable Hilbert space. -/
theorem isTypeIIOne_iff (M : VonNeumannAlgebra H) :
    M.IsTypeIIOne ↔ TopologicalSpace.SeparableSpace H ∧ M.IsFactor ∧
      ¬ FiniteDimensional ℂ M.toStarSubalgebra ∧
      ∃ τ : M.toStarSubalgebra →ₗ[ℂ] ℂ, M.IsTracialState τ :=
  VonNeumannAlgebra.isTypeIIOne_iff

/-- The definition in the form of the source: on a separable Hilbert space the factors of type
II₁ are the factors of type II that carry a tracial state. -/
theorem isTypeIIOne_iff_isTypeII [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H) :
    M.IsTypeIIOne ↔ M.IsTypeII ∧ ∃ τ : M.toStarSubalgebra →ₗ[ℂ] ℂ, M.IsTracialState τ :=
  VonNeumannAlgebra.isTypeIIOne_iff_isTypeII

/-- The notion agrees with `VonNeumannAlgebra.IsIIOneFactor` on separable Hilbert spaces: the
factors of type II₁ are the infinite-dimensional factors with a trace that act on a separable
space. -/
theorem isTypeIIOne_iff_isIIOneFactor (M : VonNeumannAlgebra H) :
    M.IsTypeIIOne ↔ TopologicalSpace.SeparableSpace H ∧ M.IsIIOneFactor :=
  VonNeumannAlgebra.isTypeIIOne_iff_separableSpace_and_isIIOneFactor

/-- The algebra of all bounded operators on a Hilbert space is not of type II₁. -/
theorem not_isTypeIIOne_allOperators : ¬ (allOperators H).IsTypeIIOne := fun h =>
  h.2.elim fun _ hτ => (VonNeumannAlgebra.isTypeIIOne_iff.1 h).2.2.1
    (VonNeumannAlgebra.isTypeI_allOperators.finiteDimensional_of_isTracialState hτ)

/-- The algebra `B(ℂ²)` is a factor with a tracial state, but it is not of type II₁. -/
theorem not_isTypeIIOne_allOperators_two :
    ¬ (allOperators (EuclideanSpace ℂ (Fin 2))).IsTypeIIOne :=
  not_isTypeIIOne_allOperators

/-- In a factor of type II₁ every isometry is unitary. -/
theorem IsTypeIIOne.mul_star_eq_one {M : VonNeumannAlgebra H} (hM : M.IsTypeIIOne)
    {v : M.toStarSubalgebra} (hv : star v * v = 1) : v * star v = 1 := by
  obtain ⟨-, τ, hτ⟩ := hM
  exact hτ.mul_star_eq_one hv

/-- A factor of type II₁ acts on a separable Hilbert space. -/
theorem IsTypeIIOne.separableSpace {M : VonNeumannAlgebra H} (hM : M.IsTypeIIOne) :
    TopologicalSpace.SeparableSpace H :=
  VonNeumannAlgebra.IsTypeIIOne.separableSpace hM

/-- On the Hilbert space `ℓ²(ι)` over an uncountable index set, which is not separable, no von
Neumann algebra is of type II₁. -/
theorem not_isTypeIIOne_of_uncountable (ι : Type) [Uncountable ι]
    (M : VonNeumannAlgebra (lp (fun _ : ι => ℂ) 2)) : ¬ M.IsTypeIIOne := fun h =>
  OperatorSeparability.not_separableSpace_lp ι (VonNeumannAlgebra.IsTypeIIOne.separableSpace h)

section GroupExample

open GroupVonNeumann

/-- The von Neumann algebra of a nontrivial subgroup of a countable group, all of whose
nontrivial conjugacy classes are infinite, is a factor of type II₁; the vector state at the
identity is a tracial state. -/
theorem isTypeIIOne_groupVN {G : Type u} [Group G] [Countable G] (Λ : Subgroup G)
    (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g ∈ Λ, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    (groupVN Λ).IsTypeIIOne := by
  obtain ⟨hF, hinf, -⟩ := isIIOneFactor_groupVN Λ hne hICC
  obtain ⟨τ, hτ, -⟩ := exists_isTracialState_of_traceVector (M := groupVN Λ) (delta 1)
    (norm_delta 1)
    (fun x hx y hy => groupTrace_mul_comm (mul_rightRegular_of_mem_groupVN hx)
      (mul_rightRegular_of_mem_groupVN hy))
    (fun x hx h0 => eq_zero_of_comm_of_apply_delta_one (mul_rightRegular_of_mem_groupVN hx) h0)
  exact VonNeumannAlgebra.isTypeIIOne_iff.2
    ⟨inferInstance, VonNeumannAlgebra.isFactor_iff_isFactorB.2 hF, hinf, τ, hτ⟩

/-- The vector state at the identity is a tracial state on the von Neumann algebra of a
group. -/
theorem exists_isTracialState_groupVN {G : Type u} [Group G] (Λ : Subgroup G) :
    ∃ τ : (groupVN Λ).toStarSubalgebra →ₗ[ℂ] ℂ, (groupVN Λ).IsTracialState τ ∧
      ∀ x : (groupVN Λ).toStarSubalgebra,
        τ x = ⟪(delta 1 : GroupL2 G), (x : GroupL2 G →L[ℂ] GroupL2 G) (delta 1)⟫_ℂ :=
  exists_isTracialState_of_traceVector (M := groupVN Λ) (delta 1) (norm_delta 1)
    (fun _ hx _ hy => groupTrace_mul_comm (mul_rightRegular_of_mem_groupVN hx)
      (mul_rightRegular_of_mem_groupVN hy))
    (fun _ hx h0 => eq_zero_of_comm_of_apply_delta_one (mul_rightRegular_of_mem_groupVN hx) h0)

/-- The group of finitary permutations of `ℕ` is countable, so its `ℓ²` space is separable. -/
instance countable_finitaryPerm : Countable finitaryPerm := by
  have h : (finitaryPerm : Set (Equiv.Perm ℕ)).Countable := by
    rw [coe_finitaryPerm]
    exact Set.countable_iUnion fun n => (Set.finite_coe_iff.mp (finite_permBelow n)).countable
  exact h.to_subtype

/-- The von Neumann algebra of the group of finitary permutations of `ℕ`, which acts on the
separable Hilbert space `ℓ²` of that group, is a factor of type II₁. -/
theorem isTypeIIOne_groupVN_finitaryPerm : (groupVN (⊤ : Subgroup finitaryPerm)).IsTypeIIOne := by
  refine isTypeIIOne_groupVN ⊤
    ⟨⟨Equiv.swap 0 1, swap_mem_finitaryPerm 0 1⟩, Subgroup.mem_top _, fun h => ?_⟩
    fun g _ hg => ?_
  · have h1 := congrArg (fun τ : finitaryPerm => (τ : Equiv.Perm ℕ) 0) h
    simp at h1
  · have hg' : (g : Equiv.Perm ℕ) ≠ 1 := fun h => hg (Subtype.ext h)
    refine Set.Infinite.of_image (Subtype.val : finitaryPerm → Equiv.Perm ℕ)
      ((finitaryPerm_conjClass_infinite (g : Equiv.Perm ℕ) hg').mono ?_)
    rintro _ ⟨ρ, hρ, rfl⟩
    exact ⟨⟨ρ, hρ⟩ * g * (⟨ρ, hρ⟩ : finitaryPerm)⁻¹, ⟨⟨ρ, hρ⟩, Subgroup.mem_top _, rfl⟩, rfl⟩

/-- The von Neumann algebra of the group of finitary permutations of `ℕ`, which acts on a
separable Hilbert space, is a factor of type II. -/
theorem isTypeII_groupVN_finitaryPerm : (groupVN (⊤ : Subgroup finitaryPerm)).IsTypeII :=
  isTypeIIOne_groupVN_finitaryPerm.isTypeII

/-- The von Neumann algebra of the group of finitary permutations of `ℕ` is a factor that is
neither of type I nor of type III. -/
theorem not_isTypeI_groupVN_finitaryPerm :
    (groupVN (⊤ : Subgroup finitaryPerm)).IsFactor ∧
      ¬ (groupVN (⊤ : Subgroup finitaryPerm)).IsTypeI ∧
      ¬ (groupVN (⊤ : Subgroup finitaryPerm)).IsTypeIII :=
  isTypeII_groupVN_finitaryPerm

/-- The von Neumann algebra of the free group on two letters, acting on `ℓ²` of that group, is a
factor: every conjugacy class other than that of the identity is infinite. -/
theorem isFactor_groupVN_freeGroup :
    (groupVN (⊤ : Subgroup (FreeGroup (Fin 2)))).IsFactor :=
  VonNeumannAlgebra.isFactor_iff_isFactorB.2
    (isFactor_groupVN_top_iff.2 fun _ => FreeGroup.infinite_conj)

/-- The von Neumann algebra of the free group on two letters is a factor of type II₁. -/
theorem isTypeIIOne_groupVN_freeGroup :
    (groupVN (⊤ : Subgroup (FreeGroup (Fin 2)))).IsTypeIIOne := by
  have : Countable (FreeGroup (Fin 2)) := FreeGroup.toWord_injective.countable
  refine isTypeIIOne_groupVN ⊤ ⟨FreeGroup.of 0, Subgroup.mem_top _, FreeGroup.of_ne_one 0⟩
    fun g _ hg => (FreeGroup.infinite_conj hg).mono ?_
  rintro k ⟨h, hh⟩
  exact ⟨h, Subgroup.mem_top h, hh⟩

/-- The Hilbert space `ℓ²` of the group of all permutations of `ℕ` is not separable. -/
theorem not_separableSpace_groupL2_perm :
    ¬ TopologicalSpace.SeparableSpace (GroupL2 (Equiv.Perm ℕ)) := by
  have h : Uncountable (Equiv.Perm ℕ) := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_perm_eq_self_power, Cardinal.mk_nat,
      Cardinal.aleph0_power_aleph0]
    exact Cardinal.cantor _
  exact OperatorSeparability.not_separableSpace_lp _

/-- Off the separable spaces. The algebra generated by the finitary permutations of `ℕ` on `ℓ²`
of the group of all permutations is an infinite-dimensional factor with a tracial state, like a
factor of type II₁, but that space is not separable, and the algebra is not of type II₁. -/
theorem not_isTypeIIOne_groupVN_finitaryPerm :
    (groupVN finitaryPerm).IsFactor ∧
      ¬ FiniteDimensional ℂ (groupVN finitaryPerm).toStarSubalgebra ∧
      (∃ τ : (groupVN finitaryPerm).toStarSubalgebra →ₗ[ℂ] ℂ,
        (groupVN finitaryPerm).IsTracialState τ) ∧
      ¬ (groupVN finitaryPerm).IsTypeIIOne := by
  obtain ⟨hF, hinf, -⟩ := isIIOneFactor_groupVN_finitaryPerm
  obtain ⟨τ, hτ, -⟩ := exists_isTracialState_groupVN finitaryPerm
  exact ⟨VonNeumannAlgebra.isFactor_iff_isFactorB.2 hF, hinf, ⟨τ, hτ⟩, fun h =>
    not_separableSpace_groupL2_perm (VonNeumannAlgebra.IsTypeIIOne.separableSpace h)⟩

/-- Off the separable spaces the notion is narrower than `VonNeumannAlgebra.IsIIOneFactor`: the
algebra generated by the finitary permutations of `ℕ` on `ℓ²` of the group of all permutations
satisfies the latter and is not of type II₁. -/
theorem isIIOneFactor_and_not_isTypeIIOne_groupVN_finitaryPerm :
    (groupVN finitaryPerm).IsIIOneFactor ∧ ¬ (groupVN finitaryPerm).IsTypeIIOne :=
  ⟨isIIOneFactor_groupVN_finitaryPerm, not_isTypeIIOne_groupVN_finitaryPerm.2.2.2⟩

end GroupExample

end FactorTypeSanity

end VonNeumannAlgebra
