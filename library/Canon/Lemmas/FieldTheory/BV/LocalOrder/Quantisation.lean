/-
Quantisations of an interaction, and their observables.
-/
import Canon.FieldTheory.BV.QuantumObservables

/-!
# Quantisations of an interaction

The quantisations of a classical theory see its interaction in the classical limit alone.  Here the
interaction is any sequence `S` of functionals on the fields of a theory, so that nothing is asked
of the order of the operators that make it.  The names are those of the quantisations of a theory.

## Main definitions

* `BVTheory.QuantisationOf`: BV quantisations of an interaction.
* `BVTheory.QuantisationOf.IsObservable`, `BVTheory.QuantisationOf.IsObservableDifferential`,
  `BVTheory.QuantisationOf.IsObservableProduct`, `BVTheory.QuantisationOf.IsClassicalLimit`,
  `BVTheory.QuantisationOf.observablesDual`: their observables.
* `BVTheory.ClassicalTheory.IsDifferentialFor`: the differential `Q + {S, -}`.

## Main results

* `BVTheory.Quantisation.toQuantisationOf`, `BVTheory.QuantisationOf.exists_toQuantisationOf_eq`:
  for the interaction of the theory these are its quantisations.
* `BVTheory.Quantisation.isObservable_eq`: the observables are the same.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter
open TopologicalSpace (Opens)

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M]

/-- `O'` is the differential `Q O + {S, O}` of `O` for the interaction `S`. -/
def ClassicalTheory.IsDifferentialFor (T : ClassicalTheory n M) (S O O' : Jet T.bundle) : Prop :=
  ∀ (m : ℕ) (w : Kernel T.bundle m), IsTestKernel w →
    O' m w = opDerivation T.differential (O m) w +
      bracketId T.density T.coevaluation S O m w

variable {T : ClassicalTheory n M}

/-- A **BV quantisation of the interaction `S`** of the fields of `T`: effective interactions, one
for each parametrix, that are related by the flow, solve the quantum master equation at each scale,
have smooth first derivatives, are supported near the diagonal for small parametrices, and tend to
`S` modulo `ħ`. -/
structure QuantisationOf (G : GaugeFixing T) (S : Jet T.bundle) where
  /-- The effective interaction at each scale. -/
  interaction : Parametrix G → Series T.bundle
  /-- It is an interaction. -/
  isInteraction : ∀ Φ, IsInteraction (interaction Φ)
  /-- It has smooth first derivatives. -/
  exists_firstDerivative : ∀ Φ i k,
    ∃ δ, IsFirstDerivative T.density (interaction Φ i (1 + k)) δ
  /-- The renormalisation group equation. -/
  isRGFlow : ∀ Φ Ψ P, IsPropagatorDifference Φ Ψ P →
    IsRGFlow P (interaction Φ) (interaction Ψ)
  /-- The quantum master equation at every scale. -/
  master_equation : ∀ Φ K, IsRegularisedKernel Φ K → ∀ i m, 0 < m →
    ∀ w : Kernel T.bundle m, IsTestKernel w →
      opDerivation T.differential (interaction Φ i m) w +
        hbarShift (fun _ => bvLaplacian K) (interaction Φ) i m w +
          (1 / 2 : ℝ) * regularisedBracket K (interaction Φ) (interaction Φ) i m w = 0
  /-- Locality. -/
  locality : ∀ i k (W : Set (Fin k → M)), IsDiagonalNhd W →
    ∃ W', IsDiagonalNhd W' ∧ ∀ Φ : Parametrix G, Φ.IsWithin W' →
      distSupport (interaction Φ i k) ⊆ W
  /-- The classical limit. -/
  tendsto_interaction : ∀ Φ : ℕ → Parametrix G, TendsToZero Φ → PropagatorsTendToZero Φ →
    ∀ (k : ℕ) (w : Kernel T.bundle k), IsTestKernel w →
      Tendsto (fun j => interaction (Φ j) 0 k w) atTop (𝓝 (S k w))

variable {G : GaugeFixing T} {S : Jet T.bundle}

namespace QuantisationOf

variable (I : QuantisationOf G S)

/-- A family of series, one for each parametrix. -/
abbrev Family (_I : QuantisationOf G S) : Type u :=
  Parametrix G → Series T.bundle

/-- `O` is a **quantum observable of degree `d` on the open set `U`**: symmetric functionals with
compact supports, related by the linearised flow, with supports in a compact subset of `U` for small
parametrices. -/
structure IsObservable (U : Set M) (d : ℤ) (O : I.Family) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The coefficients are functionals. -/
  isDistribution : ∀ Φ i k, IsDistribution (O Φ i k)
  /-- They are symmetric. -/
  isSymmetric : ∀ Φ i k, IsSymmetric (O Φ i k)
  /-- They have degree `d`. -/
  isOfDegree : ∀ Φ i k, IsOfDegree (O Φ i k) d
  /-- They have compact supports. -/
  hasCompactSupportIn : ∀ Φ i k, HasCompactSupportIn (O Φ i k) Set.univ
  /-- The renormalisation group equation. -/
  isObservableFlow : ∀ Φ Ψ P, IsPropagatorDifference Φ Ψ P →
    IsObservableFlow P (I.interaction Φ) (O Φ) (O Ψ)
  /-- The support condition. -/
  support : ∀ i k, ∃ C ⊆ U, IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧
    ∀ Φ : Parametrix G, Φ.IsWithin W → distSupport (O Φ i k) ⊆ Set.univ.pi fun _ => C

/-- `O'` is the differential of `O`: `Q O + {I[Φ], O}_Φ + ħ Δ_Φ O` at each scale. -/
def IsObservableDifferential (O O' : I.Family) : Prop :=
  ∀ Φ K, IsRegularisedKernel Φ K → ∀ i m, ∀ w : Kernel T.bundle m, IsTestKernel w →
    O' Φ i m w = opDerivation T.differential (O Φ i m) w +
      regularisedBracket K (I.interaction Φ) (O Φ) i m w +
        hbarShift (fun _ => bvLaplacian K) (O Φ) i m w

/-- `O` is the **product** of `O₁` and `O₂`: in each order and degree the flow of the product of
their values at any small enough scale. -/
def IsObservableProduct (O₁ O₂ O : I.Family) : Prop :=
  ∀ Φ i m, ∃ W, IsDiagonalNhd W ∧ (∃ Ψ : Parametrix G, Ψ.IsWithin W) ∧
    ∀ Ψ : Parametrix G, Ψ.IsWithin W →
      (∃ P R, IsPropagatorDifference Ψ Φ P ∧
        IsObservableFlow P (I.interaction Ψ) (seriesMul (O₁ Ψ) (O₂ Ψ)) R) ∧
      ∀ P, IsPropagatorDifference Ψ Φ P → ∀ R,
        IsObservableFlow P (I.interaction Ψ) (seriesMul (O₁ Ψ) (O₂ Ψ)) R →
          ∀ w : Kernel T.bundle m, IsTestKernel w → R i m w = O Φ i m w

/-- `o` is the **classical limit** of `O`: the limit of the coefficients of order zero in `ħ` as the
parametrix tends to zero. -/
def IsClassicalLimit (O : I.Family) (o : Jet T.bundle) : Prop :=
  ∀ Φ : ℕ → Parametrix G, TendsToZero Φ → PropagatorsTendToZero Φ →
    ∀ (k : ℕ) (w : Kernel T.bundle k), IsTestKernel w →
    Tendsto (fun j => O (Φ j) 0 k w) atTop (𝓝 (o k w))

/-- The **bornological dual** of the observables of degree `p` on `U`: the real forms that are
linear on them and bounded on each of their bounded sets. -/
def observablesDual (U : Set M) (p : ℤ) : Set (QuantumSeries G → ℝ) :=
  {φ | (∀ O : QuantumSeries G, I.IsObservable U p O.family →
      ∀ O' : QuantumSeries G, I.IsObservable U p O'.family → φ (O + O') = φ O + φ O') ∧
    (∀ (c : ℝ) (O : QuantumSeries G), I.IsObservable U p O.family → φ (c • O) = c * φ O) ∧
    ∀ B ⊆ {O | I.IsObservable U p O.family}, IsBoundedObservables U B →
      ∃ c : ℝ, ∀ O ∈ B, |φ O| ≤ c}

/-- The maps `π` are the **reduction modulo `ħ`** of the observables that `e` identifies with the
values of `F`: the classical limit, onto the classical observables, with the multiples of `ħ` as
kernel, compatible with the operations, bounded and with bounded lifts. -/
structure IsReductionModHbar
    (F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M)
    (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
    (π : ∀ U p, (F.obj U).X p →+ Jet T.bundle) : Prop where
  /-- It is the classical limit. -/
  isClassicalLimit : ∀ U p a, I.IsClassicalLimit (e U p a).family (π U p a)
  /-- It is onto the classical observables of the open and the degree. -/
  range_eq : ∀ (U : Opens M) p,
    Set.range (π U p) = {O | IsClassicalObservable (U : Set M) p O}
  /-- A series in `ħ` acts through its constant coefficient. -/
  map_smul : ∀ U p (c : PowerSeries ℝ) a, π U p (c • a) = PowerSeries.constantCoeff c • π U p a
  /-- The kernel consists of the multiples of `ħ`. -/
  eq_zero_iff : ∀ U p a, π U p a = 0 ↔ ∃ b, a = (PowerSeries.X : PowerSeries ℝ) • b
  /-- It takes the differential to the classical one, `Q + {S, -}`. -/
  map_d : ∀ U p a, T.IsDifferentialFor S (π U p a) (π U (p + 1) ((F.obj U).d p (p + 1) a))
  /-- It commutes with extension. -/
  map_extend : ∀ {U W : Opens M} (h : U ≤ W) p a, π W p ((F.extend h).f p a) = π U p a
  /-- It takes products to products. -/
  map_mul : ∀ {U V W : Opens M} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
    (hr : p + q = r) a b, π W r (F.mul hU hV h hr a b) = observableMul (π U p a) (π V q b)
  /-- It takes the unit to the unit. -/
  map_one : π ⊥ 0 F.one = observableOne T.bundle
  /-- It takes bounded sets to bounded sets. -/
  isScalarlyBounded_image : ∀ (U : Opens M) p A, IsBoundedObservables (U : Set M) (e U p '' A) →
    IsScalarlyBounded (observableValue (U : Set M)) (π U p '' A)
  /-- Bounded sets have bounded lifts. -/
  exists_bounded_lift : ∀ (U : Opens M) p, ∀ B ⊆ Set.range (π U p),
    IsScalarlyBounded (observableValue (U : Set M)) B →
      ∃ A, IsBoundedObservables (U : Set M) (e U p '' A) ∧ π U p '' A = B

/-- The algebra `F` of observables, reduced by `π`, is a **flat deformation over `ℝ[[ħ]]`** of the
classical observables. -/
structure IsFlatDeformation
    (F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M)
    (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
    (π : ∀ U p, (F.obj U).X p →+ Jet T.bundle) : Prop where
  /-- The values are flat. -/
  flat : ∀ U p, Module.Flat (PowerSeries ℝ) ((F.obj U).X p)
  /-- The values are complete for powers of `ħ`. -/
  isAdicComplete : ∀ U p,
    IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries ℝ)}) ((F.obj U).X p)
  /-- Modulo `ħ` they are the classical observables. -/
  isReductionModHbar : I.IsReductionModHbar F e π

/-- `e` identifies `F` over `ℝ[[ħ]]` with the **prefactorization algebra of quantum observables**:
its elements are the observables, with their differential and their products. -/
structure IsObservablesAlgebra
    (F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M)
    (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
    (mul : QuantumSeries G → QuantumSeries G → QuantumSeries G)
    (d : QuantumSeries G → QuantumSeries G) : Prop
    extends F.IsAlgebraOfElements e (fun U p => {O | I.IsObservable U p O.family})
      (QuantumSeries.one G) mul d where
  /-- The differential and the products are those of observables. -/
  isObservableOperations :
    (∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family →
      I.IsObservableDifferential O.family (d O).family) ∧
    ∀ (U U' : Opens M), Disjoint U U' → ∀ (p q : ℤ),
      ∀ O : QuantumSeries G, I.IsObservable U p O.family →
      ∀ O' : QuantumSeries G, I.IsObservable U' q O'.family →
        I.IsObservableProduct O.family O'.family (mul O O').family

/-- A quantisation of the interaction of a theory is one of the theory. -/
theorem exists_toQuantisationOf_eq (I : QuantisationOf G T.interaction) :
    ∃ J : Quantisation G, J.interaction = I.interaction :=
  ⟨{ I with }, rfl⟩

end QuantisationOf

namespace Quantisation

/-- A quantisation of a theory is one of its interaction. -/
def toQuantisationOf (I : Quantisation G) : QuantisationOf G T.interaction :=
  { I with }

variable (I : Quantisation G)

/-- The observables of a quantisation are those of the quantisation of the interaction. -/
theorem isObservable_eq : I.IsObservable = I.toQuantisationOf.IsObservable :=
  funext fun _ => funext fun _ => funext fun _ => propext ⟨fun h => { h with }, fun h => { h with }⟩

/-- So are the bounded linear forms on them. -/
theorem observablesDual_eq : I.observablesDual = I.toQuantisationOf.observablesDual := by
  unfold observablesDual QuantisationOf.observablesDual
  rw [I.isObservable_eq]

/-- The reductions modulo `ħ` are the same. -/
theorem isReductionModHbar_iff {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
    {π : ∀ U p, (F.obj U).X p →+ Jet T.bundle} :
    I.IsReductionModHbar F e π ↔ I.toQuantisationOf.IsReductionModHbar F e π :=
  ⟨fun h => { h with }, fun h => { h with }⟩

/-- The flat deformations are the same. -/
theorem isFlatDeformation_iff [SecondCountableTopology M]
    {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
    {π : ∀ U p, (F.obj U).X p →+ Jet T.bundle} :
    I.IsFlatDeformation F e π ↔ I.toQuantisationOf.IsFlatDeformation F e π :=
  ⟨fun h => ⟨h.flat, h.isAdicComplete, I.isReductionModHbar_iff.1 h.isReductionModHbar⟩,
    fun h => ⟨h.flat, h.isAdicComplete, I.isReductionModHbar_iff.2 h.isReductionModHbar⟩⟩

/-- The algebras of observables are the same. -/
theorem isObservablesAlgebra_iff [SecondCountableTopology M]
    {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
    {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
    {d : QuantumSeries G → QuantumSeries G} :
    I.IsObservablesAlgebra F e mul d ↔ I.toQuantisationOf.IsObservablesAlgebra F e mul d := by
  constructor
  · rintro ⟨h, h'⟩
    rw [I.isObservable_eq] at h h'
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    rw [← I.isObservable_eq] at h h'
    exact ⟨h, h'⟩

end Quantisation

end BVTheory
