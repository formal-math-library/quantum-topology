/-
The principal part of a state of a BF-like theory.
-/
import Canon.FieldTheoryResults.BVBFV.StateSpace

/-!
# The principal part of a state

Each order in `ħ` of a state on a closed manifold is a family of distributions: sums of integrals
over configurations of points, at which the boundary fields sit, and of such integrals in which
several fields sit at one point.  Its principal part is the first sum.

## Main definitions

* `FieldTheoryResults.BVBFV.IsPrincipalPart`: the principal part of a coefficient of a state.
* `FieldTheoryResults.BVBFV.IsPrincipalState`: the principal part of a state.
* `FieldTheoryResults.BVBFV.HasNoPrincipalPart`: the states whose principal part is zero.
* `FieldTheoryResults.BVBFV.HasPrincipalForms`: forms on `N ^ k` that give it.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {deg : ρ → ℕ} {aPart : Set N}
  {k : ℕ}

/-- The boundary fields of one letter, of the representations `b` and the components `i`. -/
def singleFields (b : Fin k → Bool) (i : Fin k → ι) (a : Fin k) : WordKind ι :=
  (b a, ⟨[i a], List.cons_ne_nil _ _⟩)

/-- The functional `Φ` of `k` boundary fields, of the representations `b` and the components `i`, is
the **principal part** of the coefficient of `ħ ^ e` of the state `F` at the residual coordinates
`r`. The coefficient is a sum of integrals over configurations of points at which the fields sit;
`Φ` is the sum of those in which no two fields sit at one point, a distribution on `N ^ k`, while
the others are distributions on the diagonals. For `n ≥ 1` the state of a manifold has no others
(`FieldTheoryResults.BVBFV.isPrincipalState_orderCoefficient`).

For a clopen `aPart` there is at most one (`FieldTheoryResults.BVBFV.IsPrincipalPart.unique`), and every state
has one (`FieldTheoryResults.BVBFV.existsUnique_isPrincipalState_of_mem_stateSpace`).  For a state `Φ` is the
principal part exactly when it is a sum of integrals over configurations of different points and
agrees with the coefficient at fields with disjoint supports (`FieldTheoryResults.BVBFV.isPrincipalPart_iff`).

See more: cmr-perturbative-quantum-gauge p.55
See more: cmr-perturbative-quantum-gauge p.51
See more: cmr-perturbative-quantum-gauge p.42
Convention: several fields at one point give distributions on diagonals (p.55); `R` of p.42 is the whole coefficient of `ħ ^ e`, the exponential in front of the sum being multiplied out; residual fields enter through coordinates, so with numbers in place of half-densities; the constant `T_M` is not written. -/
def IsPrincipalPart (oN : Manifold.Orientation (𝓡 n) N)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (r : List ((Bool × ι × ρ) × ℝ)) (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ)
    (Φ : FieldFunction n N aPart (singleFields b i)) : Prop :=
  ∃ ts us : List (ConfigurationTerm n N k),
    (∀ t ∈ ts, Function.Injective t.place) ∧ (∀ u ∈ us, ¬ Function.Injective u.place) ∧
      ∀ q β, Φ q β = (ts.map fun t => t.value oN (singleFields b i) q β).sum ∧
        orderCoefficient F r (singleFields b i) e q β =
          Φ q β + (us.map fun u => u.value oN (singleFields b i) q β).sum

/-- The functionals `Φ` are the **principal part** of the state `F`: they are the principal parts of
its coefficients. That of `ħ ^ e` at the residual coordinates `r`, on `k` boundary fields of the
representations `b` and the components `i`, is `Φ r k b i e`. Composite fields of more letters do
not occur. For `n ≥ 1` that of the state of a manifold is all of it that has no composite fields
(`FieldTheoryResults.BVBFV.isPrincipalState_orderCoefficient`).

For a clopen `aPart` every state has exactly one
(`FieldTheoryResults.BVBFV.existsUnique_isPrincipalState_of_mem_stateSpace`). It is the family of sums of
integrals over configurations of different points that agrees with the state on fields with disjoint
supports (`FieldTheoryResults.BVBFV.isPrincipalState_iff_of_mem_stateSpace`).

See more: cmr-perturbative-quantum-gauge p.51
See more: cmr-perturbative-quantum-gauge p.53
See more: cmr-perturbative-quantum-gauge p.55
Convention: a state without composite fields is given by its coefficients; residual fields enter through coordinates, so with numbers in place of half-densities; the constant `T_M` is not written; for a manifold's state this is all of it on single fields (`FieldTheoryResults.BVBFV.isPrincipalState_orderCoefficient`). -/
def IsPrincipalState (oN : Manifold.Orientation (𝓡 n) N)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (Φ : List ((Bool × ι × ρ) × ℝ) → ∀ (k : ℕ) (b : Fin k → Bool) (i : Fin k → ι),
      ℤ → FieldFunction n N aPart (singleFields b i)) : Prop :=
  ∀ r k b i e, IsPrincipalPart oN F r b i e (Φ r k b i e)

/-- The state `F` has **no principal part**: its coefficients are sums of integrals in which several
fields sit at one point, distributions on the diagonals of `N ^ k`. Without composite fields too
such integrals are not part of the principal part, and nothing depends on this: in pairings every
state can be replaced by a state without them, which has no principal part exactly if it vanishes
without composite fields (`FieldTheoryResults.BVBFV.exists_principalState` for the first of the two states,
`FieldTheoryResults.BVBFV.exists_principalState_right` for the second). For `n ≥ 1` the state of a manifold
has none of them (`FieldTheoryResults.BVBFV.hasNoPrincipalPart_iff_of_isSummedState`).

For a clopen `aPart` the states without principal part are those that vanish on fields with disjoint
supports (`FieldTheoryResults.BVBFV.hasNoPrincipalPart_iff_of_mem_stateSpace`).

See more: cmr-perturbative-quantum-gauge p.51
See more: cmr-perturbative-quantum-gauge p.53
See more: cmr-perturbative-quantum-gauge p.55
Convention: the principal part is that of `IsPrincipalState`, a distribution on `N ^ k` (p.55); each state has exactly one, and here it is zero; nothing depends on the terms with several fields at one point (`FieldTheoryResults.BVBFV.exists_principalState`). -/
def HasNoPrincipalPart (oN : Manifold.Orientation (𝓡 n) N)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) : Prop :=
  IsPrincipalState oN F 0

variable (n N k) in
/-- A form on configurations of `k` points with a complex coefficient. -/
abbrev PointForm : Type :=
  ℂ × Σ r : ℕ, (Fin k → N) → PowerVector n k [⋀^Fin r]→L[ℝ] ℝ

/-- A product of forms on configurations of `k` points, as an integrand. -/
def productIntegrand (l : (Fin k → N) → List (HomForm (PowerVector n k))) :
    (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ :=
  fun _ y w => wedgeValue (l y) fun s => (w s).2

/-- The form `x` times fields at the points of the configurations. -/
def PointForm.withFields (x : PointForm n N k) {q : Fin k → ℕ}
    (β : ∀ a, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q a)]→L[ℝ] ℝ) (y : Fin k → N) :
    List (HomForm (PowerVector n k)) :=
  ⟨x.2.1, x.2.2 y⟩ :: List.ofFn fun a =>
    ⟨q a, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q a)]→L[ℝ] ℝ from
      β a (y a)).compContinuousLinearMap (ContinuousLinearMap.proj a)⟩

/-- The functional of `k` boundary fields that is given by forms on configurations of `k` points.
The parameters of the fields stand on the left: each passes the integral, the form and the forms of
the fields before it. -/
def pointFunctional (oN : Manifold.Orientation (𝓡 n) N) (c : Fin k → WordKind ι)
    (κ : List (PointForm n N k)) : FieldFunction n N aPart c := fun q β =>
  (κ.map fun x => x.1 *
    ((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) *
      (k * n + x.2.1 + ∑ b ∈ Finset.Iio a, q b : ℕ)).negOnePow : ℤˣ) *
    configurationIntegral (emptyOrientation n) oN
      (productIntegrand (x.withFields fun a => (β a).1))).sum

/-- The form `x` belongs to `k` boundary fields of the representations `b`: it is smooth at distinct
points, in products of charts, it vanishes where a point is not in the part of its field, and its
products with fields can be integrated. -/
def PointForm.IsAdmissible (aPart : Set N) (oN : Manifold.Orientation (𝓡 n) N) (b : Fin k → Bool)
    (x : PointForm n N k) : Prop :=
  (∀ c : Fin k → N, ContDiffOn ℝ ∞
    (fun u : PowerVector n k =>
      (x.2.2 fun v => (extChartAt (𝓡 n) (c v)).symm (u v)).compContinuousLinearMap
        (ContinuousLinearMap.pi fun v =>
          (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
            tangentCoordChange (𝓡 n) (c v) ((extChartAt (𝓡 n) (c v)).symm (u v))
              ((extChartAt (𝓡 n) (c v)).symm (u v))).comp (ContinuousLinearMap.proj v)))
    {u | (∀ v, u v ∈ (extChartAt (𝓡 n) (c v)).target) ∧
      Function.Injective fun v => (extChartAt (𝓡 n) (c v)).symm (u v)}) ∧
  (∀ y, (∃ a, y a ∉ bif b a then aPart else aPartᶜ) → x.2.2 y = 0) ∧
  ∀ (q : Fin k → ℕ) (β : ∀ a, sideForms n N Set.univ (q a)),
    IsConfigurationIntegrable (emptyOrientation n) oN
      (productIntegrand (x.withFields fun a => (β a).1))

/-- The forms `κ` give the principal part of the coefficient of `ħ ^ e` of the state `F` on `k`
fields of the representations `b` and the components `i`. -/
def HasPrincipalForms (oN : Manifold.Orientation (𝓡 n) N)
    (F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ) (b : Fin k → Bool)
    (i : Fin k → ι) (e : ℤ) (κ : List (PointForm n N k)) : Prop :=
  (∀ x ∈ κ, x.IsAdmissible aPart oN b) ∧ IsPrincipalPart oN F [] b i e (pointFunctional oN _ κ)

end FieldTheoryResults.BVBFV
