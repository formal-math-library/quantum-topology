/-
The modules of quantum observables of a BV quantisation over formal series in ħ.
-/
import Canon.FieldTheory.BV.Observables
import Canon.FieldTheory.BV.Quantisation
import Canon.FieldTheory.ConvenientSpace
import Canon.FieldTheory.WeissDescent
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Quantum observables as modules over `ℝ[[ħ]]`

A quantum observable is a series with one coefficient, a functional for each parametrix, for
each order `i` in `ħ` and each polynomial degree `k`.  These series form a module over `ℝ[[ħ]]`,
and the observables on an open set are cut out of it degree by degree.  A set of observables is
bounded when each coefficient is bounded on each test kernel and, for small parametrices, the
supports lie in a common compact subset of the open; the linear forms that are bounded on these
sets are the bornological dual, by which the observables form a convenient vector space.  With the
differential of observables and the products of those on disjoint opens they form a prefactorization
algebra.

## Main definitions

* `BVTheory.QuantumSeries`: the module of series.
* `BVTheory.Quantisation.IsReductionModHbar`: reduction modulo `ħ` to classical observables.
* `BVTheory.Quantisation.IsFlatDeformation`: flat deformations of classical observables.
* `BVTheory.Quantisation.IsObservablesAlgebra`: the prefactorization algebra that is made of them.
* `BVTheory.IsBoundedObservables`: the bornology of observables on an open.
* `BVTheory.Quantisation.observablesDual`: the linear forms bounded on bounded sets.
* `BVTheory.IsDifferentiableSeriesModule`: differentiable `ℝ[[ħ]]`-modules.
* `FurtherNotions.PrefactorizationAlgebra.IsDifferentiable`: prefactorization algebras in differentiable
  cochain complexes over `ℝ[[ħ]]`.
-/

open scoped Manifold ContDiff
open MeasureTheory Filter Finset
open TopologicalSpace (Opens)

noncomputable section

universe u v

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M}

/-- The series from which quantum observables are cut: for each order in `ħ` and each polynomial
degree a function of the parametrix with values in functionals. An observable on all of `M` is known
from its value at one parametrix, which can be any series of classical observables:
`BVTheory.Quantisation.bijOn_family`.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, quantum observables as families over parametrices) -/
def QuantumSeries (G : GaugeFixing T) : Type u :=
  (a : ℕ × ℕ) → Parametrix G → Functional T.bundle a.2

namespace QuantumSeries

variable {G : GaugeFixing T}

instance : AddCommGroup (QuantumSeries G) :=
  inferInstanceAs (AddCommGroup ((a : ℕ × ℕ) → _))

instance : Module ℝ (QuantumSeries G) :=
  inferInstanceAs (Module ℝ ((a : ℕ × ℕ) → _))

/-- The family of series in `ħ`, one for each parametrix. For an observable on all of `M` one member
determines the family, and it can be any series of classical observables:
`BVTheory.Quantisation.bijOn_family`.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, quantum observables as families over parametrices) -/
def family (O : QuantumSeries G) : Parametrix G → Series T.bundle :=
  fun Φ i k => O (i, k) Φ

/-- The multiplication by a formal series in `ħ`. -/
instance : SMul (PowerSeries ℝ) (QuantumSeries G) where
  smul c O := fun a Φ => seriesSMul c (O.family Φ) a.1 a.2

theorem smul_apply (c : PowerSeries ℝ) (O : QuantumSeries G) (a : ℕ × ℕ) (Φ : Parametrix G)
    (s : Kernel T.bundle a.2) :
    (c • O) a Φ s = PowerSeries.coeff a.1 (c * PowerSeries.mk fun i => O (i, a.2) Φ s) := by
  show seriesSMul c (O.family Φ) a.1 a.2 s = _
  simp [seriesSMul, PowerSeries.coeff_mul, family, Finset.sum_apply]

instance : Module (PowerSeries ℝ) (QuantumSeries G) where
  one_smul O := funext fun a => funext fun Φ => funext fun s => by
    rw [smul_apply, one_mul, PowerSeries.coeff_mk]
  mul_smul c c' O := funext fun a => funext fun Φ => funext fun s => by
    rw [smul_apply, smul_apply, mul_assoc]
    congr 2
    ext i
    rw [PowerSeries.coeff_mk, smul_apply]
  smul_zero c := funext fun a => funext fun Φ => funext fun s => by
    rw [smul_apply, show (PowerSeries.mk fun i => (0 : QuantumSeries G) (i, a.2) Φ s) = 0 by
      ext i; rw [PowerSeries.coeff_mk]; rfl, mul_zero, map_zero]
    rfl
  smul_add c O O' := funext fun a => funext fun Φ => funext fun s => by
    show (c • (O + O')) a Φ s = (c • O) a Φ s + (c • O') a Φ s
    rw [smul_apply, smul_apply, smul_apply, ← map_add, ← mul_add]
    congr 2
  add_smul c c' O := funext fun a => funext fun Φ => funext fun s => by
    show ((c + c') • O) a Φ s = (c • O) a Φ s + (c' • O) a Φ s
    rw [smul_apply, smul_apply, smul_apply, add_mul, map_add]
  zero_smul O := funext fun a => funext fun Φ => funext fun s => by
    rw [smul_apply, zero_mul, map_zero]
    rfl

end QuantumSeries

variable {G : GaugeFixing T}

/-- The functional of degree `0` with value `1`. -/
def constantOne : Functional T.bundle 0 :=
  fun s => s Fin.elim0 Fin.elim0

/-- The constant observable `1`. -/
def QuantumSeries.one (G : GaugeFixing T) : QuantumSeries G
  | (0, 0) => fun _ => constantOne
  | _ => 0

/-- The series in `B` have at each index their supports in the power of one compact subset of `U`
for the parametrices small over some compact set. -/
def HasSupportsOverCompacts (U : Set M) (B : Set (QuantumSeries G)) : Prop :=
  ∀ a : ℕ × ℕ, ∃ C ⊆ U, IsCompact C ∧ ∃ (W : Set (Fin 2 → M)) (K : Set M), IsDiagonalNhd W ∧
    IsCompact K ∧ ∀ O ∈ B, ∀ Φ : Parametrix G, distSupport Φ.1 ∩ {x | x 0 ∈ K} ⊆ W →
      distSupport (O a Φ) ⊆ Set.univ.pi fun _ => C

/-- `B` is a **bounded set** of observables on `U`: each coefficient at each parametrix is bounded
on each test kernel, and for small parametrices the supports lie in a common compact subset of
`U`. These are the sets on which every bounded linear form is bounded
(`BVTheory.Quantisation.isBoundedObservables_iff_observablesDual`), and a family of observables over
`ℝᵐ` is smooth exactly when its coefficients are smooth and it is bounded over compact sets of
parameters (`BVTheory.Quantisation.contDiff_observablesDual_iff`).

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, quantum observables as differentiable vector spaces; Kriegl and Michor, The convenient setting of global analysis, 2.11: bornology)
Convention: the bornology whose smooth families are those weakly smooth in each coefficient with supports, at small parametrices, locally uniformly in a compact subset of the open; small means near the diagonal over a compact. -/
def IsBoundedObservables (U : Set M) (B : Set (QuantumSeries G)) : Prop :=
  (∀ (a : ℕ × ℕ) (Φ : Parametrix G) (w : Kernel T.bundle a.2), IsTestKernel w →
    ∃ c : ℝ, ∀ O ∈ B, |O a Φ w| ≤ c) ∧ HasSupportsOverCompacts U B

/-- The **bornological dual** of the observables of degree `p` on `U`: the real forms that are
linear on them and bounded on each of their bounded sets.  On a set that is not open there are no
observables, and every function belongs.  The sets on which all of them are bounded are the bounded
sets of observables (`BVTheory.Quantisation.isBoundedObservables_iff_observablesDual`).

See more: standard notion (Kriegl and Michor, The convenient setting of global analysis, 2.1 and 2.11: the bornological dual, the bounded linear functionals)
Convention: a form is given on all series, and only its values on the observables count. -/
def Quantisation.observablesDual (I : Quantisation G) (U : Set M) (p : ℤ) :
    Set (QuantumSeries G → ℝ) :=
  {φ | (∀ O : QuantumSeries G, I.IsObservable U p O.family →
      ∀ O' : QuantumSeries G, I.IsObservable U p O'.family → φ (O + O') = φ O + φ O') ∧
    (∀ (c : ℝ) (O : QuantumSeries G), I.IsObservable U p O.family → φ (c • O) = c * φ O) ∧
    ∀ B ⊆ {O | I.IsObservable U p O.family}, IsBoundedObservables U B →
      ∃ c : ℝ, ∀ O ∈ B, |φ O| ≤ c}

namespace Quantisation

variable (I : Quantisation G)

/-- The maps `π` are the **reduction modulo `ħ`** of the observables that `e` identifies with the
values of `F`: `π` takes the classical limit and is, on each open and in each degree, onto the
classical observables with kernel `ħ` times the values of `F`, linear over the constant coefficient,
takes the differential to `Q + {I, -}`, respects extension, products and unit, is bounded and has
bounded lifts of bounded sets.  So `π` is `a ↦ 1 ⊗ a` followed by an isomorphism of `F ⊗ ℝ` over
`ℝ[[ħ]]` with the algebra of classical observables:
`BVTheory.Quantisation.isReductionModHbar_iff_exists_iso`.  Every classical theory has this algebra:
`FurtherNotions.ClassicalObservables.exists_algebra`.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, quantum observables modulo ħ are the classical ones)
Convention: an isomorphism from the quotient by ħ is given as the surjection with that kernel; of differentiable spaces, by boundedness in both directions. -/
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
  /-- It takes the differential to the classical one, `Q + {I, -}`. -/
  map_d : ∀ U p a, T.IsObservableDifferential (π U p a) (π U (p + 1) ((F.obj U).d p (p + 1) a))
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
classical observables: its values are flat and `ħ`-adically complete, and modulo `ħ` they are the
classical observables with their differential `Q + {I, -}`.  So the values are the formal series in
`ħ` with classical observables as coefficients, and `π` is the term of order zero:
`Checks.ObservableSeries.exists_linearEquiv_observables`.  The manifold is second countable, as
smooth manifolds are.  Flat deformations are exactly the flat and complete algebras over `ℝ[[ħ]]`
whose reduction is isomorphic to the prefactorization algebra of classical observables, by the
classical limit and with the same bounded sets:
`BVTheory.Quantisation.isFlatDeformation_iff_exists_iso`.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (flat formal deformations: flat and complete modules over formal series with a given reduction modulo ħ) -/
structure IsFlatDeformation [SecondCountableTopology M]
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
the elements of `F` over an open set are the quantum observables on it, in each degree, and an
observable extends to a larger open set as it is; the differential `d` is that of the observables at
every scale, and the product `mul` of observables on disjoint opens is the one of small scales
carried by the flow.  The manifold is second countable, as smooth manifolds are.  Every quantisation
has such an algebra, and only one up to isomorphism:
`StatementNotions.QuantumObservables.exists_quantumObservablesAlgebra`,
`BVTheory.Quantisation.IsObservablesAlgebra.exists_iso`.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, the factorization algebra of quantum observables)
Convention: a factorization algebra is a prefactorization algebra with Weiss descent, as in Costello and Gwilliam's books; no tensor condition on disjoint unions is asked.  Descent and flatness over ℝ[[ħ]] are theorems about this algebra. -/
structure IsObservablesAlgebra [SecondCountableTopology M]
    (F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M)
    (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
    (mul : QuantumSeries G → QuantumSeries G → QuantumSeries G)
    (d : QuantumSeries G → QuantumSeries G) : Prop
    extends F.IsAlgebraOfElements e (fun U p => {O | I.IsObservable U p O.family})
      (QuantumSeries.one G) mul d where
  /-- At every scale the differential is `Q + {I[Φ], -}_Φ + ħ Δ_Φ`, and the product of observables
  on disjoint opens is that of small scales carried by the flow. -/
  isObservableOperations :
    (∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family →
      I.IsObservableDifferential O.family (d O).family) ∧
    ∀ (U U' : Opens M), Disjoint U U' → ∀ (p q : ℤ),
      ∀ O : QuantumSeries G, I.IsObservable U p O.family →
      ∀ O' : QuantumSeries G, I.IsObservable U' q O'.family →
        I.IsObservableProduct O.family O'.family (mul O O').family

end Quantisation

/-- The subset `S` of an `ℝ[[ħ]]`-module is, with the linear forms `φ`, a **differentiable
`ℝ[[ħ]]`-module**: the maps from manifolds to `S` that are smooth under the forms, which are a sheaf
of modules over the smooth functions, have a flat connection that differentiates them, and series
act on this differentiable vector space.  That the definition says this is
`BVTheory.isDifferentiableSeriesModule_iff_flatConnection`.  It is written for the space itself: a
convenient vector space that is closed under the action of series, with real numbers acting as
constants, on which the action is bounded in both variables together.

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 1, Appendix B: differentiable vector spaces and modules over formal series; Kriegl and Michor, The convenient setting of global analysis, 2.11 and 5.5: smooth bilinear maps are the bounded ones)
Convention: differentiable vector spaces are the convenient ones, given by linear forms that define their bounded sets, and a bilinear map of such spaces is smooth when it is bounded; the ring of formal series has the product bornology of its coefficients. The source allows other sheaves with a flat connection. -/
structure IsDifferentiableSeriesModule {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module (PowerSeries ℝ) V] (φ : ι → V → ℝ) (S : Set V) : Prop
    extends IsConvenientOn φ S where
  /-- The space is closed under series. -/
  series_smul_mem : ∀ (c : PowerSeries ℝ), ∀ x ∈ S, c • x ∈ S
  /-- A constant series acts as the real number. -/
  C_smul : ∀ (r : ℝ), ∀ x ∈ S, PowerSeries.C r • x = r • x
  /-- The action is bounded. -/
  isScalarlyBounded_smul : ∀ A, IsScalarlyBounded (fun i c => PowerSeries.coeff i c) A →
    ∀ B ⊆ S, IsScalarlyBounded φ B → IsScalarlyBounded φ (Set.image2 (· • ·) A B)

end BVTheory

namespace FurtherNotions.PrefactorizationAlgebra

/-- With the sets `probe` of linear forms on its values `F` is a **prefactorization algebra in
differentiable cochain complexes** over `ℝ[[ħ]]`: its values are differentiable `ℝ[[ħ]]`-modules,
and the differential, the extension maps and the products of disjoint opens are maps of
differentiable vector spaces, that is of the sheaves of smooth maps to the values:
`FurtherNotions.PrefactorizationAlgebra.isDifferentiable_iff_exists_hom`.  These are the bounded maps,
as which they are written.

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, prefactorization algebras in differentiable cochain complexes over ℝ[[ħ]])
Convention: differentiable vector spaces are the convenient ones, given by their bounded linear forms; a linear or bilinear map of such spaces is smooth when it is bounded (Kriegl and Michor, 2.11 and 5.5). They are those of the smooth maps to a vector space with linear forms, as in `BVTheory.IsDifferentiableSeriesModule`. -/
structure IsDifferentiable {X : Type v} [TopologicalSpace X]
    (F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) X)
    (probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)) : Prop where
  /-- The values are differentiable modules. -/
  isDifferentiableSeriesModule : ∀ (U : Opens X) (p : ℤ),
    letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ (PowerSeries ℝ))
    BVTheory.IsDifferentiableSeriesModule (fun φ : probe U p => φ.1) Set.univ
  /-- The differential is smooth. -/
  isScalarlyBoundedMap_d : ∀ (U : Opens X) (p : ℤ),
    IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe U (p + 1) => φ.1) Set.univ
      ((F.obj U).d p (p + 1))
  /-- The extension maps are smooth. -/
  isScalarlyBoundedMap_extend : ∀ {U W : Opens X} (h : U ≤ W) (p : ℤ),
    IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe W p => φ.1) Set.univ
      ((F.extend h).f p)
  /-- The products are smooth. -/
  isScalarlyBounded_mul : ∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V)
    {p q r : ℤ} (hr : p + q = r) (A : Set ((F.obj U).X p)) (B : Set ((F.obj V).X q)),
    IsScalarlyBounded (fun φ : probe U p => φ.1) A →
      IsScalarlyBounded (fun φ : probe V q => φ.1) B →
        IsScalarlyBounded (fun φ : probe W r => φ.1)
          (Set.image2 (fun a b => F.mul hU hV h hr a b) A B)

end FurtherNotions.PrefactorizationAlgebra
