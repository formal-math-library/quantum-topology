/-
Descent for Weiss covers of precosheaves of complexes of formal series.
-/
import Canon.FieldTheory.Prefactorization
import Canon.AlgebraicTopology.TQFT.FactorizationHomology.Skein
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Weiss descent

The value of a factorization algebra on an open set is computed by the Čech complex of each of its
Weiss covers.  The complexes considered here are cut out, for each open set and each degree, of one
group, and the maps of inclusions are the inclusions.

The observables of a perturbative theory are formal series in a product `Π j, P j`.  An observable
is a finite sum of observables on the members of a Weiss cover only up to terms of high degree, so
that series are compared up to such terms.

## Main definitions

* `IsComplexOn`, `IsQuasiIsoOn`: complexes of elements and their quasi-isomorphisms.
* `WeissDescent.IsCechCochain`, `WeissDescent.cechDifferential`,
  `WeissDescent.cechAugmentation`: the Čech complex.
* `SatisfiesWeissDescent`: descent for all Weiss covers.
* `PrefactorizationAlgebra.IsAlgebraOfElements`: a prefactorization algebra made of elements,
  with inclusions as extension maps.
-/

open TopologicalSpace CategoryTheory

noncomputable section

universe u v w

/-- The pieces `C m` with the maps `d m` form a **cochain complex**: each piece is a subgroup,
and `d m` is additive on `C m`, raises the degree by one and squares to zero.

See more: standard notion (cochain complexes of abelian groups)
Convention: the differential is given on an ambient group, and only its values on the pieces count. -/
structure IsComplexOn {A : Type u} [AddCommGroup A] (C : ℤ → Set A) (d : ℤ → A → A) : Prop where
  /-- Zero lies in every piece. -/
  zero_mem : ∀ m, 0 ∈ C m
  /-- The pieces are closed under differences. -/
  sub_mem : ∀ m, ∀ a ∈ C m, ∀ b ∈ C m, a - b ∈ C m
  /-- The differential has degree one. -/
  d_mem : ∀ m, ∀ a ∈ C m, d m a ∈ C (m + 1)
  /-- The differential is additive. -/
  d_sub : ∀ m, ∀ a ∈ C m, ∀ b ∈ C m, d m (a - b) = d m a - d m b
  /-- The differential squares to zero. -/
  d_d : ∀ m, ∀ a ∈ C m, d (m + 1) (d m a) = 0

/-- The map `f` is a **quasi-isomorphism** from the complex with pieces `C m` and differential
`dC m` to the one with pieces `D m` and differential `dD m`: an additive chain map that is
bijective on cohomology.

See more: standard notion (quasi-isomorphism of cochain complexes) -/
structure IsQuasiIsoOn {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (C : ℤ → Set A) (dC : ℤ → A → A) (D : ℤ → Set B) (dD : ℤ → B → B) (f : A → B) : Prop where
  /-- The source is a complex. -/
  source : IsComplexOn C dC
  /-- The target is a complex. -/
  target : IsComplexOn D dD
  /-- The map keeps the degree. -/
  map_mem : ∀ m, ∀ c ∈ C m, f c ∈ D m
  /-- The map is additive. -/
  map_sub : ∀ m, ∀ a ∈ C m, ∀ b ∈ C m, f (a - b) = f a - f b
  /-- The map commutes with the differentials. -/
  map_d : ∀ m, ∀ c ∈ C m, f (dC m c) = dD m (f c)
  /-- Every class is hit. -/
  exists_cocycle : ∀ m, ∀ x ∈ D m, dD m x = 0 →
    ∃ c ∈ C m, dC m c = 0 ∧ ∃ y ∈ D (m - 1), f c - x = dD (m - 1) y
  /-- Only exact elements have exact image. -/
  exists_primitive : ∀ m, ∀ c ∈ C m, dC m c = 0 → ∀ y ∈ D (m - 1), f c = dD (m - 1) y →
    ∃ b ∈ C (m - 1), dC (m - 1) b = c

namespace WeissDescent

variable {X : Type w} [TopologicalSpace X] {A : Type v} [AddCommGroup A] {ι : Type w}

/-- A family with an element for every `p` and every `p + 1` members of a cover. -/
abbrev CechFamily (A : Type v) (ι : Type w) : Type (max v w) :=
  (p : ℕ) → (Fin (p + 1) → ι) → A

/-- An element of degree `m` of the **Čech complex** of a cover, which is the direct sum over all
`p` and all `p + 1` members of the elements of degree `m + p` on their intersection.

See more: costello-gwilliam-factorization-algebra p.8
Convention: the members are ordered, repeats allowed; the values are subgroups of one group, with inclusions as maps. -/
def IsCechCochain (S : Opens X → ℤ → Set A) (V : ι → Opens X) (m : ℤ) (c : CechFamily A ι) :
    Prop :=
  (∀ (p : ℕ) (i : Fin (p + 1) → ι), c p i ∈ S (⨅ j, V (i j)) (m + p)) ∧
    {σ : Σ p : ℕ, Fin (p + 1) → ι | c σ.1 σ.2 ≠ 0}.Finite

/-- The total differential of the Čech complex on degree `m`: the differential `d` plus, with the
sign `(-1)^m`, the alternating sum of the maps that forget one of the members. -/
def cechDifferential (d : A → A) (m : ℤ) (c : CechFamily A ι) : CechFamily A ι := fun p i =>
  d (c p i) +
    m.negOnePow • ∑ r : Fin (p + 2), (r : ℤ).negOnePow • ∑ᶠ j, c (p + 1) (Fin.insertNth r j i)

/-- The map of the Čech complex to the complex on the whole: the sum over the single members. -/
def cechAugmentation (c : CechFamily A ι) : A :=
  ∑ᶠ j, c 0 fun _ => j

/-- The precosheaf `U ↦ S U` of complexes, with inclusions and the differential `d`, is a
**cosheaf** for Weiss covers in the derived sense: for every Weiss cover of an open `U` the map of
the Čech complex to the complex of `U` is a quasi-isomorphism. -/
def IsCosheaf (S : Opens X → ℤ → Set A) (d : A → A) : Prop :=
  ∀ (U : Opens X) (ι : Type w) (V : ι → Opens X), U.IsWeissCover V →
    IsQuasiIsoOn (fun m => {c | IsCechCochain S V m c}) (cechDifferential d) (S U) (fun _ => d)
      cechAugmentation

/-- The series `x` without its terms of degree `k` and more. -/
def truncate {P : ℕ → Type v} [∀ j, AddCommGroup (P j)] (k : ℕ) (x : (j : ℕ) → P j) :
    (j : ℕ) → P j := fun j => if j < k then x j else 0

end WeissDescent

open WeissDescent in
/-- The precosheaf `U ↦ S U` of complexes of formal series, with inclusions and the differential
`d`, **satisfies descent for Weiss covers**: for every Weiss cover of an open `U` the complex of `U`
is quasi-isomorphic to the Čech complex, up to terms of degree `k` and more for every `k`.

See more: costello-gwilliam-factorization-algebra p.8
Convention: the derived condition of the page's remark, for values which are complexes of formal series in one product, with inclusions as maps, as observables are; they are complete for the canonical filtration of p.12, here by degree, so they and their direct sums are compared modulo each of its steps. For series of terms of degree 0 alone this is the remark's condition itself. -/
structure SatisfiesWeissDescent {X : Type w} [TopologicalSpace X] {P : ℕ → Type v}
    [∀ j, AddCommGroup (P j)] (S : Opens X → ℤ → Set ((j : ℕ) → P j))
    (d : ((j : ℕ) → P j) → (j : ℕ) → P j) : Prop where
  /-- The truncated series form a cosheaf for Weiss covers. -/
  isCosheaf : ∀ k, IsCosheaf (fun U q => truncate k '' S U q) fun x => truncate k (d x)
  /-- The elements are the series all of whose truncations are elements. -/
  mem_iff : ∀ U q x, x ∈ S U q ↔ ∀ k, truncate k x ∈ S U q
  /-- The terms of `d x` of degree less than `k` depend only on those of `x`. -/
  truncate_d : ∀ U q, ∀ x ∈ S U q, ∀ k, truncate k (d x) = truncate k (d (truncate k x))

/-- `e` exhibits `F` as the **prefactorization algebra of the elements** `S U p` of the module
`V`, with differential `d`, product `mul` and unit `one`: for each open and degree `e` is a
linear bijection onto `S U p`, which turns the extension maps into inclusions, the differential
into `d`, the products of disjoint opens into `mul` and the unit into `one`.

See more: costello-gwilliam-factorization-algebra p.11
See more: standard notion (auxiliary: a prefactorization algebra presented by elements of one module, with inclusions as extensions)
Convention: a prefactorization algebra is identified by e with its image in the module in which its values are cut out, for any values, as quantum ones are, where that page has commutative algebras of functions on solutions; as there, all structure maps come from one product and inclusion maps, here inclusions. -/
structure PrefactorizationAlgebra.IsAlgebraOfElements {R : Type*} [CommRing R] {X : Type w}
    [TopologicalSpace X] {V : Type u} [AddCommGroup V] [Module R V]
    (F : PrefactorizationAlgebra.{v} R X) (e : ∀ U p, (F.obj U).X p →ₗ[R] V)
    (S : Opens X → ℤ → Set V) (one : V) (mul : V → V → V) (d : V → V) : Prop where
  /-- The map is injective. -/
  injective : ∀ U p, Function.Injective (e U p)
  /-- Its image consists of the elements of the open in that degree. -/
  range_eq : ∀ U p, Set.range (e U p) = S U p
  /-- The extension maps are the inclusions. -/
  map_extend : ∀ {U W : Opens X} (h : U ≤ W) (p : ℤ) (a : (F.obj U).X p),
    e W p ((F.extend h).f p a) = e U p a
  /-- The differential is `d`. -/
  map_d : ∀ (U : Opens X) (p : ℤ) (a : (F.obj U).X p),
    e U (p + 1) ((F.obj U).d p (p + 1) a) = d (e U p a)
  /-- The products are `mul`. -/
  map_mul : ∀ {U U' W : Opens X} (hU : U ≤ W) (hU' : U' ≤ W) (h : Disjoint U U') {p q r : ℤ}
    (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj U').X q),
    e W r (F.mul hU hU' h hr a b) = mul (e U p a) (e U' q b)
  /-- The unit is `one`. -/
  map_one : e ⊥ 0 F.one = one
