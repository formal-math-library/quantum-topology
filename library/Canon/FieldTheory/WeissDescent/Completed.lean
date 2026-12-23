/-
Descent for Weiss covers with completed direct sums.
-/
import Canon.FieldTheory.WeissDescent
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Weiss descent with completed direct sums

The observables of a perturbative field theory are formal series, and an observable on an open set
is a sum of observables on the members of a Weiss cover only if infinite sums are allowed, finite
in each order.  They form a prefactorization algebra with values in complete filtered complexes,
and the direct sums in the Čech complex of a cover are those of such complexes: completed for the
filtration.  For the filtration that ends after one step they are the plain direct sums.

## Main definitions

* `IsCompleteFiltration`: complete filtrations of a prefactorization algebra.
* `SatisfiesCompletedWeissDescent`: descent for Weiss covers with completed direct sums.
-/

open TopologicalSpace CategoryTheory

noncomputable section

universe u v w

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]

/-- The subsets `S k U p` are a **complete filtration** of the prefactorization algebra `F`: on each
open and in each degree they form a decreasing sequence of submodules that begins with everything,
the differential and the products respect them, and a sequence of elements that become compatible
modulo these submodules has exactly one limit.  So `F` has values in complete filtered complexes.

See more: standard notion (complete filtered cochain complexes and algebras in them; Costello and Gwilliam, Factorization algebras in quantum field theory 2, pro-cochain complexes) -/
structure IsCompleteFiltration (F : PrefactorizationAlgebra.{v} R X)
    (S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p)) : Prop where
  /-- It begins with everything. -/
  zero : ∀ U p, S 0 U p = Set.univ
  /-- It decreases. -/
  succ_subset : ∀ k U p, S (k + 1) U p ⊆ S k U p
  /-- It consists of submodules. -/
  exists_submodule : ∀ k U p, ∃ N : Submodule R ((F.obj U).X p), (N : Set _) = S k U p
  /-- The differential respects it. -/
  d_mem : ∀ k U p, ∀ a ∈ S k U p, (F.obj U).d p (p + 1) a ∈ S k U (p + 1)
  /-- The products respect it, and so do the extensions, which are products with the unit. -/
  mul_mem : ∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
    (hr : p + q = r) (j k : ℕ), ∀ a ∈ S j U p, ∀ b ∈ S k V q, F.mul hU hV h hr a b ∈ S (j + k) W r
  /-- Limits are unique. -/
  eq_zero : ∀ U p a, (∀ k, a ∈ S k U p) → a = 0
  /-- Limits exist. -/
  exists_limit : ∀ U p (a : ℕ → (F.obj U).X p), (∀ k, a (k + 1) - a k ∈ S k U p) →
    ∃ b, ∀ k, b - a k ∈ S k U p

/-- The sum of a family in a group, for the topology given by the cosets of the subgroups `N k`. -/
def filteredSum {A : Type*} [AddCommGroup A] (N : ℕ → Set A) {ι : Type*} (f : ι → A) : A :=
  letI : TopologicalSpace A := .generateFrom {W | ∃ k a, W = {b | b - a ∈ N k}}
  ∑' j, f j

variable (F : PrefactorizationAlgebra.{v} R X) (S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p))
  {ι : Type w} (V : ι → Opens X)

/-- A family with, for every `p`, every `p + 1` members of a cover and every degree, an element on
the intersection of these members. -/
abbrev CechFamily : Type (max v w) :=
  (p : ℕ) → (i : Fin (p + 1) → ι) → (q : ℤ) → (F.obj (⨅ j, V (i j))).X q

/-- An element of degree `m` of the completed Čech complex: a family of elements of degree `m + p`
on the intersections of `p + 1` members, all but finitely many of them in each step of the
filtration.  This is the completed direct sum of the complexes on the intersections. -/
def IsCompletedCechCochain (m : ℤ) (c : CechFamily F V) : Prop :=
  (∀ (p : ℕ) i q, q ≠ m + p → c p i q = 0) ∧
    ∀ k, {σ : Σ p : ℕ, Fin (p + 1) → ι | c σ.1 σ.2 (m + σ.1) ∉ S k _ _}.Finite

variable {V} in
theorem iInf_insertNth_le {p : ℕ} (r : Fin (p + 2)) (j : ι) (i : Fin (p + 1) → ι) :
    ⨅ a, V (Fin.insertNth (α := fun _ => ι) r j i a) ≤ ⨅ a, V (i a) :=
  le_iInf fun a => (iInf_le _ (r.succAbove a)).trans_eq (by rw [Fin.insertNth_apply_succAbove])

/-- The total differential of the Čech complex on degree `m`: the differential on the intersections
plus, with the sign `(-1)^m`, the alternating sum of the maps that forget one of the members. -/
def cechDifferential (m : ℤ) (c : CechFamily F V) : CechFamily F V := fun p i q =>
  (F.obj _).d (q - 1) q (c p i (q - 1)) +
    m.negOnePow • ∑ r : Fin (p + 2), (r : ℤ).negOnePow • filteredSum (fun k => S k _ q) fun j =>
      (F.extend (iInf_insertNth_le r j i)).f q (c (p + 1) (Fin.insertNth r j i) q)

/-- The map of the Čech complex to the complex on an open set with all members in it: the sum over
the single members. -/
def cechAugmentation {U : Opens X} (hV : ∀ i, V i ≤ U) (c : CechFamily F V) :
    ∀ q, (F.obj U).X q := fun q =>
  filteredSum (fun k => S k U q) fun j =>
    (F.extend ((iInf_le _ 0).trans (hV j))).f q (c 0 (fun _ => j) q)

/-- The prefactorization algebra `F` with the complete filtration `S` **satisfies descent for Weiss
covers with completed direct sums**: for every Weiss cover of an open `U` the map of the completed
Čech complex to the complex of `U` is an equivalence of complete filtered complexes, that is, a
quasi-isomorphism on every step of the filtration.

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, factorization algebras in pro-cochain complexes: Čech complexes of Weiss covers with completed direct sums)
Convention: direct sums are those of complete filtered complexes, hence completed; if S 1 = 0 they are the plain ones, and the condition is the derived one of costello-gwilliam-factorization-algebra p.8. Tuples of members are ordered, repeats allowed. -/
def SatisfiesCompletedWeissDescent : Prop :=
  IsCompleteFiltration F S ∧
    ∀ (U : Opens X) (ι : Type w) (V : ι → Opens X) (hV : U.IsWeissCover V) (k : ℕ),
      IsQuasiIsoOn
        (fun m => {c | IsCompletedCechCochain F S V m c ∧ ∀ p i q, c p i q ∈ S k _ q})
        (cechDifferential F S V)
        (fun m => {b : ∀ q, (F.obj U).X q | (∀ q, q ≠ m → b q = 0) ∧ ∀ q, b q ∈ S k U q})
        (fun _ b q => (F.obj U).d (q - 1) q (b (q - 1))) (cechAugmentation F S V hV.1)

end FurtherNotions.PrefactorizationAlgebra
