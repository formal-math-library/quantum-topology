/-
Čech cohomology with coefficients in continuous functions.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Čech cohomology

A cover of a space `X` by an open neighbourhood `U x` of each point `x` refines every open cover
that has `U x` inside one of its members.  So the Čech cohomology of `X` is the limit over these
covers, and a cochain is a family of functions, one for each tuple of points, which matter on the
overlaps of the members of a fine enough cover.

## Main definitions

* `CechCohomology X A n`: the cohomology of degree `n` with coefficients in the continuous functions
  with values in `A`.
* `CechCohomology.IsExpConnected`: the connecting map of the exponential sequence, as a relation.
-/

open Filter TopologicalSpace Topology

universe u v

namespace CechCohomology

variable (X : Type u) [TopologicalSpace X] (A : Type v)

/-- The pairs of an `n`-tuple `s` of points and a point of the overlap
`U (s 0) ∩ ⋯ ∩ U (s (n - 1))`, for fine enough covers `U`: a statement on them holds eventually if
it holds for one cover. -/
def overlaps (n : ℕ) : Filter ((Fin n → X) × X) :=
  ⨅ U : (x : X) → OpenNhdsOf x, 𝓟 {p | ∀ i, p.2 ∈ U (p.1 i)}

variable {X}

theorem eventually_overlaps {n : ℕ} {P : (Fin n → X) × X → Prop} :
    (∀ᶠ p in overlaps X n, P p) ↔
      ∃ U : (x : X) → OpenNhdsOf x, ∀ s x, (∀ i, x ∈ U (s i)) → P (s, x) := by
  have h : Directed (· ≥ ·) fun U : (x : X) → OpenNhdsOf x =>
      𝓟 {p : (Fin n → X) × X | ∀ i, p.2 ∈ U (p.1 i)} := fun U V =>
    ⟨fun x => U x ⊓ V x, principal_mono.2 fun _ hp i => (hp i).1,
      principal_mono.2 fun _ hp i => (hp i).2⟩
  rw [Filter.Eventually, overlaps, mem_iInf_of_directed h]
  simp only [mem_principal, Set.subset_def, Prod.forall]
  rfl

omit [TopologicalSpace X] in
/-- The coboundary: the alternating sum over the omitted entries. -/
def coboundary {M : Type*} [AddCommGroup M] {n : ℕ} :
    ((Fin n → X) → M) →+ (Fin (n + 1) → X) → M where
  toFun c s := ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • c (i.removeNth s)
  map_zero' := by
    funext s
    simp
  map_add' c c' := by
    funext s
    simp [Finset.sum_add_distrib]

variable (X) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] (n : ℕ)

/-- The cocycles of degree `n`: families of functions that are continuous on the overlaps of `n + 1`
members of a fine enough cover, and have coboundary zero on those of `n + 2`. -/
def cocycles : AddSubgroup ((Fin (n + 1) → X) → X → A) where
  carrier := {c | (∀ᶠ p in overlaps X (n + 1), ContinuousAt (c p.1) p.2) ∧
    ∀ᶠ p in overlaps X (n + 2), coboundary c p.1 p.2 = 0}
  zero_mem' := ⟨.of_forall fun _ => continuousAt_const, .of_forall fun _ => by simp⟩
  add_mem' ha hb := by
    refine ⟨?_, ?_⟩
    · filter_upwards [ha.1, hb.1] with p h k using h.add k
    · filter_upwards [ha.2, hb.2] with p h k
      simp [h, k]
  neg_mem' ha := by
    refine ⟨?_, ?_⟩
    · filter_upwards [ha.1] with p h using h.neg
    · filter_upwards [ha.2] with p h
      simp [h]

/-- The cocycles of degree `n` that are, on a fine enough cover, the coboundary of a cochain of
degree `n - 1`, which is zero for `n = 0`. -/
def coboundaries : AddSubgroup (cocycles X A n) where
  carrier := {c | ∃ b : (Fin n → X) → X → A, (n = 0 → b = 0) ∧
    (∀ᶠ p in overlaps X n, ContinuousAt (b p.1) p.2) ∧
      ∀ᶠ p in overlaps X (n + 1), c.1 p.1 p.2 = coboundary b p.1 p.2}
  zero_mem' := ⟨0, fun _ => rfl, .of_forall fun _ => continuousAt_const,
    .of_forall fun _ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha0, ha, ha'⟩ ⟨b, hb0, hb, hb'⟩
    refine ⟨a + b, fun h => by rw [ha0 h, hb0 h, add_zero], ?_, ?_⟩
    · filter_upwards [ha, hb] with p h k using h.add k
    · filter_upwards [ha', hb'] with p h k
      simp [h, k]
  neg_mem' := by
    rintro _ ⟨a, ha0, ha, ha'⟩
    refine ⟨-a, fun h => by rw [ha0 h, neg_zero], ?_, ?_⟩
    · filter_upwards [ha] with p h using h.neg
    · filter_upwards [ha'] with p h
      simp [h]

end CechCohomology

/-- The Čech cohomology of degree `n` of a space `X` with coefficients in the sheaf of continuous
functions with values in a topological abelian group `A`.

See more: standard textbooks -/
abbrev CechCohomology (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] (n : ℕ) : Type (max u v) :=
  CechCohomology.cocycles X A n ⧸ CechCohomology.coboundaries X A n

/-- Two classes are **connected by the exponential sequence** `0 → ℤ → ℂ → ℂˣ → 1` if the first is
that of a cocycle `exp (2πi a)` and the second that of the coboundary of the logarithms `a`. -/
def CechCohomology.IsExpConnected {X : Type u} [TopologicalSpace X] {n : ℕ}
    (w : CechCohomology X (Additive ℂˣ) n) (v : CechCohomology X ℤ (n + 1)) : Prop :=
  ∃ (a : (Fin (n + 1) → X) → X → ℂ) (c : cocycles X (Additive ℂˣ) n) (m : cocycles X ℤ (n + 1)),
    (∀ᶠ p in overlaps X (n + 1), ContinuousAt (a p.1) p.2) ∧
      (∀ᶠ p in overlaps X (n + 1),
        Complex.exp (2 * Real.pi * Complex.I * a p.1 p.2) = (c.1 p.1 p.2).toMul) ∧
      (∀ᶠ p in overlaps X (n + 2), coboundary a p.1 p.2 = m.1 p.1 p.2) ∧ w = c ∧ v = m
