/-
Cochains on a space with a shift: supports bounded below, bounded above, bounded on both sides.
-/
import Canon.Lemmas.Duality.MilnorShift.Support
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Data.Finsupp.Basic

/-!
# Cochains with supports bounded in the direction of a shift

Let `X` be a space with a homeomorphism `τ`, a continuous height function `h` with
`h (τ x) = h x + 1`, and a directed family of closed subsets of `X`, each invariant under `τ`:
the situation of an infinite cyclic covering, the family being the preimages of the compact
subsets of the base.  This file introduces four complexes of singular cochains:

* the cochains supported in a member of the family;
* those supported in the part of a member where `h` is bounded below;
* those supported in the part of a member where `h` is bounded above;
* those supported in the part of a member where `h` is bounded on both sides.

The second and the third are each stable under the coboundary and under the shift, their sum is
the first, and the fourth lies in their intersection.

## Main definitions

* `AlgebraicTopology.MilnorShift.ShiftData X`: the data `τ`, `h` and the family of supports.
* `ShiftData.proper`, `ShiftData.above`, `ShiftData.below`, `ShiftData.bounded`: the four
  submodules of cochains in every degree.
* `ShiftData.shiftPow i`: the action of the `i`-th power of the shift on cochains, which moves
  supports up by `i`.
* `ShiftData.act q`: the action of a finite combination `q` of powers of the shift.
* `ShiftData.reverse`: the same space with the inverse shift and the opposite height.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology.MilnorShift

/-- A space with a shift: a homeomorphism `τ` of `X`, a continuous height function which `τ`
raises by one, and a non-empty directed family of closed subsets of `X`, the supports, each
invariant under `τ`. -/
structure ShiftData (X : Type u) [TopologicalSpace X] where
  /-- The shift. -/
  τ : X ≃ₜ X
  /-- The height function. -/
  height : X → ℝ
  /-- The height function is continuous. -/
  continuous_height : Continuous height
  /-- The shift raises the height by one. -/
  height_τ : ∀ x, height (τ x) = height x + 1
  /-- The family of supports. -/
  supports : Set (Set X)
  /-- There is a support. -/
  nonempty_supports : supports.Nonempty
  /-- Two supports lie in a third one. -/
  directed : ∀ S ∈ supports, ∀ T ∈ supports, ∃ W ∈ supports, S ∪ T ⊆ W
  /-- The supports are closed. -/
  isClosed_of_mem : ∀ S ∈ supports, IsClosed S
  /-- The supports are invariant under the shift. -/
  τ_mem_iff : ∀ S ∈ supports, ∀ x, τ x ∈ S ↔ x ∈ S

namespace ShiftData

variable {X : Type u} [TopologicalSpace X] (D : ShiftData X)

/-! ### Powers of the shift -/

/-- The `i`-th power of the shift raises the height by `i`. -/
theorem height_zpow (i : ℤ) (x : X) : D.height ((D.τ ^ i) x) = D.height x + i := by
  have hnat : ∀ (k : ℕ) (x : X), D.height ((D.τ ^ k) x) = D.height x + k := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Homeomorph.mul_apply, D.height_τ, ih]
      push_cast
      ring
  obtain ⟨k, rfl | rfl⟩ := i.eq_nat_or_neg
  · rw [zpow_natCast, hnat]
    norm_cast
  · have h := hnat k ((D.τ ^ (-(k : ℤ))) x)
    rw [← Homeomorph.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero] at h
    rw [Homeomorph.one_apply] at h
    push_cast
    linarith

/-- The supports are invariant under the powers of the shift. -/
theorem zpow_mem_iff {S : Set X} (hS : S ∈ D.supports) (i : ℤ) (x : X) :
    (D.τ ^ i) x ∈ S ↔ x ∈ S := by
  have hnat : ∀ (k : ℕ) (x : X), (D.τ ^ k) x ∈ S ↔ x ∈ S := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Homeomorph.mul_apply, D.τ_mem_iff S hS, ih]
  obtain ⟨k, rfl | rfl⟩ := i.eq_nat_or_neg
  · rw [zpow_natCast, hnat]
  · have h := hnat k ((D.τ ^ (-(k : ℤ))) x)
    rw [← Homeomorph.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero] at h
    rw [Homeomorph.one_apply] at h
    exact h.symm

/-! ### Parts of a support -/

/-- The part of `S` at height at least `m`. -/
def upper (S : Set X) (m : ℝ) : Set X := S ∩ {x | m ≤ D.height x}

/-- The part of `S` at height at most `m`. -/
def lower (S : Set X) (m : ℝ) : Set X := S ∩ {x | D.height x ≤ m}

/-- The part of `S` at height between `m` and `m'`. -/
def slab (S : Set X) (m m' : ℝ) : Set X := S ∩ {x | m ≤ D.height x ∧ D.height x ≤ m'}

/-- The part of a support above a height grows with the support and as the height decreases. -/
theorem upper_mono {S T : Set X} (h : S ⊆ T) {m m' : ℝ} (hm : m' ≤ m) :
    D.upper S m ⊆ D.upper T m' :=
  fun _ hx => ⟨h hx.1, hm.trans hx.2⟩

/-- The part of a support below a height grows with the support and with the height. -/
theorem lower_mono {S T : Set X} (h : S ⊆ T) {m m' : ℝ} (hm : m ≤ m') :
    D.lower S m ⊆ D.lower T m' :=
  fun _ hx => ⟨h hx.1, le_trans hx.2 hm⟩

/-- The part of a support between two heights grows with the support and with the interval
of heights. -/
theorem slab_mono {S T : Set X} (h : S ⊆ T) {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    D.slab S a b ⊆ D.slab T a' b' :=
  fun _ hx => ⟨h hx.1, ha.trans hx.2.1, hx.2.2.trans hb⟩

/-- The part of `S` above a height lies in `S`. -/
theorem upper_subset (S : Set X) (m : ℝ) : D.upper S m ⊆ S := Set.inter_subset_left

/-- The part of `S` below a height lies in `S`. -/
theorem lower_subset (S : Set X) (m : ℝ) : D.lower S m ⊆ S := Set.inter_subset_left

/-- The part of `S` between `m` and `m'` lies in the part above `m`. -/
theorem slab_subset_upper (S : Set X) (m m' : ℝ) : D.slab S m m' ⊆ D.upper S m :=
  fun _ hx => ⟨hx.1, hx.2.1⟩

/-- The part of `S` between `m` and `m'` lies in the part below `m'`. -/
theorem slab_subset_lower (S : Set X) (m m' : ℝ) : D.slab S m m' ⊆ D.lower S m' :=
  fun _ hx => ⟨hx.1, hx.2.2⟩

/-- The parts of `S` above `m` and below `m'` meet in the part between `m` and `m'`. -/
theorem upper_inter_lower (S : Set X) (m m' : ℝ) :
    D.upper S m ∩ D.lower S m' = D.slab S m m' := by
  ext x
  constructor
  · rintro ⟨⟨hS, hm⟩, -, hm'⟩
    exact ⟨hS, hm, hm'⟩
  · rintro ⟨hS, hm, hm'⟩
    exact ⟨⟨hS, hm⟩, hS, hm'⟩

/-- A support is the union of its parts above and below any height. -/
theorem upper_union_lower (S : Set X) (m : ℝ) : D.upper S m ∪ D.lower S m = S := by
  ext x
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro hx
    rcases le_total m (D.height x) with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩

/-- The part of a support above a height is closed. -/
theorem isClosed_upper {S : Set X} (hS : S ∈ D.supports) (m : ℝ) : IsClosed (D.upper S m) :=
  (D.isClosed_of_mem S hS).inter (isClosed_le continuous_const D.continuous_height)

/-- The part of a support below a height is closed. -/
theorem isClosed_lower {S : Set X} (hS : S ∈ D.supports) (m : ℝ) : IsClosed (D.lower S m) :=
  (D.isClosed_of_mem S hS).inter (isClosed_le D.continuous_height continuous_const)

/-- A singular simplex lies below some height. -/
theorem exists_forall_height_le {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ∃ d : ℝ, ∀ x ∈ simplexRange σ, D.height x ≤ d := by
  obtain ⟨d, hd⟩ := ((isCompact_simplexRange σ).image D.continuous_height).bddAbove
  exact ⟨d, fun x hx => hd ⟨x, hx, rfl⟩⟩

/-! ### The four complexes -/

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- The cochains supported in a member of the family of supports. -/
def proper (n : ℕ) : Submodule R (singularCochain X A n) where
  carrier := {φ | ∃ S ∈ D.supports, SupportedIn φ S}
  zero_mem' := by
    obtain ⟨S, hS⟩ := D.nonempty_supports
    exact ⟨S, hS, SupportedIn.zero S⟩
  add_mem' := by
    rintro φ ψ ⟨S, hS, h⟩ ⟨T, hT, h'⟩
    obtain ⟨W, hW, hsub⟩ := D.directed S hS T hT
    exact ⟨W, hW, (h.mono (Set.subset_union_left.trans hsub)).add
      (h'.mono (Set.subset_union_right.trans hsub))⟩
  smul_mem' := by
    rintro r φ ⟨S, hS, h⟩
    exact ⟨S, hS, h.smul r⟩

/-- The cochains with support bounded below: supported in the part of a support above some
height. -/
def above (n : ℕ) : Submodule R (singularCochain X A n) where
  carrier := {φ | ∃ S ∈ D.supports, ∃ m : ℝ, SupportedIn φ (D.upper S m)}
  zero_mem' := by
    obtain ⟨S, hS⟩ := D.nonempty_supports
    exact ⟨S, hS, 0, SupportedIn.zero _⟩
  add_mem' := by
    rintro φ ψ ⟨S, hS, m, h⟩ ⟨T, hT, m', h'⟩
    obtain ⟨W, hW, hsub⟩ := D.directed S hS T hT
    exact ⟨W, hW, min m m',
      (h.mono (D.upper_mono (Set.subset_union_left.trans hsub) (min_le_left _ _))).add
        (h'.mono (D.upper_mono (Set.subset_union_right.trans hsub) (min_le_right _ _)))⟩
  smul_mem' := by
    rintro r φ ⟨S, hS, m, h⟩
    exact ⟨S, hS, m, h.smul r⟩

/-- The cochains with support bounded above: supported in the part of a support below some
height. -/
def below (n : ℕ) : Submodule R (singularCochain X A n) where
  carrier := {φ | ∃ S ∈ D.supports, ∃ m : ℝ, SupportedIn φ (D.lower S m)}
  zero_mem' := by
    obtain ⟨S, hS⟩ := D.nonempty_supports
    exact ⟨S, hS, 0, SupportedIn.zero _⟩
  add_mem' := by
    rintro φ ψ ⟨S, hS, m, h⟩ ⟨T, hT, m', h'⟩
    obtain ⟨W, hW, hsub⟩ := D.directed S hS T hT
    exact ⟨W, hW, max m m',
      (h.mono (D.lower_mono (Set.subset_union_left.trans hsub) (le_max_left _ _))).add
        (h'.mono (D.lower_mono (Set.subset_union_right.trans hsub) (le_max_right _ _)))⟩
  smul_mem' := by
    rintro r φ ⟨S, hS, m, h⟩
    exact ⟨S, hS, m, h.smul r⟩

/-- The cochains with bounded support: supported in the part of a support between two
heights. -/
def bounded (n : ℕ) : Submodule R (singularCochain X A n) where
  carrier := {φ | ∃ S ∈ D.supports, ∃ m m' : ℝ, SupportedIn φ (D.slab S m m')}
  zero_mem' := by
    obtain ⟨S, hS⟩ := D.nonempty_supports
    exact ⟨S, hS, 0, 0, SupportedIn.zero _⟩
  add_mem' := by
    rintro φ ψ ⟨S, hS, a, b, h⟩ ⟨T, hT, a', b', h'⟩
    obtain ⟨W, hW, hsub⟩ := D.directed S hS T hT
    exact ⟨W, hW, min a a', max b b',
      (h.mono (D.slab_mono (Set.subset_union_left.trans hsub) (min_le_left _ _)
        (le_max_left _ _))).add
      (h'.mono (D.slab_mono (Set.subset_union_right.trans hsub) (min_le_right _ _)
        (le_max_right _ _)))⟩
  smul_mem' := by
    rintro r φ ⟨S, hS, a, b, h⟩
    exact ⟨S, hS, a, b, h.smul r⟩

variable {R A}

/-- Membership in `proper`: support in a member of the family. -/
theorem mem_proper {n : ℕ} {φ : singularCochain X A n} :
    φ ∈ D.proper R A n ↔ ∃ S ∈ D.supports, SupportedIn φ S := Iff.rfl

/-- Cochains with support bounded below are supported in a member of the family. -/
theorem above_le_proper (n : ℕ) : D.above R A n ≤ D.proper R A n := by
  rintro φ ⟨S, hS, m, h⟩
  exact ⟨S, hS, h.mono (D.upper_subset S m)⟩

/-- Cochains with support bounded above are supported in a member of the family. -/
theorem below_le_proper (n : ℕ) : D.below R A n ≤ D.proper R A n := by
  rintro φ ⟨S, hS, m, h⟩
  exact ⟨S, hS, h.mono (D.lower_subset S m)⟩

/-- Cochains with bounded support have support bounded below. -/
theorem bounded_le_above (n : ℕ) : D.bounded R A n ≤ D.above R A n := by
  rintro φ ⟨S, hS, m, m', h⟩
  exact ⟨S, hS, m, h.mono (D.slab_subset_upper S m m')⟩

/-- Cochains with bounded support have support bounded above. -/
theorem bounded_le_below (n : ℕ) : D.bounded R A n ≤ D.below R A n := by
  rintro φ ⟨S, hS, m, m', h⟩
  exact ⟨S, hS, m', h.mono (D.slab_subset_lower S m m')⟩

/-- A cochain supported in a member of the family is the sum of a cochain with support bounded
below and a cochain with support bounded above. -/
theorem exists_add_of_mem_proper {n : ℕ} {φ : singularCochain X A n}
    (h : φ ∈ D.proper R A n) :
    ∃ φ₁ ∈ D.above R A n, ∃ φ₂ ∈ D.below R A n, φ = φ₁ + φ₂ := by
  obtain ⟨S, hS, hφ⟩ := h
  rw [← D.upper_union_lower S 0] at hφ
  obtain ⟨φ₁, φ₂, e, h₁, h₂⟩ := exists_add_of_supportedIn_union hφ
  exact ⟨φ₁, ⟨S, hS, 0, h₁⟩, φ₂, ⟨S, hS, 0, h₂⟩, e⟩

/-- The coboundary of a cochain with support bounded below has support bounded below. -/
theorem coboundary_mem_above {n : ℕ} {φ : singularCochain X A n} (h : φ ∈ D.above R A n) :
    singularCoboundary R X A n φ ∈ D.above R A (n + 1) := by
  obtain ⟨S, hS, m, hφ⟩ := h
  exact ⟨S, hS, m, hφ.coboundary R⟩

/-- The coboundary of a cochain with support bounded above has support bounded above. -/
theorem coboundary_mem_below {n : ℕ} {φ : singularCochain X A n} (h : φ ∈ D.below R A n) :
    singularCoboundary R X A n φ ∈ D.below R A (n + 1) := by
  obtain ⟨S, hS, m, hφ⟩ := h
  exact ⟨S, hS, m, hφ.coboundary R⟩

/-- A cochain with support bounded below and bounded above is supported, for some support `S`
and heights `m`, `m'`, in the part of `S` above `m` and in the part of `S` below `m'`. -/
theorem exists_supportedIn_of_mem_above_of_mem_below {n : ℕ} {φ : singularCochain X A n}
    (h : φ ∈ D.above R A n) (h' : φ ∈ D.below R A n) :
    ∃ S ∈ D.supports, ∃ m m' : ℝ, SupportedIn φ (D.upper S m) ∧ SupportedIn φ (D.lower S m') := by
  obtain ⟨S, hS, m, hφ⟩ := h
  obtain ⟨T, hT, m', hφ'⟩ := h'
  obtain ⟨W, hW, hsub⟩ := D.directed S hS T hT
  exact ⟨W, hW, m, m', hφ.mono (D.upper_mono (Set.subset_union_left.trans hsub) le_rfl),
    hφ'.mono (D.lower_mono (Set.subset_union_right.trans hsub) le_rfl)⟩

/-- A cochain of degree zero with support bounded below and bounded above has bounded
support. -/
theorem mem_bounded_zero_of_mem_above_of_mem_below {φ : singularCochain X A 0}
    (h : φ ∈ D.above R A 0) (h' : φ ∈ D.below R A 0) : φ ∈ D.bounded R A 0 := by
  obtain ⟨S, hS, m, m', h₁, h₂⟩ := D.exists_supportedIn_of_mem_above_of_mem_below h h'
  refine ⟨S, hS, m, m', ?_⟩
  rw [← D.upper_inter_lower]
  exact h₁.inter_of_zero h₂

end ShiftData

end AlgebraicTopology.MilnorShift
