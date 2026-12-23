/-
Canonical truncations of complexes with local conditions.
-/
import Canon.Lemmas.DeligneWeight.Comparison.CechComplex

/-!
# Canonical truncations

Let a complex with local conditions have elements that can be restricted: the step `0` over `V`
consists of all elements of a degree, the steps below of those that vanish over `V`.  Its canonical
truncations form another filtration: over `V` the elements of the step `m` vanish in the degrees
above `m`, and in the degree `m` they are closed.  A map that near each point is a quasi-isomorphism
is one for all the truncations.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.ofVanishing`: the complex with local conditions of a graded
  group with subgroups of elements that vanish over sets.
* `FurtherNotions.DeligneWeight.LocalComplex.truncate F`: the canonical truncations.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.Hom.IsLocalQuasiIso.truncate`: local quasi-isomorphisms are
  local quasi-isomorphisms of the truncations.
-/

open Topology Set

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u v v'

/-- The complex with local conditions of a complex with the groups `degree n` of elements of degree
`n`, where `vanish V` consists of the elements that vanish over `V`: all elements belong to the step
`0`, and to the steps below over `V` if they vanish over `V`. -/
abbrev ofVanishing {X : Type u} {A : Type v} [AddCommGroup A] (d : A →+ A)
    (degree : ℤ → AddSubgroup A) (vanish : Set X → AddSubgroup A) (d_d : ∀ a, d (d a) = 0)
    (d_degree : ∀ {n a}, a ∈ degree n → d a ∈ degree (n + 1)) (anti : Antitone vanish)
    (d_vanish : ∀ {V a}, a ∈ vanish V → d a ∈ vanish V) (empty : vanish ∅ = ⊤) :
    LocalComplex.{u, v} X where
  A := A
  d := d
  P V n m := degree n ⊓ if 0 ≤ m then ⊤ else vanish V
  d_d := d_d
  anti h n m a ha := ⟨ha.1, by
    by_cases hm : 0 ≤ m
    · simp [hm]
    · simpa [hm] using anti h (by simpa [hm] using ha.2)⟩
  mono {V n m m'} h a ha := ⟨ha.1, by
    by_cases hm' : 0 ≤ m'
    · simp [hm']
    · simpa [hm', show ¬0 ≤ m by omega] using ha.2⟩
  d_mem {V n m a} ha := ⟨d_degree ha.1, by
    by_cases hm : 0 ≤ m
    · simp [hm]
    · simpa [hm] using d_vanish (by simpa [hm] using ha.2)⟩
  mem_empty ha m' := ⟨ha.1, by simp [empty]⟩

theorem mem_ofVanishing {X : Type u} {A : Type v} [AddCommGroup A] {d : A →+ A}
    {degree : ℤ → AddSubgroup A} {vanish : Set X → AddSubgroup A} {d_d : ∀ a, d (d a) = 0}
    {d_degree : ∀ {n a}, a ∈ degree n → d a ∈ degree (n + 1)} {anti : Antitone vanish}
    {d_vanish : ∀ {V a}, a ∈ vanish V → d a ∈ vanish V} {empty : vanish ∅ = ⊤} {V : Set X}
    {n m : ℤ} {a : A} :
    a ∈ (ofVanishing d degree vanish d_d d_degree anti d_vanish empty).P V n m ↔
      a ∈ degree n ∧ (m < 0 → a ∈ vanish V) := by
  by_cases hm : 0 ≤ m
  · simp [hm, hm.not_gt]
  · simp [hm, not_le.1 hm]

variable {X : Type u}

/-- The **canonical truncations** of a complex with local conditions whose steps `0` and `-1`
consist of all elements and of those that vanish over a set: in the step `m` the elements vanish in
the degrees above `m`, and those of degree `m` are closed. -/
abbrev truncate (F : LocalComplex.{u, v} X) : LocalComplex.{u, v} X where
  A := F.A
  d := F.d
  P V n m :=
    { carrier := {a | a ∈ F.P V n 0 ∧ (m < n → a ∈ F.P V n (-1)) ∧
        (m ≤ n → F.d a ∈ F.P V (n + 1) (-1))}
      zero_mem' := ⟨zero_mem _, fun _ => zero_mem _, fun _ => by simp [zero_mem]⟩
      add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun h => add_mem (ha.2.1 h) (hb.2.1 h),
        fun h => by simpa using add_mem (ha.2.2 h) (hb.2.2 h)⟩
      neg_mem' := fun ha => ⟨neg_mem ha.1, fun h => neg_mem (ha.2.1 h),
        fun h => by simpa using ha.2.2 h⟩ }
  d_d := F.d_d
  anti h _ _ _ ha :=
    ⟨F.anti h ha.1, fun hm => F.anti h (ha.2.1 hm), fun hm => F.anti h (ha.2.2 hm)⟩
  mono h _ ha := ⟨ha.1, fun hm => ha.2.1 (by omega), fun hm => ha.2.2 (by omega)⟩
  d_mem ha := ⟨F.d_mem ha.1, fun hm => ha.2.2 (by omega), fun _ => by simp [F.d_d, zero_mem]⟩
  mem_empty ha _ := ⟨ha.1, fun _ => F.mem_empty ha.1 _, fun _ => F.mem_empty (F.d_mem ha.1) _⟩

variable {F : LocalComplex.{u, v} X} {G : LocalComplex.{u, v'} X} {V : Set X} {n m : ℤ}

theorem mem_truncate {a : F.A} : a ∈ F.truncate.P V n m ↔ a ∈ F.P V n 0 ∧
    (m < n → a ∈ F.P V n (-1)) ∧ (m ≤ n → F.d a ∈ F.P V (n + 1) (-1)) := Iff.rfl

/-- In the degrees below `m` the truncation contains all elements. -/
theorem mem_truncate_of_lt {a : F.A} (ha : a ∈ F.P V n 0) (h : n < m) : a ∈ F.truncate.P V n m :=
  ⟨ha, fun _ => by omega, fun _ => by omega⟩

/-- Elements that vanish over a set belong to all truncations. -/
theorem mem_truncate_of_vanish {a : F.A} (h : a ∈ F.P V n (-1)) : a ∈ F.truncate.P V n m :=
  ⟨F.mono (by omega) h, fun _ => h, fun _ => F.d_mem h⟩

/-- The truncations of a complex that is bounded below are bounded below. -/
theorem IsBoundedBelow.truncate (h : F.IsBoundedBelow) : F.truncate.IsBoundedBelow := by
  obtain ⟨k, hk⟩ := h 0
  exact fun m => ⟨k, fun V n hn a ha => mem_truncate_of_vanish (hk V n hn a ha.1)⟩

namespace Hom

/-- A map of complexes with local conditions is one of the truncations. -/
abbrev truncate (φ : F.Hom G) : F.truncate.Hom G.truncate where
  f := φ.f
  f_d := φ.f_d
  f_mem ha := ⟨φ.f_mem ha.1, fun h => φ.f_mem (ha.2.1 h), fun h => by
    have := φ.f_mem (ha.2.2 h)
    rwa [φ.f_d] at this⟩

variable {φ : F.Hom G}

/-- For a cocycle of the cone of a map of truncations there is a cocycle of the cone of the map
itself, such that the former is a coboundary over each smaller set where the latter is one. -/
theorem exists_truncate {a : φ.truncate.cone.A} (ha : a ∈ φ.truncate.cone.P V n m)
    (hda : φ.truncate.cone.d a ∈ φ.truncate.cone.P V (n + 1) (m - 1)) :
    ∃ b ∈ φ.cone.P V n 0, φ.cone.d b ∈ φ.cone.P V (n + 1) (-1) ∧ ∀ V' ⊆ V,
      (∃ c ∈ φ.cone.P V' (n - 1) 0, b - φ.cone.d c ∈ φ.cone.P V' n (-1)) →
        ∃ c ∈ φ.truncate.cone.P V' (n - 1) m,
          a - φ.truncate.cone.d c ∈ φ.truncate.cone.P V' n (m - 1) := by
  have h₁ : a.1 ∈ F.truncate.P V (n + 1) m := ha.1
  have h₂ : a.2 ∈ G.truncate.P V n m := ha.2
  have hd₁ : -F.d a.1 ∈ F.truncate.P V (n + 1 + 1) (m - 1) := hda.1
  have hd₂ : φ.f a.1 + G.d a.2 ∈ G.truncate.P V (n + 1) (m - 1) := hda.2
  by_cases h : n = m - 1 ∨ n = m
  · refine ⟨a, ⟨h₁.1, h₂.1⟩, ⟨hd₁.2.1 (by omega), hd₂.2.1 (by omega)⟩,
      fun V' hV ⟨c, hc, hac⟩ => ⟨c, ⟨⟨hc.1, fun h => by omega, fun h => ?_⟩,
        mem_truncate_of_lt hc.2 (by omega)⟩, mem_truncate_of_vanish hac.1,
          mem_truncate_of_vanish hac.2⟩⟩
    have hac₁ : a.1 - -F.d c.1 ∈ F.P V' (n + 1) (-1) := hac.1
    simpa using sub_mem hac₁ (F.anti hV (h₁.2.1 (by omega)))
  · refine ⟨0, zero_mem _, by simp [zero_mem], fun V' hV _ => ⟨0, zero_mem _, ?_⟩⟩
    rw [map_zero, sub_zero]
    refine ⟨F.truncate.anti hV ?_, G.truncate.anti hV ?_⟩
    · rcases lt_or_ge m n with hmn | hmn
      · exact mem_truncate_of_vanish (h₁.2.1 (by omega))
      · exact ⟨h₁.1, fun h => by omega, fun h => by simpa using hd₁.2.1 (by omega)⟩
    · rcases lt_or_ge m n with hmn | hmn
      · exact mem_truncate_of_vanish (h₂.2.1 (by omega))
      · exact mem_truncate_of_lt h₂.1 (by omega)

/-- A local quasi-isomorphism is one for the canonical truncations. -/
theorem IsLocalQuasiIso.truncate [TopologicalSpace X] (h : φ.IsLocalQuasiIso 0) (m : ℤ) :
    φ.truncate.IsLocalQuasiIso m := by
  intro x N hN n a ha hda
  obtain ⟨b, hb, hdb, hab⟩ := exists_truncate ha hda
  obtain ⟨N', hN', c, hc, hbc⟩ := h x N hN n b hb hdb
  exact ⟨N' ∩ N, Filter.inter_mem hN' hN, hab _ inter_subset_right
    ⟨c, φ.cone.anti inter_subset_left hc, φ.cone.anti inter_subset_left hbc⟩⟩

end Hom

end FurtherNotions.DeligneWeight.LocalComplex
