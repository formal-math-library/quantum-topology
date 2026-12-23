import Canon.Lemmas.Braid.ConfLoop
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Fin.Basic
import Mathlib.Order.WellFounded
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

section

/-
Uniform bounds for loops of configurations, and two lemmas on finite families of real numbers.
-/

/-!
# Uniform bounds for loops of configurations

A loop of configurations with finitely many strands has radii bounded below by a positive
constant and is uniformly continuous, uniformly in the strands.  The file also contains two
lemmas on finite families of real numbers: a family can be made injective by an arbitrarily
small change, and an injective family is sorted by a numbering of its index set.
-/

open scoped ContDiff

namespace Braid

variable {A : Type*}

/-- A property of a strand and an angle that is compatible with full turns holds at all angles as
soon as it holds for the angles of `[0, 2π)`. -/
theorem forall_of_forall_Ico_single {π : Equiv.Perm A} {P : A → ℝ → Prop}
    (hP : ∀ a θ, P a (θ + 2 * Real.pi) ↔ P (π a) θ)
    (h : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), ∀ a, P a θ) (θ : ℝ) (a : A) : P a θ := by
  have hnat : ∀ (k : ℕ) (a : A) (θ : ℝ), P a (θ + k * (2 * Real.pi)) ↔ P ((π ^ k) a) θ := by
    intro k
    induction k with
    | zero => intro a θ; simp
    | succ k ih =>
      intro a θ
      have h1 : θ + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ + k * (2 * Real.pi) + 2 * Real.pi := by
        push_cast; ring
      rw [h1, hP, ih, pow_succ]
      rfl
  obtain ⟨k, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have := (hnat n a θ₀).2 (h θ₀ hθ₀ _)
    simpa using this
  · have h3 := hnat n ((π ^ n)⁻¹ a) (θ₀ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi))
    have h2 : θ₀ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) + n * (2 * Real.pi) = θ₀ := by
      push_cast; ring
    rw [h2] at h3
    have h5 := h3.1 (h θ₀ hθ₀ _)
    simpa using h5

section Finite

variable [Finite A] {π : Equiv.Perm A} {r z : A → ℝ → ℝ}

/-- The radii of a loop of configurations with finitely many strands are bounded below by a
positive constant. -/
theorem IsConfLoop.exists_pos_le (h : IsConfLoop π r z) :
    ∃ m : ℝ, 0 < m ∧ ∀ a θ, m ≤ r a θ := by
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity⟩
  have hstrand : ∀ a, ∃ m : ℝ, 0 < m ∧ ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), m ≤ r a θ := by
    intro a
    obtain ⟨θ₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne (h.continuous_r a).continuousOn
    exact ⟨r a θ₀, h.pos a θ₀, fun θ hθ => hmin hθ⟩
  choose m hm0 hm using hstrand
  obtain ⟨δ, hδ, hδm⟩ := exists_pos_le_of_finite m hm0
  refine ⟨δ, hδ, fun a θ => ?_⟩
  refine forall_of_forall_Ico_single (π := π) (P := fun a θ => δ ≤ r a θ) ?_ ?_ θ a
  · intro a θ
    simp only [h.shift_r]
  · intro θ hθ a
    exact (hδm a).trans (hm a θ ⟨hθ.1, hθ.2.le⟩)

/-- A loop of configurations with finitely many strands is uniformly continuous, uniformly in
the strands. -/
theorem IsConfLoop.exists_modulus (h : IsConfLoop π r z) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ a θ θ', |θ - θ'| ≤ η →
      |r a θ - r a θ'| < ε ∧ |z a θ - z a θ'| < ε := by
  set K : Set ℝ := Set.Icc (-1) (2 * Real.pi + 1) with hK
  have hstrand : ∀ a, ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, ∀ y ∈ K, |x - y| < η →
      |r a x - r a y| < ε ∧ |z a x - z a y| < ε := by
    intro a
    obtain ⟨η₁, hη₁, h1⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (h.continuous_r a).continuousOn) ε hε
    obtain ⟨η₂, hη₂, h2⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (h.continuous_z a).continuousOn) ε hε
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun x hx y hy hxy => ⟨?_, ?_⟩⟩
    · have := h1 x hx y hy (by rw [Real.dist_eq]; exact hxy.trans_le (min_le_left _ _))
      rwa [Real.dist_eq] at this
    · have := h2 x hx y hy (by rw [Real.dist_eq]; exact hxy.trans_le (min_le_right _ _))
      rwa [Real.dist_eq] at this
  choose η hη0 hη using hstrand
  obtain ⟨η₀, hη₀, hη₀m⟩ := exists_pos_le_of_finite η hη0
  refine ⟨min η₀ 1 / 2, by positivity, fun a θ θ' hθθ' => ?_⟩
  have hlt0 : |θ - θ'| < η₀ := by
    have := min_le_left η₀ 1
    linarith
  have hlt1 : |θ - θ'| < 1 := by
    have := min_le_right η₀ 1
    linarith
  obtain ⟨k, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
  have hθ' : θ' = (θ' - k * (2 * Real.pi)) + k * (2 * Real.pi) := by ring
  have hd : θ₀ + k * (2 * Real.pi) - θ' = θ₀ - (θ' - k * (2 * Real.pi)) := by ring
  rw [hd] at hlt0 hlt1
  have hx : θ₀ ∈ K := ⟨by linarith [hθ₀.1], by linarith [hθ₀.2]⟩
  have hy : θ' - k * (2 * Real.pi) ∈ K := by
    have := abs_lt.1 hlt1
    exact ⟨by linarith [hθ₀.1], by linarith [hθ₀.2]⟩
  have key := hη ((π ^ k) a) θ₀ hx _ hy (hlt0.trans_le (hη₀m _))
  rw [hθ', h.shift_r_int, h.shift_r_int, h.shift_z_int, h.shift_z_int]
  exact key

end Finite

/-- A finite family of real numbers can be made injective by changing every member by less than
a given positive amount. -/
theorem exists_injective_close {ι : Type*} [Finite ι] (g : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ι → ℝ, Function.Injective f ∧ ∀ i, |f i - g i| < ε := by
  revert g
  refine Finite.induction_empty_option (P := fun ι => ∀ g : ι → ℝ,
    ∃ f : ι → ℝ, Function.Injective f ∧ ∀ i, |f i - g i| < ε) ?_ ?_ ?_ ι
  · intro α β e hα g
    obtain ⟨f, hf, hfg⟩ := hα (g ∘ e)
    refine ⟨f ∘ e.symm, hf.comp e.symm.injective, fun i => ?_⟩
    simpa using hfg (e.symm i)
  · intro g
    exact ⟨g, fun i => i.elim, fun i => i.elim⟩
  · intro α _ hα g
    obtain ⟨f, hf, hfg⟩ := hα (g ∘ some)
    have hlt : g none - ε < g none + ε := by linarith
    obtain ⟨x, hx, hxf⟩ := (Set.Ioo_infinite hlt).exists_notMem_finite (Set.finite_range f)
    refine ⟨fun o => o.elim x f, ?_, ?_⟩
    · intro o o' hoo'
      cases o with
      | none =>
        cases o' with
        | none => rfl
        | some b => exact absurd ⟨b, hoo'.symm⟩ hxf
      | some a =>
        cases o' with
        | none => exact absurd ⟨a, hoo'⟩ hxf
        | some b => exact congrArg some (hf hoo')
    · intro o
      cases o with
      | none =>
        simp only [Option.elim]
        rw [abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      | some a => exact hfg a

/-- The members of an injective family of real numbers indexed by a type with `N` elements can be
numbered from `0` to `N - 1` in decreasing order. -/
theorem exists_slots_of_injective {N : ℕ} (ι : A ≃ Fin N) {f : A → ℝ}
    (hf : Function.Injective f) : ∃ e : A ≃ Fin N, ∀ a b, e a < e b → f b < f a := by
  set g : Fin N → ℝ := fun i => -f (ι.symm i) with hg
  have hmono : Monotone (g ∘ Tuple.sort g) := Tuple.monotone_sort g
  refine ⟨ι.trans (Tuple.sort g).symm, fun a b hab => ?_⟩
  have h1 := hmono hab.le
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply, hg,
    Equiv.symm_apply_apply, neg_le_neg_iff] at h1
  refine lt_of_le_of_ne h1 fun h2 => ?_
  have h3 : b = a := hf h2
  rw [h3] at hab
  exact lt_irrefl _ hab

end Braid


end

section

/-
Reading a braid word off a loop of configurations.
-/

/-!
# Reading a word off a loop of configurations

The strands of a loop of configurations are ordered by their distance from the axis; the slots
`0, …, N - 1` number them from the outermost to the innermost.  As the angle grows the radial
order changes when a strand passes another one, and a loop *reads* a word in the letters
`(i, b)`, `i < N - 1`, when the angles of an interval split into consecutive intervals of two
kinds: on *idle* intervals every strand stays in its slot, and on the *crossing* interval of a
letter `(i, b)` the strands in the slots `i` and `i + 1` exchange their slots, the one that
leaves the slot `i + 1` staying above the other if `b` is true and below it if `b` is false,
while all other strands keep their slots.

## Main definitions

* `Braid.slotSwap i`: the transposition of the slots `i` and `i + 1`.
* `Braid.slotsAfter w e`: the slots of the strands after the word `w`, if they were `e` before.
* `Braid.IdleOn`, `Braid.CrossOn`, `Braid.ReadsOn r z w e α β`: the loop `r`, `z` reads the word
  `w` over the angles from `α` to `β`, starting with the strands in the slots `e`.

## Main results

* `Braid.ReadsOn.append`: reading is compatible with concatenation of intervals and words.
* `Braid.ReadsOn.monodromy_eq`: the word read by a loop over a full turn determines its
  monodromy.
* `Braid.ReadsOn.confHomotopic`: two loops with the same monodromy that read the same word over a
  full turn from the same slots are homotopic, after a reparametrisation of the angle.
-/

open scoped ContDiff

namespace Braid

variable {A : Type*} {N : ℕ}

/-- The transposition of the neighbouring slots `i` and `i + 1`. -/
def slotSwap (i : Fin (N - 1)) : Equiv.Perm (Fin N) :=
  Equiv.swap ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩
    ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩

/-- The slots of the strands after the crossings of the word `w`, if the strands were in the
slots `e` before: each letter exchanges the strands in two neighbouring slots. -/
def slotsAfter : List (Fin (N - 1) × Bool) → (A ≃ Fin N) → (A ≃ Fin N)
  | [], e => e
  | l :: w, e => slotsAfter w (e.trans (slotSwap l.1))

/-- The slots after the crossings of a concatenated word are the slots after the crossings of
its second part, starting from the slots after the crossings of its first part. -/
theorem slotsAfter_append (w w' : List (Fin (N - 1) × Bool)) (e : A ≃ Fin N) :
    slotsAfter (w ++ w') e = slotsAfter w' (slotsAfter w e) := by
  induction w generalizing e with
  | nil => rfl
  | cons l w ih => exact ih _

/-- On the angles from `α` to `β` every strand stays in its slot: the radii of the strands are
in the strict order given by the slots `e`, slot `0` being the outermost. -/
def IdleOn (r : A → ℝ → ℝ) (e : A ≃ Fin N) (α β : ℝ) : Prop :=
  ∀ θ ∈ Set.Icc α β, ∀ a b, e a < e b → r b θ < r a θ

/-- On the angles from `α` to `β` the strands in the slots `i` and `i + 1` may pass each other,
where `l = (i, b)`: all other pairs of strands keep the strict radial order given by the slots
`e`, and the strand from the slot `i + 1` stays above the strand from the slot `i` if `b` is
true, below it if `b` is false. -/
def CrossOn (r z : A → ℝ → ℝ) (e : A ≃ Fin N) (l : Fin (N - 1) × Bool) (α β : ℝ) : Prop :=
  ∀ θ ∈ Set.Icc α β,
    (∀ a b, e a < e b → ¬((e a : ℕ) = l.1 ∧ (e b : ℕ) = l.1 + 1) → r b θ < r a θ) ∧
      ∀ a b, (e a : ℕ) = l.1 → (e b : ℕ) = l.1 + 1 →
        if l.2 then z a θ < z b θ else z b θ < z a θ

/-- The loop `r`, `z` reads the word `w` over the angles from `α` to `β`, starting with the
strands in the slots `e`: the interval splits into an idle interval, the crossing interval of
the first letter, an idle interval, the crossing interval of the second letter, and so on, ending
with an idle interval; all these intervals have positive length, and at each letter the two
strands concerned exchange their slots. -/
def ReadsOn (r z : A → ℝ → ℝ) : List (Fin (N - 1) × Bool) → (A ≃ Fin N) → ℝ → ℝ → Prop
  | [], e, α, β => α < β ∧ IdleOn r e α β
  | l :: w, e, α, β => ∃ t s, α < t ∧ t < s ∧ s < β ∧ IdleOn r e α t ∧ CrossOn r z e l t s ∧
      ReadsOn r z w (e.trans (slotSwap l.1)) s β

/-- A loop that is idle on an interval of angles is idle on every smaller interval. -/
theorem IdleOn.mono {r : A → ℝ → ℝ} {e : A ≃ Fin N} {α β α' β' : ℝ} (h : IdleOn r e α β)
    (hα : α ≤ α') (hβ : β' ≤ β) : IdleOn r e α' β' :=
  fun θ hθ => h θ ⟨hα.trans hθ.1, hθ.2.trans hβ⟩

/-- A loop that is idle on two adjacent intervals of angles, for the same slots, is idle on
their union. -/
theorem IdleOn.union {r : A → ℝ → ℝ} {e : A ≃ Fin N} {α β γ : ℝ} (h : IdleOn r e α β)
    (h' : IdleOn r e β γ) : IdleOn r e α γ := by
  intro θ hθ
  rcases le_total θ β with hle | hle
  · exact h θ ⟨hθ.1, hle⟩
  · exact h' θ ⟨hle, hθ.2⟩

/-- Being idle on an interval of angles only depends on the radii over that interval. -/
theorem IdleOn.congr {r r' : A → ℝ → ℝ} {e : A ≃ Fin N} {α β : ℝ} (h : IdleOn r e α β)
    (hr : ∀ θ ∈ Set.Icc α β, ∀ a, r' a θ = r a θ) : IdleOn r' e α β := by
  intro θ hθ a b hab
  rw [hr θ hθ, hr θ hθ]
  exact h θ hθ a b hab

/-- The crossing condition on an interval of angles only depends on the radii and the heights
over that interval. -/
theorem CrossOn.congr {r z r' z' : A → ℝ → ℝ} {e : A ≃ Fin N} {l : Fin (N - 1) × Bool}
    {α β : ℝ} (h : CrossOn r z e l α β) (hr : ∀ θ ∈ Set.Icc α β, ∀ a, r' a θ = r a θ)
    (hz : ∀ θ ∈ Set.Icc α β, ∀ a, z' a θ = z a θ) : CrossOn r' z' e l α β := by
  intro θ hθ
  refine ⟨fun a b hab hn => ?_, fun a b ha hb => ?_⟩
  · rw [hr θ hθ, hr θ hθ]
    exact (h θ hθ).1 a b hab hn
  · rw [hz θ hθ, hz θ hθ]
    exact (h θ hθ).2 a b ha hb

namespace ReadsOn

variable {r z r' z' : A → ℝ → ℝ}

/-- An interval over which a word is read has positive length. -/
theorem lt : ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β : ℝ},
    ReadsOn r z w e α β → α < β
  | [], _, _, _, h => h.1
  | _ :: _, _, _, _, ⟨_, _, h1, h2, _, _, _, h3⟩ => h1.trans (h2.trans h3.lt)

/-- Reading a word depends only on the loop over the angles of the interval. -/
theorem congr : ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β : ℝ},
    ReadsOn r z w e α β → (∀ θ ∈ Set.Icc α β, ∀ a, r' a θ = r a θ) →
    (∀ θ ∈ Set.Icc α β, ∀ a, z' a θ = z a θ) → ReadsOn r' z' w e α β
  | [], _, _, _, h, hr, _ => ⟨h.1, h.2.congr hr⟩
  | _ :: _, _, _, _, ⟨t, s, h1, h2, h3, h4, h5, h6⟩, hr, hz =>
    ⟨t, s, h1, h2, h3,
      h4.congr fun θ hθ => hr θ ⟨hθ.1, hθ.2.trans (h2.le.trans h3.le)⟩,
      h5.congr (fun θ hθ => hr θ ⟨h1.le.trans hθ.1, hθ.2.trans h3.le⟩)
        (fun θ hθ => hz θ ⟨h1.le.trans hθ.1, hθ.2.trans h3.le⟩),
      h6.congr (fun θ hθ => hr θ ⟨(h1.trans h2).le.trans hθ.1, hθ.2⟩)
        (fun θ hθ => hz θ ⟨(h1.trans h2).le.trans hθ.1, hθ.2⟩)⟩

/-- At the start of an interval over which a word is read the strands are in their slots. -/
theorem idle_start : ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β : ℝ},
    ReadsOn r z w e α β → ∀ a b, e a < e b → r b α < r a α
  | [], _, _, _, h => h.2 _ ⟨le_rfl, h.1.le⟩
  | _ :: _, _, _, _, ⟨_, _, h1, _, _, h4, _, _⟩ => h4 _ ⟨le_rfl, h1.le⟩

/-- At the end of an interval over which a word is read the strands are in the slots that the
word assigns to them. -/
theorem idle_end : ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β : ℝ},
    ReadsOn r z w e α β → ∀ a b, slotsAfter w e a < slotsAfter w e b → r b β < r a β
  | [], _, _, _, h => h.2 _ ⟨h.1.le, le_rfl⟩
  | l :: w, e, _, _, ⟨_, _, _, _, _, _, _, h6⟩ => fun a b hab =>
    idle_end (w := w) (e := e.trans (slotSwap l.1)) h6 a b hab

/-- An idle interval may be added in front of an interval over which a word is read. -/
theorem extend_left : ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α₀ α β : ℝ},
    α₀ ≤ α → IdleOn r e α₀ α → ReadsOn r z w e α β → ReadsOn r z w e α₀ β
  | [], _, _, _, _, h0, hi, h => ⟨h0.trans_lt h.1, hi.union h.2⟩
  | _ :: _, _, _, _, _, h0, hi, ⟨t, s, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨t, s, h0.trans_lt h1, h2, h3, hi.union h4, h5, h6⟩

/-- Reading is compatible with concatenation: a word read over an interval followed by a word
read over the next interval, starting from the slots in which the first word left the strands,
is the concatenated word read over the union of the intervals. -/
theorem append : ∀ {w w' : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β γ : ℝ},
    ReadsOn r z w e α β → ReadsOn r z w' (slotsAfter w e) β γ → ReadsOn r z (w ++ w') e α γ
  | [], _, _, _, _, _, h, h' => extend_left h.1.le h.2 h'
  | _ :: _, _, _, _, _, _, ⟨t, s, h1, h2, h3, h4, h5, h6⟩, h' =>
    ⟨t, s, h1, h2, h3.trans h'.lt, h4, h5, append h6 h'⟩

/-- Relabelling the strands along a bijection does not change the word that is read. -/
theorem relabel {B : Type*} (f : A ≃ B) : ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N}
    {α β : ℝ}, ReadsOn r z w e α β →
      ReadsOn (fun b => r (f.symm b)) (fun b => z (f.symm b)) w (f.symm.trans e) α β
  | [], _, _, _, h => ⟨h.1, fun θ hθ _ _ hab => h.2 θ hθ _ _ hab⟩
  | _ :: _, _, _, _, ⟨t, s, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨t, s, h1, h2, h3, fun θ hθ _ _ hab => h4 θ hθ _ _ hab,
      fun θ hθ => ⟨fun _ _ hab hn => (h5 θ hθ).1 _ _ hab hn,
        fun _ _ ha hb => (h5 θ hθ).2 _ _ ha hb⟩,
      relabel f h6⟩

end ReadsOn

/-- The order pattern of two strands at an angle `θ` of a first loop and an angle `θ'` of a second
loop: the radii are in the same strict order, or the heights are in the same strict order. -/
def OrderPattern (r z r' z' : A → ℝ → ℝ) (θ θ' : ℝ) (a b : A) : Prop :=
  0 < (r a θ - r b θ) * (r' a θ' - r' b θ') ∨ 0 < (z a θ - z b θ) * (z' a θ' - z' b θ')

/-- The order pattern of two strands does not depend on the order in which they are named. -/
theorem OrderPattern.symm {r z r' z' : A → ℝ → ℝ} {θ θ' : ℝ} {a b : A}
    (h : OrderPattern r z r' z' θ θ' a b) : OrderPattern r z r' z' θ θ' b a := by
  rcases h with h | h
  · exact Or.inl (by linarith [h, (by ring : (r b θ - r a θ) * (r' b θ' - r' a θ') =
      (r a θ - r b θ) * (r' a θ' - r' b θ'))])
  · exact Or.inr (by linarith [h, (by ring : (z b θ - z a θ) * (z' b θ' - z' a θ') =
      (z a θ - z b θ) * (z' a θ' - z' b θ'))])

/-- Two loops that are idle in the same slots have the same order pattern. -/
theorem orderPattern_of_idle {r z r' z' : A → ℝ → ℝ} {e : A ≃ Fin N} {θ θ' : ℝ}
    (h : ∀ a b, e a < e b → r b θ < r a θ) (h' : ∀ a b, e a < e b → r' b θ' < r' a θ')
    {a b : A} (hab : a ≠ b) : OrderPattern r z r' z' θ θ' a b := by
  have key : ∀ a b, e a < e b → OrderPattern r z r' z' θ θ' a b := fun a b hlt =>
    Or.inl (mul_pos (by linarith [h a b hlt]) (by linarith [h' a b hlt]))
  rcases lt_trichotomy (e a) (e b) with hlt | heq | hgt
  · exact key a b hlt
  · exact absurd (e.injective heq) hab
  · exact (key b a hgt).symm

/-- Two loops that are in the crossing of the same letter from the same slots have the same order
pattern. -/
theorem orderPattern_of_cross {r z r' z' : A → ℝ → ℝ} {e : A ≃ Fin N}
    {l : Fin (N - 1) × Bool} {α β α' β' θ θ' : ℝ} (h : CrossOn r z e l α β)
    (h' : CrossOn r' z' e l α' β') (hθ : θ ∈ Set.Icc α β) (hθ' : θ' ∈ Set.Icc α' β') {a b : A}
    (hab : a ≠ b) : OrderPattern r z r' z' θ θ' a b := by
  have key : ∀ a b, e a < e b → OrderPattern r z r' z' θ θ' a b := by
    intro a b hlt
    by_cases hc : (e a : ℕ) = l.1 ∧ (e b : ℕ) = l.1 + 1
    · have h1 := (h θ hθ).2 a b hc.1 hc.2
      have h2 := (h' θ' hθ').2 a b hc.1 hc.2
      cases hl : l.2
      · simp only [hl, Bool.false_eq_true, if_false] at h1 h2
        exact Or.inr (mul_pos (by linarith) (by linarith))
      · simp only [hl, if_true] at h1 h2
        exact Or.inr (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    · exact Or.inl (mul_pos (by linarith [(h θ hθ).1 a b hlt hc])
        (by linarith [(h' θ' hθ').1 a b hlt hc]))
  rcases lt_trichotomy (e a) (e b) with hlt | heq | hgt
  · exact key a b hlt
  · exact absurd (e.injective heq) hab
  · exact (key b a hgt).symm

/-- Two loops that read the same word from the same slots, over two intervals, are matched by a
smooth map between the intervals: it carries the first interval into the second, is constant
before and after the first interval, and at corresponding angles any two distinct strands have
the same order pattern in the two loops. -/
theorem ReadsOn.exists_reparam {r z r' z' : A → ℝ → ℝ} :
    ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β α' β' : ℝ},
      ReadsOn r z w e α β → ReadsOn r' z' w e α' β' →
      ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ θ ≤ α, φ θ = α') ∧ (∀ θ, β ≤ θ → φ θ = β') ∧
        ∀ θ ∈ Set.Icc α β, ∀ a b, a ≠ b → OrderPattern r z r' z' θ (φ θ) a b
  | [], e, α, β, α', β', h, h' => by
    refine ⟨fun θ => α' + (β' - α') * step α β θ,
      contDiff_const.add (contDiff_const.mul (contDiff_step α β)), fun θ hθ => ?_,
      fun θ hθ => ?_, fun θ hθ a b hab => ?_⟩
    · simp [step_of_le h.1 hθ]
    · simp [step_of_ge h.1 hθ]
    · have h0 := step_nonneg α β θ
      have h1 := step_le_one α β θ
      have hd : 0 < β' - α' := sub_pos.2 h'.1
      refine orderPattern_of_idle (h.2 θ hθ) (h'.2 _ ⟨?_, ?_⟩) hab
      · nlinarith
      · nlinarith
  | l :: w, e, α, β, α', β', ⟨t, s, h1, h2, h3, h4, h5, h6⟩,
      ⟨t', s', h1', h2', h3', h4', h5', h6'⟩ => by
    obtain ⟨ψ, hψ, hψ0, hψ1, hψp⟩ := ReadsOn.exists_reparam h6 h6'
    refine ⟨fun θ => α' + (t' - α') * step α t θ + (s' - t') * step t s θ + (ψ θ - s'),
      ((contDiff_const.add (contDiff_const.mul (contDiff_step α t))).add
        (contDiff_const.mul (contDiff_step t s))).add (hψ.sub contDiff_const),
      fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ a b hab => ?_⟩
    · simp [step_of_le h1 hθ, step_of_le h2 (hθ.trans h1.le), hψ0 θ (hθ.trans (h1.trans h2).le)]
    · have hs : s ≤ θ := h3.le.trans hθ
      simp [step_of_ge h1 (h2.le.trans hs), step_of_ge h2 hs, hψ1 θ hθ]
    · rcases le_total θ t with hle | hle
      · -- the first idle interval
        have e1 : step t s θ = 0 := step_of_le h2 hle
        have e2 : ψ θ = s' := hψ0 θ (hle.trans h2.le)
        have h0 := step_nonneg α t θ
        have h01 := step_le_one α t θ
        have hd : 0 < t' - α' := sub_pos.2 h1'
        simp only [e1, e2, mul_zero, add_zero, sub_self]
        refine orderPattern_of_idle (h4 θ ⟨hθ.1, hle⟩) (h4' _ ⟨?_, ?_⟩) hab
        · nlinarith
        · nlinarith
      · rcases le_total θ s with hle' | hle'
        · -- the crossing interval
          have e1 : step α t θ = 1 := step_of_ge h1 hle
          have e2 : ψ θ = s' := hψ0 θ hle'
          have h0 := step_nonneg t s θ
          have h01 := step_le_one t s θ
          have hd : 0 < s' - t' := sub_pos.2 h2'
          simp only [e1, e2, mul_one, add_zero, sub_self]
          refine orderPattern_of_cross h5 h5' ⟨hle, hle'⟩ ⟨?_, ?_⟩ hab
          · nlinarith
          · nlinarith
        · -- the rest of the word
          have e1 : step α t θ = 1 := step_of_ge h1 (h2.le.trans hle')
          have e2 : step t s θ = 1 := step_of_ge h2 hle'
          have e3 : α' + (t' - α') * 1 + (s' - t') * 1 + (ψ θ - s') = ψ θ := by ring
          simp only [e1, e2, e3]
          exact hψp θ ⟨hle', hθ.2⟩ a b hab

/-- The word read by a loop of configurations over a full turn determines its monodromy: the
strand that continues the strand `a` after the turn is the one that started in the slot in which
`a` arrives. -/
theorem ReadsOn.monodromy_eq {π : Equiv.Perm A} {r z : A → ℝ → ℝ} (hc : IsConfLoop π r z)
    {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} (h : ReadsOn r z w e 0 (2 * Real.pi)) (a : A) :
    e (π a) = slotsAfter w e a := by
  have hstart := h.idle_start
  have hend := h.idle_end
  have hshift : ∀ a, r a (2 * Real.pi) = r (π a) 0 := by
    intro a
    have := hc.shift_r a 0
    rwa [zero_add] at this
  -- the map `slot after the turn ↦ slot of the continuing strand` is strictly monotone
  have hmono : StrictMono fun j : Fin N => e (π ((slotsAfter w e).symm j)) := by
    intro j j' hjj'
    set b := (slotsAfter w e).symm j with hb
    set b' := (slotsAfter w e).symm j' with hb'
    have h1 : r b' (2 * Real.pi) < r b (2 * Real.pi) := by
      apply hend
      simpa [hb, hb'] using hjj'
    rw [hshift, hshift] at h1
    rcases lt_trichotomy (e (π b)) (e (π b')) with hlt | heq | hgt
    · exact hlt
    · have : b = b' := π.injective (e.injective heq)
      rw [this] at h1
      exact absurd h1 (lt_irrefl _)
    · exact absurd (hstart _ _ hgt) (not_lt.2 h1.le)
  have h2 : (fun j : Fin N => e (π ((slotsAfter w e).symm j))) (slotsAfter w e a) =
      slotsAfter w e a := le_antisymm hmono.apply_le hmono.le_apply
  simpa using h2

/-- Two loops of configurations with the same monodromy that read the same word over a full turn,
starting from the same slots, differ by a homotopy and a reparametrisation of the angle: there is
a smooth map `Φ` of the line commuting with full turns such that the first loop is homotopic to
the second loop reparametrised by `Φ`. -/
theorem ReadsOn.confHomotopic {π : Equiv.Perm A} {r z r' z' : A → ℝ → ℝ}
    (hc : IsConfLoop π r z) (hc' : IsConfLoop π r' z') {w : List (Fin (N - 1) × Bool)}
    {e : A ≃ Fin N} (h : ReadsOn r z w e 0 (2 * Real.pi))
    (h' : ReadsOn r' z' w e 0 (2 * Real.pi)) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ θ, Φ (θ + 2 * Real.pi) = Φ θ + 2 * Real.pi) ∧
      ConfHomotopic π r z (fun a θ => r' a (Φ θ)) (fun a θ => z' a (Φ θ)) := by
  obtain ⟨φ, hφ, hφ0, hφ1, hφp⟩ := ReadsOn.exists_reparam h h'
  obtain ⟨Φ, hΦ, hΦs, hΦe⟩ := exists_reparam_extension hφ hφ0 hφ1
  have hc'' := hc'.comp_reparam hΦ hΦs
  refine ⟨Φ, hΦ, hΦs, ConfHomotopic.of_pattern_Ico hc hc''.contDiff_r hc''.contDiff_z hc''.pos
    hc''.shift_r hc''.shift_z fun θ hθ a b hab => ?_⟩
  have := hφp θ ⟨hθ.1, hθ.2.le⟩ a b hab
  rw [← hΦe θ hθ] at this
  exact this

end Braid


end

section

/-
The word read while a single strand moves along a segment.
-/

/-!
# One strand moves, the others rest

Over an interval of angles let all strands but one rest, and let the remaining strand move
monotonically along a straight segment of the half-plane, never meeting another strand, from a
point to a point whose distance from the axis is that of no other strand.  Then the loop reads a
word over this interval: the moving strand passes the radii of the resting strands one at a time,
and each passage is the crossing of one letter.

## Main results

* `Braid.exists_readsOn_of_move`: the statement above.
-/

open scoped ContDiff

namespace Braid

variable {A : Type*} {N : ℕ}

/-- The slot of a strand after the transposition of the slots `i` and `i + 1`. -/
theorem slotSwap_trans_val (e : A ≃ Fin N) (i : Fin (N - 1)) (c : A) :
    ((e.trans (slotSwap i) c : Fin N) : ℕ) =
      if (e c : ℕ) = i then (i : ℕ) + 1 else if (e c : ℕ) = i + 1 then (i : ℕ) else (e c : ℕ) := by
  simp only [Equiv.trans_apply, slotSwap, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

/-- If two strands `x`, `y` with `x` outside `y` have exchanged their radial order, while all
other pairs of strands are still in the order given by the slots `e`, then the strands are again
in their slots after the transposition of the slots of `x` and `y`. -/
theorem order_slotSwap {f : A → ℝ} {e : A ≃ Fin N} (i : Fin (N - 1)) (x y : A)
    (hx : (e x : ℕ) = i) (hy : (e y : ℕ) = i + 1)
    (hother : ∀ a b, e a < e b → ¬(a = x ∧ b = y) → f b < f a) (hflip : f x < f y) :
    ∀ a b, (e.trans (slotSwap i)) a < (e.trans (slotSwap i)) b → f b < f a := by
  intro a b hab
  rw [Fin.lt_def, slotSwap_trans_val, slotSwap_trans_val] at hab
  have hax : (e a : ℕ) = i → a = x := fun h => e.injective (Fin.ext (h.trans hx.symm))
  have hay : (e a : ℕ) = i + 1 → a = y := fun h => e.injective (Fin.ext (h.trans hy.symm))
  have hbx : (e b : ℕ) = i → b = x := fun h => e.injective (Fin.ext (h.trans hx.symm))
  have hby : (e b : ℕ) = i + 1 → b = y := fun h => e.injective (Fin.ext (h.trans hy.symm))
  by_cases hyx : a = y ∧ b = x
  · rw [hyx.1, hyx.2]
    exact hflip
  · have hlt : e a < e b := by
      rw [Fin.lt_def]
      by_contra hcon
      apply hyx
      constructor
      · apply hay
        split_ifs at hab <;> omega
      · apply hbx
        split_ifs at hab <;> omega
    refine hother a b hlt ?_
    rintro ⟨rfl, rfl⟩
    rw [hx, hy] at hab
    simp at hab

/-- If two strands `x`, `y` with `x` outside `y` have exchanged their radial order, while all
other pairs of strands are still in the order given by the slots `e`, then the slots of `x` and
`y` are neighbours. -/
theorem succ_eq_of_flip {f : A → ℝ} {e : A ≃ Fin N} (x y : A) (hxy : e x < e y)
    (hother : ∀ a b, e a < e b → ¬(a = x ∧ b = y) → f b < f a) (hflip : f x < f y) :
    (e x : ℕ) + 1 = e y := by
  by_contra hcon
  have hlt : (e x : ℕ) + 1 < e y := by
    have := Fin.lt_def.1 hxy
    omega
  set c := e.symm ⟨(e x : ℕ) + 1, hlt.trans (e y).isLt⟩ with hc
  have hec : (e c : ℕ) = (e x : ℕ) + 1 := by simp [hc]
  have h1 : e x < e c := by rw [Fin.lt_def, hec]; omega
  have h2 : e c < e y := by rw [Fin.lt_def, hec]; exact hlt
  have h3 : f c < f x := hother x c h1 fun h => by
    rw [h.2] at h2
    exact lt_irrefl _ h2
  have h4 : f y < f c := hother c y h2 fun h => by
    rw [h.1] at h1
    exact lt_irrefl _ h1
  linarith

/-- If, between two angles, all strands but `a₀` keep their radius and `a₀` stays on the same
side of every strand other than `b₁`, then all pairs of strands other than `a₀`, `b₁` keep their
radial order. -/
theorem order_of_same_side {r : A → ℝ → ℝ} {e : A ≃ Fin N} {α θ : ℝ} (a₀ b₁ : A)
    (hα : ∀ a b, e a < e b → r b α < r a α) (hrest : ∀ b, b ≠ a₀ → r b θ = r b α)
    (hside : ∀ b, b ≠ a₀ → b ≠ b₁ → 0 < (r a₀ θ - r b θ) * (r a₀ α - r b α)) :
    ∀ a b, e a < e b → ¬(a = a₀ ∧ b = b₁) → ¬(a = b₁ ∧ b = a₀) → r b θ < r a θ := by
  intro a b hab h1 h2
  have hne : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
  by_cases ha : a = a₀
  · subst ha
    have hb : b ≠ a := fun h => hne h.symm
    have hb1 : b ≠ b₁ := fun h => h1 ⟨rfl, h⟩
    have h3 := hside b hb hb1
    have h4 : 0 < r a α - r b α := by linarith [hα a b hab]
    have h5 := pos_of_mul_pos_left h3 h4.le
    linarith
  · by_cases hb : b = a₀
    · subst hb
      have ha1 : a ≠ b₁ := fun h => h2 ⟨h, rfl⟩
      have h3 := hside a ha ha1
      have h4 : r b α - r a α < 0 := by linarith [hα a b hab]
      have h5 := neg_of_mul_pos_left h3 h4.le
      linarith
    · rw [hrest a ha, hrest b hb]
      exact hα a b hab

section Move

variable {r z : A → ℝ → ℝ} {a₀ : A} {ρ ζ : A → ℝ} {ρ₀ ζ₀ Δr Δz : ℝ} {u : ℝ → ℝ} {α₀ β : ℝ}

/-- The word read while one strand moves: the inductive statement, in which the moving strand has
already reached an angle `α` of the interval, and `v b` is the progress at which the moving strand
has the radius of the resting strand `b`. -/
theorem exists_readsOn_of_move_aux (hΔ : Δr ≠ 0)
    (hrest_r : ∀ θ ∈ Set.Icc α₀ β, ∀ b, b ≠ a₀ → r b θ = ρ b)
    (hrest_z : ∀ θ ∈ Set.Icc α₀ β, ∀ b, b ≠ a₀ → z b θ = ζ b)
    (hmove_r : ∀ θ ∈ Set.Icc α₀ β, r a₀ θ = ρ₀ + u θ * Δr)
    (hmove_z : ∀ θ ∈ Set.Icc α₀ β, z a₀ θ = ζ₀ + u θ * Δz)
    (hu : ContinuousOn u (Set.Icc α₀ β)) (hmono : MonotoneOn u (Set.Icc α₀ β)) (hu1 : u β = 1)
    (hinj : ∀ θ ∈ Set.Icc α₀ β, ∀ b, b ≠ a₀ → r a₀ θ = r b θ → z a₀ θ ≠ z b θ)
    (hend : ∀ b, b ≠ a₀ → ρ b ≠ ρ₀ + Δr) (v : A → ℝ) (hvρ : ∀ b, ρ b = ρ₀ + v b * Δr) :
    ∀ (n : ℕ) (α : ℝ) (e : A ≃ Fin N), α₀ ≤ α → α < β → (∀ a b, e a < e b → r b α < r a α) →
      Set.ncard {b | b ≠ a₀ ∧ u α < v b ∧ v b < 1} ≤ n → ∃ w, ReadsOn r z w e α β := by
  have hside : ∀ θ ∈ Set.Icc α₀ β, ∀ θ' ∈ Set.Icc α₀ β, ∀ b, b ≠ a₀ →
      (r a₀ θ - r b θ) * (r a₀ θ' - r b θ') = Δr ^ 2 * ((u θ - v b) * (u θ' - v b)) := by
    intro θ hθ θ' hθ' b hb
    rw [hmove_r θ hθ, hmove_r θ' hθ', hrest_r θ hθ b hb, hrest_r θ' hθ' b hb, hvρ b]
    ring
  have hΔ2 : 0 < Δr ^ 2 := by positivity
  have hβmem : ∀ {α : ℝ}, α₀ ≤ α → α < β → β ∈ Set.Icc α₀ β := fun h1 h2 =>
    ⟨h1.trans h2.le, le_rfl⟩
  intro n
  induction n with
  | zero =>
    intro α e hα₀ hαβ hstart hcard
    -- no strand is left to pass: the interval is idle
    have hfin : Finite A := Finite.of_equiv _ e.symm
    have hS : {b | b ≠ a₀ ∧ u α < v b ∧ v b < 1} = ∅ := by
      have := Nat.le_zero.1 hcard
      rwa [Set.ncard_eq_zero (Set.toFinite _)] at this
    have hαmem : α ∈ Set.Icc α₀ β := ⟨hα₀, hαβ.le⟩
    refine ⟨[], hαβ, fun θ hθ => ?_⟩
    have hθmem : θ ∈ Set.Icc α₀ β := ⟨hα₀.trans hθ.1, hθ.2⟩
    have hle1 : u α ≤ u θ := hmono hαmem hθmem hθ.1
    have hle2 : u θ ≤ 1 := hu1 ▸ hmono hθmem (hβmem hα₀ hαβ) hθ.2
    have horder := order_of_same_side (e := e) (r := r) (α := α) (θ := θ) a₀ a₀ hstart
      (fun b hb => by rw [hrest_r θ hθmem b hb, hrest_r α hαmem b hb])
      (fun b hb _ => by
        rw [hside θ hθmem α hαmem b hb]
        refine mul_pos hΔ2 ?_
        have hne : u α ≠ v b := by
          intro h
          have h1 : r a₀ α = r b α := by
            rw [hmove_r α hαmem, hrest_r α hαmem b hb, hvρ b, h]
          rcases lt_trichotomy (e a₀) (e b) with h2 | h2 | h2
          · exact absurd h1 (hstart _ _ h2).ne'
          · exact hb (e.injective h2).symm
          · exact absurd h1 (hstart _ _ h2).ne
        have hne1 : v b ≠ 1 := by
          intro h
          apply hend b hb
          rw [hvρ b, h, one_mul]
        have hnot : ¬(u α < v b ∧ v b < 1) := by
          intro h
          have : b ∈ {b | b ≠ a₀ ∧ u α < v b ∧ v b < 1} := ⟨hb, h⟩
          rw [hS] at this
          exact this
        rcases lt_or_gt_of_ne hne with h | h
        · have h3 : 1 < v b := by
            by_contra hcon
            exact hnot ⟨h, lt_of_le_of_ne (not_lt.1 hcon) hne1⟩
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · exact mul_pos (by linarith) (by linarith))
    intro a b hab
    refine horder a b hab ?_ ?_
    · rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hab
    · rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hab
  | succ n ih =>
    intro α e hα₀ hαβ hstart hcard
    have hfin : Finite A := Finite.of_equiv _ e.symm
    have hαmem : α ∈ Set.Icc α₀ β := ⟨hα₀, hαβ.le⟩
    rcases Set.eq_empty_or_nonempty {b | b ≠ a₀ ∧ u α < v b ∧ v b < 1} with hS | hS
    · exact ih α e hα₀ hαβ hstart (by rw [hS]; simp)
    -- the first strand to be passed
    obtain ⟨b₁, hb₁, hmin⟩ := Set.exists_min_image _ v (Set.toFinite _) hS
    obtain ⟨hb₁a, hb₁u, hb₁1⟩ := hb₁
    set u₁ := v b₁ with hu₁
    -- radii of distinct resting strands are distinct
    have hρne : ∀ b c, b ≠ a₀ → c ≠ a₀ → b ≠ c → v b ≠ v c := by
      intro b c hb hc hbc h
      have h1 : r b α = r c α := by
        rw [hrest_r α hαmem b hb, hrest_r α hαmem c hc, hvρ b, hvρ c, h]
      rcases lt_trichotomy (e b) (e c) with h2 | h2 | h2
      · exact absurd h1 (hstart _ _ h2).ne'
      · exact hbc (e.injective h2)
      · exact absurd h1 (hstart _ _ h2).ne
    have hvα : ∀ b, b ≠ a₀ → u α ≠ v b := by
      intro b hb h
      have h1 : r a₀ α = r b α := by
        rw [hmove_r α hαmem, hrest_r α hαmem b hb, hvρ b, h]
      rcases lt_trichotomy (e a₀) (e b) with h2 | h2 | h2
      · exact absurd h1 (hstart _ _ h2).ne'
      · exact hb (e.injective h2).symm
      · exact absurd h1 (hstart _ _ h2).ne
    have hv1 : ∀ b, b ≠ a₀ → v b ≠ 1 := by
      intro b hb h
      apply hend b hb
      rw [hvρ b, h, one_mul]
    -- the height difference at the passage does not vanish
    have hIcc : Set.Icc (u α) (u β) ⊆ u '' Set.Icc α β :=
      intermediate_value_Icc hαβ.le (hu.mono (Set.Icc_subset_Icc_left hα₀))
    obtain ⟨θ₁, hθ₁, hθ₁u⟩ := hIcc ⟨hb₁u.le, hu1 ▸ hb₁1.le⟩
    have hθ₁mem : θ₁ ∈ Set.Icc α₀ β := ⟨hα₀.trans hθ₁.1, hθ₁.2⟩
    set d₁ := ζ₀ + u₁ * Δz - ζ b₁ with hd₁
    have hd₁ne : d₁ ≠ 0 := by
      have h1 : r a₀ θ₁ = r b₁ θ₁ := by
        rw [hmove_r θ₁ hθ₁mem, hrest_r θ₁ hθ₁mem b₁ hb₁a, hvρ b₁, hθ₁u]
      have h2 := hinj θ₁ hθ₁mem b₁ hb₁a h1
      rw [hmove_z θ₁ hθ₁mem, hrest_z θ₁ hθ₁mem b₁ hb₁a, hθ₁u] at h2
      exact sub_ne_zero.2 h2
    -- a margin around the passage
    obtain ⟨δ₀, hδ₀, hδ₀m⟩ := exists_pos_le_of_finite
      (fun b : {b : A // b ≠ a₀ ∧ b ≠ b₁} => |v b.1 - u₁|)
      (fun b => abs_pos.2 (sub_ne_zero.2 (hρne _ _ b.2.1 hb₁a b.2.2)))
    set η := min (min δ₀ (u₁ - u α)) (min (1 - u₁) (|d₁| / (|Δz| + 1))) / 2 with hη
    have hz1 : 0 < |Δz| + 1 := by positivity
    have hq : 0 < |d₁| / (|Δz| + 1) := div_pos (abs_pos.2 hd₁ne) hz1
    have hmpos : 0 < min (min δ₀ (u₁ - u α)) (min (1 - u₁) (|d₁| / (|Δz| + 1))) :=
      lt_min (lt_min hδ₀ (by linarith)) (lt_min (by linarith) hq)
    have hηpos : 0 < η := by rw [hη]; linarith
    have hη1 : η < δ₀ := by
      have h2 : min (min δ₀ (u₁ - u α)) (min (1 - u₁) (|d₁| / (|Δz| + 1))) ≤ δ₀ :=
        (min_le_left _ _).trans (min_le_left _ _)
      rw [hη]; linarith
    have hη2 : η < u₁ - u α := by
      have h2 : min (min δ₀ (u₁ - u α)) (min (1 - u₁) (|d₁| / (|Δz| + 1))) ≤ u₁ - u α :=
        (min_le_left _ _).trans (min_le_right _ _)
      rw [hη]; linarith
    have hη3 : η < 1 - u₁ := by
      have h2 : min (min δ₀ (u₁ - u α)) (min (1 - u₁) (|d₁| / (|Δz| + 1))) ≤ 1 - u₁ :=
        (min_le_right _ _).trans (min_le_left _ _)
      rw [hη]; linarith
    have hη4 : η * |Δz| < |d₁| := by
      have h2 : min (min δ₀ (u₁ - u α)) (min (1 - u₁) (|d₁| / (|Δz| + 1))) ≤
          |d₁| / (|Δz| + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have h3 : η < |d₁| / (|Δz| + 1) := by rw [hη]; linarith
      have h4 : η * (|Δz| + 1) < |d₁| := (lt_div_iff₀ hz1).1 h3
      nlinarith [abs_nonneg Δz]
    -- the angles at which the passage begins and ends
    obtain ⟨t, ht, htu⟩ := hIcc (show u₁ - η ∈ Set.Icc (u α) (u β) from
      ⟨by linarith, by rw [hu1]; linarith⟩)
    obtain ⟨s, hs, hsu⟩ := hIcc (show u₁ + η ∈ Set.Icc (u α) (u β) from
      ⟨by linarith, by rw [hu1]; linarith⟩)
    have htmem : t ∈ Set.Icc α₀ β := ⟨hα₀.trans ht.1, ht.2⟩
    have hsmem : s ∈ Set.Icc α₀ β := ⟨hα₀.trans hs.1, hs.2⟩
    have hαt : α < t := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h] at htu; linarith
      · exact h
    have hts : t < s := by
      by_contra hcon
      have := hmono hsmem htmem (not_lt.1 hcon)
      linarith
    have hsβ : s < β := by
      rcases eq_or_lt_of_le hs.2 with h | h
      · rw [h, hu1] at hsu; linarith
      · exact h
    -- position of the progress with respect to the strands other than `b₁`
    have hfar : ∀ b, b ≠ a₀ → b ≠ b₁ → v b < u α ∨ u₁ + η < v b := by
      intro b hb hb1
      have h1 : δ₀ ≤ |v b - u₁| := hδ₀m ⟨b, hb, hb1⟩
      rcases lt_or_gt_of_ne (hvα b hb) with h | h
      · right
        have h2 : v b < 1 ∨ 1 < v b := lt_or_gt_of_ne (hv1 b hb)
        rcases h2 with h2 | h2
        · have h3 : u₁ ≤ v b := hmin b ⟨hb, h, h2⟩
          rw [abs_of_nonneg (by linarith)] at h1
          linarith
        · linarith
      · exact Or.inl h
    have hside_other : ∀ θ ∈ Set.Icc α s, ∀ b, b ≠ a₀ → b ≠ b₁ →
        0 < (r a₀ θ - r b θ) * (r a₀ α - r b α) := by
      intro θ hθ b hb hb1
      have hθmem : θ ∈ Set.Icc α₀ β := ⟨hα₀.trans hθ.1, hθ.2.trans hs.2⟩
      rw [hside θ hθmem α hαmem b hb]
      refine mul_pos hΔ2 ?_
      have hle1 : u α ≤ u θ := hmono hαmem hθmem hθ.1
      have hle2 : u θ ≤ u₁ + η := hsu ▸ hmono hθmem hsmem hθ.2
      rcases hfar b hb hb1 with h | h
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hrest' : ∀ θ ∈ Set.Icc α s, ∀ b, b ≠ a₀ → r b θ = r b α := by
      intro θ hθ b hb
      rw [hrest_r θ ⟨hα₀.trans hθ.1, hθ.2.trans hs.2⟩ b hb, hrest_r α hαmem b hb]
    have horder : ∀ θ ∈ Set.Icc α s, ∀ a b, e a < e b → ¬(a = a₀ ∧ b = b₁) →
        ¬(a = b₁ ∧ b = a₀) → r b θ < r a θ := fun θ hθ =>
      order_of_same_side a₀ b₁ hstart (hrest' θ hθ) (hside_other θ hθ)
    -- the first interval is idle
    have hidle : IdleOn r e α t := by
      intro θ hθ
      have hθmem : θ ∈ Set.Icc α₀ β := ⟨hα₀.trans hθ.1, hθ.2.trans ht.2⟩
      have hθs : θ ∈ Set.Icc α s := ⟨hθ.1, hθ.2.trans hts.le⟩
      have hle1 : u α ≤ u θ := hmono hαmem hθmem hθ.1
      have hle2 : u θ ≤ u₁ - η := htu ▸ hmono hθmem htmem hθ.2
      have horder' := order_of_same_side (e := e) (r := r) (α := α) (θ := θ) a₀ a₀ hstart
        (hrest' θ hθs) (fun b hb _ => by
          by_cases hb1 : b = b₁
          · rw [hb1, hside θ hθmem α hαmem b₁ hb₁a]
            exact mul_pos hΔ2 (mul_pos_of_neg_of_neg (by linarith) (by linarith))
          · exact hside_other θ hθs b hb hb1)
      intro a b hab
      refine horder' a b hab ?_ ?_
      · rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hab
      · rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hab
    -- the moving strand has changed sides with respect to `b₁`
    have hopp : (r a₀ s - r b₁ s) * (r a₀ α - r b₁ α) < 0 := by
      rw [hside s hsmem α hαmem b₁ hb₁a, hsu]
      exact mul_neg_of_pos_of_neg hΔ2 (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    -- the height difference keeps its sign during the passage
    have hzdiff : ∀ θ ∈ Set.Icc t s, z a₀ θ - z b₁ θ = d₁ + (u θ - u₁) * Δz := by
      intro θ hθ
      have hθmem : θ ∈ Set.Icc α₀ β := ⟨hα₀.trans (hαt.le.trans hθ.1), hθ.2.trans hs.2⟩
      rw [hmove_z θ hθmem, hrest_z θ hθmem b₁ hb₁a, hd₁]
      ring
    have hzsmall : ∀ θ ∈ Set.Icc t s, |(u θ - u₁) * Δz| < |d₁| := by
      intro θ hθ
      have hθmem : θ ∈ Set.Icc α₀ β := ⟨hα₀.trans (hαt.le.trans hθ.1), hθ.2.trans hs.2⟩
      have hle1 : u₁ - η ≤ u θ := htu ▸ hmono htmem hθmem hθ.1
      have hle2 : u θ ≤ u₁ + η := hsu ▸ hmono hθmem hsmem hθ.2
      rw [abs_mul]
      have h1 : |u θ - u₁| ≤ η := abs_le.2 ⟨by linarith, by linarith⟩
      calc |u θ - u₁| * |Δz| ≤ η * |Δz| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ < |d₁| := hη4
    -- the remaining strands to pass
    have hcard' : Set.ncard {b | b ≠ a₀ ∧ u s < v b ∧ v b < 1} ≤ n := by
      have hsub : {b | b ≠ a₀ ∧ u s < v b ∧ v b < 1} ⊂ {b | b ≠ a₀ ∧ u α < v b ∧ v b < 1} := by
        refine ⟨fun b hb => ⟨hb.1, by rw [hsu] at hb; linarith [hb.2.1], hb.2.2⟩, fun hcon => ?_⟩
        have := hcon (show b₁ ∈ {b | b ≠ a₀ ∧ u α < v b ∧ v b < 1} from ⟨hb₁a, hb₁u, hb₁1⟩)
        have h2 := this.2.1
        rw [hsu] at h2
        linarith
      have := Set.ncard_lt_ncard hsub (Set.toFinite _)
      omega
    -- the two strands exchange their slots
    have hne : e a₀ ≠ e b₁ := fun h => hb₁a (e.injective h).symm
    have hrs : r b₁ s = r b₁ α := hrest' s ⟨(hαt.trans hts).le, le_rfl⟩ b₁ hb₁a
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- the moving strand is outside `b₁` and moves towards the axis
      have h1 : r b₁ α < r a₀ α := hstart _ _ hlt
      have hflip : r a₀ s < r b₁ s := by
        have h2 : 0 < r a₀ α - r b₁ α := by linarith
        have := neg_of_mul_neg_left hopp h2.le
        linarith
      have hother : ∀ θ ∈ Set.Icc α s, ∀ a b, e a < e b → ¬(a = a₀ ∧ b = b₁) →
          r b θ < r a θ := by
        intro θ hθ a b hab hn
        refine horder θ hθ a b hab hn ?_
        rintro ⟨rfl, rfl⟩
        exact lt_asymm hab hlt
      have hadj := succ_eq_of_flip a₀ b₁ hlt (hother s ⟨(hαt.trans hts).le, le_rfl⟩) hflip
      have hi : (e a₀ : ℕ) < N - 1 := by have := (e b₁).isLt; omega
      obtain ⟨w', hw'⟩ := ih s (e.trans (slotSwap ⟨e a₀, hi⟩)) hsmem.1 hsβ
        (order_slotSwap ⟨e a₀, hi⟩ a₀ b₁ rfl hadj.symm
          (hother s ⟨(hαt.trans hts).le, le_rfl⟩) hflip) hcard'
      refine ⟨(⟨e a₀, hi⟩, decide (d₁ < 0)) :: w', t, s, hαt, hts, hsβ, hidle, ?_, hw'⟩
      intro θ hθ
      refine ⟨fun a b hab hn => hother θ ⟨hαt.le.trans hθ.1, hθ.2⟩ a b hab ?_, ?_⟩
      · rintro ⟨rfl, rfl⟩
        exact hn ⟨rfl, hadj.symm⟩
      · intro a b ha hb
        have haa : a = a₀ := e.injective (Fin.ext ha)
        have hbb : b = b₁ := e.injective (Fin.ext (hb.trans hadj))
        rw [haa, hbb]
        have h3 := hzdiff θ hθ
        have h4 := abs_lt.1 (hzsmall θ hθ)
        by_cases hd : d₁ < 0
        · simp only [hd, decide_true, if_true]
          rw [abs_of_neg hd] at h4
          linarith
        · simp only [hd, decide_false, Bool.false_eq_true, if_false]
          have hd' : 0 < d₁ := lt_of_le_of_ne (not_lt.1 hd) hd₁ne.symm
          rw [abs_of_pos hd'] at h4
          linarith
    · -- the moving strand is inside `b₁` and moves away from the axis
      have h1 : r a₀ α < r b₁ α := hstart _ _ hgt
      have hflip : r b₁ s < r a₀ s := by
        have h2 : r a₀ α - r b₁ α < 0 := by linarith
        have := pos_of_mul_neg_left hopp h2.le
        linarith
      have hother : ∀ θ ∈ Set.Icc α s, ∀ a b, e a < e b → ¬(a = b₁ ∧ b = a₀) →
          r b θ < r a θ := by
        intro θ hθ a b hab hn
        refine horder θ hθ a b hab ?_ hn
        rintro ⟨rfl, rfl⟩
        exact lt_asymm hab hgt
      have hadj := succ_eq_of_flip b₁ a₀ hgt (hother s ⟨(hαt.trans hts).le, le_rfl⟩) hflip
      have hi : (e b₁ : ℕ) < N - 1 := by have := (e a₀).isLt; omega
      obtain ⟨w', hw'⟩ := ih s (e.trans (slotSwap ⟨e b₁, hi⟩)) hsmem.1 hsβ
        (order_slotSwap ⟨e b₁, hi⟩ b₁ a₀ rfl hadj.symm
          (hother s ⟨(hαt.trans hts).le, le_rfl⟩) hflip) hcard'
      refine ⟨(⟨e b₁, hi⟩, decide (0 < d₁)) :: w', t, s, hαt, hts, hsβ, hidle, ?_, hw'⟩
      intro θ hθ
      refine ⟨fun a b hab hn => hother θ ⟨hαt.le.trans hθ.1, hθ.2⟩ a b hab ?_, ?_⟩
      · rintro ⟨rfl, rfl⟩
        exact hn ⟨rfl, hadj.symm⟩
      · intro a b ha hb
        have haa : a = b₁ := e.injective (Fin.ext ha)
        have hbb : b = a₀ := e.injective (Fin.ext (hb.trans hadj))
        rw [haa, hbb]
        have h3 := hzdiff θ hθ
        have h4 := abs_lt.1 (hzsmall θ hθ)
        by_cases hd : 0 < d₁
        · simp only [hd, decide_true, if_true]
          rw [abs_of_pos hd] at h4
          linarith
        · simp only [hd, decide_false, Bool.false_eq_true, if_false]
          have hd' : d₁ < 0 := lt_of_le_of_ne (not_lt.1 hd) hd₁ne
          rw [abs_of_neg hd'] at h4
          linarith

/-- The word read while one strand moves.  Over the angles from `α` to `β` let every strand
`b ≠ a₀` rest at the radius `ρ b` and the height `ζ b`, and let the strand `a₀` be at the point
`(ρ₀ + u θ * Δr, ζ₀ + u θ * Δz)` of a segment, where the progress `u` is continuous and
monotone from `u α = 0` to `u β = 1`.  If the moving strand never meets a resting one, the radius
of its end point is that of no resting strand, and at the angle `α` the strands are in the slots
`e`, then the loop reads some word over the interval, starting from the slots `e`. -/
theorem exists_readsOn_of_move {α : ℝ} {e : A ≃ Fin N} (hαβ : α < β)
    (hrest_r : ∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → r b θ = ρ b)
    (hrest_z : ∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → z b θ = ζ b)
    (hmove_r : ∀ θ ∈ Set.Icc α β, r a₀ θ = ρ₀ + u θ * Δr)
    (hmove_z : ∀ θ ∈ Set.Icc α β, z a₀ θ = ζ₀ + u θ * Δz)
    (hu : ContinuousOn u (Set.Icc α β)) (hmono : MonotoneOn u (Set.Icc α β)) (hu1 : u β = 1)
    (hinj : ∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → r a₀ θ = r b θ → z a₀ θ ≠ z b θ)
    (hend : ∀ b, b ≠ a₀ → ρ b ≠ ρ₀ + Δr)
    (hstart : ∀ a b, e a < e b → r b α < r a α) :
    ∃ w, ReadsOn r z w e α β := by
  by_cases hΔ : Δr = 0
  · -- the radius of the moving strand does not change: nothing happens
    have hαmem : α ∈ Set.Icc α β := ⟨le_rfl, hαβ.le⟩
    refine ⟨[], hαβ, fun θ hθ a b hab => ?_⟩
    have hconst : ∀ c, r c θ = r c α := by
      intro c
      by_cases hc : c = a₀
      · rw [hc, hmove_r θ hθ, hmove_r α hαmem, hΔ]
        simp
      · rw [hrest_r θ hθ c hc, hrest_r α hαmem c hc]
    rw [hconst a, hconst b]
    exact hstart a b hab
  · refine exists_readsOn_of_move_aux hΔ hrest_r hrest_z hmove_r hmove_z hu hmono hu1 hinj hend
      (fun b => (ρ b - ρ₀) / Δr) (fun b => ?_) _ α e le_rfl hαβ hstart le_rfl
    field_simp
    ring

end Move

end Braid


end

section

/-
Smooth staircases through a finite sequence of values.
-/

/-!
# Smooth staircases

Given values `x 0, …, x M` and a tick length `h > 0`, `Braid.stair h x M` is a smooth function
that equals `x 0` up to `h`, moves from `x T` to `x (T + 1)` by a smooth step during the `T`-th
tick `[h (T + 1), h (T + 2)]`, and equals `x M` from `h (M + 1)` on.
-/

open scoped ContDiff

namespace Braid

/-- The smooth staircase through the values `x 0, …, x M` with ticks of length `h`. -/
noncomputable def stair (h : ℝ) (x : ℕ → ℝ) (M : ℕ) (θ : ℝ) : ℝ :=
  x 0 + ∑ T ∈ Finset.range M, (x (T + 1) - x T) * step (h * (T + 1)) (h * (T + 2)) θ

/-- The smooth staircase is a smooth function. -/
theorem contDiff_stair (h : ℝ) (x : ℕ → ℝ) (M : ℕ) : ContDiff ℝ ∞ (stair h x M) :=
  contDiff_const.add (ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_step _ _))

/-- The staircase through one more value is the staircase through the earlier values plus one
more step. -/
theorem stair_succ (h : ℝ) (x : ℕ → ℝ) (M : ℕ) (θ : ℝ) :
    stair h x (M + 1) θ =
      stair h x M θ + (x (M + 1) - x M) * step (h * (M + 1)) (h * (M + 2)) θ := by
  simp only [stair, Finset.sum_range_succ]
  ring

/-- Before the end of the tick number `M - 1` the values after `x M` do not matter, and after it
the staircase through `x 0, …, x M` has arrived at `x M`. -/
theorem stair_of_ge {h : ℝ} (hh : 0 < h) (x : ℕ → ℝ) (M : ℕ) {θ : ℝ}
    (hθ : h * (M + 1) ≤ θ) : stair h x M θ = x M := by
  induction M with
  | zero => simp [stair]
  | succ M ih =>
    have h1 : h * ((M : ℝ) + 1) ≤ θ := by
      push_cast at hθ
      nlinarith
    have h2 : h * ((M : ℝ) + 1) < h * ((M : ℝ) + 2) := by nlinarith
    have h3 : h * ((M : ℝ) + 2) ≤ θ := by
      push_cast at hθ
      linarith [hθ, (by ring : h * ((M : ℝ) + 1 + 1) = h * ((M : ℝ) + 2))]
    rw [stair_succ, ih h1, step_of_ge h2 h3]
    ring

/-- Up to the beginning of the tick number `K` the staircase through `x 0, …, x M` agrees with
the staircase through `x 0, …, x K`. -/
theorem stair_eq_of_le {h : ℝ} (hh : 0 < h) (x : ℕ → ℝ) {K M : ℕ} (hKM : K ≤ M) {θ : ℝ}
    (hθ : θ ≤ h * (K + 1)) : stair h x M θ = stair h x K θ := by
  induction M, hKM using Nat.le_induction with
  | base => rfl
  | succ M hKM ih =>
    have h1 : h * ((M : ℝ) + 1) < h * ((M : ℝ) + 2) := by nlinarith
    have h2 : θ ≤ h * ((M : ℝ) + 1) := by
      have : (K : ℝ) ≤ M := Nat.cast_le.2 hKM
      nlinarith
    rw [stair_succ, ih, step_of_le h1 h2]
    ring

/-- Up to the first tick the staircase is at its first value. -/
theorem stair_of_le {h : ℝ} (hh : 0 < h) (x : ℕ → ℝ) (M : ℕ) {θ : ℝ} (hθ : θ ≤ h) :
    stair h x M θ = x 0 := by
  rw [stair_eq_of_le hh x (Nat.zero_le M) (by simpa using hθ)]
  simp [stair]

/-- During the tick number `T` the staircase moves from `x T` to `x (T + 1)` by a smooth step. -/
theorem stair_of_mem {h : ℝ} (hh : 0 < h) (x : ℕ → ℝ) {T M : ℕ} (hTM : T < M) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (h * (T + 1)) (h * (T + 2))) :
    stair h x M θ = x T + (x (T + 1) - x T) * step (h * (T + 1)) (h * (T + 2)) θ := by
  have h1 : θ ≤ h * (((T + 1 : ℕ) : ℝ) + 1) := by
    push_cast
    linarith [hθ.2, (by ring : h * ((T : ℝ) + 1 + 1) = h * ((T : ℝ) + 2))]
  rw [stair_eq_of_le hh x (Nat.succ_le_of_lt hTM) h1, stair_succ, stair_of_ge hh x T hθ.1]

/-- Between the first and the last tick every angle lies in a tick. -/
theorem exists_tick {h : ℝ} (M : ℕ) {θ : ℝ} (h1 : h ≤ θ) (h2 : θ ≤ h * (M + 1)) :
    θ = h ∨ ∃ T, T < M ∧ θ ∈ Set.Icc (h * (T + 1)) (h * (T + 2)) := by
  induction M with
  | zero =>
    left
    simp at h2
    linarith
  | succ M ih =>
    rcases le_or_gt θ (h * (M + 1)) with hle | hgt
    · rcases ih hle with h3 | ⟨T, hT, hT'⟩
      · exact Or.inl h3
      · exact Or.inr ⟨T, Nat.lt_succ_of_lt hT, hT'⟩
    · refine Or.inr ⟨M, Nat.lt_succ_self M, hgt.le, ?_⟩
      push_cast at h2
      linarith [h2, (by ring : h * ((M : ℝ) + 1 + 1) = h * ((M : ℝ) + 2))]

/-- A staircase stays close to a function `f` as soon as every value `x T` is close to `f`
over the two ticks at which the staircase arrives at `x T` and leaves it. -/
theorem abs_stair_sub_lt {h : ℝ} (hh : 0 < h) {x : ℕ → ℝ} {M : ℕ} {f : ℝ → ℝ} {c : ℝ}
    (hx : ∀ T ≤ M, ∀ θ ∈ Set.Icc (h * T) (h * (T + 2)), |x T - f θ| < c) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (h * (M + 2))) : |stair h x M θ - f θ| < c := by
  have hfirst : θ ≤ h → |stair h x M θ - f θ| < c := by
    intro h1
    rw [stair_of_le hh x M h1]
    refine hx 0 (Nat.zero_le M) θ ⟨by simpa using hθ.1, ?_⟩
    push_cast
    linarith
  rcases le_total θ h with h1 | h1
  · exact hfirst h1
  · rcases le_total θ (h * (M + 1)) with h2 | h2
    · rcases exists_tick M h1 h2 with h3 | ⟨T, hT, hT'⟩
      · exact hfirst h3.le
      · rw [stair_of_mem hh x hT hT']
        have hs0 := step_nonneg (h * (T + 1)) (h * (T + 2)) θ
        have hs1 := step_le_one (h * (T + 1)) (h * (T + 2)) θ
        have ha := hx T hT.le θ ⟨by linarith [hT'.1], hT'.2⟩
        have hb := hx (T + 1) hT θ ⟨by push_cast; exact hT'.1, by push_cast; linarith [hT'.2]⟩
        have key : ∀ A B s : ℝ, 0 < A → 0 < B → 0 ≤ s → s ≤ 1 → 0 < (1 - s) * A + s * B := by
          intro A B s hA hB h0 h1
          rcases le_total s (1 / 2) with hs | hs
          · have e1 := mul_pos (show 0 < 1 - s by linarith) hA
            have e2 := mul_nonneg h0 hB.le
            linarith
          · have e1 := mul_pos (show 0 < s by linarith) hB
            have e2 := mul_nonneg (show 0 ≤ 1 - s by linarith) hA.le
            linarith
        rw [abs_lt] at ha hb ⊢
        constructor
        · have := key (x T - f θ + c) (x (T + 1) - f θ + c) _ (by linarith [ha.1])
            (by linarith [hb.1]) hs0 hs1
          linarith
        · have := key (c - (x T - f θ)) (c - (x (T + 1) - f θ)) _ (by linarith [ha.2])
            (by linarith [hb.2]) hs0 hs1
          linarith
    · rw [stair_of_ge hh x M h2]
      exact hx M le_rfl θ ⟨by linarith, hθ.2⟩

end Braid


end

section

/-
The word read by a staircase loop in which one strand moves per tick.
-/

/-!
# One strand per tick

Let the radii and heights of the strands be smooth staircases through the values `X T a` and
`Y T a`, `T = 0, …, M`.  If between two consecutive values only one strand moves, if the radius at
which it arrives is that of no other strand, and if the strands never meet, then the staircases
read a word over the angles from `0` to the end of the last tick.

## Main results

* `Braid.exists_readsOn_stair`: the statement above.
-/

open scoped ContDiff

namespace Braid

variable {A : Type*} {N : ℕ}

/-- A staircase loop in which one strand moves per tick reads a word.  The radii and heights of
the strands are the staircases through `X T a` and `Y T a`; at the start the strands are in the
slots `e`; during each tick only one strand moves, to a radius that no other strand has at that
tick; and distinct strands are at distinct points at all angles of the interval. -/
theorem exists_readsOn_stair {X Y : ℕ → A → ℝ} {h : ℝ} (hh : 0 < h) (M : ℕ) (e : A ≃ Fin N)
    (he : ∀ a b, e a < e b → X 0 b < X 0 a)
    (hmove : ∀ T < M, ∃ a₀, (∀ b, b ≠ a₀ → X (T + 1) b = X T b ∧ Y (T + 1) b = Y T b) ∧
      ∀ b, b ≠ a₀ → X T b ≠ X (T + 1) a₀)
    (hinj : ∀ θ ∈ Set.Icc 0 (h * (M + 2)), ∀ a b, a ≠ b →
      stair h (fun T => X T a) M θ = stair h (fun T => X T b) M θ →
        stair h (fun T => Y T a) M θ ≠ stair h (fun T => Y T b) M θ) :
    ∃ w, ReadsOn (fun a => stair h (fun T => X T a) M) (fun a => stair h (fun T => Y T a) M) w e
      0 (h * (M + 2)) := by
  have key : ∀ K : ℕ, K ≤ M → ∃ w, ReadsOn (fun a => stair h (fun T => X T a) M)
      (fun a => stair h (fun T => Y T a) M) w e 0 (h * (K + 1)) := by
    intro K
    induction K with
    | zero =>
      intro _
      refine ⟨[], by simpa using hh, fun θ hθ a b hab => ?_⟩
      have hθ' : θ ≤ h := by simpa using hθ.2
      simp only
      rw [stair_of_le hh _ M hθ', stair_of_le hh _ M hθ']
      exact he a b hab
    | succ K ih =>
      intro hK
      have hKM : K < M := hK
      obtain ⟨w, hw⟩ := ih hKM.le
      obtain ⟨a₀, hrest, hend⟩ := hmove K hKM
      have hαβ : h * ((K : ℝ) + 1) < h * ((K : ℝ) + 2) := by nlinarith
      have hval : ∀ (S : ℕ → A → ℝ) (a : A),
          ∀ θ ∈ Set.Icc (h * ((K : ℝ) + 1)) (h * ((K : ℝ) + 2)),
          stair h (fun T => S T a) M θ =
            S K a + (S (K + 1) a - S K a) * step (h * (K + 1)) (h * (K + 2)) θ :=
        fun S a θ hθ => stair_of_mem hh _ hKM hθ
      have hKle : (K : ℝ) + 2 ≤ M + 2 := by
        have : (K : ℝ) ≤ M := Nat.cast_le.2 hKM.le
        linarith
      obtain ⟨w', hw'⟩ := exists_readsOn_of_move
        (r := fun a => stair h (fun T => X T a) M) (z := fun a => stair h (fun T => Y T a) M)
        (a₀ := a₀) (ρ := fun b => X K b) (ζ := fun b => Y K b) (ρ₀ := X K a₀) (ζ₀ := Y K a₀)
        (Δr := X (K + 1) a₀ - X K a₀) (Δz := Y (K + 1) a₀ - Y K a₀)
        (u := step (h * (K + 1)) (h * (K + 2))) (e := slotsAfter w e) hαβ
        (fun θ hθ b hb => by
          rw [hval X b θ hθ, (hrest b hb).1]
          ring)
        (fun θ hθ b hb => by
          rw [hval Y b θ hθ, (hrest b hb).2]
          ring)
        (fun θ hθ => by
          rw [hval X a₀ θ hθ]
          ring)
        (fun θ hθ => by
          rw [hval Y a₀ θ hθ]
          ring)
        (continuous_step _ _).continuousOn
        ((monotone_step hαβ).monotoneOn _)
        (step_right hαβ)
        (fun θ hθ b hb => hinj θ ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩ a₀ b (Ne.symm hb))
        (fun b hb hcon => hend b hb (by rw [hcon]; ring))
        hw.idle_end
      refine ⟨w ++ w', ?_⟩
      have happ := hw.append hw'
      have hcast : h * (((K + 1 : ℕ) : ℝ) + 1) = h * ((K : ℝ) + 2) := by
        push_cast
        ring
      rw [hcast]
      exact happ
  obtain ⟨w, hw⟩ := key M le_rfl
  refine ⟨w ++ [], hw.append ⟨by nlinarith, fun θ hθ a b hab => ?_⟩⟩
  have h1 := hw.idle_end a b hab
  simp only at h1 ⊢
  rw [stair_of_ge hh _ M hθ.1, stair_of_ge hh _ M hθ.1]
  rw [stair_of_ge hh _ M le_rfl, stair_of_ge hh _ M le_rfl] at h1
  exact h1

end Braid


end

section

/-
Every loop of configurations is homotopic to one that reads a word.
-/

/-!
# Discretising a loop of configurations

Every loop of configurations with finitely many strands is homotopic to a loop that reads a word
over a full turn.  The turn is cut into many short rounds; the new loop is at the sample of the
old loop at the beginning of every round, with slightly changed radii so that all radii that
occur are distinct, and during a round the strands move one at a time, each in its own tick, from
their sample to the next one.  The new loop is uniformly close to the old one, hence homotopic to
it, and it reads a word since only one strand moves at a time.

## Main definitions and results

* `Braid.roundValue ι S T a`: the value of the strand `a` after `T` ticks, when the strands move
  in the order `ι` through the samples `S 0`, `S 1`, ….
* `Braid.IsConfLoop.exists_confHomotopic_readsOn`: the statement above.
-/

open scoped ContDiff

namespace Braid

variable {A : Type*} {N : ℕ}

/-- The round schedule.  A round has `N` ticks; during the round number `k` the strands move one
after the other, in the order given by the numbering `ι`, from their sample `S k` to their sample
`S (k + 1)`.  After `T` ticks the strands that have already moved in the current round `T / N`
are at the next sample, the others at the sample of the round. -/
def roundValue (ι : A ≃ Fin N) (S : ℕ → A → ℝ) (T : ℕ) (a : A) : ℝ :=
  if (ι a : ℕ) < T % N then S (T / N + 1) a else S (T / N) a

/-- Before the first tick every strand is at its first sample. -/
theorem roundValue_zero (ι : A ≃ Fin N) (S : ℕ → A → ℝ) (a : A) :
    roundValue ι S 0 a = S 0 a := by
  simp [roundValue]

/-- The schedule in terms of the number `k` of the round and the number `j` of the tick within
the round. -/
theorem roundValue_mul_add (ι : A ≃ Fin N) (S : ℕ → A → ℝ) (k : ℕ) {j : ℕ} (hj : j < N)
    (a : A) : roundValue ι S (N * k + j) a = if (ι a : ℕ) < j then S (k + 1) a else S k a := by
  have hN : 0 < N := Fin.pos (ι a)
  have e1 : (N * k + j) % N = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have e2 : (N * k + j) / N = k := by rw [Nat.mul_add_div hN, Nat.div_eq_of_lt hj, add_zero]
  simp only [roundValue, e1, e2]

/-- After `m` full rounds every strand is at its sample number `m`. -/
theorem roundValue_mul (ι : A ≃ Fin N) (S : ℕ → A → ℝ) (m : ℕ) (a : A) :
    roundValue ι S (m * N) a = S m a := by
  have hN : 0 < N := Fin.pos (ι a)
  have h := roundValue_mul_add ι S m hN a
  rw [add_zero, mul_comm] at h
  rw [h, if_neg (Nat.not_lt_zero _)]

/-- At every tick a strand is at its sample of the current round or of the next one. -/
theorem roundValue_eq_or (ι : A ≃ Fin N) (S : ℕ → A → ℝ) (T : ℕ) (a : A) :
    roundValue ι S T a = S (T / N) a ∨ roundValue ι S T a = S (T / N + 1) a := by
  unfold roundValue
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- During the tick number `T` only the strand whose number is `T % N` moves, and it arrives at
its sample of the next round. -/
theorem roundValue_succ (ι : A ≃ Fin N) (S : ℕ → A → ℝ) (T : ℕ) (a : A) :
    roundValue ι S (T + 1) a =
      if (ι a : ℕ) = T % N then S (T / N + 1) a else roundValue ι S T a := by
  have hN : 0 < N := Fin.pos (ι a)
  have hlt : (ι a : ℕ) < N := (ι a).isLt
  have hj : T % N < N := Nat.mod_lt T hN
  have hT : N * (T / N) + T % N = T := Nat.div_add_mod T N
  generalize T / N = k at hT ⊢
  generalize T % N = j at hT hj ⊢
  subst hT
  rw [roundValue_mul_add ι S k hj]
  rcases Nat.lt_or_ge (j + 1) N with h1 | h1
  · rw [Nat.add_assoc, roundValue_mul_add ι S k h1]
    split_ifs <;> first | rfl | omega
  · have h2 : N * k + j + 1 = N * (k + 1) + 0 := by
      have h3 : j + 1 = N := by omega
      rw [Nat.mul_succ]
      omega
    rw [h2, roundValue_mul_add ι S (k + 1) hN]
    split_ifs <;> first | rfl | omega

/-- The values of the round schedule stay close to a family of functions `f` as soon as every
sample `S j` is close to `f` at the angles around the beginning `h (j N + 1)` of the round number
`j`, where `h` is the length of a tick. -/
theorem abs_roundValue_sub_lt (ι : A ≃ Fin N) {S : ℕ → A → ℝ} {f : A → ℝ → ℝ} {m : ℕ}
    {h c : ℝ} (hh : 0 < h)
    (hS : ∀ j ≤ m, ∀ a θ, |θ - h * (j * N + 1)| ≤ h * (N + 1) → |S j a - f a θ| < c)
    {T : ℕ} (hT : T ≤ m * N) (a : A) {θ : ℝ} (hθ : θ ∈ Set.Icc (h * T) (h * (T + 2))) :
    |roundValue ι S T a - f a θ| < c := by
  have hN : 0 < N := Fin.pos (ι a)
  have hj : T % N < N := Nat.mod_lt T hN
  have hdm : N * (T / N) + T % N = T := Nat.div_add_mod T N
  have hk : T / N ≤ m := Nat.div_le_of_le_mul (by rwa [mul_comm] at hT)
  have hTr : (T : ℝ) = N * ((T / N : ℕ) : ℝ) + ((T % N : ℕ) : ℝ) := by exact_mod_cast hdm.symm
  have hjr : ((T % N : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hj
  have p1 : 0 ≤ h * (N : ℝ) := mul_nonneg hh.le (Nat.cast_nonneg _)
  have p2 : 0 ≤ h * ((T % N : ℕ) : ℝ) := mul_nonneg hh.le (Nat.cast_nonneg _)
  have p3 : 0 ≤ h * ((N : ℝ) - ((T % N : ℕ) : ℝ) - 1) := mul_nonneg hh.le (by linarith)
  obtain ⟨hθ1, hθ2⟩ := hθ
  rw [hTr] at hθ1 hθ2
  unfold roundValue
  split_ifs with hlt
  · have hj1 : (1 : ℝ) ≤ ((T % N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ T % N by omega)
    have p4 : 0 ≤ h * (((T % N : ℕ) : ℝ) - 1) := mul_nonneg hh.le (by linarith)
    have hk1 : T / N + 1 ≤ m := by
      by_contra hcon
      have h1 : N * m ≤ N * (T / N) := Nat.mul_le_mul_left N (by omega)
      rw [mul_comm] at hT
      omega
    refine hS _ hk1 a θ (abs_le.2 ⟨?_, ?_⟩)
    · push_cast
      linarith
    · push_cast
      linarith
  · refine hS _ hk a θ (abs_le.2 ⟨?_, ?_⟩)
    · linarith
    · linarith

/-- For every positive `η` there is a number `m ≥ 2` of rounds such that `N + 3` ticks of a turn
cut into `m N + 2` ticks are shorter than `η`. -/
theorem exists_rounds {η : ℝ} (hη : 0 < η) (hN : 0 < N) :
    ∃ m : ℕ, 2 ≤ m ∧ 2 * Real.pi / ((m * N : ℕ) + 2) * (N + 3) ≤ η := by
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge (8 * Real.pi / η)
  obtain ⟨m, hm2, hmm⟩ : ∃ m : ℕ, 2 ≤ m ∧ m₁ ≤ m :=
    ⟨max m₁ 2, le_max_right _ _, le_max_left _ _⟩
  refine ⟨m, hm2, ?_⟩
  have hm' : 8 * Real.pi ≤ η * (m : ℝ) := by
    have h0 : (m₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hmm
    have h1 := hm₁.trans h0
    rw [div_le_iff₀ hη] at h1
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have f1 := mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg N)
  have f2 := mul_nonneg hpi.le (sub_nonneg.2 hN1)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  push_cast
  linarith

/-- Every loop of configurations with finitely many strands is homotopic to a loop that reads a
word over the full turn from `0` to `2π`, starting from suitable slots. -/
theorem IsConfLoop.exists_confHomotopic_readsOn {π : Equiv.Perm A} {r z : A → ℝ → ℝ}
    (hc : IsConfLoop π r z) (ι : A ≃ Fin N) :
    ∃ (e : A ≃ Fin N) (w : List (Fin (N - 1) × Bool)) (r' z' : A → ℝ → ℝ),
      ConfHomotopic π r z r' z' ∧ ReadsOn r' z' w e 0 (2 * Real.pi) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : IsEmpty A := ι.isEmpty
    exact ⟨ι, [], r, z, ConfHomotopic.refl hc, by positivity, fun θ _ a => isEmptyElim a⟩
  have : Finite A := Finite.of_equiv _ ι.symm
  obtain ⟨δ, hδ, hsep⟩ := hc.exists_separation
  obtain ⟨m₀, hm₀, hm₀le⟩ := hc.exists_pos_le
  obtain ⟨ε, hε, hεδ, hεm⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ δ / 2 ∧ 2 * ε ≤ m₀ / 2 := by
    refine ⟨min δ m₀ / 4, by have := lt_min hδ hm₀; linarith, ?_, ?_⟩
    · linarith [min_le_left δ m₀]
    · linarith [min_le_right δ m₀]
  obtain ⟨η, hη, hmod⟩ := hc.exists_modulus hε
  obtain ⟨m, hm2, hmη⟩ := exists_rounds hη hN
  have hm0 : 0 < m := by omega
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = m * N := ⟨_, rfl⟩
  rw [← hM] at hmη
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = 2 * Real.pi / ((M : ℝ) + 2) := ⟨_, rfl⟩
  rw [← hh_def] at hmη
  have hMr : (M : ℝ) = m * N := by rw [hM]; push_cast; rfl
  have hh : 0 < h := by rw [hh_def]; positivity
  have h2π : h * ((M : ℝ) + 2) = 2 * Real.pi := by rw [hh_def]; field_simp
  -- the samples
  obtain ⟨P₀, hP₀inj, hP₀close⟩ := exists_injective_close
    (fun p : Fin m × A => r p.2 (h * (((p.1 : ℕ) : ℝ) * N + 1))) hε
  obtain ⟨P, hPlt, hPm⟩ : ∃ P : ℕ → A → ℝ, (∀ k (hk : k < m) a, P k a = P₀ (⟨k, hk⟩, a)) ∧
      ∀ a, P m a = P₀ (⟨0, hm0⟩, π a) :=
    ⟨fun k a => if hk : k < m then P₀ (⟨k, hk⟩, a) else P₀ (⟨0, hm0⟩, π a),
      fun k hk a => dif_pos hk, fun a => dif_neg (lt_irrefl m)⟩
  obtain ⟨Q, hQlt, hQm⟩ : ∃ Q : ℕ → A → ℝ, (∀ k, k < m → ∀ a, Q k a = z a (h * ((k : ℝ) * N + 1))) ∧
      ∀ a, Q m a = z (π a) (h * (((0 : ℕ) : ℝ) * N + 1)) :=
    ⟨fun k a =>
        if k < m then z a (h * ((k : ℝ) * N + 1)) else z (π a) (h * (((0 : ℕ) : ℝ) * N + 1)),
      fun k hk a => if_pos hk, fun a => if_neg (lt_irrefl m)⟩
  have hP0m : ∀ a, P m a = P 0 (π a) := fun a => by rw [hPm, hPlt 0 hm0]
  have hQ0m : ∀ a, Q m a = Q 0 (π a) := fun a => by rw [hQm, hQlt 0 hm0]
  have hP0inj : Function.Injective (P 0) := by
    intro a b hab
    rw [hPlt 0 hm0, hPlt 0 hm0] at hab
    exact congrArg Prod.snd (hP₀inj hab)
  have hPend : ∀ k, k < m → ∀ a b, a ≠ b → P (k + 1) a ≠ P k b ∧ P (k + 1) a ≠ P (k + 1) b := by
    intro k hk a b hab
    rcases Nat.lt_or_ge (k + 1) m with hlt | hge
    · rw [hPlt (k + 1) hlt a, hPlt k hk b, hPlt (k + 1) hlt b]
      refine ⟨fun hcon => ?_, fun hcon => ?_⟩
      · have h1 := congrArg (fun p : Fin m × A => (p.1 : ℕ)) (hP₀inj hcon)
        simp at h1
      · exact hab (congrArg Prod.snd (hP₀inj hcon))
    · have hkm : k + 1 = m := le_antisymm hk hge
      rw [hkm, hPm a, hPm b, hPlt k hk b]
      refine ⟨fun hcon => ?_, fun hcon => ?_⟩
      · have h1 := congrArg (fun p : Fin m × A => (p.1 : ℕ)) (hP₀inj hcon)
        simp only at h1
        omega
      · exact hab (π.injective (congrArg Prod.snd (hP₀inj hcon)))
  -- the samples are close to the loop around the beginning of their round
  have hshift0 : ∀ (f : A → ℝ → ℝ), (∀ a θ, f a (θ + 2 * Real.pi) = f (π a) θ) → ∀ a,
      f (π a) (h * (((0 : ℕ) : ℝ) * N + 1)) = f a (h * ((M : ℝ) + 3)) := by
    intro f hf a
    rw [← hf]
    congr 1
    push_cast
    linarith
  have hnear : ∀ j ≤ m, ∀ θ : ℝ, |θ - h * ((j : ℝ) * N + 1)| ≤ h * ((N : ℝ) + 1) →
      ∃ θ' : ℝ, |θ - θ'| ≤ η ∧ (∀ a, |P j a - r a θ'| < ε) ∧ ∀ a, Q j a = z a θ' := by
    intro j hj θ hθ
    have p1 : 0 ≤ h * (N : ℝ) := mul_nonneg hh.le (Nat.cast_nonneg _)
    rcases Nat.lt_or_ge j m with hlt | hge
    · refine ⟨h * ((j : ℝ) * N + 1), hθ.trans (by linarith), fun a => ?_, fun a => hQlt j hlt a⟩
      rw [hPlt j hlt]
      exact hP₀close (⟨j, hlt⟩, a)
    · have hjm : j = m := le_antisymm hj hge
      rw [hjm] at hθ ⊢
      refine ⟨h * ((M : ℝ) + 3), ?_, fun a => ?_, fun a => ?_⟩
      · have h1 := abs_le.1 hθ
        rw [← hMr] at h1
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2]
      · rw [hPm, ← hshift0 r hc.shift_r a]
        exact hP₀close (⟨0, hm0⟩, π a)
      · rw [hQm, hshift0 z hc.shift_z a]
  have hSr : ∀ j ≤ m, ∀ a θ, |θ - h * ((j : ℝ) * N + 1)| ≤ h * ((N : ℝ) + 1) →
      |P j a - r a θ| < 2 * ε := by
    intro j hj a θ hθ
    obtain ⟨θ', h1, h2, -⟩ := hnear j hj θ hθ
    have h3 := abs_lt.1 (hmod a θ θ' h1).1
    have h4 := abs_lt.1 (h2 a)
    rw [abs_lt]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hSz : ∀ j ≤ m, ∀ a θ, |θ - h * ((j : ℝ) * N + 1)| ≤ h * ((N : ℝ) + 1) →
      |Q j a - z a θ| < 2 * ε := by
    intro j hj a θ hθ
    obtain ⟨θ', h1, -, h2⟩ := hnear j hj θ hθ
    have h3 := abs_lt.1 (hmod a θ θ' h1).2
    rw [h2 a, abs_lt]
    constructor <;> linarith [h3.1, h3.2]
  -- the new loop over one turn
  obtain ⟨gr, hgr⟩ : ∃ gr : A → ℝ → ℝ,
      gr = fun a => stair h (fun T => roundValue ι P T a) M := ⟨_, rfl⟩
  obtain ⟨gz, hgz⟩ : ∃ gz : A → ℝ → ℝ,
      gz = fun a => stair h (fun T => roundValue ι Q T a) M := ⟨_, rfl⟩
  have hends : ∀ (S : ℕ → A → ℝ), (∀ a, S m a = S 0 (π a)) → ∀ a,
      (∀ θ ≤ 0, stair h (fun T => roundValue ι S T a) M θ = S 0 a) ∧
        ∀ θ, 2 * Real.pi ≤ θ → stair h (fun T => roundValue ι S T a) M θ = S 0 (π a) := by
    intro S hS a
    refine ⟨fun θ hθ => ?_, fun θ hθ => ?_⟩
    · rw [stair_of_le hh _ M (hθ.trans hh.le), roundValue_zero]
    · rw [stair_of_ge hh _ M (by linarith), hM, roundValue_mul, hS]
  have hclose : ∀ (S : ℕ → A → ℝ) (f : A → ℝ → ℝ),
      (∀ j ≤ m, ∀ a θ, |θ - h * ((j : ℝ) * N + 1)| ≤ h * ((N : ℝ) + 1) →
        |S j a - f a θ| < 2 * ε) →
      ∀ a, ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
        |stair h (fun T => roundValue ι S T a) M θ - f a θ| < 2 * ε := by
    intro S f hS a θ hθ
    refine abs_stair_sub_lt hh (f := f a)
      (fun T hT θ' hθ' => abs_roundValue_sub_lt ι hh hS (hM ▸ hT) a hθ') ?_
    rw [h2π]
    exact hθ
  have hgr0 : ∀ a, ∀ θ ≤ 0, gr a θ = P 0 a := fun a => by
    rw [hgr]
    exact (hends P hP0m a).1
  have hgr1 : ∀ a θ, 2 * Real.pi ≤ θ → gr a θ = P 0 (π a) := fun a => by
    rw [hgr]
    exact (hends P hP0m a).2
  have hgz0 : ∀ a, ∀ θ ≤ 0, gz a θ = Q 0 a := fun a => by
    rw [hgz]
    exact (hends Q hQ0m a).1
  have hgz1 : ∀ a θ, 2 * Real.pi ≤ θ → gz a θ = Q 0 (π a) := fun a => by
    rw [hgz]
    exact (hends Q hQ0m a).2
  have hgr_smooth : ∀ a, ContDiff ℝ ∞ (gr a) := fun a => by
    rw [hgr]
    exact contDiff_stair _ _ _
  have hgz_smooth : ∀ a, ContDiff ℝ ∞ (gz a) := fun a => by
    rw [hgz]
    exact contDiff_stair _ _ _
  have hagree_r : ∀ a, ∀ θ ∈ Set.Icc 0 (2 * Real.pi), monodromyExtend π gr a θ = gr a θ :=
    fun a θ hθ => monodromyExtend_of_mem_Icc
      (fun a => by rw [hgr1 a _ le_rfl, hgr0 (π a) 0 le_rfl]) a hθ
  have hagree_z : ∀ a, ∀ θ ∈ Set.Icc 0 (2 * Real.pi), monodromyExtend π gz a θ = gz a θ :=
    fun a θ hθ => monodromyExtend_of_mem_Icc
      (fun a => by rw [hgz1 a _ le_rfl, hgz0 (π a) 0 le_rfl]) a hθ
  have hclose_r : ∀ a θ, |monodromyExtend π gr a θ - r a θ| < 2 * ε := by
    intro a θ
    refine forall_of_forall_Ico_single (π := π)
      (P := fun a θ => |monodromyExtend π gr a θ - r a θ| < 2 * ε)
      (fun a θ => by simp only [monodromyExtend_add_two_pi, hc.shift_r]) (fun θ hθ a => ?_) θ a
    have hθ' : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hθ.1, hθ.2.le⟩
    have h1 : |gr a θ - r a θ| < 2 * ε := by
      rw [hgr]
      exact hclose P r hSr a θ hθ'
    rw [hagree_r a θ hθ']
    exact h1
  have hclose_z : ∀ a θ, |monodromyExtend π gz a θ - z a θ| < 2 * ε := by
    intro a θ
    refine forall_of_forall_Ico_single (π := π)
      (P := fun a θ => |monodromyExtend π gz a θ - z a θ| < 2 * ε)
      (fun a θ => by simp only [monodromyExtend_add_two_pi, hc.shift_z]) (fun θ hθ a => ?_) θ a
    have hθ' : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hθ.1, hθ.2.le⟩
    have h1 : |gz a θ - z a θ| < 2 * ε := by
      rw [hgz]
      exact hclose Q z hSz a θ hθ'
    rw [hagree_z a θ hθ']
    exact h1
  have hpos' : ∀ a θ, 0 < monodromyExtend π gr a θ := by
    intro a θ
    have h1 := abs_lt.1 (hclose_r a θ)
    linarith [hm₀le a θ, h1.1]
  have hhom : ConfHomotopic π r z (monodromyExtend π gr) (monodromyExtend π gz) :=
    ConfHomotopic.of_close hc hsep
      (contDiff_monodromyExtend hgr_smooth (fun a => P 0 a) hgr0 hgr1)
      (contDiff_monodromyExtend hgz_smooth (fun a => Q 0 a) hgz0 hgz1) hpos'
      (monodromyExtend_add_two_pi π gr) (monodromyExtend_add_two_pi π gz)
      (fun a θ => (hclose_r a θ).trans_le hεδ) (fun a θ => (hclose_z a θ).trans_le hεδ)
  have hc' := hhom.isConfLoop_right
  -- the new loop reads a word
  obtain ⟨e, he⟩ := exists_slots_of_injective ι hP0inj
  obtain ⟨w, hw⟩ := exists_readsOn_stair (X := fun T a => roundValue ι P T a)
    (Y := fun T a => roundValue ι Q T a) hh M e
    (fun a b hab => by
      rw [roundValue_zero, roundValue_zero]
      exact he a b hab)
    (fun T hT => by
      have hTlt : T < N * m := by rw [mul_comm, ← hM]; exact hT
      have hmodlt : T % N < N := Nat.mod_lt T hN
      have hk : T / N < m := Nat.div_lt_of_lt_mul hTlt
      have ha₀ : (ι (ι.symm ⟨T % N, hmodlt⟩) : ℕ) = T % N := by simp
      refine ⟨ι.symm ⟨T % N, hmodlt⟩, fun b hb => ?_, fun b hb => ?_⟩
      · have hb' : (ι b : ℕ) ≠ T % N := fun hcon =>
          hb ((Equiv.eq_symm_apply ι).2 (Fin.ext hcon))
        rw [roundValue_succ, if_neg hb', roundValue_succ, if_neg hb']
        exact ⟨rfl, rfl⟩
      · rw [roundValue_succ, if_pos ha₀]
        have hne := hPend (T / N) hk (ι.symm ⟨T % N, hmodlt⟩) b (Ne.symm hb)
        rcases roundValue_eq_or ι P T b with h1 | h1
        · rw [h1]
          exact fun hcon => hne.1 hcon.symm
        · rw [h1]
          exact fun hcon => hne.2 hcon.symm)
    (fun θ hθ a b hab hr hz => by
      rw [h2π] at hθ
      have hr' : gr a θ = gr b θ := by rw [hgr]; exact hr
      have hz' : gz a θ = gz b θ := by rw [hgz]; exact hz
      exact hab (hc'.inj θ a b (by rw [hagree_r a θ hθ, hagree_r b θ hθ]; exact hr')
        (by rw [hagree_z a θ hθ, hagree_z b θ hθ]; exact hz')))
  rw [h2π, ← hgr, ← hgz] at hw
  exact ⟨e, w, monodromyExtend π gr, monodromyExtend π gz, hhom,
    hw.congr (fun θ hθ a => hagree_r a θ hθ) (fun θ hθ a => hagree_z a θ hθ)⟩

end Braid


end
