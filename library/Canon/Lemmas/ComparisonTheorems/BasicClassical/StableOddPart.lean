/-
Subspaces of the odd part that are stable under the even part.
-/
import Canon.Lemmas.ComparisonTheorems.BasicClassical.TrivialCentre
import Canon.Lemmas.LieSuper.Kac.CartanDerivation
import Canon.Lemmas.LieSuper.Kac.OddRoot
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Stable subspaces of the odd part of a simple metrized Lie superalgebra

Let `g` be a simple Lie superalgebra metrized by `B`.  A non-zero subspace `P` of the odd part that
is stable under the even part and on which `B` is non-degenerate is the whole odd part: otherwise
`P + [P, P]` would be a proper ideal.

## Main results

* `ComparisonTheorems.BasicClassical.eq_part_one_of_stable`: the statement above.
* `ComparisonTheorems.BasicClassical.eq_zero_of_forall_bracket_part_one_eq_zero`: if the odd part is not
  zero, the even part acts faithfully on it.
* `ComparisonTheorems.BasicClassical.eq_zero_of_forall_bracket_part_zero_eq_zero`: the even part has no
  invariant vector in the odd part other than zero.
-/

open LieSuperalgebraB

namespace ComparisonTheorems.BasicClassical

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The bracket of two odd elements is symmetric. -/
theorem bracket_comm_of_mem_part_one (g : LieSuperalgebraB K L) {x y : L} (hx : x ∈ g.part 1)
    (hy : y ∈ g.part 1) : g.bracket x y = g.bracket y x := by
  have h := g.bracket_skew 1 1 x y hx hy
  rwa [ZMod.val_one, mul_one, pow_one, neg_smul, one_smul, neg_neg] at h

/-- Even elements act by antisymmetric endomorphisms. -/
theorem form_bracket_left_of_mem_part_zero (h : g.IsMetrized B) {a : L} (ha : a ∈ g.part 0)
    (x y : L) : B (g.bracket a x) y = -B x (g.bracket a y) := by
  rw [g.bracket_eq_neg_of_mem_part_zero ha, map_neg, LinearMap.neg_apply, h.invariant]

/-- An even element that is orthogonal to every even element is zero. -/
theorem eq_zero_of_forall_form_part_zero (h : g.IsMetrized B) {a : L} (ha : a ∈ g.part 0)
    (h0 : ∀ b ∈ g.part 0, B a b = 0) : a = 0 := by
  refine h.nondegenerate.1 a fun y => ?_
  obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := LieSuper.exists_add_part g 0 y
  rw [map_add, h0 y₀ hy₀, (h.even a ha y₁ hy₁).1, add_zero]

/-- Let `P` be a subspace of the odd part that is stable under the even part.  An odd element that
is orthogonal to `P` commutes with `P`. -/
theorem bracket_eq_zero_of_forall_form_eq_zero (h : g.IsMetrized B) {P : Submodule K L}
    (hP1 : P ≤ g.part 1) (hP : ∀ a ∈ g.part 0, ∀ x ∈ P, g.bracket a x ∈ P) {q : L}
    (hq : q ∈ g.part 1) (hqP : ∀ y ∈ P, B q y = 0) {p : L} (hp : p ∈ P) : g.bracket q p = 0 := by
  refine eq_zero_of_forall_form_part_zero h (g.bracket_mem_part_zero_of_mem_part_one hq (hP1 hp))
    fun b hb => ?_
  have h1 := g.bracket_eq_neg_of_mem_part_zero hb p
  rw [h.invariant, ← neg_eq_iff_eq_neg.mpr h1, map_neg, hqP _ (hP b hb p hp), neg_zero]

/-- If the odd part of a simple Lie superalgebra is not zero, the even part acts faithfully on it:
the even elements that act by zero form an ideal. -/
theorem eq_zero_of_forall_bracket_part_one_eq_zero (hs : g.IsSimple) (h1 : g.part 1 ≠ ⊥) {a : L}
    (ha : a ∈ g.part 0) (h0 : ∀ x ∈ g.part 1, g.bracket a x = 0) : a = 0 := by
  let I : Submodule K L :=
    { carrier := {a | a ∈ g.part 0 ∧ ∀ x ∈ g.part 1, g.bracket a x = 0}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun x hx => by
        rw [map_add, LinearMap.add_apply, ha.2 x hx, hb.2 x hx, add_zero]⟩
      zero_mem' := ⟨zero_mem _, fun x _ => by rw [map_zero, LinearMap.zero_apply]⟩
      smul_mem' := fun r a ha => ⟨Submodule.smul_mem _ _ ha.1, fun x hx => by
        rw [map_smul, LinearMap.smul_apply, ha.2 x hx, smul_zero]⟩ }
  have hideal : g.IsIdeal I := by
    refine ⟨fun a ha => Submodule.mem_sup_left ⟨ha, ha.1⟩, fun x a ha => ?_⟩
    obtain ⟨b, hb, y, hy, rfl⟩ := LieSuper.exists_add_part g 0 x
    have h2 : g.bracket y a = 0 := by
      rw [← neg_eq_iff_eq_neg.mpr (g.bracket_eq_neg_of_mem_part_zero ha.1 y), ha.2 y hy, neg_zero]
    rw [map_add, LinearMap.add_apply, h2, add_zero]
    refine ⟨by simpa using g.bracket_mem 0 0 b a hb ha.1, fun x hx => ?_⟩
    have h3 : g.bracket b x ∈ g.part 1 := by simpa using g.bracket_mem 0 1 b x hb hx
    rw [g.bracket_bracket_of_mem_part_zero' hb, ha.2 x hx, ha.2 _ h3, map_zero, sub_zero]
  rcases hs.2 I hideal with hbot | htop
  · have h2 : a ∈ I := ⟨ha, h0⟩
    rwa [hbot, Submodule.mem_bot] at h2
  · refine absurd (eq_bot_iff.mpr fun x hx => ?_) h1
    have h2 : x ∈ I := htop ▸ Submodule.mem_top
    have h3 : x ∈ g.part 0 ⊓ g.part 1 := ⟨h2.1, hx⟩
    rwa [g.isCompl.inf_eq_bot] at h3

/-- An odd element of a simple metrized Lie superalgebra that commutes with every even element is
zero. -/
theorem eq_zero_of_forall_bracket_part_zero_eq_zero (h : g.IsMetrized B) (hs : g.IsSimple) {x : L}
    (hx : x ∈ g.part 1) (h0 : ∀ a ∈ g.part 0, g.bracket a x = 0) : x = 0 := by
  have h1 : ∀ a ∈ g.part 0, g.bracket x a = 0 := fun a ha => by
    rw [← neg_eq_iff_eq_neg.mpr (g.bracket_eq_neg_of_mem_part_zero ha x), h0 a ha, neg_zero]
  refine eq_zero_of_bracket_eq_zero hs (LinearMap.ext fun y => ?_)
  obtain ⟨a, ha, z, hz, rfl⟩ := LieSuper.exists_add_part g 0 y
  rw [map_add, h1 a ha, zero_add, LinearMap.zero_apply, bracket_comm_of_mem_part_one g hx hz]
  refine eq_zero_of_forall_form_part_zero h (g.bracket_mem_part_zero_of_mem_part_one hz hx)
    fun b hb => ?_
  rw [h.invariant, h1 b hb, map_zero]

variable [FiniteDimensional K L]

/-- If the form is non-degenerate on a subspace `P` of the odd part, every odd element is the sum
of an element of `P` and an odd element orthogonal to `P`. -/
theorem exists_eq_add_of_mem_part_one {P : Submodule K L}
    (hP1 : P ≤ g.part 1) (hP0 : ∀ x ∈ P, (∀ y ∈ P, B x y = 0) → x = 0) {z : L}
    (hz : z ∈ g.part 1) :
    ∃ p ∈ P, ∃ q ∈ g.part 1, (∀ y ∈ P, B q y = 0) ∧ z = p + q := by
  have hinj : Function.Injective (B.restrict P) := by
    refine (injective_iff_map_eq_zero _).mpr fun t ht => ?_
    exact Subtype.ext (hP0 t t.2 fun y hy => LinearMap.congr_fun ht ⟨y, hy⟩)
  have hsurj : Function.Surjective (B.restrict P) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := P)).symm).mp hinj
  obtain ⟨p, hp⟩ := hsurj (B z ∘ₗ P.subtype)
  refine ⟨p, p.2, z - p, sub_mem hz (hP1 p.2), fun y hy => ?_, (add_sub_cancel _ _).symm⟩
  have h1 : B (p : L) y = B z y := LinearMap.congr_fun hp ⟨y, hy⟩
  rw [map_sub, LinearMap.sub_apply, h1, sub_self]

/-- A non-zero subspace `P` of the odd part of a simple metrized Lie superalgebra that is stable
under the even part and on which the form is non-degenerate is the whole odd part. -/
theorem eq_part_one_of_stable (h : g.IsMetrized B) (hs : g.IsSimple) {P : Submodule K L}
    (hP1 : P ≤ g.part 1) (hP : ∀ a ∈ g.part 0, ∀ x ∈ P, g.bracket a x ∈ P)
    (hP0 : ∀ x ∈ P, (∀ y ∈ P, B x y = 0) → x = 0) (hne : P ≠ ⊥) : P = g.part 1 := by
  set S : Submodule K L := Submodule.span K (Set.range fun z : P × P => g.bracket z.1 z.2) with hS
  have hSmem : ∀ x ∈ P, ∀ y ∈ P, g.bracket x y ∈ S := fun x hx y hy =>
    Submodule.subset_span ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  have hS0 : S ≤ g.part 0 := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    exact g.bracket_mem_part_zero_of_mem_part_one (hP1 z.1.2) (hP1 z.2.2)
  -- the sum of `P` and `[P, P]` is an ideal
  have hideal : g.IsIdeal (P ⊔ S) := by
    refine ⟨sup_le (le_sup_of_le_right (le_inf le_sup_left hP1))
      (le_sup_of_le_left (le_inf le_sup_right hS0)), fun x y hy => ?_⟩
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := LieSuper.exists_add_part g 0 x
    obtain ⟨p, hp, q, hq, hqP, rfl⟩ := exists_eq_add_of_mem_part_one hP1 hP0 hx₁
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    refine add_mem ?_ ?_
    · rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        bracket_eq_zero_of_forall_form_eq_zero h hP1 hP hq hqP hy₁, add_zero]
      exact add_mem (Submodule.mem_sup_left (hP _ hx₀ _ hy₁))
        (Submodule.mem_sup_right (hSmem _ hp _ hy₁))
    · clear hy
      induction hy₂ using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨⟨u, v⟩, rfl⟩ := hy
        have h1 : g.bracket x₀ (g.bracket (u : L) (v : L)) ∈ S := by
          rw [g.bracket_bracket_of_mem_part_zero hx₀]
          exact add_mem (hSmem _ (hP _ hx₀ _ u.2) _ v.2) (hSmem _ u.2 _ (hP _ hx₀ _ v.2))
        have huv := g.bracket_mem_part_zero_of_mem_part_one (hP1 u.2) (hP1 v.2)
        have h2 : g.bracket p (g.bracket (u : L) (v : L)) ∈ P := by
          rw [← neg_eq_iff_eq_neg.mpr (g.bracket_eq_neg_of_mem_part_zero huv p)]
          exact neg_mem (hP _ huv _ hp)
        have h3 : g.bracket q (g.bracket (u : L) (v : L)) = 0 := by
          rw [← neg_eq_iff_eq_neg.mpr (g.bracket_eq_neg_of_mem_part_zero huv q),
            g.bracket_bracket_apply_of_mem_part_one (hP1 u.2) (hP1 v.2),
            bracket_comm_of_mem_part_one g (hP1 v.2) hq,
            bracket_comm_of_mem_part_one g (hP1 u.2) hq,
            bracket_eq_zero_of_forall_form_eq_zero h hP1 hP hq hqP v.2,
            bracket_eq_zero_of_forall_form_eq_zero h hP1 hP hq hqP u.2, map_zero, map_zero,
            add_zero, neg_zero]
        change g.bracket (x₀ + (p + q)) (g.bracket (u : L) (v : L)) ∈ _
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h3, add_zero]
        exact add_mem (Submodule.mem_sup_right h1) (Submodule.mem_sup_left h2)
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul t y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
  rcases hs.2 _ hideal with hbot | htop
  · exact absurd (eq_bot_iff.mpr (hbot ▸ le_sup_left)) hne
  · refine le_antisymm hP1 fun z hz => ?_
    have hz' : z ∈ P ⊔ S := htop ▸ Submodule.mem_top
    obtain ⟨p, hp, s, hs', rfl⟩ := Submodule.mem_sup.mp hz'
    have h1 : s ∈ g.part 0 ⊓ g.part 1 := by
      refine ⟨hS0 hs', ?_⟩
      have h2 := sub_mem hz (hP1 hp)
      rwa [add_sub_cancel_left] at h2
    rw [g.isCompl.inf_eq_bot, Submodule.mem_bot] at h1
    rwa [h1, add_zero]

end ComparisonTheorems.BasicClassical
