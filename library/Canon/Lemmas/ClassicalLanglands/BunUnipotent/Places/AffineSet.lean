/-
Affine sets of places of a curve field and strong approximation on them.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Approximation

/-!
# Affine sets of places

A set of places with finite non-empty complement is affine when at every place outside it some
element regular on the set has a pole; then one element has its poles exactly outside the set,
and strong approximation holds on the set.

## Main results

* `CurveField.regularOn`, `CurveField.IsAffineSet`, `CurveField.IsAffineSet.exists_approximation`.
-/

open AlgebraicSet

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The elements of the field regular at every place of a set. -/
def regularOn (A : Set (Place k K)) : Subalgebra k K where
  carrier := {f | ∀ x ∈ A, f ∈ x.ring}
  add_mem' hf hg x hx := add_mem (hf x hx) (hg x hx)
  mul_mem' hf hg x hx := mul_mem (hf x hx) (hg x hx)
  algebraMap_mem' c x _ := x.algebraMap_mem c

/-- Membership in `regularOn`. -/
@[simp]
theorem mem_regularOn {A : Set (Place k K)} {f : K} : f ∈ regularOn A ↔ ∀ x ∈ A, f ∈ x.ring :=
  Iff.rfl

/-- A smaller set has more regular elements. -/
theorem regularOn_anti {A B : Set (Place k K)} (h : A ⊆ B) : regularOn B ≤ regularOn A :=
  fun _ hf x hx => hf x (h hx)

/-- A set of places with finite non-empty complement, at each point of which a function regular
on the set has a pole. -/
structure IsAffineSet (A : Set (Place k K)) : Prop where
  /-- The complement is finite. -/
  finite_compl : Aᶜ.Finite
  /-- The complement is non-empty. -/
  nonempty_compl : Aᶜ.Nonempty
  /-- Every point outside is a pole of a function regular on the set. -/
  exists_pole : ∀ x ∉ A, ∃ f ∈ regularOn A, f ∉ x.ring

namespace IsAffineSet

variable {A : Set (Place k K)} [IsAlgClosed k]

/-- One element regular on an affine set has poles at all places outside it. -/
theorem exists_forall_notMem (hA : IsAffineSet A) :
    ∃ h ∈ regularOn A, ∀ x ∉ A, h ∉ x.ring := by
  classical
  suffices ∀ s : Finset (Place k K), (∀ x ∈ s, x ∉ A) →
      ∃ h ∈ regularOn A, ∀ x ∈ s, h ∉ x.ring by
    obtain ⟨h, hA', hh⟩ := this hA.finite_compl.toFinset (fun x hx => by simpa using hx)
    exact ⟨h, hA', fun x hx => hh x (by simpa using hx)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact fun _ => ⟨0, zero_mem _, by simp⟩
  | insert y s hy ih =>
    intro hs
    obtain ⟨h, hA', hh⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨f, hfA, hf⟩ := hA.exists_pole y (hs y (Finset.mem_insert_self y s))
    have hbad : ∀ x ∈ insert y s, {c : k | h + c • f ∈ x.ring}.Subsingleton := by
      intro x hx c (hc : h + c • f ∈ x.ring) c' (hc' : h + c' • f ∈ x.ring)
      by_contra hne
      have hdiff : (c - c') • f ∈ x.ring := by
        have := sub_mem hc hc'
        rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
      have hfx : f ∈ x.ring := by
        have := mul_mem (x.algebraMap_mem (c - c')⁻¹) hdiff
        rwa [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at this
      have hhx : h ∈ x.ring := by
        have := sub_mem hc (mul_mem (x.algebraMap_mem c) hfx)
        rwa [← Algebra.smul_def, add_sub_cancel_right] at this
      rcases Finset.mem_insert.1 hx with rfl | hxs
      · exact hf hfx
      · exact hh x hxs hhx
    have hfin : (⋃ x ∈ insert y s, {c : k | h + c • f ∈ x.ring}).Finite :=
      Set.Finite.biUnion (insert y s).finite_toSet fun x hx => (hbad x hx).finite
    obtain ⟨c, hc⟩ := hfin.exists_notMem
    refine ⟨h + c • f, add_mem hA' (Subalgebra.smul_mem _ hfA c), fun x hx hmem => hc ?_⟩
    exact Set.mem_biUnion hx hmem

/-- An element outside the ring of a place is transcendental. -/
theorem transcendental_of_notMem {x : Place k K} {f : K} (hf : f ∉ x.ring) :
    Transcendental k f := by
  intro halg
  have : (minpoly k f).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible halg.isIntegral)
  obtain ⟨c, rfl⟩ := minpoly.degree_eq_one_iff.1 this
  exact hf (x.algebraMap_mem c)

/-- Strong approximation on an affine set of places. -/
theorem exists_approximation [IsCurveField k K] (hA : IsAffineSet A) (s : Finset (Place k K))
    (hs : ∀ x ∈ s, x ∈ A) (a : Place k K → K) :
    ∃ f : K, (∀ x ∈ s, f - a x ∈ x.ring) ∧ ∀ x ∈ A, x ∉ s → f ∈ x.ring := by
  obtain ⟨h, hA', hh⟩ := hA.exists_forall_notMem
  obtain ⟨y, hy⟩ := hA.nonempty_compl
  have hiff (x : Place k K) : h ∈ x.ring ↔ x ∈ A :=
    ⟨fun hx => by_contra fun hn => hh x hn hx, fun hx => hA' x hx⟩
  obtain ⟨f, h₁, h₂⟩ := exists_strong_approximation (transcendental_of_notMem (hh y hy)) s
    (fun x hx => (hiff x).2 (hs x hx)) a
  exact ⟨f, h₁, fun x hx => h₂ x ((hiff x).2 hx)⟩

/-- A function with finitely many poles on an affine set is corrected on the whole set by one
element. -/
theorem exists_sub_mem [IsCurveField k K] (hA : IsAffineSet A) (a : Place k K → K)
    (ha : {x | x ∈ A ∧ a x ∉ x.ring}.Finite) : ∃ f : K, ∀ x ∈ A, f - a x ∈ x.ring := by
  obtain ⟨f, h₁, h₂⟩ := hA.exists_approximation ha.toFinset (fun x hx => by simp at hx; exact hx.1) a
  refine ⟨f, fun x hx => ?_⟩
  by_cases hax : a x ∈ x.ring
  · exact sub_mem (h₂ x hx (by simp [hax])) hax
  · exact h₁ x (by simp [hx, hax])

end IsAffineSet

end CurveField
