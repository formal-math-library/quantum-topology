/-
Homomorphisms out of a surface group, from values on the standard generators.
-/
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupCocycle
import Mathlib.Tactic.Group

/-!
# Homomorphisms out of a surface group

A homomorphism on a surface group is the same as a tuple of values on the standard generators
whose product of commutators is trivial.  To verify that relation for a tuple that differs from
another one on a few handles, the products of commutators are compared on the ranges where the
tuples agree.

## Main results

* `Goldman.CompactErgodicity.commutatorPrefix_congr`: comparison on a range where tuples agree.
* `Goldman.CompactErgodicity.exists_hom_surfaceGroup`: values satisfying the relation extend.
* `Goldman.CompactErgodicity.surfaceGroup_hom_ext`: the extension is unique.
-/

open scoped commutatorElement

namespace Goldman.CompactErgodicity

/-- Two tuples that agree on a range of handles have commutator products differing by the same
factor before and after it. -/
theorem commutatorPrefix_congr {Γ : Type*} [Group Γ] {g : ℕ} {a b a' b' : Fin g → Γ} {m k : ℕ}
    (hmk : m ≤ k) (hk : k ≤ g)
    (h : ∀ i : Fin g, m ≤ i → (i : ℕ) < k → a' i = a i ∧ b' i = b i) :
    commutatorPrefix a' b' k =
      commutatorPrefix a' b' m * (commutatorPrefix a b m)⁻¹ * commutatorPrefix a b k := by
  induction k, hmk using Nat.le_induction with
  | base => group
  | succ k hmk ih =>
    have h' := ih (by omega) fun i h1 h2 => h i h1 (by omega)
    obtain ⟨ha, hb⟩ := h ⟨k, by omega⟩ hmk (Nat.lt_succ_self k)
    rw [commutatorPrefix_succ a' b' ⟨k, by omega⟩, commutatorPrefix_succ a b ⟨k, by omega⟩,
      ha, hb]
    simp only [h', mul_assoc]

/-- Values satisfying the relation define a homomorphism on the surface group. -/
theorem exists_hom_surfaceGroup {H : Type*} [Group H] {g : ℕ} (a b : Fin g → H)
    (h : commutatorPrefix a b g = 1) :
    ∃ φ : SurfaceGroup g →* H, ∀ i, φ (surfaceA g i) = a i ∧ φ (surfaceB g i) = b i := by
  refine ⟨PresentedGroup.toGroup (f := Sum.elim a b) fun r hr => ?_,
    fun i => ⟨PresentedGroup.toGroup.of _, PresentedGroup.toGroup.of _⟩⟩
  rw [Set.mem_singleton_iff.1 hr, SurfaceGroup.relator, map_list_prod, List.map_ofFn]
  rw [commutatorPrefix_self] at h
  simpa [Function.comp_def, map_commutatorElement] using h

/-- Homomorphisms equal on the standard generators are equal. -/
theorem surfaceGroup_hom_ext {H : Type*} [Group H] {g : ℕ} {φ ψ : SurfaceGroup g →* H}
    (ha : ∀ i, φ (surfaceA g i) = ψ (surfaceA g i))
    (hb : ∀ i, φ (surfaceB g i) = ψ (surfaceB g i)) : φ = ψ :=
  PresentedGroup.ext (Sum.rec ha hb)

end Goldman.CompactErgodicity
