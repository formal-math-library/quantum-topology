/-
Relatively graded filtered chain complexes over the field with two elements and their filtered
chain homotopy equivalences.
-/
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Filtered chain homotopy equivalence with a relative grading

A Floer complex over the field with two elements is spanned by a set `G` of generators.  Its
Maslov grading is only relative: the generators fall into parts, one for each `Spin^c` structure,
and on a part the degree of one generator over another is an integer modulo a number `δ`, which is
`0` when the `Spin^c` structure is torsion.  We record this function by its graph `deg x y m`: the
two generators lie in one part and `m` is, modulo `δ`, the degree of `x` over `y`.  A filtration
gives every generator a level in a preordered type.

## Main definitions

* `FloerAnalysis.IsRelativelyGradedComplex d deg A`: `deg` is a relative grading, and the
  differential `d` lowers it by one, has square zero and does not raise the level, and the levels
  are bounded above.
* `FloerAnalysis.AreFilteredHomotopyEquivalent d deg A d' deg' A'`: two such complexes are filtered
  chain homotopy equivalent by maps that keep the relative gradings.
-/

namespace FloerAnalysis

/-- The endomorphism `d` of the vector space over the field with two elements spanned by `G`, the
relation `deg` and the levels `A` form a *relatively graded filtered chain complex*.  The
generators are partitioned into parts, each with a modulus `δ`, and `deg` is the graph of a
relative grading: for some function `gr` the values of the degree of `x` over `y` are the integers
congruent to `gr x - gr y` modulo `δ` when `x` and `y` lie in one part, and none otherwise.  So
the grading has values in `ℤ` on a part of modulus zero and in `ℤ/δ` on any other.  The
differential has square zero, and every generator `y` in the differential of a generator `x` lies
in the part of `x`, one degree below it and at level at most that of `x`, so that the generators
of level at most a given one span a subcomplex.  Some level bounds those of all generators, so
that the subcomplexes of all sufficiently large levels are the whole complex.

See more: ozsvath-szabo-holomorphic-disks p.33 ; ozsvath-szabo-holomorphic-disks p.40 ; manolescu-ozsvath-sarkar-combinatorial p.8
Convention: coefficients F₂; the relative grading function is given by its graph, only within a part and modulo any δ ≥ 0, the sources having δ = 0 for torsion `Spin^c` structures and δ = d(s) in general; generators of any type, levels in any preordered type, the sources having finitely many and integer levels. -/
structure IsRelativelyGradedComplex {G Γ : Type*} [Preorder Γ]
    (d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (deg : G → G → ℤ → Prop) (A : G → Γ) : Prop where
  /-- The differential has square zero. -/
  d_comp_d : d ∘ₗ d = 0
  /-- The values of `deg` are those of a relative grading on parts, modulo the modulus of each. -/
  exists_grading : ∃ (part : Setoid G) (δ : G → ℕ) (gr : G → ℤ),
    (∀ x y, part x y → δ x = δ y) ∧
      ∀ x y m, deg x y m ↔ part x y ∧ m ≡ gr x - gr y [ZMOD δ x]
  /-- The differential lowers the relative degree by one. -/
  deg_of_mem_support : ∀ x, ∀ y ∈ (d (Finsupp.single x 1)).support, deg x y 1
  /-- The differential does not raise the level. -/
  level_le_of_mem_support : ∀ x, ∀ y ∈ (d (Finsupp.single x 1)).support, A y ≤ A x
  /-- The levels are bounded above, so that the generators of level at most any sufficiently large
  one are all the generators. -/
  exists_level_le : ∃ s, ∀ x, A x ≤ s

namespace IsRelativelyGradedComplex

variable {G Γ : Type*} [Preorder Γ] {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  {deg : G → G → ℤ → Prop} {A : G → Γ}

/-- A generator has degree zero over itself. -/
theorem deg_self (h : IsRelativelyGradedComplex d deg A) (x : G) : deg x x 0 := by
  obtain ⟨part, δ, gr, -, hdeg⟩ := h.exists_grading
  exact (hdeg x x 0).2 ⟨part.refl x, by rw [sub_self]⟩

/-- Exchanging two generators changes the sign of their relative degree. -/
theorem deg_symm (h : IsRelativelyGradedComplex d deg A) (x y : G) (m : ℤ) (hm : deg x y m) :
    deg y x (-m) := by
  obtain ⟨part, δ, gr, hδ, hdeg⟩ := h.exists_grading
  obtain ⟨hxy, hm⟩ := (hdeg x y m).1 hm
  refine (hdeg y x _).2 ⟨part.symm hxy, ?_⟩
  rw [← hδ x y hxy, ← neg_sub]
  exact hm.neg

/-- Relative degrees add. -/
theorem deg_add (h : IsRelativelyGradedComplex d deg A) (x y z : G) (m n : ℤ) (hm : deg x y m)
    (hn : deg y z n) : deg x z (m + n) := by
  obtain ⟨part, δ, gr, hδ, hdeg⟩ := h.exists_grading
  obtain ⟨hxy, hm⟩ := (hdeg x y m).1 hm
  obtain ⟨hyz, hn⟩ := (hdeg y z n).1 hn
  refine (hdeg x z _).2 ⟨part.trans hxy hyz, ?_⟩
  rw [← hδ x y hxy] at hn
  rw [← sub_add_sub_cancel (gr x) (gr y) (gr z)]
  exact hm.add hn

end IsRelativelyGradedComplex

/-- The two relatively graded filtered chain complexes `(d, deg, A)` on `G` and `(d', deg', A')`
on `G'` are *filtered chain homotopy equivalent, with their relative gradings kept*: there are
chain maps `f`, `g` in the two directions and homotopies `h`, `h'` from their composites to the
identities, none of which raises the level; the homotopies raise the degree by one; and the pairs
of generators joined by `f`, and those joined by `g` read backwards, lie in a relation `R` along
which relative degrees agree: if `x` is related to `x'` and `y` to `y'`, the degree of `x` over `y`
has the same values as that of `x'` over `y'`.  Thus `f` and `g` respect the splitting into parts
with a common relative grading and are of degree zero for the gradings shifted on each part.

See more: ozsvath-szabo-knot-invariants p.15 ; ozsvath-szabo-holomorphic-disks p.33
Convention: coefficients F₂ and no `U`-action, as for hat complexes; gradings are kept up to one shift on each part in which the relative degree is defined, and a part without homology may match none; both sides must be relatively graded filtered complexes; levels are compared as given, without a shift. -/
def AreFilteredHomotopyEquivalent {G G' Γ : Type*} [Preorder Γ]
    (d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (deg : G → G → ℤ → Prop) (A : G → Γ)
    (d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) (deg' : G' → G' → ℤ → Prop)
    (A' : G' → Γ) : Prop :=
  IsRelativelyGradedComplex d deg A ∧ IsRelativelyGradedComplex d' deg' A' ∧
    ∃ (f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2))
      (g : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
      (h : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
      (h' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) (R : G → G' → Prop),
      (∀ x, ∀ x' ∈ (f (Finsupp.single x 1)).support, R x x' ∧ A' x' ≤ A x) ∧
      (∀ x', ∀ x ∈ (g (Finsupp.single x' 1)).support, R x x' ∧ A x ≤ A' x') ∧
      (∀ x x' y y' m, R x x' → R y y' → (deg x y m ↔ deg' x' y' m)) ∧
      (∀ x, ∀ y ∈ (h (Finsupp.single x 1)).support, deg y x 1 ∧ A y ≤ A x) ∧
      (∀ x', ∀ y' ∈ (h' (Finsupp.single x' 1)).support, deg' y' x' 1 ∧ A' y' ≤ A' x') ∧
      f ∘ₗ d = d' ∘ₗ f ∧ g ∘ₗ d' = d ∘ₗ g ∧
      d ∘ₗ h + h ∘ₗ d = g ∘ₗ f - LinearMap.id ∧
      d' ∘ₗ h' + h' ∘ₗ d' = f ∘ₗ g - LinearMap.id

end FloerAnalysis
