/-
The pieces of a filtered complex on the generators of a convex set of levels.
-/
import Canon.Lemmas.FloerAnalysis.ALG.FilteredEquivalence
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Levels, associated graded complexes and their homology

A convex set `C` of levels of a filtered complex cuts out a subquotient complex on the generators
with levels in `C`: a set closed downwards gives a subcomplex of the filtration, one level the
corresponding piece of the associated graded complex.  Filtered chain homotopy equivalent
complexes have isomorphic homology on every such piece.

## Main results

* `FloerAnalysis.levelComponent A B C f`: the component of `f` between the generators with levels
  in `C`.
* `FloerAnalysis.IsRelativelyGradedComplex.levelComponent_comp_levelComponent`: the pieces are
  complexes.
* `FloerAnalysis.AreFilteredHomotopyEquivalent.nonempty_levelHomologyEquiv`: equivalent complexes
  have isomorphic homology of every piece.
-/

namespace FloerAnalysis

open HeegaardFloer

variable {G G' G'' Γ : Type*} {A : G → Γ} {B : G' → Γ} {D : G'' → Γ} {C : Set Γ}

/-- The component of `f` from the generators with level in `C` to those with level in `C`. -/
noncomputable def levelComponent (A : G → Γ) (B : G' → Γ) (C : Set Γ)
    (f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) :
    ({x : G // A x ∈ C} →₀ ZMod 2) →ₗ[ZMod 2] ({x : G' // B x ∈ C} →₀ ZMod 2) :=
  Finsupp.lcomapDomain Subtype.val Subtype.val_injective ∘ₗ f ∘ₗ
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) Subtype.val

/-- The entries of a component are those of the map. -/
theorem levelComponent_single (f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) (x : {x : G // A x ∈ C})
    (y : {y : G' // B y ∈ C}) :
    levelComponent A B C f (Finsupp.single x 1) y = f (Finsupp.single (x : G) 1) y := by
  rw [levelComponent, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  rfl

/-- The component of zero is zero. -/
theorem levelComponent_zero : levelComponent A B C 0 = 0 := by
  rw [levelComponent, LinearMap.zero_comp, LinearMap.comp_zero]

/-- The component of a sum is the sum of the components. -/
theorem levelComponent_add (f g : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) :
    levelComponent A B C (f + g) = levelComponent A B C f + levelComponent A B C g := by
  rw [levelComponent, levelComponent, levelComponent, LinearMap.add_comp, LinearMap.comp_add]

/-- The component of a difference is the difference of the components. -/
theorem levelComponent_sub (f g : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) :
    levelComponent A B C (f - g) = levelComponent A B C f - levelComponent A B C g := by
  rw [levelComponent, levelComponent, levelComponent, LinearMap.sub_comp, LinearMap.comp_sub]

/-- The component of the identity is the identity. -/
theorem levelComponent_id : levelComponent A A C LinearMap.id = LinearMap.id := by
  classical
  refine Counts.ext_entries fun x y => ?_
  rw [levelComponent_single, LinearMap.id_apply, LinearMap.id_apply]
  simp [Finsupp.single_apply, Subtype.ext_iff]

variable [Preorder Γ]

/-- For maps that do not raise levels the component of a composite is the composite of the
components. -/
theorem levelComponent_comp [hC : C.OrdConnected] {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    {g : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G'' →₀ ZMod 2)}
    (hf : ∀ x, ∀ y ∈ (f (Finsupp.single x 1)).support, B y ≤ A x)
    (hg : ∀ y, ∀ z ∈ (g (Finsupp.single y 1)).support, D z ≤ B y) :
    levelComponent A D C (g ∘ₗ f) = levelComponent B D C g ∘ₗ levelComponent A B C f := by
  refine Counts.ext_entries fun x z => ?_
  rw [levelComponent_single, LinearMap.comp_apply, LinearMap.comp_apply,
    Counts.apply_eq_sum_support g, Counts.apply_eq_sum_support (levelComponent B D C g)]
  refine (Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn ?_ ?_ ?_).symm
  · intro y hy
    rw [Finset.mem_coe, Finsupp.mem_support_iff, levelComponent_single] at hy
    exact Finsupp.mem_support_iff.2 hy
  · intro y hy hne
    by_contra h0
    have hgy : g (Finsupp.single y 1) (z : G'') ≠ 0 := right_ne_zero_of_mul h0
    have hyC : B y ∈ C := hC.out z.2 x.2
      ⟨hg y z (Finsupp.mem_support_iff.2 hgy), hf x y hy⟩
    exact hne ⟨⟨y, hyC⟩, Finsupp.mem_support_iff.2 (by
      rw [levelComponent_single]; exact left_ne_zero_of_mul h0), rfl⟩
  · intro y _
    rw [levelComponent_single, levelComponent_single]

variable {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop}
  {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {deg' : G' → G' → ℤ → Prop}

/-- The piece of a filtered complex on a convex set of levels is a complex. -/
theorem IsRelativelyGradedComplex.levelComponent_comp_levelComponent [C.OrdConnected]
    (h : IsRelativelyGradedComplex d deg A) :
    levelComponent A A C d ∘ₗ levelComponent A A C d = 0 := by
  rw [← levelComponent_comp h.level_le_of_mem_support h.level_le_of_mem_support, h.d_comp_d,
    levelComponent_zero]

/-- Equivalent complexes have isomorphic homology of the pieces on every convex set of levels: of
every subcomplex of the filtration and of every piece of the associated graded complex. -/
theorem AreFilteredHomotopyEquivalent.nonempty_levelHomologyEquiv [C.OrdConnected]
    (e : AreFilteredHomotopyEquivalent d deg A d' deg' B) :
    Nonempty (differentialHomology (levelComponent A A C d) ≃ₗ[ZMod 2]
      differentialHomology (levelComponent B B C d')) := by
  obtain ⟨h1, h2, f, g, h, h', R, hf, hg, -, hh, hh', fd, gd, r, r'⟩ := e
  have lf : ∀ x, ∀ y ∈ (f (Finsupp.single x 1)).support, B y ≤ A x := fun x y hy => (hf x y hy).2
  have lg : ∀ x, ∀ y ∈ (g (Finsupp.single x 1)).support, A y ≤ B x := fun x y hy => (hg x y hy).2
  have lh : ∀ x, ∀ y ∈ (h (Finsupp.single x 1)).support, A y ≤ A x := fun x y hy => (hh x y hy).2
  have lh' : ∀ x, ∀ y ∈ (h' (Finsupp.single x 1)).support, B y ≤ B x :=
    fun x y hy => (hh' x y hy).2
  have ld := h1.level_le_of_mem_support
  have ld' := h2.level_le_of_mem_support
  refine ⟨homologyEquivOfHomotopic (levelComponent A B C f) (levelComponent B A C g) ?_ ?_
    (levelComponent A A C h) (levelComponent B B C h') ?_ ?_⟩
  · rw [← levelComponent_comp ld lf, ← levelComponent_comp lf ld', fd]
  · rw [← levelComponent_comp ld' lg, ← levelComponent_comp lg ld, gd]
  · rw [← levelComponent_comp lh ld, ← levelComponent_comp ld lh, ← levelComponent_comp lf lg,
      ← levelComponent_id (A := A) (C := C), ← levelComponent_add, ← levelComponent_sub, r]
  · rw [← levelComponent_comp lh' ld', ← levelComponent_comp ld' lh', ← levelComponent_comp lg lf,
      ← levelComponent_id (A := B) (C := C), ← levelComponent_add, ← levelComponent_sub, r']

end FloerAnalysis
