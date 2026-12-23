/-
Tests for the Magnus expansion of the pure braid group.
-/
import Canon.Braid.MagnusExpansion
import Canon.Lemmas.Braid.Magnus.NonMultiplicative
import Canon.Lemmas.Braid.Magnus.Universal

/-!
# Tests for the Magnus expansion of the pure braid group

* The expansion is `Braid.magnus` with integer coefficients, and it is given by the formula of
  the source on the combing of a braid, which exists and is unique.
* Values: `1` on the trivial braid, `1 + u_ij` on the generator `A i j`, the alternating
  geometric series on its inverse, `(1 + u_ij) (1 + u_i'j')` on a combed product of two
  generators, and the Magnus expansion of a free group on the braids in which one strand moves.
* Properties: the constant term is `1`, the term of degree one is additive, the expansion is
  injective, and on at least three strands it is not multiplicative.
-/

namespace Braid.PureBraidGroup.magnusExpansion.Sanity

open ChordDiagram GradedCompletion

variable {m : ℕ}

/-! ### The formula -/

/-- The expansion is the Magnus expansion of pure braids `Braid.magnus` over the integers. -/
theorem eq_magnus (β : ↥(PureBraidGroup m)) : magnusExpansion m β = Braid.magnus ℤ m β :=
  rfl

/-- Every pure braid on `m` strands is the combed product `β_{m-1} ⋯ β_1 β_0` of exactly one
family of elements of the free groups of the strands: the combing that the expansion reads
exists and is unique. -/
theorem existsUnique_combProd (β : ↥(PureBraidGroup m)) :
    ∃! b : (j : Fin m) → FreeGroup (Fin j), combProd m b = β :=
  (combProd_bijective m).existsUnique β

/-- The formula of the source: the expansion of a combed product `β_{m-1} ⋯ β_1 β_0` is the
product, in the same order, of the Magnus expansions of the factors in their free groups, the
variable of a strand `i < j` in the expansion of `β_j` being read as the chord `u_ij`. -/
theorem of_combProd (b : (j : Fin m) → FreeGroup (Fin j)) :
    magnusExpansion m (combProd m b) =
      ((List.finRange m).reverse.map fun j =>
        HorizontalAlgebra.strandFreeCompletion ℤ j
          (FreeGroup.magnus ℤ (Fin j) (b j)).val).prod :=
  magnus_combProd ℤ b

/-- On the pure braids in which only the strand `j` moves, around the strands to its left, the
expansion is the Magnus expansion of the free group on these strands, with the variable of the
strand `i` read as the chord `u_ij`. -/
theorem of_strandHom (j : Fin m) (x : FreeGroup (Fin j)) :
    magnusExpansion m (PureBraidGroup.strandHom m j x) =
      HorizontalAlgebra.strandFreeCompletion ℤ j (FreeGroup.magnus ℤ (Fin j) x).val :=
  magnus_strandHom ℤ j x

/-! ### Values -/

/-- The expansion of the trivial braid is `1`. -/
theorem of_one : magnusExpansion m 1 = 1 :=
  magnus_one ℤ

/-- Value: the expansion of the generator `A i j`, for `i < j`, is `1 + u_ij`: its term of
degree zero is `1`, its term of degree one is the chord `u_ij`, and its other terms vanish. -/
theorem component_A {i j : Fin m} (h : i < j) (d : ℕ) :
    component (HorizontalAlgebra.gradedPart ℤ m) d
        (magnusExpansion m ⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩) =
      if d = 0 then 1 else if d = 1 then HorizontalAlgebra.chord ℤ i j h.ne else 0 :=
  component_magnus_A ℤ h d

/-- Value: the expansion of the inverse of `A i j`, for `i < j`, is the alternating geometric
series `1 - u_ij + u_ij ^ 2 - ⋯`. -/
theorem component_A_inv {i j : Fin m} (h : i < j) (d : ℕ) :
    component (HorizontalAlgebra.gradedPart ℤ m) d
        (magnusExpansion m ⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩⁻¹) =
      (-HorizontalAlgebra.chord ℤ i j h.ne) ^ d :=
  component_magnus_A_inv ℤ h d

/-- Value: for `i < j`, `i' < j'` and `j' < j`, the expansion of the combed braid
`A i j * A i' j'` is `(1 + u_ij) (1 + u_i'j') = 1 + u_ij + u_i'j' + u_ij u_i'j'`, the chord of
the strand further to the right standing first in the term of degree two. -/
theorem component_A_mul_A {i j i' j' : Fin m} (h : i < j) (h' : i' < j') (hj : j' < j)
    (d : ℕ) :
    component (HorizontalAlgebra.gradedPart ℤ m) d
        (magnusExpansion m (⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ *
          ⟨PureBraidGroup.A i' j', PureBraidGroup.A_mem i' j'⟩)) =
      if d = 0 then 1
      else if d = 1 then HorizontalAlgebra.chord ℤ i j h.ne + HorizontalAlgebra.chord ℤ i' j' h'.ne
      else if d = 2 then HorizontalAlgebra.chord ℤ i j h.ne * HorizontalAlgebra.chord ℤ i' j' h'.ne
      else 0 := by
  rcases d with _ | d
  · rw [if_pos rfl]
    exact component_zero_magnus ℤ _
  · rw [magnusExpansion, ← PureBraidGroup.strandHom_of h',
      component_succ_magnus_A_mul_strandHom ℤ h hj, PureBraidGroup.strandHom_of h',
      component_magnus_A ℤ h', component_magnus_A ℤ h']
    rcases d with _ | _ | d
    · simp [add_comm]
    · simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_zero, add_zero]

/-! ### Properties -/

/-- The constant term of the expansion of every pure braid is `1`. -/
theorem component_zero (β : ↥(PureBraidGroup m)) :
    component (HorizontalAlgebra.gradedPart ℤ m) 0 (magnusExpansion m β) = 1 :=
  component_zero_magnus ℤ β

/-- The term of degree one of the expansion is additive: the expansion is multiplicative up to
terms of degree two. -/
theorem component_one_mul (β γ : ↥(PureBraidGroup m)) :
    component (HorizontalAlgebra.gradedPart ℤ m) 1 (magnusExpansion m (β * γ)) =
      component (HorizontalAlgebra.gradedPart ℤ m) 1 (magnusExpansion m β) +
        component (HorizontalAlgebra.gradedPart ℤ m) 1 (magnusExpansion m γ) :=
  component_one_magnus_mul ℤ β γ

/-- The expansion is multiplicative on the braids in which only the strand `j` moves around the
strands to its left: there it is the Magnus expansion of a free group, a homomorphism. -/
theorem of_strandHom_mul (j : Fin m) (x y : FreeGroup (Fin j)) :
    magnusExpansion m (PureBraidGroup.strandHom m j (x * y)) =
      magnusExpansion m (PureBraidGroup.strandHom m j x) *
        magnusExpansion m (PureBraidGroup.strandHom m j y) :=
  magnus_strandHom_mul ℤ j x y

/-- The expansion is injective: a pure braid is determined by its Magnus expansion. -/
theorem injective : Function.Injective (magnusExpansion m) :=
  magnus_injective ℤ m

/-- Non-example: on at least three strands the expansion is not multiplicative, so that it is
not a homomorphism of groups into the units of the completed algebra. -/
theorem exists_mul_ne (hm : 3 ≤ m) :
    ∃ β γ : ↥(PureBraidGroup m),
      magnusExpansion m (β * γ) ≠ magnusExpansion m β * magnusExpansion m γ :=
  exists_magnus_mul_ne ℤ m hm

/-- Non-example: the expansion of `A i j`, for `i < j`, is not that of the trivial braid. -/
theorem A_ne_one {i j : Fin m} (h : i < j) :
    magnusExpansion m ⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ ≠ 1 := by
  intro he
  have h1 := congrArg (component (HorizontalAlgebra.gradedPart ℤ m) 1) he
  rw [component_A h, component_one, if_neg one_ne_zero, if_pos rfl, if_neg one_ne_zero] at h1
  exact HorizontalAlgebra.ι_ne_zero _ h1

end Braid.PureBraidGroup.magnusExpansion.Sanity
