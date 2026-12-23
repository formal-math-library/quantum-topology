import Canon.Braid.Magnus
import Canon.Lemmas.ChordDiagram.HorizontalCombed
import Canon.Lemmas.GroupTheory.MagnusExpansion

/-!
# The recursion for the Magnus expansion of pure braids

Under the isomorphism `Braid.combing m` of the pure braid group on `m + 1` strands with a
semidirect product, the first factor of the combed form of a pure braid is the free component
and the remaining factors are the combed form of the component in the pure braid group on `m`
strands. Hence the Magnus expansion of pure braids satisfies a recursion in the number of
strands: `Braid.magnus_succ`.

The Magnus expansion of a combed product is the product of the expansions of its factors
(`Braid.magnus_combProd`). In particular the expansion of a pure braid in which only the strand
`j` moves, around the strands to its left, is the Magnus expansion of the corresponding element
of a free group, read in the chords that end on the strand `j`; the expansion of `A i j` is
`1 + u_ij`; and the expansion is multiplicative on a product of such braids for decreasing
strands.
-/

namespace Braid

open BraidGroup Combing ChordDiagram

variable {m : ℕ}

variable (R : Type*) [CommRing R]

/-- The recursion for the Magnus expansion of pure braids: the expansion of a pure braid on
`m + 1` strands is the expansion of its free component, read as a series of chord diagrams
with all chords on the last strand, times the expansion of its component on `m` strands. -/
theorem magnus_succ (β : ↥(PureBraidGroup (m + 1))) :
    magnus R (m + 1) β =
      HorizontalAlgebra.strandFreeCompletion R (Fin.last m)
          (FreeGroup.magnus R (Fin m) (combing m β).left).val *
        HorizontalAlgebra.inclSuccCompletion R m (magnus R m (combing m β).right) := by
  rw [magnus, prod_finRange_reverse_succ, magnus, map_list_prod, List.map_map,
    combedForm_last]
  congr 3
  funext j
  simp only [Function.comp_apply]
  rw [HorizontalAlgebra.inclSuccCompletion_strandFreeCompletion, combedForm_castSucc]
  rfl

/-- The Magnus expansion of a product of an element of the free group of the last strand and a
pure braid on the other strands. -/
theorem magnus_combing_symm (x : FreeGroup (Fin m)) (p : ↥(PureBraidGroup m)) :
    magnus R (m + 1) ((combing m).symm ⟨x, p⟩) =
      HorizontalAlgebra.strandFreeCompletion R (Fin.last m) (FreeGroup.magnus R (Fin m) x).val *
        HorizontalAlgebra.inclSuccCompletion R m (magnus R m p) := by
  rw [magnus_succ, MulEquiv.apply_symm_apply]

/-- The Magnus expansion of the unique braid without strands is `1`. -/
theorem magnus_zero (β : ↥(PureBraidGroup 0)) : magnus R 0 β = 1 := by
  simp [magnus]

/-! ### Values on combed products and on the generators -/

/-- The Magnus expansion of a combed product is the product of the Magnus expansions of its
factors, read in the chords that end on the respective strands. -/
theorem magnus_combProd (b : (j : Fin m) → FreeGroup (Fin j)) :
    magnus R m (combProd m b) =
      ((List.finRange m).reverse.map fun j =>
        HorizontalAlgebra.strandFreeCompletion R j
          (FreeGroup.magnus R (Fin j) (b j)).val).prod := by
  rw [magnus, combedForm_combProd]

/-- The Magnus expansion of the trivial braid is `1`. -/
@[simp]
theorem magnus_one : magnus R m 1 = 1 := by
  rw [← combProd_one, magnus_combProd]
  exact List.prod_eq_one fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    rw [Pi.one_apply, map_one, Units.val_one, map_one]

/-- Multiplying a combed product whose factors above the strand `j` are trivial by a braid in
which only the strand `j` moves multiplies the Magnus expansion by that of the new factor. -/
theorem magnus_strandHom_mul_combProd (j : Fin m) (x : FreeGroup (Fin j))
    (b : (l : Fin m) → FreeGroup (Fin l)) (hb : ∀ l, j < l → b l = 1) :
    magnus R m (PureBraidGroup.strandHom m j x * combProd m b) =
      HorizontalAlgebra.strandFreeCompletion R j (FreeGroup.magnus R (Fin j) x).val *
        magnus R m (combProd m b) := by
  rw [← combProd_mulSingle_mul j x b hb, magnus_combProd, magnus_combProd]
  refine Combing.prod_map_eq_mul_prod_map _ (Combing.pairwise_reverse_finRange m) _ _ j
    (List.mem_reverse.mpr (List.mem_finRange j)) _ (fun l hl => ?_) ?_ (fun l hl => ?_)
  · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hl.ne', hb l hl, one_mul, map_one, Units.val_one,
      map_one]
    exact ⟨rfl, rfl⟩
  · rw [Pi.mul_apply, Pi.mulSingle_eq_same, map_mul, Units.val_mul, map_mul]
  · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hl.ne, one_mul]

/-- The Magnus expansion of a pure braid in which only the strand `j` moves, around the
strands to its left, is the Magnus expansion of the corresponding element of the free group,
read in the chords that end on the strand `j`. -/
theorem magnus_strandHom (j : Fin m) (x : FreeGroup (Fin j)) :
    magnus R m (PureBraidGroup.strandHom m j x) =
      HorizontalAlgebra.strandFreeCompletion R j (FreeGroup.magnus R (Fin j) x).val := by
  have h := magnus_strandHom_mul_combProd R j x 1 fun _ _ => rfl
  rwa [combProd_one, mul_one, magnus_one, mul_one] at h

/-- The Magnus expansion is multiplicative on a product of two braids in which only the strand
`j`, respectively only a strand `j'` to the left of `j`, moves around the strands to its
left. -/
theorem magnus_strandHom_mul_strandHom {j j' : Fin m} (h : j' < j) (x : FreeGroup (Fin j))
    (y : FreeGroup (Fin j')) :
    magnus R m (PureBraidGroup.strandHom m j x * PureBraidGroup.strandHom m j' y) =
      magnus R m (PureBraidGroup.strandHom m j x) *
        magnus R m (PureBraidGroup.strandHom m j' y) := by
  have h1 := magnus_strandHom_mul_combProd R j x (Pi.mulSingle j' y) fun l hl =>
    Pi.mulSingle_eq_of_ne (M := fun l : Fin m => FreeGroup (Fin l)) (h.trans hl).ne' y
  rwa [combProd_mulSingle, ← magnus_strandHom] at h1

/-- The Magnus expansion is multiplicative on the pure braids in which only the strand `j`
moves around the strands to its left. -/
theorem magnus_strandHom_mul (j : Fin m) (x y : FreeGroup (Fin j)) :
    magnus R m (PureBraidGroup.strandHom m j (x * y)) =
      magnus R m (PureBraidGroup.strandHom m j x) *
        magnus R m (PureBraidGroup.strandHom m j y) := by
  rw [magnus_strandHom, magnus_strandHom, magnus_strandHom, map_mul, Units.val_mul, map_mul]

/-- The Magnus expansion of the pure braid `A i j`, for `i < j`, is `1 + u_ij`: its term of
degree zero is `1`, its term of degree one is the chord `u_ij`, and its other terms vanish. -/
theorem component_magnus_A {i j : Fin m} (h : i < j) (d : ℕ) :
    GradedCompletion.component (HorizontalAlgebra.gradedPart R m) d
        (magnus R m ⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩) =
      if d = 0 then 1 else if d = 1 then HorizontalAlgebra.chord R i j h.ne else 0 := by
  rw [← PureBraidGroup.strandHom_of h, magnus_strandHom,
    HorizontalAlgebra.component_strandFreeCompletion, FreeGroup.component_magnus_of]
  split_ifs
  · exact map_one _
  · rw [HorizontalAlgebra.strandFree_ι]
    rfl
  · exact map_zero _

/-- The Magnus expansion of the inverse of the pure braid `A i j`, for `i < j`, is the
alternating geometric series `1 - u_ij + u_ij ^ 2 - ⋯`. -/
theorem component_magnus_A_inv {i j : Fin m} (h : i < j) (d : ℕ) :
    GradedCompletion.component (HorizontalAlgebra.gradedPart R m) d
        (magnus R m ⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩⁻¹) =
      (-HorizontalAlgebra.chord R i j h.ne) ^ d := by
  rw [← PureBraidGroup.strandHom_of h, ← map_inv, magnus_strandHom,
    HorizontalAlgebra.component_strandFreeCompletion, FreeGroup.component_magnus_of_inv,
    map_pow, map_neg, HorizontalAlgebra.strandFree_ι]
  rfl

/-- The terms of positive degree of the Magnus expansion of a product `A i j * β`, where only
a strand `j'` to the left of `j` moves in `β`: the term of degree `d + 1` is the term of degree
`d + 1` of the expansion of `β` plus `u_ij` times its term of degree `d`. -/
theorem component_succ_magnus_A_mul_strandHom {i j j' : Fin m} (h : i < j) (hj : j' < j)
    (y : FreeGroup (Fin j')) (d : ℕ) :
    GradedCompletion.component (HorizontalAlgebra.gradedPart R m) (d + 1)
        (magnus R m (⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ *
          PureBraidGroup.strandHom m j' y)) =
      GradedCompletion.component (HorizontalAlgebra.gradedPart R m) (d + 1)
          (magnus R m (PureBraidGroup.strandHom m j' y)) +
        HorizontalAlgebra.chord R i j h.ne *
          GradedCompletion.component (HorizontalAlgebra.gradedPart R m) d
            (magnus R m (PureBraidGroup.strandHom m j' y)) := by
  rw [← PureBraidGroup.strandHom_of h, magnus_strandHom_mul_strandHom R hj,
    PureBraidGroup.strandHom_of h]
  exact GradedCompletion.component_succ_mul_of_component (component_magnus_A R h) _ d

end Braid
