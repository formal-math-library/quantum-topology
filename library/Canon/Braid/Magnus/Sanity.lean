import Canon.Braid.Magnus
import Canon.Lemmas.Braid.Magnus.NonMultiplicative
import Canon.Lemmas.Braid.Magnus.Universal

/-!
# Tests for the Magnus expansion of pure braids

The combed form of a pure braid exists and is unique, so that the expansion is well defined;
its values on the generators `A i j`, on their inverses, on the braids in which one strand
moves, and on combed products; its constant term and its term of degree one; the powers of the
augmentation ideal read off from it; its injectivity; and its failure to be multiplicative.
-/

namespace Braid.magnus.Sanity

open ChordDiagram GradedCompletion

variable {R : Type*} [CommRing R] {m : ℕ}

/-! ### The combed form -/

/-- Every pure braid on `m` strands is the combed product `β_{m-1} ⋯ β_1 β_0` of exactly one
family of elements of the free groups of the strands: the combed form that the Magnus expansion
reads exists and is unique. -/
theorem existsUnique_combProd (β : ↥(PureBraidGroup m)) :
    ∃! b : (j : Fin m) → FreeGroup (Fin j), combProd m b = β :=
  (combProd_bijective m).existsUnique β

/-- The combed form `Braid.combedForm m β` of a pure braid `β` is the family of elements of the
free groups of the strands whose combed product is `β`. -/
theorem combedForm_eq_iff (β : ↥(PureBraidGroup m)) (b : (j : Fin m) → FreeGroup (Fin j)) :
    combedForm m β = b ↔ combProd m b = β := by
  constructor
  · rintro rfl
    exact combProd_combedForm β
  · rintro rfl
    exact combedForm_combProd b

/-- Value: the combed form of a braid in which only the strand `j` moves, around the strands to
its left, has that braid as its factor of the strand `j` and trivial factors elsewhere. -/
theorem combedForm_strandHom (j : Fin m) (x : FreeGroup (Fin j)) :
    combedForm m (PureBraidGroup.strandHom m j x) = Pi.mulSingle j x := by
  rw [← combProd_mulSingle, combedForm_combProd]

/-- Value: the combed form of the generator `A i j`, for `i < j`, is the free generator of the
strand `i` in the factor of the strand `j`, with trivial factors elsewhere. -/
theorem combedForm_A {i j : Fin m} (h : i < j) :
    combedForm m ⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ =
      Pi.mulSingle j (FreeGroup.of ⟨i.val, h⟩) :=
  Braid.combedForm_A h

/-- The pure braids in which only the strand `j` moves, around the strands to its left, form a
free group on the braids `A i j` with `i < j`: the homomorphism from the free group on the
strands to the left of `j` is injective. -/
theorem strandHom_injective (j : Fin m) : Function.Injective (PureBraidGroup.strandHom m j) := by
  intro x y h
  have h1 := congrArg (combedForm m) h
  rw [combedForm_strandHom, combedForm_strandHom] at h1
  exact Pi.mulSingle_injective j h1

/-- The Magnus expansion of a combed product `β_{m-1} ⋯ β_1 β_0` is the product, in the same
order, of the Magnus expansions of the factors, the variable of a strand `i < j` in the
expansion of `β_j` being read as the chord `u_ij`. -/
theorem of_combProd (b : (j : Fin m) → FreeGroup (Fin j)) :
    magnus R m (combProd m b) =
      ((List.finRange m).reverse.map fun j =>
        HorizontalAlgebra.strandFreeCompletion R j
          (FreeGroup.magnus R (Fin j) (b j)).val).prod :=
  magnus_combProd R b

/-! ### Values -/

/-- The Magnus expansion of the trivial braid is `1`. -/
theorem of_one : magnus R m 1 = 1 :=
  magnus_one R

/-- Value: the Magnus expansion of the generator `A i j`, for `i < j`, is `1 + u_ij`: its term
of degree zero is `1`, its term of degree one is the chord `u_ij`, and its other terms
vanish. -/
theorem component_A {i j : Fin m} (h : i < j) (d : ℕ) :
    component (HorizontalAlgebra.gradedPart R m) d
        (magnus R m ⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩) =
      if d = 0 then 1 else if d = 1 then HorizontalAlgebra.chord R i j h.ne else 0 :=
  component_magnus_A R h d

/-- Value: the Magnus expansion of the inverse of `A i j`, for `i < j`, is the alternating
geometric series `1 - u_ij + u_ij ^ 2 - ⋯`. -/
theorem component_A_inv {i j : Fin m} (h : i < j) (d : ℕ) :
    component (HorizontalAlgebra.gradedPart R m) d
        (magnus R m ⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩⁻¹) =
      (-HorizontalAlgebra.chord R i j h.ne) ^ d :=
  component_magnus_A_inv R h d

/-- On the pure braids in which only the strand `j` moves, around the strands to its left, the
Magnus expansion is the Magnus expansion of the free group on these strands, with the variable
of the strand `i` read as the chord `u_ij`. -/
theorem of_strandHom (j : Fin m) (x : FreeGroup (Fin j)) :
    magnus R m (PureBraidGroup.strandHom m j x) =
      HorizontalAlgebra.strandFreeCompletion R j (FreeGroup.magnus R (Fin j) x).val :=
  magnus_strandHom R j x

/-- The Magnus expansion is multiplicative on a combed product of two factors: a braid in
which only the strand `j` moves, times a braid in which only a strand `j'` to the left of `j`
moves. -/
theorem of_strandHom_mul_strandHom {j j' : Fin m} (h : j' < j) (x : FreeGroup (Fin j))
    (y : FreeGroup (Fin j')) :
    magnus R m (PureBraidGroup.strandHom m j x * PureBraidGroup.strandHom m j' y) =
      magnus R m (PureBraidGroup.strandHom m j x) *
        magnus R m (PureBraidGroup.strandHom m j' y) :=
  magnus_strandHom_mul_strandHom R h x y

/-- Value: for `i < j`, `i' < j'` and `j' < j`, the Magnus expansion of the combed braid
`A i j * A i' j'` is `(1 + u_ij) (1 + u_i'j') = 1 + u_ij + u_i'j' + u_ij u_i'j'`. -/
theorem component_A_mul_A {i j i' j' : Fin m} (h : i < j) (h' : i' < j') (hj : j' < j)
    (d : ℕ) :
    component (HorizontalAlgebra.gradedPart R m) d
        (magnus R m (⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ *
          ⟨PureBraidGroup.A i' j', PureBraidGroup.A_mem i' j'⟩)) =
      if d = 0 then 1
      else if d = 1 then HorizontalAlgebra.chord R i j h.ne + HorizontalAlgebra.chord R i' j' h'.ne
      else if d = 2 then HorizontalAlgebra.chord R i j h.ne * HorizontalAlgebra.chord R i' j' h'.ne
      else 0 := by
  rcases d with _ | d
  · rw [if_pos rfl]
    exact component_zero_magnus R _
  · rw [← PureBraidGroup.strandHom_of h', component_succ_magnus_A_mul_strandHom R h hj,
      PureBraidGroup.strandHom_of h', component_magnus_A R h', component_magnus_A R h']
    rcases d with _ | _ | d
    · simp [add_comm]
    · simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_zero, add_zero]

/-- Value, as in the example of the source: for `i < j`, `i' < j'` and `j' < j`, the Magnus
expansion of the combed braid `A i j * (A i' j')⁻¹` is
`(1 + u_ij) (1 - u_i'j' + u_i'j' ^ 2 - ⋯)`, whose term of degree `d + 1` is
`(-u_i'j') ^ (d + 1) + u_ij (-u_i'j') ^ d`. -/
theorem component_succ_A_mul_A_inv {i j i' j' : Fin m} (h : i < j) (h' : i' < j') (hj : j' < j)
    (d : ℕ) :
    component (HorizontalAlgebra.gradedPart R m) (d + 1)
        (magnus R m (⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ *
          ⟨PureBraidGroup.A i' j', PureBraidGroup.A_mem i' j'⟩⁻¹)) =
      (-HorizontalAlgebra.chord R i' j' h'.ne) ^ (d + 1) +
        HorizontalAlgebra.chord R i j h.ne * (-HorizontalAlgebra.chord R i' j' h'.ne) ^ d := by
  rw [← PureBraidGroup.strandHom_of h', ← map_inv,
    component_succ_magnus_A_mul_strandHom R h hj, map_inv, PureBraidGroup.strandHom_of h',
    component_magnus_A_inv R h', component_magnus_A_inv R h']

/-! ### Properties -/

/-- The constant term of the Magnus expansion of every pure braid is `1`. -/
theorem component_zero (β : ↥(PureBraidGroup m)) :
    component (HorizontalAlgebra.gradedPart R m) 0 (magnus R m β) = 1 :=
  component_zero_magnus R β

/-- The Magnus expansion of every pure braid is an invertible series. -/
theorem isUnit (β : ↥(PureBraidGroup m)) : IsUnit (magnus R m β) :=
  isUnit_of_component_zero_eq_one _ (component_zero_magnus R β)

/-- The term of degree one of the Magnus expansion is additive: the expansion is
multiplicative up to terms of degree two. -/
theorem component_one_mul (β γ : ↥(PureBraidGroup m)) :
    component (HorizontalAlgebra.gradedPart R m) 1 (magnus R m (β * γ)) =
      component (HorizontalAlgebra.gradedPart R m) 1 (magnus R m β) +
        component (HorizontalAlgebra.gradedPart R m) 1 (magnus R m γ) :=
  component_one_magnus_mul R β γ

/-- Adding a straight last strand to a pure braid adds a bare last strand to the diagrams of
its Magnus expansion. -/
theorem of_inclSucc (p : ↥(PureBraidGroup m)) :
    magnus R (m + 1) (PureBraidGroup.inclSucc m p) =
      HorizontalAlgebra.inclSuccCompletion R m (magnus R m p) :=
  magnus_inclSucc R p

/-- Without strands the Magnus expansion is `1`. -/
theorem of_zero_strands (β : ↥(PureBraidGroup 0)) : magnus R 0 β = 1 :=
  magnus_zero R β

/-- The Magnus expansion reads off the powers of the augmentation ideal of the group algebra
of the pure braid group: an element lies in the `n`-th power exactly when the linear extension
of the expansion sends it to a series without terms of degree less than `n`. -/
theorem mem_augmentationIdeal_pow_iff (n : ℕ) (x : MonoidAlgebra R ↥(PureBraidGroup m)) :
    x ∈ MonoidAlgebra.augmentationIdealB R ↥(PureBraidGroup m) ^ n ↔
      Finsupp.linearCombination R (magnus R m) x.coeff ∈
        degreeGE (HorizontalAlgebra.gradedPart R m) n := by
  have h : x ∈ MonoidAlgebra.augmentationIdealB R ↥(PureBraidGroup m) ^ n ↔
      x ∈ GroupAlgebra.augPow R ↥(PureBraidGroup m) n := by
    rw [← MonoidAlgebra.augmentationIdeal_pow_restrictScalars]
    rfl
  rw [h, ← magnusLin_apply]
  exact ⟨magnusLin_mem_degreeGE R m, mem_augPow_of_magnusLin_mem_degreeGE⟩

/-- The Magnus expansion is injective, over a ring of coefficients of characteristic zero. -/
theorem injective [CharZero R] : Function.Injective (magnus R m) :=
  magnus_injective R m

/-- Non-example: on at least three strands the Magnus expansion is not multiplicative, over a
nonzero ring of coefficients. -/
theorem exists_mul_ne [Nontrivial R] (hm : 3 ≤ m) :
    ∃ β γ : ↥(PureBraidGroup m), magnus R m (β * γ) ≠ magnus R m β * magnus R m γ :=
  exists_magnus_mul_ne R m hm

/-- Non-example: over a nonzero ring the Magnus expansion of `A i j`, for `i < j`, is not that
of the trivial braid. -/
theorem A_ne_one [Nontrivial R] {i j : Fin m} (h : i < j) :
    magnus R m ⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ ≠ magnus R m 1 := by
  intro he
  have h1 := congrArg (component (HorizontalAlgebra.gradedPart R m) 1) he
  rw [component_magnus_A R h, magnus_one, component_one, if_neg one_ne_zero, if_pos rfl,
    if_neg one_ne_zero] at h1
  exact HorizontalAlgebra.ι_ne_zero _ h1

end Braid.magnus.Sanity
