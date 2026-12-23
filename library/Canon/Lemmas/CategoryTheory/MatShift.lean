/-
Shifts and scalars on the category of formal direct sums of a preadditive category.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Shift.Basic

/-!
# Shifts and scalars on formal direct sums

Let `C` be a preadditive category and `Mat_ C` the category of its formal finite direct sums,
with matrices as morphisms.

* `Mat_.diag`, `Mat_.diagIso`: the diagonal matrix of a family of morphisms between two formal
  direct sums with the same index type, and the isomorphism of a family of isomorphisms.
* `Mat_.shiftMkCore`: shifts by the integers on `C`, by additive functors, give shifts on
  `Mat_ C`, which shift every summand and every entry of a matrix.
* `Mat_.entrywiseLinear`: when `C` is linear over a semiring `k`, so is `Mat_ C`, a scalar
  multiplying every entry of a matrix.
-/

namespace CategoryTheory.Mat_

open Preadditive Limits

universe v₁ u₁

noncomputable section

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]

section Diag

variable {ι : Type} [Fintype ι] {X Y Z : ι → C}

open scoped Classical in
/-- The diagonal matrix of a family of morphisms, between two formal direct sums with the same
index type. -/
def diag (f : ∀ i, X i ⟶ Y i) : (⟨ι, X⟩ : Mat_ C) ⟶ ⟨ι, Y⟩ :=
  fun i j => if h : i = j then f i ≫ eqToHom (congrArg Y h) else 0

/-- A diagonal entry of the diagonal matrix of a family is the morphism of that index. -/
theorem diag_apply_self (f : ∀ i, X i ⟶ Y i) (i : ι) : diag f i i = f i := by
  simp [diag]

/-- The entries of the diagonal matrix of a family off the diagonal are zero. -/
theorem diag_apply_of_ne (f : ∀ i, X i ⟶ Y i) {i j : ι} (h : i ≠ j) : diag f i j = 0 := by
  simp [diag, h]

/-- The entries of the product of a diagonal matrix with a matrix. -/
theorem diag_comp_apply (f : ∀ i, X i ⟶ Y i) {N : Mat_ C} (φ : (⟨ι, Y⟩ : Mat_ C) ⟶ N) (i : ι)
    (k : N.ι) : (diag f ≫ φ) i k = f i ≫ φ i k := by
  classical
  rw [comp_apply, Finset.sum_eq_single i]
  · rw [diag_apply_self]
  · intro j _ hj
    rw [diag_apply_of_ne f (Ne.symm hj), zero_comp]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The entries of the product of a matrix with a diagonal matrix. -/
theorem comp_diag_apply {M : Mat_ C} (φ : M ⟶ (⟨ι, X⟩ : Mat_ C)) (f : ∀ i, X i ⟶ Y i) (i : M.ι)
    (k : ι) : (φ ≫ diag f) i k = φ i k ≫ f k := by
  classical
  rw [comp_apply, Finset.sum_eq_single k]
  · rw [diag_apply_self]
  · intro j _ hj
    rw [diag_apply_of_ne f hj, comp_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- The product of two diagonal matrices is the diagonal matrix of the composites. -/
theorem diag_comp_diag (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    diag f ≫ diag g = diag fun i => f i ≫ g i := by
  ext i k
  rw [diag_comp_apply]
  by_cases h : i = k
  · subst h
    rw [diag_apply_self, diag_apply_self]
  · rw [diag_apply_of_ne _ h, diag_apply_of_ne _ h, comp_zero]

/-- The diagonal matrix of the identities is the identity of the formal direct sum. -/
theorem diag_id : diag (fun i => 𝟙 (X i)) = 𝟙 (⟨ι, X⟩ : Mat_ C) := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [diag_apply_self, id_apply_self]
  · rw [diag_apply_of_ne _ h, id_apply_of_ne _ _ _ h]

/-- The diagonal isomorphism of a family of isomorphisms. -/
@[simps]
def diagIso (e : ∀ i, X i ≅ Y i) : (⟨ι, X⟩ : Mat_ C) ≅ ⟨ι, Y⟩ where
  hom := diag fun i => (e i).hom
  inv := diag fun i => (e i).inv
  hom_inv_id := by
    rw [diag_comp_diag]
    simp only [Iso.hom_inv_id]
    exact diag_id
  inv_hom_id := by
    rw [diag_comp_diag]
    simp only [Iso.inv_hom_id]
    exact diag_id

omit [Category.{v₁} C] [Preadditive C] in
/-- Two formal direct sums with the same index type and equal summands are equal. -/
theorem mk_congr (h : ∀ i, X i = Y i) : (⟨ι, X⟩ : Mat_ C) = ⟨ι, Y⟩ := by
  obtain rfl : X = Y := funext h
  rfl

/-- The identification of two formal direct sums with equal summands is the diagonal matrix of
the identifications of the summands. -/
theorem eqToHom_eq_diag (h : ∀ i, X i = Y i) :
    eqToHom (mk_congr h) = diag fun i => eqToHom (h i) := by
  obtain rfl : X = Y := funext h
  exact diag_id.symm

/-- An additive functor takes a diagonal matrix to the diagonal matrix of the images. -/
theorem map_diag {D : Type*} [Category.{v₁} D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (f : ∀ i, X i ⟶ Y i) :
    F.mapMat_.map (diag f) =
      (diag fun i => F.map (f i) : (⟨ι, fun i => F.obj (X i)⟩ : Mat_ D) ⟶ _) := by
  refine hom_ext _ _ fun (i j : ι) => ?_
  show F.map (diag f i j) = diag (fun i => F.map (f i)) i j
  by_cases h : i = j
  · subst h
    rw [diag_apply_self, diag_apply_self]
  · rw [diag_apply_of_ne _ h, diag_apply_of_ne _ h, F.map_zero]

end Diag

section Shift

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The isomorphism from the shift by `0` of a formal direct sum to the sum itself: the
diagonal matrix of the isomorphisms of the summands. -/
def shiftZeroIso (M : Mat_ C) : (shiftFunctor C (0 : ℤ)).mapMat_.obj M ≅ M :=
  diagIso fun i => (shiftFunctorZero C ℤ).app (M.X i)

/-- The isomorphism from the shift by `m + n` of a formal direct sum to its shift by `m`
shifted by `n`: the diagonal matrix of the isomorphisms of the summands. -/
def shiftAddIso (m n : ℤ) (M : Mat_ C) :
    (shiftFunctor C (m + n)).mapMat_.obj M ≅
      (shiftFunctor C n).mapMat_.obj ((shiftFunctor C m).mapMat_.obj M) :=
  diagIso fun i => (shiftFunctorAdd C m n).app (M.X i)

/-- The shifts of the formal direct sums of a preadditive category with shifts by the integers
whose shift functors are additive: the shift by `n` shifts every summand of a formal direct sum
and every entry of a matrix, and the isomorphisms for `0` and for sums are the diagonal matrices
of those of the summands. -/
def shiftMkCore : ShiftMkCore (Mat_ C) ℤ where
  F n := (shiftFunctor C n).mapMat_
  zero := NatIso.ofComponents shiftZeroIso fun {M N} φ => by
    refine hom_ext _ _ fun (i : M.ι) (k : N.ι) => ?_
    exact (comp_diag_apply ((shiftFunctor C 0).mapMat_.map φ) _ i k).trans
      (((shiftFunctorZero C ℤ).hom.naturality (φ i k)).trans
        (diag_comp_apply (fun i => (shiftFunctorZero C ℤ).hom.app (M.X i)) φ i k).symm)
  add m n := NatIso.ofComponents (shiftAddIso m n) fun {M N} φ => by
    refine hom_ext _ _ fun (i : M.ι) (k : N.ι) => ?_
    exact (comp_diag_apply ((shiftFunctor C (m + n)).mapMat_.map φ) _ i k).trans
      (((shiftFunctorAdd C m n).hom.naturality (φ i k)).trans
        (diag_comp_apply (fun i => (shiftFunctorAdd C m n).hom.app (M.X i))
          ((shiftFunctor C n).mapMat_.map ((shiftFunctor C m).mapMat_.map φ)) i k).symm)
  assoc_hom_app m₁ m₂ m₃ M := by
    have h : ∀ i, ((M.X i)⟦m₁ + m₂ + m₃⟧ : C) = (M.X i)⟦m₁ + (m₂ + m₃)⟧ := fun i => by
      rw [add_assoc]
    show diag (fun i => (shiftFunctorAdd C (m₁ + m₂) m₃).hom.app (M.X i)) ≫
        (shiftFunctor C m₃).mapMat_.map
          (diag fun i => (shiftFunctorAdd C m₁ m₂).hom.app (M.X i)) =
      eqToHom (mk_congr h) ≫ diag (fun i => (shiftFunctorAdd C m₁ (m₂ + m₃)).hom.app (M.X i)) ≫
        diag fun i => (shiftFunctorAdd C m₂ m₃).hom.app ((M.X i)⟦m₁⟧)
    rw [eqToHom_eq_diag h, diag_comp_diag, diag_comp_diag, map_diag]
    refine (diag_comp_diag _ _).trans (congrArg diag (funext fun i => ?_))
    rw [shiftFunctorAdd_assoc_hom_app]
    simp [shiftFunctorAdd', eqToHom_app]
  zero_add_hom_app n M := by
    have h : ∀ i, ((M.X i)⟦(0 : ℤ) + n⟧ : C) = (M.X i)⟦n⟧ := fun i => by rw [zero_add]
    show diag (fun i => (shiftFunctorAdd C 0 n).hom.app (M.X i)) =
      eqToHom (mk_congr h) ≫ (shiftFunctor C n).mapMat_.map
        (diag fun i => (shiftFunctorZero C ℤ).inv.app (M.X i))
    rw [eqToHom_eq_diag h, map_diag]
    exact (congrArg diag (funext fun i => shiftFunctorAdd_zero_add_hom_app n (M.X i))).trans
      (diag_comp_diag _ _).symm
  add_zero_hom_app n M := by
    have h : ∀ i, ((M.X i)⟦n + (0 : ℤ)⟧ : C) = (M.X i)⟦n⟧ := fun i => by rw [add_zero]
    show diag (fun i => (shiftFunctorAdd C n 0).hom.app (M.X i)) =
      eqToHom (mk_congr h) ≫ diag fun i => (shiftFunctorZero C ℤ).inv.app ((M.X i)⟦n⟧)
    rw [eqToHom_eq_diag h, diag_comp_diag]
    exact congrArg diag (funext fun i => shiftFunctorAdd_add_zero_hom_app n (M.X i))

end Shift

section Linear

variable (k : Type*) [Semiring k] [Linear k C]

/-- The category of formal direct sums of a category that is linear over `k` is linear over
`k`: a scalar multiplies every entry of a matrix.  It is stated for every semiring, and is a
definition rather than an instance. -/
@[instance_reducible]
def entrywiseLinear : Linear k (Mat_ C) where
  homModule M N := inferInstanceAs (Module k (∀ (i : M.ι) (j : N.ι), (M.X i ⟶ N.X j)))
  smul_comp M N K r f g := by
    ext i j
    change ∑ l : N.ι, (r • f i l) ≫ g l j = r • ∑ l : N.ι, f i l ≫ g l j
    simp only [Linear.smul_comp, Finset.smul_sum]
  comp_smul M N K f r g := by
    ext i j
    change ∑ l : N.ι, f i l ≫ (r • g l j) = r • ∑ l : N.ι, f i l ≫ g l j
    simp only [Linear.comp_smul, Finset.smul_sum]

end Linear

end

end CategoryTheory.Mat_
