/-
A character of the mapping class group of the torus, on all labeled surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusCharacter.Determinant
import Canon.Lemmas.ComplementaryLemmas.TorusCharacter.Orientation
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# A character of the mapping class group of the torus

The group of integral matrices of determinant `1` has a character with values in `ℤ/3` that is `0`
on the quarter turn `S` and `1` on the shear `T`. A morphism of labeled surfaces between two tori
acts on loops by such a matrix, in coordinates that keep the orientation. So the character gives a
functor from labeled surfaces up to isotopy to the group `ℤ/3`, trivial on all other surfaces.

## Main definitions

* `ComplementaryLemmas.slCharacter`: the character of the matrices.
* `ComplementaryLemmas.torusCharacter`: the functor.
-/

open CategoryTheory TorusWinding ComplementaryLemmas.TorusMap unitInterval

noncomputable section

universe u v

namespace ComplementaryLemmas

/-- The character of the integral matrices of determinant `1` with values in `ℤ/3`. -/
def slCharacter (A : Matrix (Fin 2) (Fin 2) ℤ) : ZMod 3 :=
  (A 0 0 + A 1 1) * A 1 0 - A 0 1 * A 1 1 * (A 1 0 ^ 2 - 1)

/-- The character is multiplicative on matrices of determinant `1`. -/
theorem slCharacter_mul {A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = 1) (hB : B.det = 1) :
    slCharacter (A * B) = slCharacter A + slCharacter B := by
  have key : ∀ a b c d : ZMod 3, a * d - b * c = 1 → ∀ a' b' c' d' : ZMod 3,
      a' * d' - b' * c' = 1 → (a * a' + b * c' + (c * b' + d * d')) * (c * a' + d * c') -
        (a * b' + b * d') * (c * b' + d * d') * ((c * a' + d * c') ^ 2 - 1) =
          (a + d) * c - b * d * (c ^ 2 - 1) + ((a' + d') * c' - b' * d' * (c' ^ 2 - 1)) := by
    decide +kernel
  rw [Matrix.det_fin_two] at hA hB
  simp only [slCharacter, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  exact key _ _ _ _ (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) hA) _ _ _ _
    (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) hB)

/-- The matrix of a homeomorphism of the torus. -/
def torusMatrix (h : T2 ≃ₜ T2) : Matrix (Fin 2) (Fin 2) ℤ :=
  (exists_hasMatrix h.continuous).choose

/-- A homeomorphism of the torus has its matrix. -/
theorem hasMatrix_torusMatrix (h : T2 ≃ₜ T2) : HasMatrix h (torusMatrix h) :=
  (exists_hasMatrix h.continuous).choose_spec

/-- The matrix of a composite is the product of the matrices. -/
theorem torusMatrix_trans (h k : T2 ≃ₜ T2) :
    torusMatrix (h.trans k) = torusMatrix k * torusMatrix h :=
  (hasMatrix_torusMatrix _).unique (h.trans k).continuous
    ((hasMatrix_torusMatrix k).comp (hasMatrix_torusMatrix h))

variable {C : Type v}

/-- Coordinates of a labeled surface that is homeomorphic to the torus, in which its positive discs
wind once counterclockwise. -/
def coordinates (S : LabeledSurface.{u} C) (h : Nonempty (S ≃ₜ T2)) : S ≃ₜ T2 :=
  (exists_positive_coordinates S.orientation h.some).choose

/-- In the coordinates, the positive discs are those that wind once counterclockwise. -/
theorem coordinates_comp_mem_iff (S : LabeledSurface.{u} C) (h : Nonempty (S ≃ₜ T2))
    (φ : C(I × I, S)) :
    (coordinates S h : C(S, T2)).comp φ ∈ posSquares ↔ φ ∈ S.orientation.discs :=
  (exists_positive_coordinates S.orientation h.some).choose_spec φ

/-- A morphism of labeled surfaces between tori, in coordinates. -/
def inCoordinates {S S' : LabeledSurface.{u} C} (hS : Nonempty (S ≃ₜ T2))
    (hS' : Nonempty (S' ≃ₜ T2)) (f : LabeledSurface.Hom S S') : T2 ≃ₜ T2 :=
  (coordinates S hS).symm.trans (f.toHomeomorph.trans (coordinates S' hS'))

/-- A morphism of labeled surfaces between tori has determinant `1` in coordinates. -/
theorem det_inCoordinates {S S' : LabeledSurface.{u} C} (hS : Nonempty (S ≃ₜ T2))
    (hS' : Nonempty (S' ≃ₜ T2)) (f : LabeledSurface.Hom S S') :
    (torusMatrix (inCoordinates hS hS' f)).det = 1 := by
  refine det_eq_one (hasMatrix_torusMatrix _) ((coordinates_comp_mem_iff S' hS' _).2
    (f.comp_mem (((coordinates S hS).symm : C(T2, S)).comp halfSquare)
      ((coordinates_comp_mem_iff S hS _).1 ?_)))
  convert halfSquare_mem
  ext1 x
  exact (coordinates S hS).apply_symm_apply _

open Classical in
/-- The value of the character on a morphism of labeled surfaces: that of its matrix between tori,
and `0` between other surfaces. -/
def torusValue {S S' : LabeledSurface.{u} C} (f : LabeledSurface.Hom S S') : ZMod 3 :=
  if h : Nonempty (S ≃ₜ T2) ∧ Nonempty (S' ≃ₜ T2) then
    slCharacter (torusMatrix (inCoordinates h.1 h.2 f)) else 0

/-- The character is additive on composites. -/
theorem torusValue_comp {S S' S'' : LabeledSurface.{u} C} (f : S ⟶ S') (g : S' ⟶ S'') :
    torusValue (f ≫ g) = torusValue g + torusValue f := by
  by_cases hS : Nonempty (S ≃ₜ T2)
  · have hS' : Nonempty (S' ≃ₜ T2) := ⟨f.toHomeomorph.symm.trans hS.some⟩
    have hS'' : Nonempty (S'' ≃ₜ T2) := ⟨g.toHomeomorph.symm.trans hS'.some⟩
    rw [torusValue, torusValue, torusValue, dif_pos ⟨hS, hS''⟩, dif_pos ⟨hS', hS''⟩,
      dif_pos ⟨hS, hS'⟩, ← slCharacter_mul (det_inCoordinates _ _ _) (det_inCoordinates _ _ _),
      ← torusMatrix_trans]
    congr 2
    ext1 x
    show coordinates S'' hS'' (g.toHomeomorph (f.toHomeomorph ((coordinates S hS).symm x))) =
      coordinates S'' hS'' (g.toHomeomorph ((coordinates S' hS').symm (coordinates S' hS'
        (f.toHomeomorph ((coordinates S hS).symm x)))))
    rw [Homeomorph.symm_apply_apply]
  · have hS' : ¬ Nonempty (S' ≃ₜ T2) := fun h => hS ⟨f.toHomeomorph.trans h.some⟩
    rw [torusValue, torusValue, torusValue, dif_neg fun h => hS h.1, dif_neg fun h => hS' h.1,
      dif_neg fun h => hS h.1, add_zero]

/-- The character agrees on isotopic morphisms. -/
theorem torusValue_eq_of_isotopic {S S' : LabeledSurface.{u} C} {f g : S ⟶ S'}
    (h : LabeledSurface.Isotopic f g) : torusValue f = torusValue g := by
  obtain ⟨H, -⟩ := h
  by_cases hS : Nonempty (S ≃ₜ T2) ∧ Nonempty (S' ≃ₜ T2)
  · rw [torusValue, torusValue, dif_pos hS, dif_pos hS]
    refine congrArg slCharacter ((hasMatrix_torusMatrix _).eq_of_homotopy (hasMatrix_torusMatrix _)
      (H := fun p => coordinates S' hS.2 (H (p.1, (coordinates S hS.1).symm p.2))) (by fun_prop)
      (fun x => ?_) fun x => ?_)
    · exact congrArg (coordinates S' hS.2) (H.apply_zero _)
    · exact congrArg (coordinates S' hS.2) (H.apply_one _)
  · rw [torusValue, torusValue, dif_neg hS, dif_neg hS]

/-- **A character of the mapping class group of the torus**, as a functor on all labeled surfaces up
to isotopy with values in the group `ℤ/3`. -/
def torusCharacter : Surf.{u} C ⥤ SingleObj (Multiplicative (ZMod 3)) :=
  CategoryTheory.Quotient.lift _
    { obj := fun _ => SingleObj.star _
      map := fun f => Multiplicative.ofAdd (torusValue f)
      map_id := fun S => by
        have h := torusValue_comp (𝟙 S) (𝟙 S)
        rw [Category.comp_id, left_eq_add] at h
        exact congrArg Multiplicative.ofAdd h
      map_comp := fun f g => congrArg Multiplicative.ofAdd (torusValue_comp f g) }
    fun _ _ _ _ h => congrArg Multiplicative.ofAdd (torusValue_eq_of_isotopic h)

/-- The matrix of the quarter turn `S` of the torus. -/
theorem hasMatrix_torusS : HasMatrix Homeomorph.torusS !![0, -1; 1, 0] := by
  have h1 := hasSlopes_linear 0 (-1)
  have h2 := hasSlopes_linear 1 0
  simp only [zero_smul, neg_smul, one_smul, zero_add, add_zero] at h1 h2
  constructor
  · have e1 : (fun x : T2 => (Homeomorph.torusS x).1) = fun x => -x.2 := rfl
    have e2 : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -1 := rfl
    have e3 : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0 := rfl
    rw [e1, e2, e3]
    exact h1
  · exact h2

/-- The matrix of the shear `T` of the torus. -/
theorem hasMatrix_torusT : HasMatrix Homeomorph.torusT !![1, 1; 0, 1] := by
  have h1 := hasSlopes_linear 1 1
  have h2 := hasSlopes_linear 0 1
  simp only [zero_smul, one_smul, zero_add] at h1 h2
  exact ⟨h1, h2⟩

end ComplementaryLemmas

end
