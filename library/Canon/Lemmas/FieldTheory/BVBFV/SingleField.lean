/-
Functionals that depend linearly on one boundary field.
-/
import Canon.FieldTheory.BVBFV.AbelianBF

/-!
# Functionals of a single boundary field

A linear form on the boundary fields of one kind gives a formal function that is zero on every
list but those of one field of this kind.

## Main definitions

* `BVBFV.singleField V j φ`: this function.

## Main results

* `BVBFV.singleField_mem`: it is a formal functional.
* `BVBFV.singleField_fields`: its value on residual arguments followed by boundary fields.
-/

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

open scoped Classical in
/-- The functional `φ` of one boundary field of kind `j`. -/
def singleField (V : ℤ → Type) [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    (j : (boundaryFields P).Index) (φ : (boundaryFields P).space j →ₗ[ℝ] ℂ) :
    List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ
  | [⟨Sum.inr i, a⟩] => if h : i = j then φ (h ▸ a) else 0
  | _ => 0

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {j : (boundaryFields P).Index} (φ : (boundaryFields P).space j →ₗ[ℝ] ℂ)

/-- Its value on one field of the kind `j`. -/
theorem singleField_self (a : (boundaryFields P).space j) :
    singleField V j φ [⟨Sum.inr j, a⟩] = φ a := by
  simp [singleField]

/-- It vanishes on a single field of another kind. -/
theorem singleField_of_ne {i : (boundaryFields P).Index} (h : i ≠ j)
    (a : (boundaryFields P).space i) : singleField V j φ [⟨Sum.inr i, a⟩] = 0 := by
  simp [singleField, h]

/-- It vanishes on lists of other lengths. -/
theorem singleField_of_length {l : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point}
    (h : l.length ≠ 1) : singleField V j φ l = 0 := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · rfl
  · exact absurd rfl h
  · obtain ⟨i | i, a⟩ := x <;> rfl

/-- It is a formal functional. -/
theorem singleField_mem :
    singleField V j φ ∈
      formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · rcases List.eq_nil_or_concat pre with rfl | ⟨_, _, rfl⟩
    · rcases post with _ | ⟨z, post⟩
      · rcases i with i | i
        · simp [singleField]
        · by_cases h : i = j
          · subst h
            simp only [List.nil_append]
            exact (singleField_self φ _).trans ((φ.map_add v v').trans
              (congrArg₂ (· + ·) (singleField_self φ v).symm (singleField_self φ v').symm))
          · simp [singleField, h]
      · simp (disch := (simp <;> omega)) [singleField_of_length]
    · simp (disch := (simp <;> omega)) [singleField_of_length]
  · rcases List.eq_nil_or_concat pre with rfl | ⟨_, _, rfl⟩
    · rcases post with _ | ⟨z, post⟩
      · rcases i with i | i
        · simp [singleField]
        · by_cases h : i = j
          · subst h
            simp only [List.nil_append]
            exact (singleField_self φ _).trans ((φ.map_smul c v).trans
              (congrArg (c • ·) (singleField_self φ v).symm))
          · simp [singleField, h]
      · simp (disch := (simp <;> omega)) [singleField_of_length]
    · simp (disch := (simp <;> omega)) [singleField_of_length]
  · simp (disch := (simp <;> omega)) [singleField_of_length]

/-- On residual arguments followed by boundary fields it vanishes unless these are no residual
argument and one field of kind `j`. -/
theorem singleField_fields (r : List (GradedSpace.ofDegrees V).Point) (m : ℕ)
    (i : Fin m → (boundaryFields P).Index) (β : ∀ k, (boundaryFields P).space (i k))
    (h : r ≠ [] ∨ m ≠ 1 ∨ ∃ k, i k ≠ j) :
    singleField V j φ (r.map (fun x =>
        (⟨Sum.inl x.1, x.2⟩ : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point)) ++
      List.ofFn fun k => ⟨Sum.inr (i k), β k⟩) = 0 := by
  by_cases hl : r.length + m = 1
  · rcases r with _ | ⟨x, r⟩
    · obtain rfl : m = 1 := by simpa using hl
      obtain ⟨k, hk⟩ := (h.resolve_left fun h' => h' rfl).resolve_left fun h' => h' rfl
      rw [Subsingleton.elim k 0] at hk
      simpa using singleField_of_ne (V := V) φ hk (β 0)
    · obtain ⟨rfl, rfl⟩ : r = [] ∧ m = 0 := by
        simp only [List.length_cons] at hl
        exact ⟨List.length_eq_zero_iff.1 (by omega), by omega⟩
      rfl
  · exact singleField_of_length φ (by simpa using hl)

end BVBFV

end
