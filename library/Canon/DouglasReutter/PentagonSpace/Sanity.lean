import Canon.DouglasReutter.PentagonSpace
import Canon.Lemmas.Bicategory.GradedWords.Lines
import Canon.Lemmas.Bicategory.GradedWords.Pentagon
import Canon.Lemmas.DouglasReutter.LineState

/-!
# Tests for the pentagon labels and the pentagon hom-spaces

In the 2-category of words the four pentagon labels are the concatenations of three lines, in
the order in which the factors act.  The pentagon hom-spaces of either sign are a line or zero
according as the sums of the three degrees at the two ends agree or not.
-/

namespace DouglasReutter.PentagonSpaceSanity

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type} [DecidableEq G] [AddCommGroup G] {k : Type} [Field k] (c : Bichar G k)
  (φ : Fin 5 → Fin 5 → Fin 5 → G)

/-- The labelling of the 4-simplex by the lines of a function on its triangles. -/
def lineLabel : SimplexLabel (semistrict c) 4 :=
  ⟨fun _ _ _ => ⟨MonoidalSingleObj.star _, isSimple_deloop _⟩,
    fun a b d _ _ => ⟨(line (φ a b d) : Word G k), simple_line (φ a b d)⟩⟩

/-- The bracketing `[((012)3)4]` is the word of the lines of `(012)`, `(023)`, `(034)`. -/
theorem letters_label_zero :
    Word.letters ((lineLabel c φ).pentagonLabels 0 : Word G k) =
      (line (φ 0 1 2) : Word G k).letters ++ ((line (φ 0 2 3) : Word G k).letters ++
        (line (φ 0 3 4) : Word G k).letters) :=
  List.append_assoc _ _ _

/-- The bracketing `[(0(123))4]` is the word of the lines of `(123)`, `(013)`, `(034)`. -/
theorem letters_label_one :
    Word.letters ((lineLabel c φ).pentagonLabels 1 : Word G k) =
      (line (φ 1 2 3) : Word G k).letters ++ ((line (φ 0 1 3) : Word G k).letters ++
        (line (φ 0 3 4) : Word G k).letters) :=
  List.append_assoc _ _ _

/-- The bracketing `[0((123)4)]` is the word of the lines of `(123)`, `(134)`, `(014)`. -/
theorem letters_label_two :
    Word.letters ((lineLabel c φ).pentagonLabels 2 : Word G k) =
      (line (φ 1 2 3) : Word G k).letters ++ ((line (φ 1 3 4) : Word G k).letters ++
        (line (φ 0 1 4) : Word G k).letters) :=
  List.append_assoc _ _ _

/-- The bracketing `[0(1(234))]` is the word of the lines of `(234)`, `(124)`, `(014)`. -/
theorem letters_label_three :
    Word.letters ((lineLabel c φ).pentagonLabels 3 : Word G k) =
      (line (φ 2 3 4) : Word G k).letters ++ ((line (φ 1 2 4) : Word G k).letters ++
        (line (φ 0 1 4) : Word G k).letters) :=
  List.append_assoc _ _ _

/-- The multi-index of `[((012)3)4]`. -/
theorem Ix_label_zero :
    Ix (Word.letters ((lineLabel c φ).pentagonLabels 0 : Word G k)) =
      {[(φ 0 1 2, 0), (φ 0 2 3, 0), (φ 0 3 4, 0)]} := by
  rw [letters_label_zero]
  exact Ix_append_eq_singleton (Ix_line _) (Ix_append_eq_singleton (Ix_line _) (Ix_line _))

/-- The multi-index of `[0(1(234))]`. -/
theorem Ix_label_three :
    Ix (Word.letters ((lineLabel c φ).pentagonLabels 3 : Word G k)) =
      {[(φ 2 3 4, 0), (φ 1 2 4, 0), (φ 0 1 4, 0)]} := by
  rw [letters_label_three]
  exact Ix_append_eq_singleton (Ix_line _) (Ix_append_eq_singleton (Ix_line _) (Ix_line _))

/-- The pentagon hom-spaces of lines are lines when the degrees at the two ends add up to the
same sum, and zero otherwise. -/
theorem finrank_pentagonSpace (s : Bool) :
    Module.finrank k ((lineLabel c φ).PentagonSpace s) =
      if φ 0 1 2 + φ 0 2 3 + φ 0 3 4 = φ 2 3 4 + φ 1 2 4 + φ 0 1 4 then 1 else 0 := by
  cases s
  · refine (finrank_hom_of_Ix_eq_singleton (Ix_label_three c φ) (Ix_label_zero c φ)).trans ?_
    simp [deg, add_assoc, eq_comm]
  · refine (finrank_hom_of_Ix_eq_singleton (Ix_label_zero c φ) (Ix_label_three c φ)).trans ?_
    simp [deg, add_assoc]

/-- A pentagon hom-space of lines has only one element exactly when the degrees at the two ends
add up to different sums. -/
theorem subsingleton_pentagonSpace_iff (s : Bool) :
    Subsingleton ((lineLabel c φ).PentagonSpace s) ↔
      φ 0 1 2 + φ 0 2 3 + φ 0 3 4 ≠ φ 2 3 4 + φ 1 2 4 + φ 0 1 4 := by
  have key : ∀ {S T : Word G k} {x y : List (G × ℕ)}, Ix S.letters = {x} → Ix T.letters = {y} →
      (Subsingleton (S ⟶ T) ↔ deg x ≠ deg y) := fun hS hT =>
    ⟨fun h hdeg => not_subsingleton k ((entryEquiv hS hT hdeg).toEquiv.subsingleton_congr.1 h),
      fun hdeg => ⟨fun α β => (eq_zero_of_Ix_eq_singleton hS hT hdeg α).trans
        (eq_zero_of_Ix_eq_singleton hS hT hdeg β).symm⟩⟩
  cases s
  · refine (key (Ix_label_three c φ) (Ix_label_zero c φ)).trans ?_
    simp [deg, add_assoc, eq_comm]
  · refine (key (Ix_label_zero c φ) (Ix_label_three c φ)).trans ?_
    simp [deg, add_assoc]

/-- An element of `V⁺(01234)` of lines has its only entry from the multi-index of
`[((012)3)4]` to that of `[0(1(234))]`. -/
theorem pentagonSpace_true_toFun_eq_zero (α : (lineLabel c φ).PentagonSpace true)
    (x y : List (G × ℕ))
    (h : ¬(x = [(φ 0 1 2, 0), (φ 0 2 3, 0), (φ 0 3 4, 0)] ∧
      y = [(φ 2 3 4, 0), (φ 1 2 4, 0), (φ 0 1 4, 0)])) : α.toFun x y = 0 := by
  by_contra hne
  obtain ⟨hx, hy, -⟩ := α.supp x y hne
  erw [Ix_label_zero c φ, Finset.mem_singleton] at hx
  erw [Ix_label_three c φ, Finset.mem_singleton] at hy
  exact h ⟨hx, hy⟩

/-- An element of `V⁻(01234)` of lines has its only entry from the multi-index of
`[0(1(234))]` to that of `[((012)3)4]`. -/
theorem pentagonSpace_false_toFun_eq_zero (α : (lineLabel c φ).PentagonSpace false)
    (x y : List (G × ℕ))
    (h : ¬(x = [(φ 2 3 4, 0), (φ 1 2 4, 0), (φ 0 1 4, 0)] ∧
      y = [(φ 0 1 2, 0), (φ 0 2 3, 0), (φ 0 3 4, 0)])) : α.toFun x y = 0 := by
  by_contra hne
  obtain ⟨hx, hy, -⟩ := α.supp x y hne
  erw [Ix_label_three c φ, Finset.mem_singleton] at hx
  erw [Ix_label_zero c φ, Finset.mem_singleton] at hy
  exact h ⟨hx, hy⟩

end DouglasReutter.PentagonSpaceSanity
