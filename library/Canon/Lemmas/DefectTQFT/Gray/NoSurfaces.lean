/-
Sequences of steps in a theory without surface labels.
-/
import Canon.DefectTQFT.Gray.Diagram

/-!
# Diagrams without surfaces

Generators between empty words at a bulk `a`, put one after the other with no surface beside them,
form a 2-morphism from the empty word to itself; concatenation of lists is composition and also the
Gray product. If there are no surface labels these are all sequences of steps.

## Main definitions and results

* `DefectTQFT.Step.ofBulk`: a generator between empty words, with no surface beside it.
* `DefectTQFT.StepSequence.ofList`: the sequence of a list of such generators.
* `DefectTQFT.StepSequence.ofList_append`, `DefectTQFT.StepSequence.ofList_append_eq_box`.
* `DefectTQFT.StepSequence.ofList_bijective`: without surface labels every sequence is of this form.
-/

universe u

namespace DefectTQFT

variable {D : DefectData₃.{u}} {a : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

/-- A generator between empty words, with no surface beside it. -/
def Step.ofBulk (x : G (SurfaceWord.id a) (SurfaceWord.id a)) :
    Step G (SurfaceWord.id a) (SurfaceWord.id a) :=
  ⟨a, a, SurfaceWord.id a, SurfaceWord.id a, SurfaceWord.id a, SurfaceWord.id a, x, rfl, rfl⟩

namespace StepSequence

/-- The sequence of a list of generators between empty words. -/
def ofList (l : List (G (SurfaceWord.id a) (SurfaceWord.id a))) :
    StepSequence G (SurfaceWord.id a) (SurfaceWord.id a) :=
  l.foldl (fun p x => .cons p (Step.ofBulk x)) .nil

theorem ofList_concat (l : List (G (SurfaceWord.id a) (SurfaceWord.id a)))
    (x : G (SurfaceWord.id a) (SurfaceWord.id a)) :
    ofList (l ++ [x]) = .cons (ofList l) (Step.ofBulk x) := by
  simp [ofList]

/-- Concatenation of lists is the composition of sequences. -/
theorem ofList_append (l m : List (G (SurfaceWord.id a) (SurfaceWord.id a))) :
    ofList (l ++ m) = (ofList l).comp (ofList m) := by
  induction m using List.reverseRecOn with
  | nil => simp [ofList, comp]
  | append_singleton m x ih => rw [← List.append_assoc, ofList_concat, ih, ofList_concat]; rfl

/-- Putting the empty word beside a sequence of such generators does not change it. -/
theorem whisker_ofList (l : List (G (SurfaceWord.id a) (SurfaceWord.id a))) :
    whiskerLeft (SurfaceWord.id a) (ofList l) = ofList l ∧
      whiskerRight (ofList l) (SurfaceWord.id a) = ofList l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton l x ih =>
    rw [ofList_concat]
    exact ⟨congrArg (StepSequence.cons · _) ih.1, congrArg (StepSequence.cons · _) ih.2⟩

/-- Concatenation of lists is also the Gray product. -/
theorem ofList_append_eq_box (l m : List (G (SurfaceWord.id a) (SurfaceWord.id a))) :
    ofList (l ++ m) = (ofList l).box (ofList m) := by
  refine (ofList_append l m).trans ?_
  conv_lhs => rw [← (whisker_ofList l).2, ← (whisker_ofList m).1]
  rfl

/-- The generators of such a sequence are those of the list. -/
theorem gens_ofList (l : List (G (SurfaceWord.id a) (SurfaceWord.id a))) :
    (ofList l).gens = l.map fun x => ⟨(a, a), SurfaceWord.id a, SurfaceWord.id a, x⟩ := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => rw [ofList_concat, gens, ih, List.map_append]; rfl

/-- Without surface labels every sequence of steps at an empty word is that of exactly one list. -/
theorem ofList_bijective [IsEmpty D.D2] :
    Function.Bijective (ofList : List (G (SurfaceWord.id a) (SurfaceWord.id a)) → _) := by
  have hnil : ∀ {b c : D.D3} (f : SurfaceWord D b c), f.letters = [] := fun f =>
    List.eq_nil_iff_forall_not_mem.2 fun x => (IsEmpty.false x.1).elim
  refine ⟨fun l m h => ?_, fun X => ?_⟩
  · have h' := congrArg gens h
    rw [gens_ofList, gens_ofList] at h'
    exact List.map_injective_iff.2 (fun x y e => by simpa using e) h'
  · suffices ∀ {g : SurfaceWord D a a} (X : StepSequence G (SurfaceWord.id a) g)
        (h : g = SurfaceWord.id a), ∃ l, ofList l = h ▸ X from this X rfl
    intro g X
    induction X with
    | nil => exact fun _ => ⟨[], rfl⟩
    | @cons g h p s ih =>
      rintro rfl
      obtain rfl : g = SurfaceWord.id a := SurfaceWord.ext' (hnil g)
      obtain ⟨l, hl⟩ := ih rfl
      obtain ⟨b, c, f, A, A', f', x, h₁, h₂⟩ := s
      obtain rfl : a = b := by have := f.isChain; rwa [hnil f] at this
      obtain rfl : a = c := by have := A.isChain; rwa [hnil A] at this
      obtain rfl : f = SurfaceWord.id a := SurfaceWord.ext' (hnil f)
      obtain rfl : A = SurfaceWord.id a := SurfaceWord.ext' (hnil A)
      obtain rfl : A' = SurfaceWord.id a := SurfaceWord.ext' (hnil A')
      obtain rfl : f' = SurfaceWord.id a := SurfaceWord.ext' (hnil f')
      exact ⟨l ++ [x], by rw [ofList_concat, hl]; rfl⟩

end StepSequence

end DefectTQFT
