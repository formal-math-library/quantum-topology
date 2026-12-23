/-
A line alone in a bulk, as an example for the Gray category of a theory.
-/
import Canon.Lemmas.DefectTQFT.Examples.ConstantTheory
import Canon.Lemmas.DefectTQFT.Gray.Builder.Laws
import Canon.Lemmas.DefectTQFT.Gray.SingleLine
import Canon.Lemmas.DefectTQFT.Gray.SphereLimit

/-!
# A line alone in a bulk

In defect data with one phase and one line without surfaces there is a line from the empty word to
itself. In the constant theory there are non-zero 3-morphisms between any two sequences, so a
composition that vanishes on such a line cannot obey the laws.

## Main results

* `DefectTQFT.SingleLine.exists_line`, `DefectTQFT.SingleLine.exists_sequence`,
  `DefectTQFT.SingleLine.exists_ne_zero`, `DefectTQFT.choose_eq_zero`.
* `DefectTQFT.GrayOperations.IsCoherent.eq_zero`.
-/

open CategoryTheory

namespace DefectTQFT

variable (A : AdjacencyReading SingleLine.line)

/-- The sequences of lines that point down. -/
abbrev SingleLine.Lines {a b : A.data.D3} (f g : SurfaceWord A.data a b) : Type :=
  StepSequence (fun {_ _} s t => {l : LineLabel (D := A.data) s t // l.sign ∈ ({-1} : Set ℤˣ)}) f g

/-- The 3-morphisms of the constant theory between them. -/
abbrev SingleLine.Mor {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X X' : Lines A f g) :
    Type :=
  threeMorphisms (LineLabel.glyphOn (A := A) {-1}) (ConstantTheory.theory SingleLine.line ℚ) X X'

/-- For either orientation there is a line from the empty word to itself. -/
theorem SingleLine.exists_line : ∃ a : A.data.D3, ∀ ε : ℤˣ,
    ∃ l : LineLabel (SurfaceWord.id (D := A.data) a) (.id a), l.sign = ε := by
  obtain ⟨S, -, a, l, hf, -⟩ := A.line_sphere ()
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => (x.1 : Empty).elim
  exact ⟨a, fun ε => ⟨⟨(), ε, (hf.trans (if_pos rfl)).trans (ite_self (c := ε = 1) _).symm⟩, rfl⟩⟩

/-- So there is a 2-morphism of one line that points down. -/
theorem SingleLine.exists_sequence :
    ∃ (a : A.data.D3) (S : Lines A (.id a) (.id a)), S.gens.length = 1 := by
  obtain ⟨a, h⟩ := exists_line A
  obtain ⟨l, hl⟩ := h (-1)
  let w := SurfaceWord.id (D := A.data) a
  exact ⟨a, .single ⟨a, a, w, w, w, w, ⟨l, hl⟩, rfl, rfl⟩, rfl⟩

/-- In the constant theory there is a 3-morphism that is not zero. -/
theorem SingleLine.exists_ne_zero {a b : A.data.D3} {f g : SurfaceWord A.data a b}
    (X X' : Lines A f g) : ∃ φ : Mor A X X', φ ≠ 0 := by
  obtain ⟨P⟩ := nonempty_presentation (LineLabel.isLineOrFold_glyphOn (A := A) {-1})
  let e := limitEquiv (LineLabel.isLineOrFold_glyphOn (A := A) {-1}) P
    (ConstantTheory.theory SingleLine.line ℚ) X X'
  exact ⟨e.symm (1 : ℚ), e.symm.map_ne_zero_iff.2 (one_ne_zero (α := ℚ))⟩

/-- If the identity of `X` is zero, so are all 3-morphisms from `X`. -/
theorem GrayOperations.IsCoherent.eq_zero {k : Type*} [Field k] {O : GrayOperations k False}
    (h : O.IsCoherent) {a b : O.Obj} {f g : O.Hom₁ a b} {X Y : O.Hom₂ f g} (hX : O.id₃ X = 0)
    (φ : O.Hom₃ X Y) : φ = 0 := by
  rw [← h.id_comp₃ φ, hX]
  exact LinearMap.map_zero₂ _ _

/-- What is chosen by a condition that everything satisfies is zero. -/
theorem choose_eq_zero {M : Type*} [Zero M] {p : M → Prop} {_ : Decidable (∃! x, p x)}
    (hp : ∀ x, p x) : (if h : ∃! x, p x then h.choose else 0) = 0 := by
  split_ifs with h
  exacts [h.unique (hp _) (hp _), rfl]

end DefectTQFT
