/-
The Gray category of a defect theory for the lines over vertices.
-/
import Canon.Lemmas.DefectTQFT.Gray.FullPart
import Canon.Lemmas.Supplements.DefectGray.LimitRealisation

/-!
# The lines over the vertices of the computad

A line of a 2-morphism of `T'_Z` is any line around which the cube is a decorated 3-manifold. The
source constructs the 2-morphisms over the vertices of the computad of the defect data, with an
orientation chosen for the line over each vertex. This gives the lines that point down, and an upward
one only if the word around it is its own reverse; every other line is the half turn of one of these.
That `T'_Z` is a linear Gray category does not depend on this choice: it holds for the full part of
`T'_Z` on the 2-morphisms with lines over vertices, and for every other choice among the lines.

## Main definitions

* `DefectTQFT.LineLabel.fullPart P Z`: the 2-morphisms of `T'_Z` whose lines all belong to `P`.
* `DefectTQFT.LineLabel.halfTurn`: a line turned upside down.

## Main results

* `DefectTQFT.LineLabel.isLinearGrayCategory_vertexLines`: the 2-morphisms with lines over vertices
  form a linear Gray category.
* `DefectTQFT.LineLabel.isLinearGrayCategory_fullPart`: so they do for every choice of lines.
* `DefectTQFT.LineLabel.exists_vertex_or_halfTurn`: every line or its half turn lies over a vertex.
-/

open CategoryTheory

namespace DefectTQFT

universe v u

namespace StepSequence

variable {D : DefectData₃.{u}} {a b c : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

/-- The generators of a composite are those of the first sequence and then those of the second. -/
theorem gens_comp {f g h : SurfaceWord D a b} (X : StepSequence G f g) (Y : StepSequence G g h) :
    (X.comp Y).gens = X.gens ++ Y.gens := by
  induction Y with
  | nil => exact (List.append_nil _).symm
  | cons p s ih => rw [comp, gens, gens, ih, List.append_assoc]

/-- Further surfaces before all surfaces of a sequence do not change its generators. -/
theorem gens_whiskerLeft (e : SurfaceWord D a b) {f g : SurfaceWord D b c}
    (X : StepSequence G f g) : (X.whiskerLeft e).gens = X.gens := by
  induction X with
  | nil => rfl
  | cons p s ih => exact congrArg (· ++ _) ih

/-- Further surfaces after all surfaces of a sequence do not change its generators. -/
theorem gens_whiskerRight {f g : SurfaceWord D a b} (X : StepSequence G f g)
    (e : SurfaceWord D b c) : (X.whiskerRight e).gens = X.gens := by
  induction X with
  | nil => rfl
  | cons p s ih => exact congrArg (· ++ _) ih

/-- The generators of a Gray product are those of the front factor and then those of the other. -/
theorem gens_box {f f' : SurfaceWord D a b} {g g' : SurfaceWord D b c} (X : StepSequence G f f')
    (Y : StepSequence G g g') : (X.box Y).gens = X.gens ++ Y.gens := by
  rw [box, gens_comp, gens_whiskerRight, gens_whiskerLeft]

end StepSequence

namespace LineLabel

section Vertices

variable {D : DefectData₃.{u}} {a b : D.D3} {src tgt : SurfaceWord D a b}

/-- A line turned upside down, from `tgt` to `src`. -/
def halfTurn (l : LineLabel src tgt) : LineLabel tgt src where
  label := l.label
  sign := -l.sign
  fold_eq := l.fold_eq.trans <| by
    rcases Int.units_eq_one_or l.sign with h | h
    · rw [h, if_pos rfl, if_neg (by decide)]
    · rw [h, if_neg (by decide), neg_neg, if_pos rfl]

/-- Every line, or else its half turn, lies over a vertex of the computad. -/
theorem exists_vertex_or_halfTurn (l : LineLabel src tgt) :
    (∃ v : LineVertex src tgt, v.label = l.label) ∨
      ∃ v : LineVertex tgt src, v.label = l.halfTurn.label := by
  rcases Int.units_eq_one_or l.sign with h | h
  · exact .inr ⟨⟨l.label, l.fold_eq.trans (if_pos h)⟩, rfl⟩
  · exact .inl ⟨⟨l.label, l.fold_eq.trans (if_neg (by rw [h]; decide))⟩, rfl⟩

end Vertices

variable {D : DefectData.{u} 3} {k : Type v} [Field k]

/-- The full part of `T'_Z` on the 2-morphisms all of whose lines belong to `P`. -/
def fullPart (P : ∀ {a b : D.reading.data.D3} {src tgt : SurfaceWord D.reading.data a b},
    LineLabel src tgt → Prop) (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided] :
    (tPrime (Z := Z)).FullPart where
  mem X := ∀ t ∈ StepSequence.gens X, P t.2.2.2.1
  id₂_mem _ _ h := (List.not_mem_nil h).elim
  comp₂_mem {_ _ _ _ _ X Y} hX hY t ht :=
    (List.mem_append.1 (StepSequence.gens_comp X Y ▸ ht)).elim (hX t) (hY t)
  box₂_mem {_ _ _ _ _ _ _ X Y} hX hY t ht :=
    (List.mem_append.1 (StepSequence.gens_box X Y ▸ ht)).elim (hX t) (hY t)

/-- Whichever lines are allowed, the 2-morphisms with these lines form a linear Gray category. -/
theorem isLinearGrayCategory_fullPart
    (P : ∀ {a b : D.reading.data.D3} {src tgt : SurfaceWord D.reading.data a b},
      LineLabel src tgt → Prop) (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided] :
    (fullPart P Z).operations.IsLinearGrayCategory :=
  (fullPart P Z).isLinearGrayCategory
    (isLinearGrayCategory_diagramOperations Z (isLineOrFold_glyphOn Set.univ))

/-- The 2-morphisms of `T'_Z` that page 31 of the source constructs, with all lines over vertices of
the computad and an orientation for each of them such that the cube is a decorated 3-manifold, form
a linear Gray category. It has the 3-morphisms and the operations of `T'_Z`. -/
theorem isLinearGrayCategory_vertexLines (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided] :
    (fullPart (fun {_ _ src tgt} (l : LineLabel src tgt) =>
      ∃ v : LineVertex src tgt, v.label = l.label) Z).operations.IsLinearGrayCategory :=
  isLinearGrayCategory_fullPart _ Z

end LineLabel

end DefectTQFT
