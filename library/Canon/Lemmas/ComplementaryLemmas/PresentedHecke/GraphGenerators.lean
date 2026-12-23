import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.GraphClass
import Canon.RepresentationTheory.Soergel.Diagrammatic.GraphCategory.Generators

/-!
# Graphs named by the generators of the category of graphs

With the generators of the Soergel calculus in the category of graphs, a word of layers names the
class of the graph that it is.

## Main results

* `ComplementaryLemmas.GraphModel.isClass_evalWord`
-/

universe u v w

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization

namespace ComplementaryLemmas.GraphModel

open GraphCategory hiding word

variable {B : Type u} {M : CoxeterMatrix B} {k : Type v} {h : Type w} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  {P : M.Realization k h} {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-! ### The generators -/

/-- The graph with one vertex is the class of its layer. -/
theorem isClass_generator (g : P.Generator) :
    IsClass (generator P cs g) g.degree (word [⟨[], g, []⟩]) :=
  IsClass.of_mem (by
    simpa [Layer.bottom, Layer.top] using word_mem (IsGraph.single (⟨[], g, []⟩ : P.Layer)))

/-- The object of a colour has this one colour. -/
theorem obj_word (s : B) : ((generators P cs).obj s).word = [s] := rfl

/-- The colour sequence of the Bott–Samelson object of a colour sequence. -/
theorem wordObj_word (x : List B) : ((generators P cs).wordObj x).word = x := foldr_obj_word P cs x

/-- The start dot is the class of a graph of degree one. -/
theorem isClass_startDot (s : B) :
    IsClass ((generators P cs).startDot s) 1 (word [⟨[], .startDot s, []⟩]) :=
  isClass_generator (.startDot s)

/-- The end dot is the class of a graph of degree one. -/
theorem isClass_endDot (s : B) :
    IsClass ((generators P cs).endDot s) 1 (word [⟨[], .endDot s, []⟩]) :=
  isClass_generator (.endDot s)

/-- The merging vertex is the class of a graph of degree minus one. -/
theorem isClass_merge (s : B) :
    IsClass ((generators P cs).merge s) (-1) (word [⟨[], .merge s, []⟩]) :=
  isClass_generator (.merge s)

/-- The splitting vertex is the class of a graph of degree minus one. -/
theorem isClass_split (s : B) :
    IsClass ((generators P cs).split s) (-1) (word [⟨[], .split s, []⟩]) :=
  isClass_generator (.split s)

/-- A vertex of two colours is the class of a graph of degree zero. -/
theorem isClass_vertex (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) :
    IsClass ((generators P cs).vertex s t hst hm) 0 (word [⟨[], .vertex s t hst hm, []⟩]) := by
  refine ⟨?_, rfl⟩
  change _ ∈ P.graphCombinations ((generators P cs).wordObj _).word
    ((generators P cs).wordObj _).word 0
  rw [wordObj_word, wordObj_word]
  exact (isClass_generator (cs := cs) (.vertex s t hst hm)).mem

/-- The box holding a homogeneous polynomial is the class of the one-layer graph. -/
theorem isClass_box {i : ℤ} (f : SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    IsClass ((generators P cs).box f : 𝟙_ (GraphCategory P cs) ⟶ 𝟙_ _) i
      (word [⟨[], .box i f, []⟩]) := by
  have h : (generators P cs).box f = generator P cs (.box i f) := box_coe P cs f
  rw [h]
  exact isClass_generator (.box i f)

/-! ### Words of layers -/

/-- The identification of the object of a concatenation is the class of the empty graph. -/
theorem isClass_wordAppendIso (x y : List B) :
    IsClass ((generators P cs).wordAppendIso x y).hom 0 1 ∧
      IsClass ((generators P cs).wordAppendIso x y).inv 0 1 := by
  induction x with
  | nil => exact ⟨(IsClass.leftUnitor _).2, (IsClass.leftUnitor _).1⟩
  | cons s x ih =>
    constructor
    · change IsClass ((generators P cs).obj s ◁ ((generators P cs).wordAppendIso x y).hom ≫
        (α_ _ _ _).inv) 0 1
      exact ((ih.1.whiskerLeft _).comp (IsClass.associator _ _ _).2).of_eq (add_zero 0)
        (by rw [map_one, mul_one])
    · change IsClass ((α_ _ _ _).hom ≫
        (generators P cs).obj s ◁ ((generators P cs).wordAppendIso x y).inv) 0 1
      exact ((IsClass.associator _ _ _).1.comp (ih.2.whiskerLeft _)).of_eq (add_zero 0)
        (by rw [map_one, mul_one])

/-- The morphism named by a generator is the class of the one-layer graph. -/
theorem isClass_evalGenerator (g : P.Generator) :
    IsClass ((generators P cs).evalGenerator g) g.degree (word [⟨[], g, []⟩]) := by
  cases g with
  | startDot s =>
    exact ((isClass_startDot s).comp (IsClass.rightUnitor _).2).of_eq (add_zero _) (mul_one _)
  | endDot s =>
    exact ((IsClass.rightUnitor _).1.comp (isClass_endDot s)).of_eq (zero_add _) (one_mul _)
  | merge s =>
    exact (((IsClass.rightUnitor _).1.whiskerLeft ((generators P cs).obj s)).comp
      ((isClass_merge s).comp (IsClass.rightUnitor _).2)).of_eq (zero_add _)
        (by rw [map_one, one_mul, mul_one])
  | split s =>
    exact ((IsClass.rightUnitor _).1.comp ((isClass_split s).comp
      ((IsClass.rightUnitor _).2.whiskerLeft ((generators P cs).obj s)))).of_eq (zero_add _)
        (by rw [map_one, one_mul, mul_one])
  | vertex s t hst hm => exact isClass_vertex s t hst hm
  | box i f => exact isClass_box f

/-- The morphism named by a layer is the class of the one-layer graph. -/
theorem isClass_evalLayer (a : P.Layer) :
    IsClass ((generators P cs).evalLayer a) a.gen.degree (word [a]) := by
  obtain ⟨l, g, r⟩ := a
  exact ((isClass_wordAppendIso l _).1.comp ((((isClass_wordAppendIso _ r).1.comp
    (((isClass_evalGenerator g).whiskerRight _).comp
      (isClass_wordAppendIso _ r).2)).whiskerLeft ((generators P cs).wordObj l)).comp
        (isClass_wordAppendIso l _).2)).of_eq (by simp)
          (by simp [wordObj_word, whisker_word, Layer.whisker])

/-- The morphism named by a graph is the class of this graph. -/
theorem isClass_evalWord {ls : List P.Layer} {x y : List B} {n : ℤ} (hls : IsGraph ls x y n) :
    IsClass ((generators P cs).evalWord ls x y) n (word ls) := by
  induction hls using IsGraph.induction with
  | nil x =>
    rw [SoergelGenerators.evalWord, dif_pos rfl, eqToHom_refl, word_nil]
    exact IsClass.id _
  | cons a hls ih =>
    rw [SoergelGenerators.evalWord, dif_pos rfl, eqToHom_refl, Category.id_comp]
    exact ((isClass_evalLayer a).comp ih).of_eq rfl (word_append [a] _).symm

end ComplementaryLemmas.GraphModel
