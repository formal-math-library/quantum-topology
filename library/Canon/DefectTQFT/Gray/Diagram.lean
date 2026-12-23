/-
Words of surface labels and sequences of line labels.
-/
import Canon.AlgebraicTopology.TQFT.Defect.GrayCategory

/-!
# Parallel surface and line defects

The cells of dimension below three in the Gray category of a defect theory depend on the defect
data alone: a 1-morphism is a word of oriented surface labels, a 2-morphism is a sequence of
lines, each of which replaces one block of the word by another.

## Main definitions

* `DefectTQFT.SurfaceWord D a b`: the words from `a` to `b`, with `comp` and `reverse`.
* `DefectTQFT.LineVertex src tgt`: the vertices of the computad from `src` to `tgt`.
* `DefectTQFT.LineLabel src tgt`: the lines that can separate `src` from `tgt`.
* `DefectTQFT.Step G f g`: one generator of a family `G` in a stack of parallel surfaces.
* `DefectTQFT.StepSequence G f g`: the sequences of steps, the free category on them, with the
  Gray product `DefectTQFT.StepSequence.box`.
-/

universe u

open CategoryTheory

namespace DefectTQFT

variable {D : DefectData₃.{u}} {a b c d : D.D3}

/-- `l` is a chain of oriented surface labels from `a` to `b`: each source is the preceding
target. -/
def IsChainFrom (D : DefectData₃.{u}) : D.D3 → List (D.D2 × ℤˣ) → D.D3 → Prop
  | a, [], b => a = b
  | a, x :: l, b => DefectData₃.signedEnd D.source D.target x = a ∧
      IsChainFrom D (DefectData₃.signedEnd D.target D.source x) l b

theorem IsChainFrom.append : ∀ {a b c : D.D3} {l m : List (D.D2 × ℤˣ)},
    IsChainFrom D a l b → IsChainFrom D b m c → IsChainFrom D a (l ++ m) c
  | _, _, _, [], _, h, h' => by subst h; exact h'
  | _, _, _, _ :: _, _, h, h' => ⟨h.1, IsChainFrom.append h.2 h'⟩

/-- Flipping an orientation exchanges the two sides. -/
theorem signedEnd_neg (s t : D.D2 → D.D3) (x : D.D2) (ε : ℤˣ) :
    DefectData₃.signedEnd s t (x, -ε) = DefectData₃.signedEnd t s (x, ε) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [DefectData₃.signedEnd]

theorem IsChainFrom.reverse : ∀ {a b : D.D3} {l : List (D.D2 × ℤˣ)},
    IsChainFrom D a l b → IsChainFrom D b (l.map fun x => (x.1, -x.2)).reverse a
  | _, _, [], h => h.symm
  | _, _, x :: l, h => by
      rw [List.map_cons, List.reverse_cons]
      refine h.2.reverse.append ⟨signedEnd_neg D.source D.target x.1 x.2, ?_⟩
      change DefectData₃.signedEnd D.target D.source (x.1, -x.2) = _
      rw [signedEnd_neg]
      exact h.1

/-- A 1-morphism `u → v` of the Gray category `T'_Z` of a defect theory: a cube with finitely many
parallel planes, each with a surface label and an orientation, taken up to linear isotopy, that is
the composable list of these oriented labels, the first one next to `a`: the linear isotopy classes
of cubes are exactly these lists (`DefectTQFT.PlaneCube.exists_quot_equiv_surfaceWord`). The regions
between the planes are labelled by the sources and targets, which a flipped orientation exchanges.
The empty list is the cube labelled `a` without planes, the identity.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.39
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.30
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.31

Convention: a linear isotopy class of a cube with parallel planes is recorded by its list of oriented surface labels; the cylinder is a decorated 3-manifold (p.31), so its planes, being 2-strata, carry surface labels only, and a bulk label alone is the cube without planes, the identity. -/
structure SurfaceWord (D : DefectData₃.{u}) (a b : D.D3) : Type u where
  /-- The surfaces, from source to target. -/
  letters : List (D.D2 × ℤˣ)
  isChain : IsChainFrom D a letters b

namespace SurfaceWord

theorem ext' {f g : SurfaceWord D a b} (h : f.letters = g.letters) : f = g := by
  cases f; cases g; congr

/-- The empty word at `a`, the identity 1-morphism. -/
def id (a : D.D3) : SurfaceWord D a a := ⟨[], rfl⟩

/-- The word of a single oriented surface. -/
def single (x : D.D2 × ℤˣ) : SurfaceWord D (DefectData₃.signedEnd D.source D.target x)
    (DefectData₃.signedEnd D.target D.source x) :=
  ⟨[x], rfl, rfl⟩

/-- Concatenation, the fusion of parallel surfaces: `f.comp g` crosses `f`, then `g`. It is the word
of the two stacks of planes put on top of each other: `DefectTQFT.PlaneCube.word_stack`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.33 -/
def comp (f : SurfaceWord D a b) (g : SurfaceWord D b c) : SurfaceWord D a c :=
  ⟨f.letters ++ g.letters, f.isChain.append g.isChain⟩

/-- The list read backwards with every orientation flipped. It is the word of the stack of planes
turned upside down: `DefectTQFT.PlaneCube.word_turn`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.18
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.39 -/
def reverse (f : SurfaceWord D a b) : SurfaceWord D b a :=
  ⟨(f.letters.map fun x => (x.1, -x.2)).reverse, f.isChain.reverse⟩

theorem id_comp (f : SurfaceWord D a b) : (id a).comp f = f := rfl

theorem comp_id (f : SurfaceWord D a b) : f.comp (id b) = f := ext' (List.append_nil _)

theorem comp_assoc (f : SurfaceWord D a b) (g : SurfaceWord D b c) (h : SurfaceWord D c d) :
    (f.comp g).comp h = f.comp (g.comp h) := ext' (List.append_assoc _ _ _)

theorem reverse_reverse (f : SurfaceWord D a b) : f.reverse.reverse = f :=
  ext' (by simp [reverse, List.map_reverse, Function.comp_def])

theorem reverse_comp (f : SurfaceWord D a b) (g : SurfaceWord D b c) :
    (f.comp g).reverse = g.reverse.comp f.reverse :=
  ext' (by simp [reverse, comp])

/-- What the folding map must give on a line around which the signed surfaces `f` are met: their
cyclic word, or the bulk label if there is none. -/
def around (f : SurfaceWord D a a) : D.D3 ⊕ Cycle (D.D2 × ℤˣ) :=
  if f.letters.isEmpty then .inl a else .inr ↑f.letters

end SurfaceWord

/-- A line label as a vertex of the computad of the defect data, from the word `src` to the word
`tgt`: it is folded to the surfaces of `tgt` and then those of `src` reversed, or to the bulk label
if there are no surfaces. These are what the positive loop around a line between `src` and `tgt`
meets if the line points down. These are the 2-cells of the computad between words of edges with
these surfaces: `DefectTQFT.LineVertex.exists_label_iff`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.18
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.19

Convention: the lines in `K₀`: `D₃ ⊂ K₀`, for (0, 0), holds identities and is left out. `src`, `tgt` are `A`, `A'` of (3.4) without bulk letters, which draw no plane: a label folded to a bulk label `u`, where `A` or `A'` is the word `u` and (m, m') is not (0, 0), runs between empty words, as p.42 needs. -/
structure LineVertex (src tgt : SurfaceWord D a b) : Type u where
  /-- The label. -/
  label : D.D1
  fold_eq : D.fold label = (tgt.comp src.reverse).around

/-- A line of a 2-morphism of `T'_Z` from the word `src` to the word `tgt`: a line label and an
orientation for which the cube around the line is a decorated 3-manifold. That is, the label is
folded to what the positive, right-handed loop around the line meets: the surfaces of `tgt` and then
those of `src` reversed if it points down, the surfaces of `src` and then those of `tgt` reversed if
it points up, and the bulk label if there are none, in which case it may point either way. By
`Supplements.GrayDiagram.exists_line_iff_isDecoratedAround` these are the same lines.

Page 31 has cylinders over diagrams of `K₀`, with either orientation for a line, and they are
decorated 3-manifolds. With the upward one (sign 1) the cube over a vertex of `K₀` is decorated only
if the word around it is its own reverse. Definition 3.10 (p.35) decorates the lines of a
progressive diagram in any way that the folding map allows, and its two ends are 2-morphisms of
`T'_Z`. So the downward lines here are the vertices of `K₀` (`LineVertex`), and the upward ones are
half turns of vertices, like `X†` on p.40. By `RefinedNotions.exists_line_iff_halfTurn` the lines are
the smallest family that has the vertices of `K₀`, drawn downwards, and the half turn of each of its
lines.

So a surface that begins on a line can end on the half turn of that line, also where no vertex of
`K₀` ends it: see `Supplements.GrayDiagram.surface_ends_without_vertex`. The lines that point
down, which `tPrime {-1}` keeps, give the narrower reading of page 31.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.31
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.13
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.12
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.40
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.42
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.18
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.68

Convention: wider than p.31: a vertex of `K₀` from `src` to `tgt`, down, or from `tgt` to `src`, up. P.31 has both over one vertex and a decorated cube, which clash: a reversed line meets the reversed word (p.12). `D₃ ⊂ K₀` holds identities; bulk letters draw no plane, so labels folded to one have empty words. -/
structure LineLabel (src tgt : SurfaceWord D a b) : Type u where
  /-- The label. -/
  label : D.D1
  /-- The orientation of the line. -/
  sign : ℤˣ
  fold_eq : D.fold label =
    if sign = 1 then (src.comp tgt.reverse).around else (tgt.comp src.reverse).around

/-- One generator in a stack of parallel surfaces, from the word `f` to the word `g`: a common
left part, a common right part, and a generator of the family `G` between the blocks between
them. -/
structure Step (G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u)
    (f g : SurfaceWord D a b) : Type u where
  /-- The bulk label where the changed block begins. -/
  start : D.D3
  /-- The bulk label where the changed block ends. -/
  finish : D.D3
  /-- The surfaces before the block. -/
  left : SurfaceWord D a start
  /-- The block before the generator. -/
  src : SurfaceWord D start finish
  /-- The block after the generator. -/
  tgt : SurfaceWord D start finish
  /-- The surfaces after the block. -/
  right : SurfaceWord D finish b
  /-- The generator. -/
  gen : G src tgt
  src_eq : f = left.comp (src.comp right)
  tgt_eq : g = left.comp (tgt.comp right)

variable {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

/-- A finite sequence of steps of the family `G` leading from the word `f` to the word `g`, in
the order in which they are met: a morphism of the free category on the steps, with the composition
`StepSequence.comp`. Steps in different positions are not allowed to pass each other: the sequences
are the progressive string diagrams up to progressive isotopy
(`DefectTQFT.StringDiagram.exists_reading_bijective_stepSequence`), the 2-morphisms of the free
pre-2-category on the generators `G` (`Checks.FreePreTwoCategory.existsUnique_extension`). With the
family `LineLabel` these are the sequences of oriented lines, of which those between two empty words
meet no surface.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.18
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.31

Convention: a class of progressive diagrams under isotopies keeping the order of the generators is recorded by their sequence with the surfaces beside each; `G` holds the generators allowed, lines for `T'` and lines and folds for `T`. -/
inductive StepSequence (G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u)
    (f : SurfaceWord D a b) : SurfaceWord D a b → Type u where
  /-- The empty sequence. -/
  | nil : StepSequence G f f
  /-- A sequence followed by one more step. -/
  | cons {g h : SurfaceWord D a b} : StepSequence G f g → Step G g h → StepSequence G f h

namespace Step

variable {f g : SurfaceWord D b c}

/-- A step with further surfaces `e` put before all its surfaces. -/
def whiskerLeft (e : SurfaceWord D a b) (s : Step G f g) : Step G (e.comp f) (e.comp g) where
  start := s.start
  finish := s.finish
  left := e.comp s.left
  src := s.src
  tgt := s.tgt
  right := s.right
  gen := s.gen
  src_eq := (congrArg e.comp s.src_eq).trans (SurfaceWord.comp_assoc _ _ _).symm
  tgt_eq := (congrArg e.comp s.tgt_eq).trans (SurfaceWord.comp_assoc _ _ _).symm

/-- A step with further surfaces `e` put after all its surfaces. -/
def whiskerRight (s : Step G f g) (e : SurfaceWord D c d) : Step G (f.comp e) (g.comp e) where
  start := s.start
  finish := s.finish
  left := s.left
  src := s.src
  tgt := s.tgt
  right := s.right.comp e
  gen := s.gen
  src_eq := (congrArg (SurfaceWord.comp · e) s.src_eq).trans
    ((SurfaceWord.comp_assoc _ _ _).trans (congrArg _ (SurfaceWord.comp_assoc _ _ _)))
  tgt_eq := (congrArg (SurfaceWord.comp · e) s.tgt_eq).trans
    ((SurfaceWord.comp_assoc _ _ _).trans (congrArg _ (SurfaceWord.comp_assoc _ _ _)))

end Step

namespace StepSequence

variable {f g h : SurfaceWord D a b}

/-- The sequence of one step. -/
def single (s : Step G f g) : StepSequence G f g := .cons .nil s

/-- The composition of 2-morphisms along a common word, the steps of `X` followed by those of `Y`:
horizontal composition `⊗` in the Gray category, which is vertical composition in the free
pre-2-category. String diagrams are composed by putting them side by side:
`DefectTQFT.StringDiagram.IsStringDiagram.isReading_beside`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.34
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.18 -/
def comp (X : StepSequence G f g) : ∀ {h : SurfaceWord D a b}, StepSequence G g h →
    StepSequence G f h
  | _, .nil => X
  | _, .cons p s => .cons (comp X p) s

/-- The generators of a sequence, forgetting where they sit, in order. -/
def gens : ∀ {g : SurfaceWord D a b}, StepSequence G f g →
    List (Σ (p : D.D3 × D.D3) (A A' : SurfaceWord D p.1 p.2), G A A')
  | _, .nil => []
  | _, .cons p s => gens p ++ [⟨(s.start, s.finish), s.src, s.tgt, s.gen⟩]

theorem nil_comp : ∀ {g : SurfaceWord D a b} (X : StepSequence G f g),
    (nil (G := G) (f := f)).comp X = X
  | _, .nil => rfl
  | _, .cons p s => by rw [comp, nil_comp p]

theorem comp_nil (X : StepSequence G f g) : X.comp nil = X := rfl

theorem comp_assoc {i : SurfaceWord D a b} (X : StepSequence G f g) (Y : StepSequence G g h) :
    ∀ (W : StepSequence G h i), (X.comp Y).comp W = X.comp (Y.comp W) := by
  intro W
  induction W with
  | nil => rfl
  | cons p s ih => simp only [comp, ih]

/-- A sequence with further surfaces `e` put before all surfaces. -/
def whiskerLeft (e : SurfaceWord D a b) {f : SurfaceWord D b c} :
    ∀ {g : SurfaceWord D b c}, StepSequence G f g → StepSequence G (e.comp f) (e.comp g)
  | _, .nil => .nil
  | _, .cons p s => .cons (whiskerLeft e p) (s.whiskerLeft e)

/-- A sequence with further surfaces `e` put after all surfaces. -/
def whiskerRight {f : SurfaceWord D b c} :
    ∀ {g : SurfaceWord D b c}, StepSequence G f g → ∀ (e : SurfaceWord D c d),
      StepSequence G (f.comp e) (g.comp e)
  | _, .nil, _ => .nil
  | _, .cons p s, e => .cons (whiskerRight p e) (s.whiskerRight e)

/-- The Gray product of `X` in front and `Y` behind: `X` next to the unchanged `g`, then `Y` next to
the changed `f'`. So the steps of `X` come first. It is the gluing of string diagrams of the source:
`DefectTQFT.StringDiagram.IsStringDiagram.isReading_grayDiagram`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.34
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.20

Convention: 2-morphisms are the classes recorded by step sequences of the allowed generators `G`, as at `StepSequence`. -/
def box {f f' : SurfaceWord D a b} {g g' : SurfaceWord D b c} (X : StepSequence G f f')
    (Y : StepSequence G g g') : StepSequence G (f.comp g) (f'.comp g') :=
  (whiskerRight X g).comp (whiskerLeft f' Y)

end StepSequence

end DefectTQFT
