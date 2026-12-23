import Canon.CategoryTheory.Monoidal.Graphical.Signature
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Logic.Relation
import Mathlib.Topology.Path

namespace CategoryTheory

open MonoidalCategory FreeMonoidalCategory

universe u v w

/-- A *simple categorical signature*: object variables, morphism variables, domain and codomain.
See more: Selinger, A survey of graphical languages for monoidal categories, §2, unnumbered.
Catalogue: qt-def-simple-categorical-signature. -/
structure CategoricalSignature : Type (u + 1) where
  /-- The object variables `Σ₀`. -/ Obj : Type u
  /-- The morphism variables `Σ₁`. -/ Hom : Type u
  /-- The domain of a morphism variable. -/ dom : Hom → Obj
  /-- The codomain of a morphism variable. -/ cod : Hom → Obj

namespace CategoricalSignature

variable (S : CategoricalSignature.{u})

/-- The wires of diagrams over `S`, labelled by object variables. The quiver of `S` lives on this
one-field wrapper, not on `S.Obj`, whose carrier may already be a quiver (the order on `Bool`).
See more: Selinger, A survey of graphical languages for monoidal categories, §2, unnumbered.
Catalogue: qt-def-simple-categorical-signature. -/
structure Wire : Type u where
  /-- The object variable labelling the wire. -/ obj : S.Obj

/-- A signature is a quiver: an arrow `⟨A⟩ ⟶ ⟨B⟩` is a morphism variable `f : A → B`.
See more: Selinger, A survey of graphical languages for monoidal categories, §2, unnumbered.
Catalogue: qt-def-simple-categorical-signature. -/
instance : Quiver S.Wire where
  Hom A B := {f : S.Hom // S.dom f = A.obj ∧ S.cod f = B.obj}

/-- Morphism terms over `S` (`comp t u` is `u ∘ t`); the index enforces well-formedness.
See more: Selinger, A survey of graphical languages for monoidal categories, Table 1.
Catalogue: qt-not-string-diagram-calculus-for-categories. -/
inductive Term : S.Obj → S.Obj → Type u
  | gen (f : S.Hom) : Term (S.dom f) (S.cod f)
  | id (A : S.Obj) : Term A A
  | comp {A B C : S.Obj} : Term A B → Term B C → Term A C

variable {S}

/-- Equality of terms derivable from the axioms of categories (unit laws, associativity).
See more: Selinger, A survey of graphical languages for monoidal categories, Table 1.
Catalogue: qt-not-string-diagram-calculus-for-categories. -/
inductive Term.Derivable : {A B : S.Obj} → S.Term A B → S.Term A B → Prop
  | refl {A B : S.Obj} (t : S.Term A B) : Derivable t t
  | symm {A B : S.Obj} {t u : S.Term A B} : Derivable t u → Derivable u t
  | trans {A B : S.Obj} {t u r : S.Term A B} : Derivable t u → Derivable u r → Derivable t r
  | comp {A B C : S.Obj} {t t' : S.Term A B} {u u' : S.Term B C} :
      Derivable t t' → Derivable u u' → Derivable (t.comp u) (t'.comp u')
  | id_comp {A B : S.Obj} (t : S.Term A B) : Derivable ((Term.id A).comp t) t
  | comp_id {A B : S.Obj} (t : S.Term A B) : Derivable (t.comp (Term.id B)) t
  | assoc {A B C D : S.Obj} (t : S.Term A B) (u : S.Term B C) (r : S.Term C D) :
      Derivable ((t.comp u).comp r) (t.comp (u.comp r))

/-- The diagram of a term up to isomorphism: its boxes in sequence, identities as bare wires.
This uses a different carrier than the source. In the source, diagrams are drawings (p. 5), and
isomorphism of diagrams is a relation between drawings (p. 6). Here no drawing is declared: the
value is a path in the quiver of the signature, the sequence of the boxes, and two diagrams are
isomorphic when the paths are equal. That the paths are the source's drawings up to isomorphism
is not shown in this library.
See more: Selinger, A survey of graphical languages for monoidal categories, Table 1.
Catalogue: qt-not-string-diagram-calculus-for-categories. -/
def Term.draw : {A B : S.Obj} → S.Term A B → Quiver.Path (⟨A⟩ : S.Wire) ⟨B⟩
  | _, _, .gen f => Quiver.Hom.toPath (V := S.Wire) ⟨f, by simp⟩
  | _, _, .id _ => .nil
  | _, _, .comp t u => t.draw.comp u.draw

end CategoricalSignature

/-- A *graphical calculus*: terms with provable equality, diagrams with isomorphism, drawing.
The page prints no such structure: it speaks of ⸤the graphical language⸥ of a notion of
category (here, of categories), with its terms, its axioms and its drawings. This structure is
this library's carrier for that phrase, and it is wider: any index type, any families `Term`
and `Diagram`, any two equivalence relations and any function `draw`; nothing in it ties
`provable` to axioms or `isotopic` to the page's isomorphism of diagrams.
See more: Selinger, A survey of graphical languages for monoidal categories, §2, unnumbered.
Catalogue: qt-def-soundness-of-a-graphical-calculus. -/
structure GraphicalCalculus {ι : Type u} (Term : ι → ι → Type v) (Diagram : ι → ι → Type w) where
  /-- Equality of terms provable from the axioms. -/ provable (A B : ι) : Setoid (Term A B)
  /-- Isomorphism (isotopy) of diagrams. -/ isotopic (A B : ι) : Setoid (Diagram A B)
  /-- The diagram of a term. -/ draw {A B : ι} : Term A B → Diagram A B

namespace GraphicalCalculus

variable {ι : Type u} {Term : ι → ι → Type v} {Diagram : ι → ι → Type w}
  (L : GraphicalCalculus Term Diagram)

/-- A calculus is *sound* if provably equal terms have isomorphic diagrams.
The source (p. 6) states soundness for the graphical language of categories, in terms of its
three axioms; the form taken here, on all provably equal terms, is the ⸤only if⸥ half of its
Theorem 2.1. It is stated for any `GraphicalCalculus`, which is wider than the source (see
there).
See more: Selinger, A survey of graphical languages for monoidal categories, §2, unnumbered.
Catalogue: qt-def-soundness-of-a-graphical-calculus. -/
def IsSound : Prop :=
  ∀ {A B : ι} (t u : Term A B), (L.provable A B).r t u → (L.isotopic A B).r (L.draw t) (L.draw u)

/-- A calculus is *complete* if terms with isomorphic diagrams are provably equal.
The source (p. 6) states completeness for the graphical language of categories. It is stated
here for any `GraphicalCalculus`, which is wider than the source (see there).
See more: Selinger, A survey of graphical languages for monoidal categories, §2, unnumbered.
Catalogue: qt-def-completeness-of-a-graphical-calculus. -/
def IsComplete : Prop :=
  ∀ {A B : ι} (t u : Term A B), (L.isotopic A B).r (L.draw t) (L.draw u) → (L.provable A B).r t u

/-- A *coherence theorem* for a calculus is the statement that it is sound and complete.
The source gives this definition on p. 6. It is stated here for any `GraphicalCalculus`, which
is wider than the source (see there).
See more: Selinger, A survey of graphical languages for monoidal categories, §2, unnumbered.
Catalogue: qt-def-coherence-theorem. -/
def IsCoherent : Prop := L.IsSound ∧ L.IsComplete

end GraphicalCalculus

/-- The calculus of categories: terms up to derivable equality, drawn as paths of boxes.
Its `isotopic` is equality of paths, which stands for the page's isomorphism of drawings
(see `Term.draw`: another carrier than the page).
See more: Selinger, A survey of graphical languages for monoidal categories, Table 1.
Catalogue: qt-not-string-diagram-calculus-for-categories. -/
def CategoricalSignature.graphicalCalculus (S : CategoricalSignature.{u}) :
    GraphicalCalculus S.Term (fun A B : S.Obj => Quiver.Path (⟨A⟩ : S.Wire) ⟨B⟩) where
  provable _ _ := ⟨Term.Derivable, ⟨.refl, .symm, .trans⟩⟩
  isotopic _ _ := ⟨Eq, eq_equivalence⟩
  draw := Term.draw

/-- A plane wire is *progressive* (points left-to-right): it ends to the right of its start, its
`x`-coordinate never decreases, and the drawn curve meets each vertical line at most once. This
is a property of the curve, invariant under monotone reparametrisation (pauses allowed).
The source uses the word in §3 (p. 8) and in Caveat 3.2 (p. 11), only for notions of monoidal
category and of diagrams; it states no condition on a single curve. The three clauses above, on
one plane path, are how the source's notion is read here: this is a convention of this library,
not settled by the source.
See more: Selinger, A survey of graphical languages for monoidal categories, §3, unnumbered.
Catalogue: qt-def-progressive-notions. -/
def _root_.Path.IsProgressive {x y : ℝ × ℝ} (γ : Path x y) : Prop :=
  x.1 < y.1 ∧ Monotone (fun t => (γ t).1) ∧ Set.InjOn _root_.Prod.fst (Set.range γ)

/-- The wires of an object term, bottom to top; `I` is no wires.
See more: Selinger, A survey of graphical languages for monoidal categories, Table 2.
Catalogue: qt-not-string-diagram-calculus-for-monoidal-categories-2. -/
def FreeMonoidalCategory.toList {X : Type u} : FreeMonoidalCategory X → List X
  | .of x => [x]
  | .unit => []
  | .tensor A B => A.toList ++ B.toList

namespace MonoidalSignature

variable {S : MonoidalSignature.{u}}

variable (S) in
/-- Boundaries of progressive plane diagrams: words of wire labels, bottom to top.
See more: Selinger, A survey of graphical languages for monoidal categories, Table 2.
Catalogue: qt-not-string-diagram-calculus-for-monoidal-categories-2. -/
structure Boundary : Type u where
  /-- The wire labels, bottom to top. -/ word : List S.Obj

variable (S) in
/-- A *layer* from `x` to `y`: one box with the wires `below` under it and `above` over it.
See more: Selinger, A survey of graphical languages for monoidal categories, Table 2.
Catalogue: qt-not-string-diagram-calculus-for-monoidal-categories-2. -/
structure Layer (x y : S.Boundary) : Type u where
  /-- The wires below the box. -/ below : List S.Obj
  /-- The box. -/ box : S.Hom
  /-- The wires above the box. -/ above : List S.Obj
  /-- The source word. -/ src : x.word = below ++ (S.dom box).toList ++ above
  /-- The target word. -/ tgt : y.word = below ++ (S.cod box).toList ++ above

/-- Layers are the arrows between boundaries.
See more: Selinger, A survey of graphical languages for monoidal categories, Table 2.
Catalogue: qt-not-string-diagram-calculus-for-monoidal-categories-2. -/
instance : Quiver S.Boundary where
  Hom := S.Layer

/-- The one-layer diagram with box `f`, wires `p` below and `q` above.
See more: Selinger, A survey of graphical languages for monoidal categories, Table 2.
Catalogue: qt-not-string-diagram-calculus-for-monoidal-categories-2. -/
def layer (x y : S.Boundary) (p : List S.Obj) (f : S.Hom) (q : List S.Obj)
    (hx : x.word = p ++ (S.dom f).toList ++ q) (hy : y.word = p ++ (S.cod f).toList ++ q) :
    Quiver.Path x y :=
  Quiver.Hom.toPath (V := S.Boundary) (Layer.mk p f q hx hy)

/-- Adding the wires `w` below every layer.
See more: Selinger, A survey of graphical languages for monoidal categories, Table 2.
Catalogue: qt-not-string-diagram-calculus-for-monoidal-categories-2. -/
def whiskerLeftLayer (w : List S.Obj) : S.Boundary ⥤q S.Boundary where
  obj x := ⟨w ++ x.word⟩
  map l := ⟨w ++ l.below, l.box, l.above, by simp [l.src], by simp [l.tgt]⟩

/-- Adding the wires `w` above every layer.
See more: Selinger, A survey of graphical languages for monoidal categories, Table 2.
Catalogue: qt-not-string-diagram-calculus-for-monoidal-categories-2. -/
def whiskerRightLayer (w : List S.Obj) : S.Boundary ⥤q S.Boundary where
  obj x := ⟨x.word ++ w⟩
  map l := ⟨l.below, l.box, l.above ++ w, by simp [l.src], by simp [l.tgt]⟩

variable (S) in
/-- Progressive plane diagrams from `A` to `B`: finite sequences of layers.
Selinger (§3.1, pp. 10–11) gives no formal definition of a diagram; there the diagrams are the
drawings of Table 2. Here a diagram is a finite sequence of layers. Each layer is one box with a
word of wires below it and a word of wires above it (`Boundary`, `Layer`). This is a
combinatorial stand-in for the drawing. This library does not show that every drawing in the
source has such a layered form.
See more: Selinger, A survey of graphical languages for monoidal categories, Table 2.
Catalogue: qt-not-string-diagram-calculus-for-monoidal-categories-2. -/
abbrev Diagram (A B : FreeMonoidalCategory S.Obj) : Type u :=
  Quiver.Path (⟨A.toList⟩ : S.Boundary) ⟨B.toList⟩

/-- One *interchange move* in a context `a`, `c`: box `f` below box `g`, wires `m` between.
See more: Selinger, A survey of graphical languages for monoidal categories, Table 2.
Catalogue: qt-not-string-diagram-calculus-for-monoidal-categories-2. -/
inductive Interchange : {x y : S.Boundary} → Quiver.Path x y → Quiver.Path x y → Prop
  | swap {x y : S.Boundary} (p m q : List S.Obj) (f g : S.Hom)
      (a : Quiver.Path x ⟨p ++ (S.dom f).toList ++ m ++ (S.dom g).toList ++ q⟩)
      (c : Quiver.Path ⟨p ++ (S.cod f).toList ++ m ++ (S.cod g).toList ++ q⟩ y) :
      Interchange
        (a.comp (((layer _ ⟨p ++ (S.cod f).toList ++ m ++ (S.dom g).toList ++ q⟩
          p f (m ++ (S.dom g).toList ++ q) (by simp) (by simp)).comp
          (layer _ _ (p ++ (S.cod f).toList ++ m) g q (by simp) (by simp))).comp c))
        (a.comp (((layer _ ⟨p ++ (S.dom f).toList ++ m ++ (S.cod g).toList ++ q⟩
          (p ++ (S.dom f).toList ++ m) g q (by simp) (by simp)).comp
          (layer _ _ p f (m ++ (S.cod g).toList ++ q) (by simp) (by simp))).comp c))

/-- The diagram of a term: boxes are layers, `t ⊗ u` stacks `u` above `t`, `α, λ, ρ` are bare.
See more: Selinger, A survey of graphical languages for monoidal categories, Table 2.
Catalogue: qt-not-string-diagram-calculus-for-monoidal-categories-2. -/
def Term.draw : {A B : FreeMonoidalCategory S.Obj} → S.Term A B → S.Diagram A B
  | _, _, .gen f => layer _ _ [] f [] (by simp) (by simp)
  | _, _, .id _ => Quiver.Path.nil
  | _, _, .comp t u => Quiver.Path.comp (draw t) (draw u)
  | _, _, @Term.tensor _ _ B C _ t u => ((whiskerRightLayer C.toList).mapPath (draw t)).comp
      ((whiskerLeftLayer B.toList).mapPath (draw u))
  | _, _, .α_hom A B C => .cast rfl (congrArg Boundary.mk (List.append_assoc _ _ _)) .nil
  | _, _, .α_inv A B C => .cast rfl (congrArg Boundary.mk (List.append_assoc _ _ _).symm) .nil
  | _, _, .l_hom A => .cast rfl (congrArg Boundary.mk (List.nil_append _)) .nil
  | _, _, .l_inv A => .cast rfl (congrArg Boundary.mk (List.nil_append _).symm) .nil
  | _, _, .ρ_hom A => .cast rfl (congrArg Boundary.mk (List.append_nil _)) .nil
  | _, _, .ρ_inv A => .cast rfl (congrArg Boundary.mk (List.append_nil _).symm) .nil

/-- Terms *equal by the monoidal axioms*: equal in every monoidal category (`Type u`-homs).
See more: Selinger, A survey of graphical languages for monoidal categories, §3.1, unnumbered.
Catalogue: qt-not-string-diagram-calculus-for-monoidal-categories-2. -/
def Term.MonoidalEq {A B : FreeMonoidalCategory S.Obj} (t t' : S.Term A B) : Prop :=
  ∀ (C : Type (u + 1)) [Category.{u} C] [MonoidalCategory C] (i : S.Interpretation C),
    t.eval i = t'.eval i

variable (S) in
/-- The calculus of monoidal categories: terms up to the axioms, diagrams up to planar isotopy.
The relation on diagrams differs from the source's. The source (§3.1, p. 11) identifies diagrams
up to planar isotopy of their drawings. Here `isotopic` is the equivalence relation generated by
the moves `Interchange` on sequences of layers, and no continuous motion is declared. This
library does not show that two layered sequences are related by interchange moves exactly when
their drawings are planar isotopic in the source's sense.
See more: Selinger, A survey of graphical languages for monoidal categories, Table 2.
Catalogue: qt-not-string-diagram-calculus-for-monoidal-categories-2. -/
def graphicalCalculus : GraphicalCalculus S.Term S.Diagram where
  provable _ _ := ⟨Term.MonoidalEq, ⟨fun _ _ _ _ _ => rfl, fun h C _ _ i => (h C i).symm,
    fun h h' C _ _ i => (h C i).trans (h' C i)⟩⟩
  isotopic _ _ := Relation.EqvGen.setoid Interchange
  draw := Term.draw

end MonoidalSignature

end CategoryTheory
