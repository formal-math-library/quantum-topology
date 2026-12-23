/-
The evaluation of coloured graphs on the sphere in a spherical fusion category.
-/
import Canon.CategoryTheory.Monoidal.Spherical.PlanarCalculus
import Canon.Lemmas.Pivotal.DualFamily
import Canon.Lemmas.PrTensor.CenterAction
import Canon.TensorCat.SphericalFusion
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The evaluation of coloured graphs on the sphere

A coloured oriented graph on the sphere becomes, when a point off it is removed, a coloured
graph in the plane: circular coupons at the vertices, joined by oriented strands.  Cut into
layers, such a graph is a diagram of the planar calculus of a pivotal category, and so it
denotes an endomorphism of the unit object, a scalar in a fusion category.  When the category
is spherical the scalar depends only on the graph in the sphere: it is not changed by isotopies
of the plane, by another first edge at a vertex, or by the passage of a strand over the removed
point.

A graph may also have arcs coloured by objects of the Drinfeld centre.  The arcs pass under the
edges, and a crossing is read as the half-braiding.

An end of a strand in a row is a pair of a colour and a truth value: the strand runs up when
the truth value is true and down when it is false.  The drawings depend on a family of further
pieces, signed coupons, besides the vertices and the turning points: none for graphs, and the
crossings for graphs with arcs.

## Main definitions

* `CategoryTheory.PivotalCategoryB.ColoredSphereGraph`: the coloured graphs on the sphere.
* `CategoryTheory.PivotalCategoryB.reshetikhinTuraev`: their evaluation.
* `CategoryTheory.PivotalCategoryB.ColoredSphereGraphWithArcs`: the graphs with arcs.
* `CategoryTheory.PivotalCategoryB.reshetikhinTuraevWithArcs`: their evaluation.

## Main results

* `CategoryTheory.PivotalCategoryB.denote_eq_of_sphereMove`,
  `CategoryTheory.PivotalCategoryB.denote_eq_of_arcMove`: a move of a drawing on the sphere does
  not change the morphism that it denotes, when the category is spherical.
-/

namespace CategoryTheory.PivotalCategoryB

open MonoidalCategory StringDiagram

universe w t v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}

/-- The object at an end of a strand with the colour `obj x`: that object when the strand runs
up and its dual when the strand runs down. -/
abbrev signedEnd (obj : L → C) (e : L × Bool) : C :=
  bif e.2 then obj e.1 else (obj e.1)ᘁ

/-- The objects at the ends of a row. -/
abbrev endRow (obj : L → C) (a : List (L × Bool)) : List C :=
  a.map (signedEnd obj)

/-- A coupon with oriented strands: the ends below and above it and the morphism between
their objects. -/
abbrev SignedCoupon (obj : L → C) : Type max t v :=
  Σ a : List (L × Bool) × List (L × Bool), (rowObj (endRow obj a.1) ⟶ rowObj (endRow obj a.2))

/-- The pieces of a drawing, as a sum of three types: the vertices, each with its ends, clockwise,
true for an edge that leaves the vertex, and with its vector in their multiplicity space; the
turning points, named by the colour of the strand, by the direction of its left end and by true
for a highest point and false for a lowest one; and the further pieces `X`. -/
abbrev DrawingPiece (obj : L → C) (X : Type w) : Type max t v w :=
  (Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) ⊕ (L × Bool × Bool) ⊕ X

section Drawing

variable {obj : L → C} {X : Type w} (K : X → SignedCoupon obj)

/-- The ends below a piece. -/
def pieceDom : DrawingPiece obj X → List (L × Bool) :=
  Sum.elim (fun _ => []) (Sum.elim
    (fun t => bif t.2.2 then [(t.1, t.2.1), (t.1, !t.2.1)] else []) fun x => (K x).1.1)

/-- The ends above a piece. -/
def pieceCod : DrawingPiece obj X → List (L × Bool) :=
  Sum.elim (fun φ => φ.1) (Sum.elim
    (fun t => bif t.2.2 then [] else [(t.1, t.2.1), (t.1, !t.2.1)]) fun x => (K x).1.2)

/-- A piece in the planar calculus: a vertex is a circular coupon, the turning points are the
caps and the cups of the duality and of the pivotal structure, and a further piece is a
rectangular coupon. -/
def toPlanarPiece : DrawingPiece obj X → PlanarPiece C :=
  Sum.elim (fun φ => .circ (endRow obj φ.1) φ.2) (Sum.elim
    (fun t => bif t.2.2 then (bif t.2.1 then .pivotalCap (obj t.1) else .cap (obj t.1))
      else (bif t.2.1 then .cup (obj t.1) else .pivotalCup (obj t.1)))
    fun x => .coupon (endRow obj (K x).1.1) (endRow obj (K x).1.2) (K x).2)

/-- The ends below a piece agree with those of its piece of the planar calculus. -/
theorem dom_toPlanarPiece : ∀ x, (toPlanarPiece K x).dom = endRow obj (pieceDom K x)
  | .inl _ => rfl
  | .inr (.inl (_, true, true)) => rfl
  | .inr (.inl (_, false, true)) => rfl
  | .inr (.inl (_, true, false)) => rfl
  | .inr (.inl (_, false, false)) => rfl
  | .inr (.inr _) => rfl

/-- The ends above a piece agree with those of its piece of the planar calculus. -/
theorem cod_toPlanarPiece : ∀ x, (toPlanarPiece K x).cod = endRow obj (pieceCod K x)
  | .inl _ => rfl
  | .inr (.inl (_, true, true)) => rfl
  | .inr (.inl (_, false, true)) => rfl
  | .inr (.inl (_, true, false)) => rfl
  | .inr (.inl (_, false, false)) => rfl
  | .inr (.inr _) => rfl

/-- The category of the diagrams cut into layers. -/
abbrev Drawings : Type t :=
  Paths (Rows (pieceDom K) (pieceCod K))

/-- A row of ends, as an object of the category of diagrams. -/
def drawingRow (a : List (L × Bool)) : Drawings K :=
  a

/-- The diagram of one piece between vertical strands. -/
def drawingLayer (p : List (L × Bool)) (x : DrawingPiece obj X) (q a b : List (L × Bool))
    (ha : p ++ (pieceDom K x ++ q) = a) (hb : p ++ (pieceCod K x ++ q) = b) :
    drawingRow K a ⟶ drawingRow K b :=
  Quiver.Hom.toPath ⟨(p, x, q), ha, hb⟩

/-- A diagram as a diagram of the planar calculus. -/
def flattenDrawing :
    Drawings K ⥤ Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod) :=
  Paths.lift
    { obj := fun (a : List (L × Bool)) => endRow obj a
      map := fun {a b} l => Quiver.Hom.toPath
        ⟨(endRow obj l.1.1, toPlanarPiece K l.1.2.1, endRow obj l.1.2.2),
          by rw [dom_toPlanarPiece, ← List.map_append, ← List.map_append, l.2.1],
          by rw [cod_toPlanarPiece, ← List.map_append, ← List.map_append, l.2.2]⟩ }

/-- A further piece alone. -/
def pieceLayer (x : X) : drawingRow K (K x).1.1 ⟶ drawingRow K (K x).1.2 :=
  drawingLayer K [] (.inr (.inr x)) [] _ _ (List.append_nil _) (List.append_nil _)

/-- A vertex alone. -/
def vertexLayer (a : List (L × Bool)) (φ : 𝟙_ C ⟶ rowObj (endRow obj a)) :
    drawingRow K [] ⟶ drawingRow K a :=
  drawingLayer K [] (.inl ⟨a, φ⟩) [] [] a rfl (List.append_nil a)

/-- A lowest point of a strand whose end on the left is `(x, b)`. -/
def cupRight (x : L) (b : Bool) : drawingRow K [] ⟶ drawingRow K [(x, b), (x, !b)] :=
  drawingLayer K [] (.inr (.inl (x, b, false))) [] [] _ rfl rfl

/-- A lowest point of a strand whose end on the right is `(x, b)`. -/
def cupLeft (x : L) (b : Bool) : drawingRow K [] ⟶ drawingRow K [(x, !b), (x, b)] :=
  drawingLayer K [] (.inr (.inl (x, !b, false))) [] [] _ rfl (by cases b <;> rfl)

/-- A highest point of a strand whose end on the left is `(x, b)`. -/
def capRight (x : L) (b : Bool) : drawingRow K [(x, b), (x, !b)] ⟶ drawingRow K [] :=
  drawingLayer K [] (.inr (.inl (x, b, true))) [] _ [] rfl rfl

/-- A highest point of a strand whose end on the right is `(x, b)`. -/
def capLeft (x : L) (b : Bool) : drawingRow K [(x, !b), (x, b)] ⟶ drawingRow K [] :=
  drawingLayer K [] (.inr (.inl (x, !b, true))) [] _ [] (by cases b <;> rfl) rfl

/-- A diagram from one strand to itself, closed on the right. -/
def closeRight (x : L) (b : Bool) (d : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]) :
    drawingRow K [] ⟶ drawingRow K [] :=
  cupRight K x b ≫ (rightStrands [(x, !b)]).map d ≫ capRight K x b

/-- A diagram from one strand to itself, closed on the left. -/
def closeLeft (x : L) (b : Bool) (d : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]) :
    drawingRow K [] ⟶ drawingRow K [] :=
  cupLeft K x b ≫ (leftStrands [(x, !b)]).map d ≫ capLeft K x b

/-- A vertex with its first edge `(x, b)` carried round below it to the last place. -/
def bendVertex (x : L) (b : Bool) (l : List (L × Bool))
    (φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))) :
    drawingRow K [] ⟶ drawingRow K (l ++ [(x, b)]) :=
  cupLeft K x b ≫
    (leftStrands [(x, !b)]).map ((rightStrands [(x, b)]).map (vertexLayer K ((x, b) :: l) φ)) ≫
    (rightStrands (l ++ [(x, b)])).map (capLeft K x b)

/-- A two-strand part with the strand `(x, b)` turned over, to the right below it. -/
def turnRight (e : L × Bool) (x : L) (b : Bool)
    (d : drawingRow K [e, (x, b)] ⟶ drawingRow K [(x, b), e]) :
    drawingRow K [(x, !b), e] ⟶ drawingRow K [e, (x, !b)] :=
  (leftStrands [(x, !b), e]).map (cupRight K x b) ≫
    (leftStrands [(x, !b)]).map ((rightStrands [(x, !b)]).map d) ≫
    (rightStrands [e, (x, !b)]).map (capLeft K x b)

/-- A two-strand part with the strand `(x, b)` turned over, to the left below it. -/
def turnLeft (e : L × Bool) (x : L) (b : Bool)
    (d : drawingRow K [(x, b), e] ⟶ drawingRow K [e, (x, b)]) :
    drawingRow K [e, (x, !b)] ⟶ drawingRow K [(x, !b), e] :=
  (rightStrands [e, (x, !b)]).map (cupLeft K x b) ≫
    (leftStrands [(x, !b)]).map ((rightStrands [(x, !b)]).map d) ≫
    (leftStrands [(x, !b), e]).map (capRight K x b)

variable [PivotalCategoryB C]

/-- The morphism that a diagram denotes in the planar calculus. -/
abbrev denote : Drawings K ⥤ C :=
  flattenDrawing K ⋙ StringDiagram.value PlanarPiece.value

/-- Two closed diagrams differ only in a part, where one has `d` and the other `d'`. -/
def DifferBy (D D' : drawingRow K [] ⟶ drawingRow K []) {a b : List (L × Bool)}
    (d d' : drawingRow K a ⟶ drawingRow K b) : Prop :=
  ∃ (p q : List (L × Bool)) (pre : drawingRow K [] ⟶ drawingRow K (p ++ (a ++ q)))
    (post : drawingRow K (p ++ (b ++ q)) ⟶ drawingRow K []),
    D = pre ≫ (leftStrands p).map ((rightStrands q).map d) ≫ post ∧
      D' = pre ≫ (leftStrands p).map ((rightStrands q).map d') ≫ post

/-- The moves between the drawings of one graph on the sphere: in some part of a drawing two
pieces side by side exchange their heights, or a zigzag of a strand is straightened (the
isotopies of the plane), or a vertex is read from another first edge, its vector being the
morphism of the vertex with its first edge bent round; or a strand passes over the removed
point. -/
def SphereMove (D D' : drawingRow K [] ⟶ drawingRow K []) : Prop :=
  (∃ (a a' c c' : List (L × Bool)) (d : drawingRow K a ⟶ drawingRow K a')
      (e : drawingRow K c ⟶ drawingRow K c'),
    DifferBy K D D' (a := a ++ c) (b := a' ++ c')
      ((rightStrands c).map d ≫ (leftStrands a').map e)
      ((leftStrands a).map e ≫ (rightStrands c').map d)) ∨
  (∃ (x : L) (b : Bool),
    DifferBy K D D' (a := [(x, b)]) (b := [(x, b)])
      ((rightStrands [(x, b)]).map (cupRight K x b) ≫ (leftStrands [(x, b)]).map (capLeft K x b))
      (𝟙 _)) ∨
  (∃ (x : L) (b : Bool),
    DifferBy K D D' (a := [(x, b)]) (b := [(x, b)])
      ((leftStrands [(x, b)]).map (cupLeft K x b) ≫ (rightStrands [(x, b)]).map (capRight K x b))
      (𝟙 _)) ∨
  (∃ (x : L) (b : Bool) (l : List (L × Bool))
      (φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))),
    DifferBy K D D' (bendVertex K x b l φ)
      (vertexLayer K (l ++ [(x, b)]) ((denote K).map (bendVertex K x b l φ)))) ∨
  (∃ (x : L) (b : Bool) (d : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]),
    D = cupRight K x b ≫ (rightStrands [(x, !b)]).map d ≫ capRight K x b ∧
      D' = cupLeft K x b ≫ (leftStrands [(x, !b)]).map d ≫ capLeft K x b)

end Drawing

/-! ### Invariance -/

section Invariance

variable {obj : L → C} {X : Type w} {K : X → SignedCoupon obj}

private theorem planarLayer_eq {p p' : List C} {x : PlanarPiece C} {q q' a a' b b' : List C}
    (hp : p = p') (hq : q = q') (ha' : a = a') (hb' : b = b')
    (ha : p ++ (x.dom ++ q) = a) (hb : p ++ (x.cod ++ q) = b) :
    planarLayer p x q a b ha hb = eqToHom (congrArg planarRow ha') ≫
      planarLayer p' x q' a' b' (by rw [← hp, ← hq, ← ha', ha]) (by rw [← hp, ← hq, ← hb', hb]) ≫
      eqToHom (congrArg planarRow hb'.symm) := by
  subst hp hq ha' hb'
  simp

/-- Strands on the left of a drawing are strands on the left of its planar diagram. -/
theorem leftStrands_comp_flattenDrawing (p : List (L × Bool)) :
    leftStrands p ⋙ flattenDrawing K = flattenDrawing K ⋙ leftStrands (endRow obj p) := by
  refine Paths.ext_functor (funext fun a => ?_) fun a b l => ?_
  · exact List.map_append
  · refine planarLayer_eq List.map_append rfl List.map_append List.map_append ?_ ?_
    · rw [dom_toPlanarPiece, ← List.map_append, ← List.map_append]
      exact congrArg _ (leftStrandsHom p l).2.1
    · rw [cod_toPlanarPiece, ← List.map_append, ← List.map_append]
      exact congrArg _ (leftStrandsHom p l).2.2

/-- Strands on the right of a drawing are strands on the right of its planar diagram. -/
theorem rightStrands_comp_flattenDrawing (q : List (L × Bool)) :
    rightStrands q ⋙ flattenDrawing K = flattenDrawing K ⋙ rightStrands (endRow obj q) := by
  refine Paths.ext_functor (funext fun a => ?_) fun a b l => ?_
  · exact List.map_append
  · refine planarLayer_eq rfl List.map_append List.map_append List.map_append ?_ ?_
    · rw [dom_toPlanarPiece, ← List.map_append, ← List.map_append]
      exact congrArg _ (rightStrandsHom q l).2.1
    · rw [cod_toPlanarPiece, ← List.map_append, ← List.map_append]
      exact congrArg _ (rightStrandsHom q l).2.2

variable [PivotalCategoryB C]

/-- The object of a row with strands on its left. -/
def leftObjIso (p : List (L × Bool)) (a : Drawings K) :
    (denote K).obj ((leftStrands p).obj a) ≅ rowObj (endRow obj p) ⊗ (denote K).obj a :=
  eqToIso (congrArg rowObj (Functor.congr_obj (leftStrands_comp_flattenDrawing p) a)) ≪≫
    rowAppend (endRow obj p) ((flattenDrawing K).obj a)

/-- The object of a row with strands on its right. -/
def rightObjIso (q : List (L × Bool)) (a : Drawings K) :
    (denote K).obj ((rightStrands q).obj a) ≅ (denote K).obj a ⊗ rowObj (endRow obj q) :=
  eqToIso (congrArg rowObj (Functor.congr_obj (rightStrands_comp_flattenDrawing q) a)) ≪≫
    rowAppend ((flattenDrawing K).obj a) (endRow obj q)

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
private theorem conj_eqToHom {A A' B B' P Q : C} (h : A = A') (h' : B = B') (i : A' ≅ P)
    (j : B' ≅ Q) (f : P ⟶ Q) :
    eqToHom h ≫ (i.hom ≫ f ≫ j.inv) ≫ eqToHom h'.symm =
      (eqToIso h ≪≫ i).hom ≫ f ≫ (eqToIso h' ≪≫ j).inv := by
  subst h h'
  simp

/-- The morphism denoted by a diagram with the strands `p` on its left. -/
theorem denote_map_leftStrands (p : List (L × Bool)) {a b : Drawings K} (d : a ⟶ b) :
    (denote K).map ((leftStrands p).map d) =
      (leftObjIso p a).hom ≫ rowObj (endRow obj p) ◁ (denote K).map d ≫
        (leftObjIso p b).inv := by
  have h := Functor.congr_hom (leftStrands_comp_flattenDrawing (K := K) p) d
  refine (congrArg (StringDiagram.value PlanarPiece.value).map h).trans ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact (congrArg (fun t => _ ≫ t ≫ _) (value_map_leftStrands _ _ _)).trans
    (conj_eqToHom _ (congrArg rowObj
      (Functor.congr_obj (leftStrands_comp_flattenDrawing p) b)) _ _ _)

/-- The morphism denoted by a diagram with the strands `q` on its right. -/
theorem denote_map_rightStrands (q : List (L × Bool)) {a b : Drawings K} (d : a ⟶ b) :
    (denote K).map ((rightStrands q).map d) =
      (rightObjIso q a).hom ≫ (denote K).map d ▷ rowObj (endRow obj q) ≫
        (rightObjIso q b).inv := by
  have h := Functor.congr_hom (rightStrands_comp_flattenDrawing (K := K) q) d
  refine (congrArg (StringDiagram.value PlanarPiece.value).map h).trans ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact (congrArg (fun t => _ ≫ t ≫ _) (value_map_rightStrands _ _ _)).trans
    (conj_eqToHom _ (congrArg rowObj
      (Functor.congr_obj (rightStrands_comp_flattenDrawing q) b)) _ _ _)

/-- A part of a diagram may be replaced by one that denotes the same morphism. -/
theorem denote_eq_of_differBy {D D' : drawingRow K [] ⟶ drawingRow K []}
    {a b : List (L × Bool)} {d d' : drawingRow K a ⟶ drawingRow K b} (hD : DifferBy K D D' d d')
    (h : (denote K).map d = (denote K).map d') : (denote K).map D = (denote K).map D' := by
  obtain ⟨p, q, pre, post, rfl, rfl⟩ := hD
  have hr : (denote K).map ((rightStrands q).map d) = (denote K).map ((rightStrands q).map d') :=
    (denote_map_rightStrands q d).trans
      ((congrArg (fun t => _ ≫ t ▷ _ ≫ _) h).trans (denote_map_rightStrands q d').symm)
  have hl : ∀ {x y : List (L × Bool)} {g g' : drawingRow K x ⟶ drawingRow K y},
      (denote K).map g = (denote K).map g' →
        (denote K).map ((leftStrands p).map g) = (denote K).map ((leftStrands p).map g') :=
    fun {x y g g'} hg => (denote_map_leftStrands p g).trans
      ((congrArg (fun t => _ ≫ _ ◁ t ≫ _) hg).trans (denote_map_leftStrands p g').symm)
  refine ((denote K).map_comp _ _).trans (Eq.trans ?_ ((denote K).map_comp _ _).symm)
  refine congrArg ((denote K).map pre ≫ ·) ?_
  exact ((denote K).map_comp _ _).trans
    ((congrArg (· ≫ (denote K).map post) (hl hr)).trans ((denote K).map_comp _ _).symm)

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem exchange_conj {A A' B B' S S' : C} {i₁ : S ≅ A ⊗ B} {T T' : C} (i₂ : T ≅ A' ⊗ B)
    (i₃ : T' ≅ A ⊗ B') (i₄ : S' ≅ A' ⊗ B') (f : A ⟶ A') (g : B ⟶ B') (j₁ : S ≅ A ⊗ B)
    (j₂ : T ≅ A' ⊗ B) (j₃ : T' ≅ A ⊗ B') (j₄ : S' ≅ A' ⊗ B') (h₁ : j₁ = i₁) (h₂ : j₂ = i₂)
    (h₃ : j₃ = i₃) (h₄ : j₄ = i₄) :
    (i₁.hom ≫ f ▷ B ≫ i₂.inv) ≫ j₂.hom ≫ A' ◁ g ≫ j₄.inv =
      (j₁.hom ≫ A ◁ g ≫ j₃.inv) ≫ i₃.hom ≫ f ▷ B' ≫ i₄.inv := by
  subst h₁ h₂ h₃ h₄
  simp [whisker_exchange_assoc]

/-- The exchange of heights does not change the morphism. -/
theorem denote_map_exchange {a a' c c' : List (L × Bool)}
    (d : drawingRow K a ⟶ drawingRow K a') (e : drawingRow K c ⟶ drawingRow K c') :
    (denote K).map ((rightStrands c).map d ≫ (leftStrands a').map e :
        drawingRow K (a ++ c) ⟶ drawingRow K (a' ++ c')) =
      (denote K).map ((leftStrands a).map e ≫ (rightStrands c').map d :
        drawingRow K (a ++ c) ⟶ drawingRow K (a' ++ c')) := by
  refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (denote_map_rightStrands c d)
    (denote_map_leftStrands a' e))).trans ?_
  refine Eq.trans ?_ ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
    (denote_map_leftStrands a e) (denote_map_rightStrands c' d))).symm
  exact exchange_conj _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem vertex_aux {A T : C} (φ : 𝟙_ C ⟶ A) (r : T ≅ A ⊗ 𝟙_ C) (t : T ⟶ A)
    (w : 𝟙_ C ⟶ 𝟙_ C) (hw : w = 𝟙 _) (h : r.inv ≫ t = (ρ_ A).hom) :
    w ≫ ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ ((λ_ (𝟙_ C)).inv ≫ φ ▷ 𝟙_ C ≫ r.inv) ≫ (λ_ T).hom) ≫ t =
      φ := by
  subst hw
  simp only [id_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp, h]
  rw [rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- A vertex alone denotes its vector. -/
theorem denote_map_vertexLayer (a : List (L × Bool)) (φ : 𝟙_ C ⟶ rowObj (endRow obj a)) :
    (denote K).map (vertexLayer K a φ) = φ := by
  have h := eqToHom_comp_rowAppend_nil (endRow obj a)
  have h' : (rowAppend (endRow obj a) []).inv ≫
      eqToHom (congrArg rowObj (List.append_nil (endRow obj a))) = (ρ_ _).hom := by
    rw [← cancel_epi (eqToHom (congrArg rowObj (List.append_nil (endRow obj a)).symm) ≫
      (rowAppend (endRow obj a) []).hom), Category.assoc, Iso.hom_inv_id_assoc, eqToHom_trans,
      eqToHom_refl, h, Iso.inv_hom_id]
  exact (value_map_toPath _ _).trans (vertex_aux φ _ _ _ rfl h')

/-- The morphism of a cup. -/
theorem denote_map_cupRight_true (x : L) :
    (denote K).map (cupRight K x true) = η_ (obj x) (obj x)ᘁ :=
  value_map_cup (obj x)

/-- The morphism of a cap. -/
theorem denote_map_capRight_true (x : L) :
    (denote K).map (capRight K x true) =
      (pivotalIso (obj x)).hom ▷ (obj x)ᘁ ≫ ε_ (obj x)ᘁ (obj x)ᘁᘁ :=
  value_map_pivotalCap (obj x)

/-- The morphism of a cap. -/
theorem denote_map_capLeft_true (x : L) :
    (denote K).map (capLeft K x true) = ε_ (obj x) (obj x)ᘁ := by
  refine (value_map_planarLayer [] (PlanarPiece.cap (obj x)) []).trans ?_
  simp only [layerValue, PlanarPiece.value, PlanarPiece.cap, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod, List.nil_append, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom,
    whiskerLeftIso_hom]
  monoidal

/-- The morphism of a cup. -/
theorem denote_map_cupLeft_true (x : L) :
    (denote K).map (cupLeft K x true) =
      η_ (obj x)ᘁ (obj x)ᘁᘁ ≫ (obj x)ᘁ ◁ (pivotalIso (obj x)).inv := by
  refine (value_map_planarLayer [] (PlanarPiece.pivotalCup (obj x)) []).trans ?_
  simp only [layerValue, PlanarPiece.value, PlanarPiece.pivotalCup, rowAppend, rowObj,
    PlanarPiece.dom, PlanarPiece.cod, List.nil_append, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv,
    whiskerLeftIso_inv]
  monoidal

/-- The turning points at a strand that runs down are those at a strand that runs up. -/
theorem denote_map_turn_false (x : L) :
    (denote K).map (cupRight K x false) =
        η_ (obj x)ᘁ (obj x)ᘁᘁ ≫ (obj x)ᘁ ◁ (pivotalIso (obj x)).inv ∧
      (denote K).map (capLeft K x false) =
        (pivotalIso (obj x)).hom ▷ (obj x)ᘁ ≫ ε_ (obj x)ᘁ (obj x)ᘁᘁ ∧
      (denote K).map (cupLeft K x false) = η_ (obj x) (obj x)ᘁ ∧
      (denote K).map (capRight K x false) = ε_ (obj x) (obj x)ᘁ :=
  ⟨denote_map_cupLeft_true x, denote_map_capRight_true x, denote_map_cupRight_true x,
    denote_map_capLeft_true x⟩

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem zig_conj {V W S : C} (η' : 𝟙_ C ⟶ V ⊗ W) (ε' : W ⊗ V ⟶ 𝟙_ C) (i : S ≅ (V ⊗ W) ⊗ V)
    (j : S ≅ V ⊗ (W ⊗ V)) (e : V ≅ 𝟙_ C ⊗ V) (e' : V ≅ V ⊗ 𝟙_ C)
    (hij : i.inv ≫ j.hom = (α_ V W V).hom) (he : e = (λ_ V).symm) (he' : e' = (ρ_ V).symm)
    (h : η' ▷ V ≫ (α_ V W V).hom ≫ V ◁ ε' = (λ_ V).hom ≫ (ρ_ V).inv) :
    (e.hom ≫ η' ▷ V ≫ i.inv) ≫ j.hom ≫ V ◁ ε' ≫ e'.inv = 𝟙 V := by
  subst he he'
  simp [reassoc_of% hij, reassoc_of% h]

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem zag_conj {V W S : C} (η' : 𝟙_ C ⟶ W ⊗ V) (ε' : V ⊗ W ⟶ 𝟙_ C) (i : S ≅ V ⊗ (W ⊗ V))
    (j : S ≅ (V ⊗ W) ⊗ V) (e : V ≅ V ⊗ 𝟙_ C) (e' : V ≅ 𝟙_ C ⊗ V)
    (hij : i.inv ≫ j.hom = (α_ V W V).inv) (he : e = (ρ_ V).symm) (he' : e' = (λ_ V).symm)
    (h : V ◁ η' ≫ (α_ V W V).inv ≫ ε' ▷ V = (ρ_ V).hom ≫ (λ_ V).inv) :
    (e.hom ≫ V ◁ η' ≫ i.inv) ≫ j.hom ≫ ε' ▷ V ≫ e'.inv = 𝟙 V := by
  subst he he'
  simp [reassoc_of% hij, reassoc_of% h]

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem zig_assoc (V W Z : C) :
    (((α_ V W Z).hom ≫ V ◁ 𝟙 (W ⊗ Z)) ≫ 𝟙 (V ⊗ W ⊗ Z)) ≫ 𝟙 _ ≫ 𝟙 (V ⊗ W ⊗ Z) = (α_ V W Z).hom := by
  simp

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem zag_assoc (V W Z : C) :
    (𝟙 (V ⊗ W ⊗ Z) ≫ 𝟙 _) ≫ 𝟙 _ ≫ (V ◁ 𝟙 (W ⊗ Z) ≫ (α_ V W Z).inv) = (α_ V W Z).inv := by
  simp

/-- A zigzag denotes the identity. -/
theorem denote_map_zigzag (x : L) (b : Bool) :
    (denote K).map ((rightStrands [(x, b)]).map (cupRight K x b) ≫
        (leftStrands [(x, b)]).map (capLeft K x b) :
      drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]) = 𝟙 (signedEnd obj (x, b)) := by
  let : ExactPairing (obj x)ᘁ (obj x) := leftDualPairing (obj x)
  cases b
  · refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
      ((denote_map_rightStrands [(x, false)] _).trans
        (congrArg (fun t => _ ≫ t ▷ _ ≫ _) (denote_map_turn_false (K := K) x).1))
      ((denote_map_leftStrands [(x, false)] _).trans
        (congrArg (fun t => _ ≫ _ ◁ t ≫ _) (denote_map_turn_false (K := K) x).2.1)))).trans ?_
    refine zig_conj _ _ _ _ _ _ ?_ (Iso.ext (Category.id_comp _))
      (Iso.ext (Category.id_comp _))
      (ExactPairing.evaluation_coevaluation (obj x)ᘁ (obj x))
    exact zig_assoc _ _ _
  · refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
      ((denote_map_rightStrands [(x, true)] _).trans
        (congrArg (fun t => _ ≫ t ▷ _ ≫ _) (denote_map_cupRight_true (K := K) x)))
      ((denote_map_leftStrands [(x, true)] _).trans
        (congrArg (fun t => _ ≫ _ ◁ t ≫ _) (denote_map_capLeft_true (K := K) x))))).trans ?_
    refine zig_conj _ _ _ _ _ _ ?_ (Iso.ext (Category.id_comp _))
      (Iso.ext (Category.id_comp _))
      (ExactPairing.evaluation_coevaluation (obj x) (obj x)ᘁ)
    exact zig_assoc _ _ _

/-- The other zigzag denotes the identity. -/
theorem denote_map_zagzig (x : L) (b : Bool) :
    (denote K).map ((leftStrands [(x, b)]).map (cupLeft K x b) ≫
        (rightStrands [(x, b)]).map (capRight K x b) :
      drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]) = 𝟙 (signedEnd obj (x, b)) := by
  let : ExactPairing (obj x)ᘁ (obj x) := leftDualPairing (obj x)
  cases b
  · refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
      ((denote_map_leftStrands [(x, false)] _).trans
        (congrArg (fun t => _ ≫ _ ◁ t ≫ _) (denote_map_turn_false (K := K) x).2.2.1))
      ((denote_map_rightStrands [(x, false)] _).trans
        (congrArg (fun t => _ ≫ t ▷ _ ≫ _) (denote_map_turn_false (K := K) x).2.2.2)))).trans ?_
    refine zag_conj _ _ _ _ _ _ ?_ (Iso.ext (Category.id_comp _))
      (Iso.ext (Category.id_comp _))
      (ExactPairing.coevaluation_evaluation (obj x) (obj x)ᘁ)
    exact zag_assoc _ _ _
  · refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
      ((denote_map_leftStrands [(x, true)] _).trans
        (congrArg (fun t => _ ≫ _ ◁ t ≫ _) (denote_map_cupLeft_true (K := K) x)))
      ((denote_map_rightStrands [(x, true)] _).trans
        (congrArg (fun t => _ ≫ t ▷ _ ≫ _) (denote_map_capRight_true (K := K) x))))).trans ?_
    refine zag_conj _ _ _ _ _ _ ?_ (Iso.ext (Category.id_comp _))
      (Iso.ext (Category.id_comp _))
      (ExactPairing.coevaluation_evaluation (obj x)ᘁ (obj x))
    exact zag_assoc _ _ _

/-- An endomorphism of a dual object, closed on the two sides, gives the two traces of the
endomorphism of which it is the dual. -/
theorem exists_trace_dual (V : C) (g : Vᘁ ⟶ Vᘁ) : ∃ f : V ⟶ V,
    (η_ Vᘁ Vᘁᘁ ≫ Vᘁ ◁ (pivotalIso V).inv) ≫ g ▷ V ≫ ε_ V Vᘁ = leftTrace f ∧
      η_ V Vᘁ ≫ V ◁ g ≫ ((pivotalIso V).hom ▷ Vᘁ ≫ ε_ Vᘁ Vᘁᘁ) = rightTrace f := by
  obtain ⟨f, hf⟩ := (Pivotal.rightMateEquiv V Vᘁ V Vᘁ).surjective g
  have hr : Pivotal.rightMate V Vᘁ V Vᘁ f = g := hf
  let : ExactPairing Vᘁ V := leftDualPairing V
  have hl : Pivotal.leftMate V Vᘁ V Vᘁ f = g := (matesAgree f).symm.trans hr
  refine ⟨f, ?_, ?_⟩
  · rw [← hr, Pivotal.rightMate_evaluation, leftTrace_eq, Pivotal.leftTrace,
      leftDualPairing_coevaluation]
  · rw [← hl, ← leftDualPairing_evaluation, Pivotal.leftMate_evaluation, rightTrace_eq,
      Pivotal.rightTrace]

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
private theorem close_aux {Z A : C} (a : Z ⟶ A) (M : A ⟶ A) (b : A ⟶ Z) (i i' : A ≅ A)
    (hi : i = Iso.refl A) (hi' : i' = Iso.refl A) :
    a ≫ (i.hom ≫ M ≫ i'.inv) ≫ b = a ≫ M ≫ b := by
  subst hi hi'
  simp

/-- A diagram closed on the right with the strand running up denotes a right trace. -/
theorem denote_map_closeRight_true (x : L)
    (d : drawingRow K [(x, true)] ⟶ drawingRow K [(x, true)]) :
    (denote K).map (closeRight K x true d) = rightTrace ((denote K).map d : obj x ⟶ obj x) := by
  refine (((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (denote_map_cupRight_true x)
    ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (denote_map_rightStrands _ d)
      (denote_map_capRight_true x))))).trans
    (close_aux _ _ _ _ _ (Iso.ext (Category.id_comp _))
      (Iso.ext (Category.id_comp _)))).trans ?_
  have h : ∀ {A B : C} (p : A ⟶ B) (g : A ⟶ A) (a : 𝟙_ C ⟶ A ⊗ (obj x)ᘁ)
      (b : B ⊗ (obj x)ᘁ ⟶ 𝟙_ C),
      a ≫ g ▷ (obj x)ᘁ ≫ (p ▷ (obj x)ᘁ ≫ b) = a ≫ (g ≫ p) ▷ (obj x)ᘁ ≫ b := by
    intros
    simp
  exact h _ _ _ _

/-- A diagram closed on the left with the strand running up denotes a left trace. -/
theorem denote_map_closeLeft_true (x : L)
    (d : drawingRow K [(x, true)] ⟶ drawingRow K [(x, true)]) :
    (denote K).map (closeLeft K x true d) = leftTrace ((denote K).map d : obj x ⟶ obj x) := by
  refine (((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (denote_map_cupLeft_true x)
    ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (denote_map_leftStrands _ d)
      (denote_map_capLeft_true x))))).trans
    (close_aux _ _ _ _ _ (Iso.ext (Category.id_comp _))
      (Iso.ext (Category.id_comp _)))).trans ?_
  have h : ∀ {W A : C} (p : W ⟶ A) (g : A ⟶ A) (a : 𝟙_ C ⟶ (obj x)ᘁ ⊗ W)
      (b : (obj x)ᘁ ⊗ A ⟶ 𝟙_ C),
      (a ≫ (obj x)ᘁ ◁ p) ≫ (obj x)ᘁ ◁ g ≫ b = a ≫ (obj x)ᘁ ◁ (p ≫ g) ≫ b := by
    intros
    simp
  exact h _ _ _ _

/-- In a spherical category a strand may pass over the removed point. -/
theorem denote_map_closeRight_eq_closeLeft [IsSpherical C] (x : L) (b : Bool)
    (d : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]) :
    (denote K).map (closeRight K x b d) = (denote K).map (closeLeft K x b d) := by
  cases b
  · obtain ⟨f, h₁, h₂⟩ := exists_trace_dual (obj x) ((denote K).map d)
    refine (((Functor.map_comp _ _ _).trans
      (congrArg₂ (· ≫ ·) (denote_map_turn_false (K := K) x).1
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (denote_map_rightStrands _ d)
        (denote_map_turn_false (K := K) x).2.2.2)))).trans
      ((close_aux _ _ _ _ _ (Iso.ext (Category.id_comp _))
        (Iso.ext (Category.id_comp _))).trans h₁)).trans ?_
    refine Eq.trans (IsSpherical.leftTrace_eq_rightTrace f) (Eq.symm ?_)
    exact ((Functor.map_comp _ _ _).trans
      (congrArg₂ (· ≫ ·) (denote_map_turn_false (K := K) x).2.2.1
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (denote_map_leftStrands _ d)
        (denote_map_turn_false (K := K) x).2.1)))).trans
      ((close_aux _ _ _ _ _ (Iso.ext (Category.id_comp _))
        (Iso.ext (Category.id_comp _))).trans h₂)
  · exact (denote_map_closeRight_true x d).trans
      ((IsSpherical.leftTrace_eq_rightTrace _).symm.trans (denote_map_closeLeft_true x d).symm)

/-- In a spherical category a move on the sphere does not change the morphism that a drawing
denotes. -/
theorem denote_eq_of_sphereMove [IsSpherical C] {D D' : drawingRow K [] ⟶ drawingRow K []}
    (h : SphereMove K D D') : (denote K).map D = (denote K).map D' := by
  obtain ⟨a, a', c, c', d, e, h⟩ | ⟨x, b, h⟩ | ⟨x, b, h⟩ | ⟨x, b, l, φ, h⟩ |
    ⟨x, b, d, rfl, rfl⟩ := h
  · exact denote_eq_of_differBy h (denote_map_exchange d e)
  · exact denote_eq_of_differBy h ((denote_map_zigzag x b).trans
      ((denote K).map_id (drawingRow K [(x, b)])).symm)
  · exact denote_eq_of_differBy h ((denote_map_zagzig x b).trans
      ((denote K).map_id (drawingRow K [(x, b)])).symm)
  · exact denote_eq_of_differBy h (denote_map_vertexLayer _ _).symm
  · exact denote_map_closeRight_eq_closeLeft x b d

end Invariance

/-! ### Graphs and their evaluations -/

section Graphs

variable (C)

/-- The further pieces of the drawings of graphs: there are none. -/
abbrev graphCoupons : Empty → SignedCoupon (id : C → C) :=
  fun x => x.elim

/-- The object of the colour of a strand of a graph with arcs. -/
abbrev colorObj : C ⊕ Center C → C :=
  Sum.elim id fun Y => Y.1

/-- The crossings of an arc, running up, under an edge, each as a coupon: with the colour `Y`
of the arc, the colour and direction `e` of the edge and, last, true when the arc goes from the
left of the edge to its right, in which case the coupon is the half-braiding of `Y` at the object
of the edge, and false when it goes from the right to the left, where it is the inverse. -/
abbrev crossingCoupons :
    Center C × (C × Bool) × Bool → SignedCoupon (colorObj C) := fun x =>
  bif x.2.2 then ⟨([(.inr x.1, true), (.inl x.2.1.1, x.2.1.2)],
      [(.inl x.2.1.1, x.2.1.2), (.inr x.1, true)]), (x.1.2.β (signedEnd id x.2.1)).hom⟩
    else ⟨([(.inl x.2.1.1, x.2.1.2), (.inr x.1, true)],
      [(.inr x.1, true), (.inl x.2.1.1, x.2.1.2)]), (x.1.2.β (signedEnd id x.2.1)).inv⟩


/-- An arc comes, running up, from the left of an edge to its right, under it. -/
def crossRight (Y : Center C) (V : C) (b : Bool) :
    drawingRow (crossingCoupons C) [(.inr Y, true), (.inl V, b)] ⟶
      drawingRow (crossingCoupons C) [(.inl V, b), (.inr Y, true)] :=
  drawingLayer (crossingCoupons C) [] (.inr (.inr (Y, (V, b), true))) [] _ _ rfl rfl

/-- An arc comes, running up, from the right of an edge to its left, under it. -/
def crossLeft (Y : Center C) (V : C) (b : Bool) :
    drawingRow (crossingCoupons C) [(.inl V, b), (.inr Y, true)] ⟶
      drawingRow (crossingCoupons C) [(.inr Y, true), (.inl V, b)] :=
  drawingLayer (crossingCoupons C) [] (.inr (.inr (Y, (V, b), false))) [] _ _ rfl rfl

variable [PivotalCategoryB C]

/-- The moves between the drawings of one graph with arcs on the sphere: those of `SphereMove`
and two turns of a crossing in the plane.  A turning point of an edge slides through a crossing,
which becomes the other crossing, or a crossing turned to the right by a half turn is turned to
the left instead. -/
def ArcMove (D D' : drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) []) :
    Prop :=
  SphereMove (crossingCoupons C) D D' ∨
  (∃ (Y : Center C) (V : C) (b : Bool),
    DifferBy (crossingCoupons C) D D'
      (turnRight (crossingCoupons C) (.inr Y, true) (.inl V) b
        (pieceLayer (crossingCoupons C) (Y, (V, b), true)))
      (pieceLayer (crossingCoupons C) (Y, (V, !b), false))) ∨
  ∃ (Y : Center C) (V : C),
    DifferBy (crossingCoupons C) D D'
      (turnRight (crossingCoupons C) (.inl V, false) (.inr Y) true
        (turnRight (crossingCoupons C) (.inr Y, true) (.inl V) true
          (pieceLayer (crossingCoupons C) (Y, (V, true), true))))
      (turnLeft (crossingCoupons C) (.inr Y, false) (.inl V) true
        (turnLeft (crossingCoupons C) (.inl V, true) (.inr Y) true
          (pieceLayer (crossingCoupons C) (Y, (V, true), true))))

variable {C}

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem halfBraiding_mate {A B S₁ S₂ T₁ T₂ : C} (Y : Center C)
    (η' : 𝟙_ C ⟶ A ⊗ B) (ε' : B ⊗ A ⟶ 𝟙_ C)
    (h : B ◁ η' ≫ (α_ B A B).inv ≫ ε' ▷ B = (ρ_ B).hom ≫ (λ_ B).inv)
    (i₀ : B ⊗ Y.1 ≅ (B ⊗ Y.1) ⊗ 𝟙_ C) (i₁ : S₁ ≅ (B ⊗ Y.1) ⊗ (A ⊗ B)) (j₁ : S₁ ≅ B ⊗ T₁)
    (k₁ : T₁ ≅ (Y.1 ⊗ A) ⊗ B) (k₂ : T₂ ≅ (A ⊗ Y.1) ⊗ B) (j₂ : S₂ ≅ B ⊗ T₂)
    (l₂ : S₂ ≅ (B ⊗ A) ⊗ (Y.1 ⊗ B)) (l₃ : Y.1 ⊗ B ≅ 𝟙_ C ⊗ (Y.1 ⊗ B))
    (h₀ : i₀.hom = (ρ_ (B ⊗ Y.1)).inv) (h₃ : l₃.inv = (λ_ (Y.1 ⊗ B)).hom)
    (h₁ : i₁.inv ≫ j₁.hom ≫ B ◁ k₁.hom = (α_ B Y.1 (A ⊗ B)).hom ≫ B ◁ (α_ Y.1 A B).inv)
    (h₂ : B ◁ k₂.inv ≫ j₂.inv ≫ l₂.hom = B ◁ (α_ A Y.1 B).hom ≫ (α_ B A (Y.1 ⊗ B)).inv) :
    (i₀.hom ≫ (B ⊗ Y.1) ◁ η' ≫ i₁.inv) ≫
        (j₁.hom ≫ B ◁ (k₁.hom ≫ (Y.2.β A).hom ▷ B ≫ k₂.inv) ≫ j₂.inv) ≫
        l₂.hom ≫ ε' ▷ (Y.1 ⊗ B) ≫ l₃.inv = (Y.2.β B).inv := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, h₀, h₃, reassoc_of% h₁,
    reassoc_of% h₂]
  rw [← cancel_epi (Y.2.β B).hom, Iso.hom_inv_id]
  have hn := Y.2.naturality ε'
  rw [HalfBraiding.monoidal, PrTensorLemmas.halfBraiding_tensorUnit] at hn
  calc _ = 𝟙 _ ⊗≫ ((Y.2.β B).hom ▷ 𝟙_ C ≫ (B ⊗ Y.1) ◁ η') ⊗≫ B ◁ (Y.2.β A).hom ▷ B ⊗≫
        ε' ▷ (Y.1 ⊗ B) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Y.1 ◁ (B ◁ η') ⊗≫ (((α_ Y.1 B A).inv ≫ (Y.2.β B).hom ▷ A ≫
        (α_ B Y.1 A).hom ≫ B ◁ (Y.2.β A).hom ≫ (α_ B A Y.1).inv) ≫ ε' ▷ Y.1) ▷ B ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Y.1 ◁ (B ◁ η' ≫ (α_ B A B).inv ≫ ε' ▷ B) ⊗≫ 𝟙 _ := by
      simp only [Category.assoc] at hn ⊢
      rw [← hn]; monoidal
    _ = 𝟙 _ := by rw [h]; monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem turn_assoc₁ (B Y A B' : C) :
    (((α_ B Y (A ⊗ B')).hom ≫ B ◁ 𝟙 (Y ⊗ A ⊗ B')) ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 (B ⊗ Y ⊗ A ⊗ B')) ≫
        B ◁ (𝟙 _ ≫ Y ◁ 𝟙 (A ⊗ B') ≫ (α_ Y A B').inv) =
      (α_ B Y (A ⊗ B')).hom ≫ B ◁ (α_ Y A B').inv := by
  simp

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem turn_assoc₂ (B A Y B' : C) :
    B ◁ (((α_ A Y B').hom ≫ A ◁ 𝟙 (Y ⊗ B')) ≫ 𝟙 _) ≫
        (𝟙 (B ⊗ A ⊗ Y ⊗ B') ≫ 𝟙 _) ≫ 𝟙 _ ≫ B ◁ 𝟙 (A ⊗ Y ⊗ B') ≫ (α_ B A (Y ⊗ B')).inv =
      B ◁ (α_ A Y B').hom ≫ (α_ B A (Y ⊗ B')).inv := by
  simp

/-- A crossing with the arc coming from the left denotes the half-braiding. -/
theorem denote_map_crossRight (Y : Center C) (V : C) (b : Bool) :
    (denote (crossingCoupons C)).map (crossRight C Y V b) =
      (Y.2.β (signedEnd id (V, b))).hom := by
  refine (value_map_planarLayer [] (PlanarPiece.coupon [Y.1, signedEnd id (V, b)]
    [signedEnd id (V, b), Y.1] (Y.2.β (signedEnd id (V, b))).hom) []).trans ?_
  simp [layerValue, PlanarPiece.value, PlanarPiece.coupon, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod]

/-- A crossing with the arc coming from the right denotes the inverse half-braiding. -/
theorem denote_map_crossLeft (Y : Center C) (V : C) (b : Bool) :
    (denote (crossingCoupons C)).map (crossLeft C Y V b) =
      (Y.2.β (signedEnd id (V, b))).inv := by
  refine (value_map_planarLayer [] (PlanarPiece.coupon [signedEnd id (V, b), Y.1]
    [Y.1, signedEnd id (V, b)] (Y.2.β (signedEnd id (V, b))).inv) []).trans ?_
  simp [layerValue, PlanarPiece.value, PlanarPiece.coupon, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod]

/-- A crossing with a turning point of its edge slid through it is the other crossing. -/
theorem denote_map_turnEdge (Y : Center C) (V : C) (b : Bool) :
    (denote (crossingCoupons C)).map
        (turnRight (crossingCoupons C) (.inr Y, true) (.inl V) b (crossRight C Y V b)) =
      (denote (crossingCoupons C)).map (crossLeft C Y V !b) := by
  refine Eq.trans ?_ (denote_map_crossLeft Y V !b).symm
  refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
    (denote_map_leftStrands [(Sum.inl V, !b), (Sum.inr Y, true)]
      (cupRight (crossingCoupons C) (.inl V) b))
    ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
      ((denote_map_leftStrands [(Sum.inl V, !b)]
          ((rightStrands [(Sum.inl V, !b)]).map (crossRight C Y V b))).trans
        (congrArg (fun t => _ ≫ _ ◁ t ≫ _)
        ((denote_map_rightStrands [(Sum.inl V, !b)] (crossRight C Y V b)).trans
          (congrArg (fun t => _ ≫ t ▷ _ ≫ _) (denote_map_crossRight Y V b)))))
      (denote_map_rightStrands [(Sum.inr Y, true), (Sum.inl V, !b)]
        (capLeft (crossingCoupons C) (.inl V) b)))))).trans ?_
  cases b
  · refine (congrArg₂ (fun u w => (_ ≫ _ ◁ u ≫ _) ≫ _ ≫ _ ≫ w ▷ _ ≫ _)
      (denote_map_turn_false (K := crossingCoupons C) (.inl V)).1
      (denote_map_turn_false (K := crossingCoupons C) (.inl V)).2.1).trans ?_
    let : ExactPairing Vᘁ V := leftDualPairing V
    refine halfBraiding_mate Y _ _ ?_ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · exact ExactPairing.coevaluation_evaluation Vᘁ V
    · refine (Category.id_comp _).trans ?_
      exact (rightUnitor_tensor_inv _ _).symm
    · show (λ_ _).hom ≫ 𝟙 _ = _
      exact Category.comp_id _
    · exact turn_assoc₁ _ _ _ _
    · exact turn_assoc₂ _ _ _ _
  · refine (congrArg₂ (fun u w => (_ ≫ _ ◁ u ≫ _) ≫ _ ≫ _ ≫ w ▷ _ ≫ _)
      (denote_map_cupRight_true (K := crossingCoupons C) (.inl V))
      (denote_map_capLeft_true (K := crossingCoupons C) (.inl V))).trans ?_
    refine halfBraiding_mate Y _ _ ?_ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · exact ExactPairing.coevaluation_evaluation V Vᘁ
    · refine (Category.id_comp _).trans ?_
      exact (rightUnitor_tensor_inv _ _).symm
    · show (λ_ _).hom ≫ 𝟙 _ = _
      exact Category.comp_id _
    · exact turn_assoc₁ _ _ _ _
    · exact turn_assoc₂ _ _ _ _

/-- A crossing turned to the right denotes the same as the crossing turned to the left. -/
theorem denote_map_turnCrossing (Y : Center C) (V : C) :
    (denote (crossingCoupons C)).map (turnRight (crossingCoupons C) (.inl V, false) (.inr Y) true
        (turnRight (crossingCoupons C) (.inr Y, true) (.inl V) true (crossRight C Y V true))) =
      (denote (crossingCoupons C)).map (turnLeft (crossingCoupons C) (.inr Y, false) (.inl V) true
        (turnLeft (crossingCoupons C) (.inl V, true) (.inr Y) true (crossRight C Y V true))) :=
  value_map_rightTurn_eq_leftTurn [Y.1, V] [V, Y.1] (Y.2.β V).hom

/-- In a spherical category a move of a graph with arcs does not change the morphism that a
drawing denotes. -/
theorem denote_eq_of_arcMove [IsSpherical C]
    {D D' : drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) []}
    (h : ArcMove C D D') :
    (denote (crossingCoupons C)).map D = (denote (crossingCoupons C)).map D' := by
  obtain h | ⟨Y, V, b, h⟩ | ⟨Y, V, h⟩ := h
  · exact denote_eq_of_sphereMove h
  · exact denote_eq_of_differBy h (denote_map_turnEdge Y V b)
  · exact denote_eq_of_differBy h (denote_map_turnCrossing Y V)

variable (C)

/-- An oriented graph embedded in the sphere with a colouring in the pivotal category `C`, up to
isotopy of the sphere: an object of `C` on each edge and, at each vertex, a morphism from the
unit object to the tensor product of the colours of the edges at it, clockwise, each as it is
when the edge leaves the vertex and as its dual when the edge enters it.

The graph is given by a closed drawing in the plane, the sphere without a point off the graph,
cut into layers: vertices with their edges going up, and turning points of the edges.  Two
drawings give the same graph when moves lead from one to the other: the exchange of heights and
the straightening of zigzags, which are the isotopies of the plane, another first edge at a
vertex with its morphism read from that edge, and the passage of a strand over the removed
point.  The graph may have several components, isolated vertices and closed edges without
vertices. -/
def ColoredSphereGraph : Type max u v :=
  Quot (SphereMove (graphCoupons C))

/-- An oriented coloured graph on the sphere with arcs: a graph whose edges are coloured by
objects of `C`, and disjoint oriented arcs between vertices coloured by objects of the Drinfeld
centre, which may cross the edges away from the vertices and pass under them.  The vector of a
vertex lies in the multiplicity space of the ends at it of edges and of arcs, clockwise, with
the underlying objects at the arcs.  The drawings are those of the coloured graphs with one kind
of piece more, the crossing of an arc, drawn running up, under an edge; arcs never cross arcs,
and no crossing lies at a vertex.  Two drawings give the same graph when moves of `ArcMove` lead
from one to the other; closed arcs without vertices are allowed. -/
def ColoredSphereGraphWithArcs : Type max u v :=
  Quot (ArcMove C)

variable {C} (k : Type w) [Field k] [Preadditive C] [Linear k C] [TensorCat.IsSphericalFusion k C]

/-- The Reshetikhin–Turaev evaluation `Z_RT(Γ)` of a coloured graph on the sphere in a spherical
fusion category `C` over `k`: the drawing of `Γ` in the plane, every vertex a circular coupon
of its morphism, is a closed diagram of the planar calculus, and its value is this scalar times
the identity of the unit object.

See more: kirillov-balsam-turaev-viro-extended-tqft p.5
Convention: graphs are drawings cut into layers up to the combinatorial moves of isotopy, of the first edge at a vertex and of the passage over the removed point; several components, isolated vertices and closed edges without vertices are allowed; the dual is the right dual. -/
noncomputable def reshetikhinTuraev : ColoredSphereGraph C → k :=
  Quot.lift (fun D => TensorCat.endScalar k ((denote (graphCoupons C)).map D)) fun _ _ h =>
    congrArg (TensorCat.endScalar k) (denote_eq_of_sphereMove h)

/-- The evaluation `Z_RT(Γ̂)` of a coloured graph with arcs on the sphere in a spherical fusion
category `C` over `k`: the scalar denoted by its drawing in the plane, where each crossing of an
arc under an edge is the half-braiding of the colour of the arc at the object of the edge, from
the arc on the left and the edge on the right, or the inverse half-braiding for the other
crossing.

See more: kirillov-balsam-turaev-viro-extended-tqft p.8
See more: kirillov-balsam-turaev-viro-extended-tqft p.9
Convention: graphs are drawings up to combinatorial moves, with crossings where arcs run up and closed arcs allowed; the half-braiding of `Y` is `Y ⊗ V ⟶ V ⊗ Y`, as in Mathlib's `Center`; an edge running down with the colour `V` is an edge running up with the colour `Vᘁ`. -/
noncomputable def reshetikhinTuraevWithArcs : ColoredSphereGraphWithArcs C → k :=
  Quot.lift (fun D => TensorCat.endScalar k ((denote (crossingCoupons C)).map D)) fun _ _ h =>
    congrArg (TensorCat.endScalar k) (denote_eq_of_arcMove h)

end Graphs

end CategoryTheory.PivotalCategoryB
