import Canon.CategoryTheory.Monoidal.Spherical.GraphEvaluation
import Canon.Lemmas.TensorCat.CharacterLines
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecSpherical
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tests for the evaluation of coloured graphs on the sphere

* The evaluation is the scalar of the morphism that a drawing denotes; the empty graph gives
  one; a circle, and a vertex with a loop whose vector is the coevaluation, give the dimension
  of the colour.
* A vertex denotes its vector.  A strand may pass over the removed point, a zigzag may be
  straightened and a vertex may be read from another first edge without a change of the graph.
* Crossings are the half-braiding and its inverse, and may be turned; a circle of an arc which crosses a circle
  twice can be pulled away, and an edge crossed once by an arc is the composite through the
  half-braiding.
* In the finite-dimensional vector spaces a circle coloured by `ℚ²` gives `2` and so is not
  the empty graph; crossed twice by an arc circle of the same colour it gives `4`.
* In a pivotal category that is not spherical the two closings of a strand denote different
  morphisms, so that no evaluation is defined there.
-/

namespace CategoryTheory.PivotalCategoryB.GraphEvaluationSanity

open MonoidalCategory StringDiagram

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A circle without a vertex. -/
def circle (X : C) : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) [] :=
  closeRight (graphCoupons C) X true (𝟙 _)

/-- A circle of an arc. -/
def arcCircle (Y : Center C) :
    drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) [] :=
  closeRight (crossingCoupons C) (.inr Y) true (𝟙 _)

/-- A vertex with a loop, whose vector is the coevaluation. -/
def flower (X : C) : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) [] :=
  vertexLayer (graphCoupons C) [(X, true), (X, false)] (η_ X Xᘁ) ≫
    capRight (graphCoupons C) X true

/-- A vertex denotes its vector. -/
theorem denote_vertex (a : List (C × Bool)) (φ : 𝟙_ C ⟶ rowObj (endRow id a)) :
    (denote (graphCoupons C)).map (vertexLayer (graphCoupons C) a φ) = φ :=
  denote_map_vertexLayer a φ

/-- The crossing with the arc coming from the left is the half-braiding at the object of the
edge. -/
theorem denote_crossRight (Y : Center C) (V : C) :
    (denote (crossingCoupons C)).map (crossRight C Y V true) = (Y.2.β V).hom ∧
      (denote (crossingCoupons C)).map (crossRight C Y V false) = (Y.2.β Vᘁ).hom := by
  exact ⟨denote_map_crossRight Y V true, denote_map_crossRight Y V false⟩

/-- The crossing with the arc coming from the right is the inverse half-braiding. -/
theorem denote_crossLeft (Y : Center C) (V : C) :
    (denote (crossingCoupons C)).map (crossLeft C Y V true) = (Y.2.β V).inv ∧
      (denote (crossingCoupons C)).map (crossLeft C Y V false) = (Y.2.β Vᘁ).inv := by
  exact ⟨denote_map_crossLeft Y V true, denote_map_crossLeft Y V false⟩

/-- A strand may be moved over the removed point. -/
theorem closeRight_eq_closeLeft (X : C) (b : Bool)
    (d : drawingRow (graphCoupons C) [(X, b)] ⟶ drawingRow (graphCoupons C) [(X, b)]) :
    (Quot.mk _ (closeRight (graphCoupons C) X b d) : ColoredSphereGraph C) =
      Quot.mk _ (closeLeft (graphCoupons C) X b d) :=
  Quot.sound (Or.inr (Or.inr (Or.inr (Or.inr ⟨X, b, d, rfl, rfl⟩))))

/-- The same holds for a strand of a graph with arcs. -/
theorem arcs_closeRight_eq_closeLeft (x : C ⊕ Center C) (b : Bool)
    (d : drawingRow (crossingCoupons C) [(x, b)] ⟶ drawingRow (crossingCoupons C) [(x, b)]) :
    (Quot.mk _ (closeRight (crossingCoupons C) x b d) : ColoredSphereGraphWithArcs C) =
      Quot.mk _ (closeLeft (crossingCoupons C) x b d) :=
  Quot.sound <| Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, b, d, rfl, rfl⟩))))

/-- A turning point of an edge may be slid through a crossing, which becomes the other
crossing. -/
theorem turnEdge_eq_crossLeft (Y : Center C) (V : C) (b : Bool)
    (p q : List ((C ⊕ Center C) × Bool))
    (pre : drawingRow (crossingCoupons C) [] ⟶
      drawingRow (crossingCoupons C) (p ++ ([(.inl V, !b), (.inr Y, true)] ++ q)))
    (post : drawingRow (crossingCoupons C) (p ++ ([(.inr Y, true), (.inl V, !b)] ++ q)) ⟶
      drawingRow (crossingCoupons C) []) :
    (Quot.mk _ (pre ≫ (leftStrands p).map ((rightStrands q).map
        (turnRight (crossingCoupons C) (.inr Y, true) (.inl V) b (crossRight C Y V b))) ≫ post) :
        ColoredSphereGraphWithArcs C) =
      Quot.mk _ (pre ≫ (leftStrands p).map ((rightStrands q).map (crossLeft C Y V !b)) ≫ post) :=
  Quot.sound (Or.inr (Or.inl ⟨Y, V, b, p, q, pre, post, rfl, rfl⟩))

/-- A crossing turned to the right may be turned to the left instead. -/
theorem turnCrossingRight_eq_turnCrossingLeft (Y : Center C) (V : C)
    (p q : List ((C ⊕ Center C) × Bool))
    (pre : drawingRow (crossingCoupons C) [] ⟶
      drawingRow (crossingCoupons C) (p ++ ([(.inr Y, false), (.inl V, false)] ++ q)))
    (post : drawingRow (crossingCoupons C) (p ++ ([(.inl V, false), (.inr Y, false)] ++ q)) ⟶
      drawingRow (crossingCoupons C) []) :
    (Quot.mk _ (pre ≫ (leftStrands p).map ((rightStrands q).map
        (turnRight (crossingCoupons C) (.inl V, false) (.inr Y) true
          (turnRight (crossingCoupons C) (.inr Y, true) (.inl V) true (crossRight C Y V true)))) ≫
        post) : ColoredSphereGraphWithArcs C) =
      Quot.mk _ (pre ≫ (leftStrands p).map ((rightStrands q).map
        (turnLeft (crossingCoupons C) (.inr Y, false) (.inl V) true
          (turnLeft (crossingCoupons C) (.inl V, true) (.inr Y) true (crossRight C Y V true)))) ≫
        post) :=
  Quot.sound (Or.inr (Or.inr ⟨Y, V, p, q, pre, post, rfl, rfl⟩))

/-- A vertex may be read from another first edge. -/
theorem vertex_rotate (X : C) (b : Bool) (l p q : List (C × Bool))
    (φ : 𝟙_ C ⟶ rowObj (endRow id ((X, b) :: l)))
    (pre : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) (p ++ ([] ++ q)))
    (post : drawingRow (graphCoupons C) (p ++ ((l ++ [(X, b)]) ++ q)) ⟶
      drawingRow (graphCoupons C) []) :
    (Quot.mk _ (pre ≫ (leftStrands p).map ((rightStrands q).map
        (bendVertex (graphCoupons C) X b l φ)) ≫ post) : ColoredSphereGraph C) =
      Quot.mk _ (pre ≫ (leftStrands p).map ((rightStrands q).map
        (vertexLayer (graphCoupons C) (l ++ [(X, b)])
          ((denote (graphCoupons C)).map (bendVertex (graphCoupons C) X b l φ)))) ≫ post) :=
  Quot.sound (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨X, b, l, φ, p, q, pre, post, rfl, rfl⟩))))

/-- Every coloured graph on the sphere has a drawing, and a strand that passes over the removed
point gives another drawing of the same graph. -/
theorem coloredSphereGraph_drawings :
    (∀ G : ColoredSphereGraph C, ∃ D : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) [],
        Quot.mk _ D = G) ∧
      ∀ (X : C) (b : Bool)
        (d : drawingRow (graphCoupons C) [(X, b)] ⟶ drawingRow (graphCoupons C) [(X, b)]),
        ∃ G : ColoredSphereGraph C, Quot.mk _ (closeRight (graphCoupons C) X b d) = G ∧
          Quot.mk _ (closeLeft (graphCoupons C) X b d) = G :=
  ⟨Quot.exists_rep, fun X b d => ⟨_, closeRight_eq_closeLeft X b d, rfl⟩⟩

/-- Every graph with arcs has a drawing, and a strand that passes over the removed point gives
another drawing of the same graph. -/
theorem coloredSphereGraphWithArcs_drawings :
    (∀ G : ColoredSphereGraphWithArcs C,
        ∃ D : drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) [],
        Quot.mk _ D = G) ∧
      ∀ (x : C ⊕ Center C) (b : Bool)
        (d : drawingRow (crossingCoupons C) [(x, b)] ⟶ drawingRow (crossingCoupons C) [(x, b)]),
        ∃ G : ColoredSphereGraphWithArcs C, Quot.mk _ (closeRight (crossingCoupons C) x b d) = G ∧
          Quot.mk _ (closeLeft (crossingCoupons C) x b d) = G :=
  ⟨Quot.exists_rep, fun x b d => ⟨_, arcs_closeRight_eq_closeLeft x b d, rfl⟩⟩

/-- The theta graph: two trivalent vertices and three edges from the one to the other. -/
def theta (A B D : C) (φ : 𝟙_ C ⟶ A ⊗ B ⊗ D) (ψ : 𝟙_ C ⟶ Dᘁ ⊗ Bᘁ ⊗ Aᘁ) :
    drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) [] :=
  vertexLayer (graphCoupons C) [(D, false), (B, false), (A, false)] ψ ≫
    ((leftStrands [(D, false), (B, false), (A, false)]).map
        (vertexLayer (graphCoupons C) [(A, true), (B, true), (D, true)] φ) :
      drawingRow (graphCoupons C) [(D, false), (B, false), (A, false)] ⟶
        drawingRow (graphCoupons C)
          [(D, false), (B, false), (A, false), (A, true), (B, true), (D, true)]) ≫
    ((leftStrands [(D, false), (B, false)]).map
        ((rightStrands [(B, true), (D, true)]).map (capLeft (graphCoupons C) A true)) :
      drawingRow (graphCoupons C)
          [(D, false), (B, false), (A, false), (A, true), (B, true), (D, true)] ⟶
        drawingRow (graphCoupons C) [(D, false), (B, false), (B, true), (D, true)]) ≫
    ((leftStrands [(D, false)]).map
        ((rightStrands [(D, true)]).map (capLeft (graphCoupons C) B true)) :
      drawingRow (graphCoupons C) [(D, false), (B, false), (B, true), (D, true)] ⟶
        drawingRow (graphCoupons C) [(D, false), (D, true)]) ≫
    capLeft (graphCoupons C) D true

/-- The layers of the theta graph. -/
theorem denote_theta_layers (A B D : C) (φ : 𝟙_ C ⟶ A ⊗ B ⊗ D) (ψ : 𝟙_ C ⟶ Dᘁ ⊗ Bᘁ ⊗ Aᘁ) :
    (denote (graphCoupons C)).map (theta A B D φ ψ) =
      layerValue PlanarPiece.value ([], PlanarPiece.circ [Dᘁ, Bᘁ, Aᘁ] ψ, []) ≫
      layerValue PlanarPiece.value ([Dᘁ, Bᘁ, Aᘁ], PlanarPiece.circ [A, B, D] φ, []) ≫
      layerValue PlanarPiece.value ([Dᘁ, Bᘁ], PlanarPiece.cap A, [B, D]) ≫
      layerValue PlanarPiece.value ([Dᘁ], PlanarPiece.cap B, [D]) ≫
      layerValue PlanarPiece.value ([], PlanarPiece.cap D, []) :=
  (Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
    (value_map_planarLayer [] (PlanarPiece.circ [Dᘁ, Bᘁ, Aᘁ] ψ) [])
    ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
      (value_map_planarLayer [Dᘁ, Bᘁ, Aᘁ] (PlanarPiece.circ [A, B, D] φ) [])
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        (value_map_planarLayer [Dᘁ, Bᘁ] (PlanarPiece.cap A) [B, D])
        ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
          (value_map_planarLayer [Dᘁ] (PlanarPiece.cap B) [D])
          (value_map_planarLayer [] (PlanarPiece.cap D) []))))))))

/-- The theta graph pairs the two vectors edge by edge. -/
theorem denote_theta (A B D : C) (φ : 𝟙_ C ⟶ A ⊗ B ⊗ D) (ψ : 𝟙_ C ⟶ Dᘁ ⊗ Bᘁ ⊗ Aᘁ) :
    (denote (graphCoupons C)).map (theta A B D φ ψ) =
      ψ ≫ (ρ_ _).inv ≫ (Dᘁ ⊗ Bᘁ ⊗ Aᘁ) ◁ φ ≫ (α_ _ _ _).hom ≫
        Dᘁ ◁ ((α_ _ _ _).hom ≫ Bᘁ ◁ ((α_ _ _ _).inv ≫ ε_ A Aᘁ ▷ (B ⊗ D) ≫ (λ_ _).hom) ≫
          (α_ _ _ _).inv ≫ ε_ B Bᘁ ▷ D ≫ (λ_ _).hom) ≫ ε_ D Dᘁ := by
  rw [denote_theta_layers]
  simp [layerValue, PlanarPiece.value, PlanarPiece.circ, PlanarPiece.cap, rowAppend, rowObj,
    PlanarPiece.dom, PlanarPiece.cod]
  monoidal

/-- An edge from `u` to `w`, crossed once by an arc from `u` to `w`. -/
def crossedSegment (Y : Center C) (V : C) (φ : 𝟙_ C ⟶ Y.1 ⊗ V) (ψ : 𝟙_ C ⟶ (Y.1ᘁ : C) ⊗ Vᘁ) :
    drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) [] :=
  vertexLayer (crossingCoupons C) [(.inr Y, false), (.inl V, false)] ψ ≫
    ((leftStrands [(Sum.inr Y, false), (Sum.inl V, false)]).map
        (vertexLayer (crossingCoupons C) [(.inr Y, true), (.inl V, true)] φ) :
      drawingRow (crossingCoupons C) [(.inr Y, false), (.inl V, false)] ⟶
        drawingRow (crossingCoupons C)
          [(.inr Y, false), (.inl V, false), (.inr Y, true), (.inl V, true)]) ≫
    ((leftStrands [(Sum.inr Y, false), (Sum.inl V, false)]).map (crossRight C Y V true) :
      drawingRow (crossingCoupons C)
          [(.inr Y, false), (.inl V, false), (.inr Y, true), (.inl V, true)] ⟶
        drawingRow (crossingCoupons C)
          [(.inr Y, false), (.inl V, false), (.inl V, true), (.inr Y, true)]) ≫
    ((leftStrands [(Sum.inr Y, false)]).map
        ((rightStrands [(Sum.inr Y, true)]).map (capLeft (crossingCoupons C) (.inl V) true)) :
      drawingRow (crossingCoupons C)
          [(.inr Y, false), (.inl V, false), (.inl V, true), (.inr Y, true)] ⟶
        drawingRow (crossingCoupons C) [(.inr Y, false), (.inr Y, true)]) ≫
    capLeft (crossingCoupons C) (.inr Y) true

/-- The segment crossed once pairs the one vector with the other through the half-braiding. -/
theorem denote_crossedSegment (Y : Center C) (V : C) (φ : 𝟙_ C ⟶ Y.1 ⊗ V)
    (ψ : 𝟙_ C ⟶ (Y.1ᘁ : C) ⊗ Vᘁ) :
    (denote (crossingCoupons C)).map (crossedSegment Y V φ ψ) =
      ψ ≫ (ρ_ _).inv ≫ ((Y.1ᘁ : C) ⊗ Vᘁ) ◁ (φ ≫ (Y.2.β V).hom) ≫ (α_ _ _ _).hom ≫
        (Y.1ᘁ : C) ◁ ((α_ _ _ _).inv ≫ ε_ V Vᘁ ▷ Y.1 ≫ (λ_ _).hom) ≫ ε_ Y.1 (Y.1ᘁ : C) := by
  refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
    (value_map_planarLayer [] (PlanarPiece.circ [(Y.1ᘁ : C), Vᘁ] ψ) [])
    ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
      (value_map_planarLayer [Y.1ᘁ, Vᘁ] (PlanarPiece.circ [Y.1, V] φ) [])
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        (value_map_planarLayer [Y.1ᘁ, Vᘁ]
          (PlanarPiece.coupon [Y.1, V] [V, Y.1] (Y.2.β V).hom) [])
        ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
          (value_map_planarLayer [Y.1ᘁ] (PlanarPiece.cap V) [Y.1])
          (value_map_planarLayer [] (PlanarPiece.cap Y.1) []))))))))).trans ?_
  simp [layerValue, PlanarPiece.value, PlanarPiece.circ, PlanarPiece.coupon, PlanarPiece.cap,
    rowAppend, rowObj, PlanarPiece.dom, PlanarPiece.cod]
  monoidal

/-- A vertex with a loop, read from one of its edges by turning it round. -/
def turnedFlower (X : C) (φ : 𝟙_ C ⟶ X ⊗ Xᘁ) :
    drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) [] :=
  bendVertex (graphCoupons C) X true [(X, false)] φ ≫ capRight (graphCoupons C) X false

/-- A vertex with a loop, with the vector of its second first edge. -/
def rotatedFlower (X : C) (φ : 𝟙_ C ⟶ X ⊗ Xᘁ) :
    drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) [] :=
  vertexLayer (graphCoupons C) [(X, false), (X, true)]
      ((denote (graphCoupons C)).map (bendVertex (graphCoupons C) X true [(X, false)] φ)) ≫
    capRight (graphCoupons C) X false

/-- An edge and an arc between two vertices, with the edge in the middle replaced by `d`. -/
def twoVertices (Y : Center C) (V : C) (φ : 𝟙_ C ⟶ Vᘁ ⊗ Y.1) (ψ : 𝟙_ C ⟶ V ⊗ Y.1ᘁ)
    (d : drawingRow (crossingCoupons C) [(.inl V, false), (.inr Y, true)] ⟶
      drawingRow (crossingCoupons C) [(.inr Y, true), (.inl V, false)]) :
    drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) [] :=
  vertexLayer (crossingCoupons C) [(.inl V, false), (.inr Y, true)] φ ≫ d ≫
    ((leftStrands [(Sum.inr Y, true), (Sum.inl V, false)]).map
        (vertexLayer (crossingCoupons C) [(.inl V, true), (.inr Y, false)] ψ) :
      drawingRow (crossingCoupons C) [(.inr Y, true), (.inl V, false)] ⟶
        drawingRow (crossingCoupons C)
          [(.inr Y, true), (.inl V, false), (.inl V, true), (.inr Y, false)]) ≫
    ((leftStrands [(Sum.inr Y, true)]).map
        ((rightStrands [(Sum.inr Y, false)]).map (capLeft (crossingCoupons C) (.inl V) true)) :
      drawingRow (crossingCoupons C)
          [(.inr Y, true), (.inl V, false), (.inl V, true), (.inr Y, false)] ⟶
        drawingRow (crossingCoupons C) [(.inr Y, true), (.inr Y, false)]) ≫
    capRight (crossingCoupons C) (.inr Y) true

section Fusion

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [TensorCat.IsSphericalFusion k C]

/-- The evaluation of a graph is the scalar of the morphism that its drawing denotes. -/
theorem reshetikhinTuraev_smul_id
    (D : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) []) :
    reshetikhinTuraev k (Quot.mk _ D) • 𝟙 (𝟙_ C) = (denote (graphCoupons C)).map D :=
  TensorCat.endScalar_smul_id_eq (TensorCat.IsFusion.unit_end (k := k) (C := C)) _

/-- The evaluation of a graph with arcs is the scalar of the morphism that its drawing
denotes. -/
theorem reshetikhinTuraevWithArcs_smul_id
    (D : drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) []) :
    reshetikhinTuraevWithArcs k (Quot.mk _ D) • 𝟙 (𝟙_ C) =
      (denote (crossingCoupons C)).map D :=
  TensorCat.endScalar_smul_id_eq (TensorCat.IsFusion.unit_end (k := k) (C := C)) _

/-- The empty graph has the value one. -/
theorem reshetikhinTuraev_empty :
    reshetikhinTuraev k (Quot.mk _ (𝟙 (drawingRow (graphCoupons C) []))) = (1 : k) := by
  refine (congrArg (TensorCat.endScalar k) ((denote (graphCoupons C)).map_id _)).trans ?_
  exact TensorCat.endScalar_id k
    (TensorCat.id_ne_zero_of_bijective_algebraMap (TensorCat.IsFusion.unit_end (k := k) (C := C)))

/-- The empty graph with arcs has the value one. -/
theorem reshetikhinTuraevWithArcs_empty :
    reshetikhinTuraevWithArcs k (Quot.mk _ (𝟙 (drawingRow (crossingCoupons C) []))) = (1 : k) := by
  refine (congrArg (TensorCat.endScalar k) ((denote (crossingCoupons C)).map_id _)).trans ?_
  exact TensorCat.endScalar_id k
    (TensorCat.id_ne_zero_of_bijective_algebraMap (TensorCat.IsFusion.unit_end (k := k) (C := C)))

/-- A circle has the dimension of its colour as its value. -/
theorem reshetikhinTuraev_circle (X : C) :
    reshetikhinTuraev k (Quot.mk _ (circle X)) = scalarDim k X :=
  congrArg (TensorCat.endScalar k) ((denote_map_closeRight_true (K := graphCoupons C) X _).trans
    ((congrArg (rightTrace (X := X)) ((denote (graphCoupons C)).map_id _)).trans
      (IsSpherical.leftTrace_eq_rightTrace (𝟙 X)).symm))

/-- A circle of an arc has the dimension of the object of its colour as its value. -/
theorem reshetikhinTuraevWithArcs_circle (Y : Center C) :
    reshetikhinTuraevWithArcs k (Quot.mk _ (arcCircle Y)) = scalarDim k Y.1 :=
  congrArg (TensorCat.endScalar k)
    ((denote_map_closeRight_true (K := crossingCoupons C) (.inr Y) _).trans
    ((congrArg (rightTrace (X := Y.1)) ((denote (crossingCoupons C)).map_id _)).trans
      (IsSpherical.leftTrace_eq_rightTrace (𝟙 Y.1)).symm))

/-- A vertex with a loop whose vector is the coevaluation has the dimension of the colour as its
value. -/
theorem reshetikhinTuraev_flower (X : C) :
    reshetikhinTuraev k (Quot.mk _ (flower X)) = scalarDim k X := by
  refine (congrArg (TensorCat.endScalar k) ((Functor.map_comp _ _ _).trans
    (congrArg₂ (· ≫ ·) (denote_map_vertexLayer _ _)
      (denote_map_capRight_true (K := graphCoupons C) X)))).trans ?_
  refine congrArg (TensorCat.endScalar k) (Eq.trans ?_
    (IsSpherical.leftTrace_eq_rightTrace (𝟙 X)).symm)
  simp [rightTrace]
  rfl

/-- An edge crossed once by an arc: two vertices joined by the edge and by the arc give the value
of the composite of their vectors through the half-braiding. -/
theorem reshetikhinTuraevWithArcs_crossed_once (Y : Center C) (V : C)
    (φ : 𝟙_ C ⟶ rowObj (endRow (colorObj C) [(.inr Y, true), (.inl V, true)]))
    (top : drawingRow (crossingCoupons C) [(.inl V, true), (.inr Y, true)] ⟶
      drawingRow (crossingCoupons C) []) :
    reshetikhinTuraevWithArcs k (Quot.mk _
      (vertexLayer (crossingCoupons C) [(.inr Y, true), (.inl V, true)] φ ≫
        crossRight C Y V true ≫ top)) • 𝟙 (𝟙_ C) =
      φ ≫ (Y.2.β V).hom ≫ (denote (crossingCoupons C)).map top := by
  refine (reshetikhinTuraevWithArcs_smul_id k _).trans ?_
  exact (Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (denote_map_vertexLayer _ φ)
    ((Functor.map_comp _ _ _).trans (congrArg (· ≫ _) (denote_crossRight Y V).1)))

end Fusion

/-- An edge that runs up, crossed from one side and back by a circle of an arc. -/
def crossedStrand (V : C) (Y : Center C) :
    drawingRow (crossingCoupons C) [(.inl V, true)] ⟶
      drawingRow (crossingCoupons C) [(.inl V, true)] :=
  ((leftStrands [(Sum.inl V, true)]).map (cupRight (crossingCoupons C) (.inr Y) true) :
    drawingRow (crossingCoupons C) [(.inl V, true)] ⟶
      drawingRow (crossingCoupons C) [(.inl V, true), (.inr Y, true), (.inr Y, false)]) ≫
  ((rightStrands [(Sum.inr Y, false)]).map (crossLeft C Y V true ≫ crossRight C Y V true) :
    drawingRow (crossingCoupons C) [(.inl V, true), (.inr Y, true), (.inr Y, false)] ⟶
      drawingRow (crossingCoupons C) [(.inl V, true), (.inr Y, true), (.inr Y, false)]) ≫
  ((leftStrands [(Sum.inl V, true)]).map (capRight (crossingCoupons C) (.inr Y) true) :
    drawingRow (crossingCoupons C) [(.inl V, true), (.inr Y, true), (.inr Y, false)] ⟶
      drawingRow (crossingCoupons C) [(.inl V, true)])

/-- An edge crossed from one side and back by a circle of an arc denotes the same as the edge
beside the circle. -/
theorem denote_crossedStrand (V : C) (Y : Center C) :
    (denote (crossingCoupons C)).map (crossedStrand V Y) =
      (denote (crossingCoupons C)).map ((leftStrands [(Sum.inl V, true)]).map (arcCircle Y) :
        drawingRow (crossingCoupons C) [(.inl V, true)] ⟶
          drawingRow (crossingCoupons C) [(.inl V, true)]) := by
  have hc : (denote (crossingCoupons C)).map (crossLeft C Y V true ≫ crossRight C Y V true) =
      𝟙 (V ⊗ Y.1) :=
    ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (denote_crossLeft Y V).1
      (denote_crossRight Y V).1)).trans (Y.2.β V).inv_hom_id
  refine (Functor.map_comp _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).trans
    ((congrArg (· ≫ _) ((denote_map_rightStrands _ _).trans
      ((congrArg (fun t => _ ≫ t ▷ _ ≫ _) hc).trans ?_))).trans
      (Category.id_comp _)))).trans ?_
  · have h : ∀ {S A B : C} (i : S ≅ A ⊗ B), i.hom ≫ 𝟙 A ▷ B ≫ i.inv = 𝟙 S := by
      intros
      simp
    exact h _
  · refine (Functor.map_comp _ _ _).symm.trans (congrArg (denote (crossingCoupons C)).map ?_)
    refine ((leftStrands [((Sum.inl V : C ⊕ Center C), true)]).map_comp _ _).symm.trans ?_
    rfl

section Crossed

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [TensorCat.IsSphericalFusion k C]

/-- A circle of an arc crossed twice by a circle has the product of the two dimensions as its
value. -/
theorem reshetikhinTuraevWithArcs_crossed (V : C) (Y : Center C) :
    reshetikhinTuraevWithArcs k
        (Quot.mk _ (closeRight (crossingCoupons C) (.inl V) true (crossedStrand V Y))) =
      scalarDim k V * scalarDim k Y.1 := by
  have hu := TensorCat.IsFusion.unit_end (k := k) (C := C)
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := C)
  have hd : ∀ X : C, rightTrace (𝟙 X) = scalarDim k X • 𝟙 (𝟙_ C) := fun X =>
    (IsSpherical.leftTrace_eq_rightTrace (𝟙 X)).symm.trans
      (TensorCat.endScalar_smul_id_eq hu _).symm
  have hb : ((denote (crossingCoupons C)).map (crossedStrand V Y) : V ⟶ V) =
      scalarDim k Y.1 • 𝟙 V := by
    refine (denote_crossedStrand V Y).trans ?_
    refine ((denote_map_leftStrands _ _).trans (congrArg (fun t => _ ≫ _ ◁ t ≫ _)
      (((denote_map_closeRight_true (K := crossingCoupons C) (.inr Y) _).trans
        (congrArg (rightTrace (X := Y.1)) ((denote (crossingCoupons C)).map_id _))).trans
        (hd Y.1)))).trans ?_
    have h : ∀ (c : k) (i j : V ≅ V ⊗ 𝟙_ C), i = (ρ_ V).symm → j = (ρ_ V).symm →
        i.hom ≫ V ◁ (c • 𝟙 (𝟙_ C)) ≫ j.inv = c • 𝟙 V := by
      rintro c i j rfl rfl
      simp
    exact h _ _ _ (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _))
  refine (congrArg (TensorCat.endScalar k)
    ((denote_map_closeRight_true (K := crossingCoupons C) (.inl V) _).trans
      (congrArg (rightTrace (X := V)) hb))).trans ?_
  have ht : rightTrace (scalarDim k Y.1 • 𝟙 V) =
      (scalarDim k V * scalarDim k Y.1) • 𝟙 (𝟙_ C) := by
    have : rightTrace (scalarDim k Y.1 • 𝟙 V) = scalarDim k Y.1 • rightTrace (𝟙 V) := by
      simp [rightTrace]
    rw [this, hd, smul_smul, mul_comm]
  exact (congrArg (TensorCat.endScalar k) ht).trans
    (TensorCat.endScalar_smul_id k (TensorCat.id_ne_zero_of_bijective_algebraMap hu) _)

end Crossed

section Vec

open TensorCat

/-- The space `ℚ²`. -/
abbrev plane : FGModuleCat.{0} ℚ :=
  FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- In the vector spaces a circle coloured by `ℚ²` has the value `2`, so it is not the empty
graph. -/
theorem exists_circle_eq_two : ∃ (_ : PivotalCategoryB (FGModuleCat.{0} ℚ))
    (_ : IsSphericalFusion ℚ (FGModuleCat.{0} ℚ)),
    reshetikhinTuraev ℚ (Quot.mk _ (circle plane)) = (2 : ℚ) ∧
      (Quot.mk _ (circle plane) : ColoredSphereGraph (FGModuleCat.{0} ℚ)) ≠
        Quot.mk _ (𝟙 (drawingRow (graphCoupons (FGModuleCat.{0} ℚ)) [])) := by
  obtain ⟨P, -⟩ := fgModuleCat_exists_pivotalCategory (K := ℚ)
  let hS : IsSphericalFusion ℚ (FGModuleCat.{0} ℚ) :=
    { toIsFusion := fgModuleCat_isFusion, toIsSpherical := fgModuleCat_isSpherical }
  have h2 : reshetikhinTuraev ℚ (Quot.mk _ (circle plane)) = (2 : ℚ) := by
    rw [reshetikhinTuraev_circle ℚ plane, fgModuleCat_scalarDim]
    exact_mod_cast Module.finrank_fin_fun (R := ℚ)
  refine ⟨P, hS, h2, fun h => ?_⟩
  have h' := congrArg (reshetikhinTuraev ℚ) h
  rw [h2, reshetikhinTuraev_empty] at h'
  norm_num at h'

/-- A circle of an arc crossed twice by a circle, both coloured by `ℚ²`, the arc with the
braiding of the vector spaces, has the value `4`, so it is not the empty graph with arcs. -/
theorem exists_crossed_eq_four : ∃ (_ : PivotalCategoryB (FGModuleCat.{0} ℚ))
    (_ : IsSphericalFusion ℚ (FGModuleCat.{0} ℚ))
    (D : drawingRow (crossingCoupons (FGModuleCat.{0} ℚ)) [] ⟶
      drawingRow (crossingCoupons (FGModuleCat.{0} ℚ)) []),
    reshetikhinTuraevWithArcs ℚ (Quot.mk _ D) = (4 : ℚ) ∧
      (Quot.mk _ D : ColoredSphereGraphWithArcs (FGModuleCat.{0} ℚ)) ≠
        Quot.mk _ (𝟙 (drawingRow (crossingCoupons (FGModuleCat.{0} ℚ)) [])) := by
  obtain ⟨P, -⟩ := fgModuleCat_exists_pivotalCategory (K := ℚ)
  let hS : IsSphericalFusion ℚ (FGModuleCat.{0} ℚ) :=
    { toIsFusion := fgModuleCat_isFusion, toIsSpherical := fgModuleCat_isSpherical }
  have h4 : reshetikhinTuraevWithArcs ℚ (Quot.mk _ (closeRight (crossingCoupons _) (.inl plane)
      true (crossedStrand plane ((Center.ofBraided (FGModuleCat.{0} ℚ)).obj plane)))) =
      (4 : ℚ) := by
    rw [reshetikhinTuraevWithArcs_crossed, Center.ofBraided_obj, Center.ofBraidedObj_fst,
      fgModuleCat_scalarDim]
    rw [show Module.finrank ℚ plane = 2 from Module.finrank_fin_fun (R := ℚ)]
    norm_num
  refine ⟨P, hS, _, h4, fun h => ?_⟩
  have h' := congrArg (reshetikhinTuraevWithArcs ℚ) h
  rw [h4, reshetikhinTuraevWithArcs_empty] at h'
  norm_num at h'

/-- There are different coloured graphs on the sphere, and different graphs with arcs. -/
theorem exists_coloredSphereGraph_ne : ∃ _ : PivotalCategoryB (FGModuleCat.{0} ℚ),
    (∃ G G' : ColoredSphereGraph (FGModuleCat.{0} ℚ), G ≠ G') ∧
      ∃ G G' : ColoredSphereGraphWithArcs (FGModuleCat.{0} ℚ), G ≠ G' := by
  obtain ⟨P, hS, -, h⟩ := exists_circle_eq_two
  refine ⟨P, ⟨_, _, h⟩, ?_⟩
  refine ⟨Quot.mk _ (arcCircle ((Center.ofBraided (FGModuleCat.{0} ℚ)).obj plane)),
    Quot.mk _ (𝟙 _), fun h' => ?_⟩
  have h'' := congrArg (reshetikhinTuraevWithArcs ℚ) h'
  rw [reshetikhinTuraevWithArcs_circle, reshetikhinTuraevWithArcs_empty, Center.ofBraided_obj,
    Center.ofBraidedObj_fst, fgModuleCat_scalarDim,
    show Module.finrank ℚ plane = 2 from Module.finrank_fin_fun (R := ℚ)] at h''
  norm_num at h''

/-- A circle of an arc coloured by `ℚ²` with the braiding of the vector spaces has the value
`2`. -/
theorem exists_arcCircle_eq_two : ∃ (_ : PivotalCategoryB (FGModuleCat.{0} ℚ))
    (_ : IsSphericalFusion ℚ (FGModuleCat.{0} ℚ)),
    reshetikhinTuraevWithArcs ℚ
      (Quot.mk _ (arcCircle ((Center.ofBraided (FGModuleCat.{0} ℚ)).obj plane))) = (2 : ℚ) := by
  obtain ⟨P, -⟩ := fgModuleCat_exists_pivotalCategory (K := ℚ)
  let hS : IsSphericalFusion ℚ (FGModuleCat.{0} ℚ) :=
    { toIsFusion := fgModuleCat_isFusion, toIsSpherical := fgModuleCat_isSpherical }
  refine ⟨P, hS, ?_⟩
  rw [reshetikhinTuraevWithArcs_circle, Center.ofBraided_obj, Center.ofBraidedObj_fst,
    fgModuleCat_scalarDim, show Module.finrank ℚ plane = 2 from Module.finrank_fin_fun (R := ℚ)]
  norm_num

/-- The vector with the value one at `i` and zero elsewhere. -/
abbrev unitVec (i : Fin 2) : Fin 2 → ℚ := Pi.single i 1

/-- The coordinate `i`. -/
abbrev coord (i : Fin 2) : Module.Dual ℚ (Fin 2 → ℚ) := LinearMap.proj i

/-- The vector of a theta graph with three outgoing edges coloured `ℚ²`. -/
abbrev triple (i j l : Fin 2) : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ plane ⊗ plane ⊗ plane :=
  FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ (unitVec i ⊗ₜ (unitVec j ⊗ₜ unitVec l)))

/-- The vector of a theta graph with three incoming edges coloured `ℚ²`. -/
noncomputable abbrev dualTriple (i j l : Fin 2) : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ planeᘁ ⊗ planeᘁ ⊗ planeᘁ :=
  FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ (coord i ⊗ₜ (coord j ⊗ₜ coord l)))

/-- A theta graph coloured by `ℚ²` denotes the product of the three pairings along its edges. -/
theorem denote_theta_plane [PivotalCategoryB (FGModuleCat.{0} ℚ)] (i j l i' j' l' : Fin 2) :
    (denote (graphCoupons _)).map
        (theta plane plane plane (triple i j l) (dualTriple l' j' i')) =
      (coord i' (unitVec i) * coord j' (unitVec j) * coord l' (unitVec l)) •
        𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  rw [denote_theta]
  ext
  have hε : ε_ plane planeᘁ = FGModuleCat.FGModuleCatEvaluation ℚ plane := rfl
  rw [hε]
  simp only [FGModuleCat.FGModuleCatEvaluation]
  show contractLeft ℚ (Fin 2 → ℚ) (((1 : ℚ) • coord l') ⊗ₜ
    ((contractLeft ℚ (Fin 2 → ℚ) (coord j' ⊗ₜ
      ((contractLeft ℚ (Fin 2 → ℚ) (coord i' ⊗ₜ ((1 : ℚ) • unitVec i))) • unitVec j))) •
        unitVec l)) = (coord i' (unitVec i) * coord j' (unitVec j) * coord l' (unitVec l)) * 1
  simp

/-- A theta graph with every edge coloured `ℚ²` has the value `1` or `0`, as the ends of its
three edges match or do not. -/
theorem exists_theta : ∃ (_ : PivotalCategoryB (FGModuleCat.{0} ℚ))
    (_ : IsSphericalFusion ℚ (FGModuleCat.{0} ℚ)),
    reshetikhinTuraev ℚ
        (Quot.mk _ (theta plane plane plane (triple 0 0 1) (dualTriple 1 0 0))) = (1 : ℚ) ∧
      reshetikhinTuraev ℚ
        (Quot.mk _ (theta plane plane plane (triple 0 0 1) (dualTriple 0 0 1))) = (0 : ℚ) := by
  obtain ⟨P, -⟩ := fgModuleCat_exists_pivotalCategory (K := ℚ)
  let hS : IsSphericalFusion ℚ (FGModuleCat.{0} ℚ) :=
    { toIsFusion := fgModuleCat_isFusion, toIsSpherical := fgModuleCat_isSpherical }
  have hu := id_ne_zero_of_bijective_algebraMap
    (IsFusion.unit_end (k := ℚ) (C := FGModuleCat.{0} ℚ))
  refine ⟨P, hS, ?_, ?_⟩
  · refine (congrArg (endScalar ℚ) (denote_theta_plane 0 0 1 0 0 1)).trans
      ((endScalar_smul_id ℚ hu _).trans ?_)
    simp [coord, unitVec]
  · refine (congrArg (endScalar ℚ) (denote_theta_plane 0 0 1 1 0 0)).trans
      ((endScalar_smul_id ℚ hu _).trans ?_)
    simp [coord, unitVec]

/-- A segment coloured by `ℚ²` crossed once by an arc coloured by `ℚ²` with the braiding of the
vector spaces: the crossing exchanges the two ends. -/
theorem exists_crossedSegment : ∃ (_ : PivotalCategoryB (FGModuleCat.{0} ℚ))
    (_ : IsSphericalFusion ℚ (FGModuleCat.{0} ℚ))
    (φ : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ plane ⊗ plane) (ψ : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ planeᘁ ⊗ planeᘁ),
    reshetikhinTuraevWithArcs ℚ (Quot.mk _
      (crossedSegment ((Center.ofBraided (FGModuleCat.{0} ℚ)).obj plane) plane φ ψ)) = (1 : ℚ) := by
  obtain ⟨P, -⟩ := fgModuleCat_exists_pivotalCategory (K := ℚ)
  let hS : IsSphericalFusion ℚ (FGModuleCat.{0} ℚ) :=
    { toIsFusion := fgModuleCat_isFusion, toIsSpherical := fgModuleCat_isSpherical }
  have hu := id_ne_zero_of_bijective_algebraMap
    (IsFusion.unit_end (k := ℚ) (C := FGModuleCat.{0} ℚ))
  refine ⟨P, hS, FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ (unitVec 0 ⊗ₜ unitVec 1)),
    FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ (coord 0 ⊗ₜ coord 1)), ?_⟩
  refine (congrArg (endScalar ℚ) (?_ : _ = (1 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)))).trans
    (endScalar_smul_id ℚ hu 1)
  refine (denote_crossedSegment _ plane _ _).trans ?_
  ext
  have hε : ε_ plane planeᘁ = FGModuleCat.FGModuleCatEvaluation ℚ plane := rfl
  rw [hε]
  simp only [FGModuleCat.FGModuleCatEvaluation]
  show contractLeft ℚ (Fin 2 → ℚ) (((1 : ℚ) • coord 0) ⊗ₜ
    ((contractLeft ℚ (Fin 2 → ℚ) (coord 1 ⊗ₜ unitVec 1)) • ((1 : ℚ) • unitVec 0))) = 1 * 1
  simp

/-- A vertex of `ℚ²` with a loop may be read from either of its edges. -/
theorem plane_turnedFlower_eq : ∀ _ : PivotalCategoryB (FGModuleCat.{0} ℚ),
    (Quot.mk _ (turnedFlower plane (η_ plane planeᘁ)) : ColoredSphereGraph (FGModuleCat.{0} ℚ)) =
      Quot.mk _ (rotatedFlower plane (η_ plane planeᘁ)) :=
  fun _ => Quot.sound (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨plane, true, [(plane, false)], η_ plane planeᘁ, [], [], 𝟙 _,
      capRight (graphCoupons _) plane false, rfl, rfl⟩))))

/-- A turning point of an edge coloured `ℚ²` may be slid through a crossing with an arc. -/
theorem plane_slide_eq : ∀ _ : PivotalCategoryB (FGModuleCat.{0} ℚ),
    (Quot.mk _ (twoVertices ((Center.ofBraided (FGModuleCat.{0} ℚ)).obj plane) plane 0 0
        (turnRight (crossingCoupons _) (.inr _, true) (.inl plane) true (crossRight _ _ plane true))) :
        ColoredSphereGraphWithArcs (FGModuleCat.{0} ℚ)) =
      Quot.mk _ (twoVertices ((Center.ofBraided (FGModuleCat.{0} ℚ)).obj plane) plane 0 0
        (crossLeft _ _ plane false)) :=
  fun _ => Quot.sound (Or.inr (Or.inl ⟨_, plane, true, [], [],
    vertexLayer (crossingCoupons _) [(Sum.inl plane, false),
      (Sum.inr ((Center.ofBraided (FGModuleCat.{0} ℚ)).obj plane), true)] 0, _, rfl, rfl⟩))

end Vec

section NotSpherical

open TensorCat

/-- Without sphericity the two closings of a strand are still one graph on the sphere: the
passage over the removed point is a move of the graph, not of the calculus. -/
theorem twoPowLines_closeRight_eq_closeLeft :
    (Quot.mk _ (closeRight (graphCoupons TwoPowLines) (TwoPowLines.obj 1) true (𝟙 _)) :
        Quot (SphereMove (graphCoupons TwoPowLines))) =
      Quot.mk _ (closeLeft (graphCoupons TwoPowLines) (TwoPowLines.obj 1) true (𝟙 _)) :=
  Quot.sound (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩))))

/-- In a pivotal category that is not spherical the two closings of a strand denote different
morphisms. -/
theorem closeRight_ne_closeLeft :
    (denote (graphCoupons TwoPowLines)).map
        (closeRight (graphCoupons TwoPowLines) (TwoPowLines.obj 1) true (𝟙 _)) ≠
      (denote (graphCoupons TwoPowLines)).map
        (closeLeft (graphCoupons TwoPowLines) (TwoPowLines.obj 1) true (𝟙 _)) := by
  intro h
  have hl : (denote (graphCoupons TwoPowLines)).map
      (closeLeft (graphCoupons TwoPowLines) (TwoPowLines.obj 1) true (𝟙 _)) =
        leftTrace (𝟙 (TwoPowLines.obj 1)) :=
    (denote_map_closeLeft_true (K := graphCoupons TwoPowLines) (TwoPowLines.obj 1) _).trans
      (congrArg (leftTrace (X := TwoPowLines.obj 1))
        ((denote (graphCoupons TwoPowLines)).map_id _))
  have hr : (denote (graphCoupons TwoPowLines)).map
      (closeRight (graphCoupons TwoPowLines) (TwoPowLines.obj 1) true (𝟙 _)) =
        rightTrace (𝟙 (TwoPowLines.obj 1)) :=
    (denote_map_closeRight_true (K := graphCoupons TwoPowLines) (TwoPowLines.obj 1) _).trans
      (congrArg (rightTrace (X := TwoPowLines.obj 1))
        ((denote (graphCoupons TwoPowLines)).map_id _))
  have h' := congrArg (endScalar ℚ)
    (((TwoPowLines.rightTrace_eq _).symm.trans (hr.symm.trans h)).trans
      (hl.trans (TwoPowLines.leftTrace_eq _)))
  have h1 : TwoPowLines.deg (TwoPowLines.obj 1) = 1 := rfl
  have hu : 𝟙 (𝟙_ TwoPowLines) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (TwoPowLines.bijective_algebraMap_end _)
  rw [endScalar_smul_id ℚ hu, endScalar_smul_id ℚ hu, h1, TwoPowLines.scalar_id] at h'
  norm_num at h'

/-- An edge coloured by the line of degree one has degree one where it leaves a vertex and minus
one where it enters. -/
theorem twoPowLines_outgoing_degree :
    TwoPowLines.deg ((denote (graphCoupons TwoPowLines)).obj
        (drawingRow (graphCoupons TwoPowLines) [(TwoPowLines.obj 1, true)])) = 1 ∧
      TwoPowLines.deg ((denote (graphCoupons TwoPowLines)).obj
        (drawingRow (graphCoupons TwoPowLines) [(TwoPowLines.obj 1, false)])) = -1 :=
  ⟨rfl, rfl⟩

/-- The same holds for the edges of a graph with arcs. -/
theorem twoPowLines_arcs_outgoing_degree :
    TwoPowLines.deg ((denote (crossingCoupons TwoPowLines)).obj
        (drawingRow (crossingCoupons TwoPowLines) [(Sum.inl (TwoPowLines.obj 1), true)])) = 1 ∧
      TwoPowLines.deg ((denote (crossingCoupons TwoPowLines)).obj
        (drawingRow (crossingCoupons TwoPowLines) [(Sum.inl (TwoPowLines.obj 1), false)])) = -1 :=
  ⟨rfl, rfl⟩

end NotSpherical

end CategoryTheory.PivotalCategoryB.GraphEvaluationSanity
