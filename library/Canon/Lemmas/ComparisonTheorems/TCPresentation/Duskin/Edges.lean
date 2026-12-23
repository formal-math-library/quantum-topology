/-
The edges and the triangles of the Duskin nerve, and their images in the nerve of a category.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.LowSimplices
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Edges and triangles of the Duskin nerve

A map from the Duskin nerve of a bicategory to the nerve of a category sends the edge of a 1-cell to
an arrow.  These arrows compose, and isomorphic 1-cells have the same arrow.

* `ComparisonTheorems.TCPresentation.cellEdge`: the edge of a 1-cell.
* `ComparisonTheorems.TCPresentation.toHom_app_edge`: the values of a map to the Duskin nerve on edges.
* `ComparisonTheorems.TCPresentation.comp_eq_of_iso`: the arrows of 1-cells compose.
-/

open CategoryTheory Simplicial SSet Bicategory Opposite Published2.DuskinNerve stdSimplex

universe u v w w'

namespace ComparisonTheorems.TCPresentation

section

variable {B : Type v} [Bicategory.{w, w'} B] {x y z x' y' : B}

/-- The edge of the Duskin nerve given by a 1-cell. -/
def cellEdge (f : x ⟶ y) : (duskinNerve B) _⦋1⦌ :=
  (SimplexData.one (X := ![x, y]) f).toDiagram

/-- The triangle of the Duskin nerve given by a 2-cell. -/
def cellTriangle {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (θ : f ≫ g ≅ h) : (duskinNerve B) _⦋2⦌ :=
  (SimplexData.two (X := ![x, y, z]) (f := f) (g := g) (h := h) θ).toDiagram

/-- A 1-cell is determined by its edge. -/
theorem heq_of_cellEdge_eq {f : x ⟶ y} {f' : x' ⟶ y'} (h : cellEdge f = cellEdge f') :
    x = x' ∧ y = y' ∧ f ≍ f' := by
  have h₀ : x = x' := congrArg (fun X : Diagram Δ[1] B => X.obj (obj₀Equiv.symm 0)) h
  have h₁ : y = y' := congrArg (fun X : Diagram Δ[1] B => X.obj (obj₀Equiv.symm 1)) h
  refine ⟨h₀, h₁, ?_⟩
  have key : ∀ {X Y : Diagram (Δ[1] : SSet.{max v w w'}) B}, X = Y → X.map edge₁ ≍ Y.map edge₁ :=
    fun h => by rw [h]
  exact key h

/-- Two vertices of an edge in ascending order. -/
theorem eq_zero_one_of_lt : ∀ {i j : Fin 2}, i < j → i = 0 ∧ j = 1 := by decide

/-- The value of the map of a diagram on an edge is the edge of the 1-cell. -/
theorem toHom_app_edge {K : SSet.{max v w w'}} (X : Diagram K B) {a b : K _⦋0⦌} (e : Edge a b) :
    X.toHom.app _ e.edge = cellEdge (X.map e) := by
  refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} _ _ h h' => by omega
  · fin_cases i
    · exact congrArg X.obj (src_eq_of_edge_eq (map_edge₁ e))
    · exact congrArg X.obj (tgt_eq_of_edge_eq (map_edge₁ e))
  · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
    exact X.map_heq (map_edge₁ e)

/-- The faces of the triangle of a 2-cell. -/
theorem δ_cellTriangle {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (θ : f ≫ g ≅ h) :
    (duskinNerve B).δ 2 (cellTriangle θ) = cellEdge f ∧
      (duskinNerve B).δ 0 (cellTriangle θ) = cellEdge g ∧
      (duskinNerve B).δ 1 (cellTriangle θ) = cellEdge h := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} _ _ h h' => by omega
    · fin_cases i <;> rfl
    · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
      rfl

/-- The edge of an identity is degenerate. -/
theorem cellEdge_id (x : B) : ∃ s, cellEdge (𝟙 x) = (duskinNerve B).σ 0 s := by
  refine ⟨(duskinNerve B).δ 0 (cellEdge (𝟙 x)), ?_⟩
  refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} _ _ h h' => by omega
  · fin_cases i <;> rfl
  · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
    rfl

end

section Base

variable {B : Type v} [Bicategory.{w, w'} B] {D : Type (max v w w')} [Category.{0} D]
  {p : duskinNerve B ⟶ nerve D} {π₀ : B → D} {π : ∀ {x y : B}, (x ⟶ y) → (π₀ x ⟶ π₀ y)}
  (hπ : ∀ {x y : B} (f : x ⟶ y), p.app _ (cellEdge f) = ComposableArrows.mk₁ (π f))
  {x y z : B}

include hπ

/-- The arrows of 1-cells compose. -/
theorem comp_eq_of_iso {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (θ : f ≫ g ≅ h) : π f ≫ π g = π h := by
  obtain ⟨h₂, h₀, h₁⟩ := δ_cellTriangle θ
  exact (nerve.nonempty_compStruct_iff _ _ _).1 ⟨.mk (p.app _ (cellTriangle θ))
    ((SSet.δ_naturality_apply p _ _).symm.trans ((congrArg (p.app _) h₂).trans (hπ f)))
    ((SSet.δ_naturality_apply p _ _).symm.trans ((congrArg (p.app _) h₀).trans (hπ g)))
    ((SSet.δ_naturality_apply p _ _).symm.trans ((congrArg (p.app _) h₁).trans (hπ h)))⟩

/-- The arrow of an identity is an identity. -/
theorem arrow_id (x : B) : π (𝟙 x) = 𝟙 (π₀ x) := by
  obtain ⟨s, hs⟩ := cellEdge_id x
  obtain ⟨z, hz⟩ := ComposableArrows.mk₀_surjective (p.app _ s)
  have h' : ComposableArrows.mk₁ (π (𝟙 x)) = ComposableArrows.mk₁ (𝟙 z) :=
    (hπ _).symm.trans ((congrArg (p.app _) hs).trans ((SSet.σ_naturality_apply p _ _).trans
      ((congrArg ((nerve D).σ 0) hz).trans (nerve.σ₀_mk₀_eq z))))
  obtain rfl : π₀ x = z := congrArg (fun F : ComposableArrows D 1 => F.obj 0) h'
  exact (Arrow.mk_inj _ _).1 (congrArg ComposableArrows.arrowEquiv h')

/-- Isomorphic 1-cells have the same arrow. -/
theorem eq_of_iso {f g : x ⟶ y} (θ : f ≅ g) : π f = π g := by
  rw [← comp_eq_of_iso hπ (λ_ f ≪≫ θ), arrow_id hπ, Category.id_comp]

end Base

end ComparisonTheorems.TCPresentation
