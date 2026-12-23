/-
The restriction of chains of 2-cells on vertices, edges and triangles.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.NormalForms
import Canon.TensorCat.TC.Presentation.ChainRows

/-!
# Restriction of chains of 2-cells on low simplices

* `ComparisonTheorems.TCPresentation.chainNerve_map_cellVertex`, `chainNerve_map_cellEdge`,
  `chainNerve_map_cellTriangle`: the maps between the rows of a bicategory on the vertices, the
  edges and the triangles of the Duskin nerve.
-/

open CategoryTheory Limits Simplicial SSet Opposite Bicategory Published2.DuskinNerve stdSimplex

universe w v u

namespace ComparisonTheorems.TCPresentation

variable {B : Type u} [Bicategory.{w, v} B] {l m : SimplexCategory} (f : m ⟶ l)

/-- The restriction of chains keeps objects. -/
theorem chainNerve_map_cellVertex (x : B) :
    ((chainNerve B).map f.op).app _ (cellVertex (B := Chains B l) x) =
      cellVertex (B := Chains B m) x :=
  vertex_ext rfl

variable {x y z : Chains B l}

/-- The restriction of the edge of a chain. -/
theorem chainNerve_map_cellEdge (F : x ⟶ y) :
    ((chainNerve B).map f.op).app _ (cellEdge F) =
      cellEdge (B := Chains B m) (x := x.as) (y := y.as) ((Chains.restrict f _ _).obj F) := by
  refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} _ _ h h' => by omega
  · fin_cases i <;> rfl
  · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
    rfl

/-- The restriction of the triangle of a transformation of chains. -/
theorem chainNerve_map_cellTriangle {F : x ⟶ y} {G : y ⟶ z} {H : x ⟶ z} (θ : F ≫ G ≅ H) :
    ((chainNerve B).map f.op).app _ (cellTriangle θ) =
      cellTriangle (B := Chains B m) (x := x.as) (y := y.as) (z := z.as)
        (f := (Chains.restrict f _ _).obj F) (g := (Chains.restrict f _ _).obj G)
        (h := (Chains.restrict f _ _).obj H) ((Chains.restrict f _ _).mapIso θ) := by
  refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} h₁ h₂ h h' => ?_
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> first | exact absurd h' (by decide) | rfl
  · obtain ⟨rfl, rfl, rfl⟩ := eq_zero_one_two_of_lt h h'
    rfl

end ComparisonTheorems.TCPresentation
