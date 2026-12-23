/-
The readings of maps on the product with a triangle.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Compatible.Homotopies

/-!
# The readings of maps on the product with a triangle

A map from the product of `K` with a triangle to the Duskin nerve of a bicategory is read as three
transformations of diagrams of shape `K` with an isomorphism of the composite of two of them with
the third.

* `ComparisonTheorems.TCPresentation.exists_isReadAs_const`: maps that are constant at the end are read as
  cocones.
* `ComparisonTheorems.TCPresentation.exists_isReadAs_of_faces`: the reading of a triangle.
-/

universe v

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve
open MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComparisonTheorems.TCPresentation

open Diagrams

variable {B : Type (v + 1)} [Bicategory.{v, v} B] {K : SSet.{v + 1}}

/-- The faces of the reading of a map on the product with a triangle. -/
theorem δ_curry (G : K ⊗ Δ[2] ⟶ duskinNerve B) (i : Fin 3) :
    (duskinNerve (Diagrams K B)).δ i (curry (Diagram.homEquiv.symm G)) =
      curry (Diagram.homEquiv.symm (K ◁ stdSimplex.δ i ≫ G)) := by
  rw [homEquiv_symm_comp]
  exact curry_comap _ _

/-- The source of the reading of a map on a cylinder. -/
theorem δ_one_curry (c : K ⊗ Δ[1] ⟶ duskinNerve B) :
    (duskinNerve (Diagrams K B)).δ 1 (curry (Diagram.homEquiv.symm c)) =
      cellVertex ⟨Diagram.homEquiv.symm (ι₀ ≫ c)⟩ := by
  rw [← read_app_funSimplex, ← read_app_mapVertex, ← (MapEdge.mapEdge c rfl rfl).src_eq]
  exact (SSet.δ_naturality_apply (read K B) 1 _).symm

/-- The target of the reading of a map on a cylinder that is constant at the end. -/
theorem δ_zero_curry {c : K ⊗ Δ[1] ⟶ duskinNerve B} {Z : B}
    (h : ι₁ ≫ c = SSet.const (cellVertex Z)) :
    (duskinNerve (Diagrams K B)).δ 0 (curry (Diagram.homEquiv.symm c)) =
      cellVertex (const K Z) := by
  rw [← read_app_funSimplex]
  exact (SSet.δ_naturality_apply (read K B) 0 _).symm.trans
    ((congrArg ((read K B).app _) ((MapEdge.mapEdge c rfl h).tgt_eq.trans
      (constFunctor_app _).symm)).trans (constRead_cellVertex K Z))

/-- A map on a cylinder that is constant at the end is read as a cocone. -/
theorem exists_isReadAs_const {c : K ⊗ Δ[1] ⟶ duskinNerve B} {Z : B}
    (h : ι₁ ≫ c = SSet.const (cellVertex Z)) :
    ∃ (X : Diagrams K B) (F : X ⟶ const K Z), IsReadAs c F := by
  obtain ⟨F, hF⟩ := exists_cellEdge_eq (δ_one_curry c) (δ_zero_curry h)
  exact ⟨_, F, hF.symm⟩

/-- A map on the product with a triangle is read as a triangle of transformations, if two of its
faces are read as given transformations to the same diagram. -/
theorem exists_isReadAs_of_faces {G : K ⊗ Δ[2] ⟶ duskinNerve B} {X Y Z : Diagrams K B} {F : X ⟶ Z}
    {F' : Y ⟶ Z} (h₁ : IsReadAs (K ◁ stdSimplex.δ 1 ≫ G) F)
    (h₀ : IsReadAs (K ◁ stdSimplex.δ 0 ≫ G) F') :
    ∃ Λ : X ⟶ Y, IsReadAs (K ◁ stdSimplex.δ 2 ≫ G) Λ ∧ Nonempty (Λ ≫ F' ≅ F) := by
  have h₁ := (δ_curry G 1).trans h₁
  have h₀ := (δ_curry G 0).trans h₀
  obtain ⟨Λ, hΛ⟩ := exists_cellEdge_eq (x := X) (y := Y)
    (E := (duskinNerve (Diagrams K B)).δ 2 (curry (Diagram.homEquiv.symm G)))
    ((δ_comp_δ_apply (i := 1) (j := 1) le_rfl _).trans
      ((congrArg ((duskinNerve (Diagrams K B)).δ 1) h₁).trans (δ_one_cellEdge F)))
    ((δ_comp_δ_apply (i := 0) (j := 1) (by decide) _).trans
      ((congrArg ((duskinNerve (Diagrams K B)).δ 1) h₀).trans (δ_one_cellEdge F')))
  obtain ⟨θ, -⟩ := exists_cellTriangle_eq hΛ.symm h₀ h₁
  exact ⟨Λ, (δ_curry G 2).symm.trans hΛ.symm, ⟨θ⟩⟩

end ComparisonTheorems.TCPresentation
