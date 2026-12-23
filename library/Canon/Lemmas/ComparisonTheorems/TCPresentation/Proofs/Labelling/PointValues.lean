/-
The values of chains of algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.Values

/-!
# The values of chains of algebras

The value, at the identity of `⟨1⟩`, of one chain of maps into the first power of a row.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.pointValue`: the value, a map to the row.
* `ComparisonTheorems.TCPresentation.lift_const_comp_levelValue`: the values of a family at its vertices.
* `ComparisonTheorems.TCPresentation.levelValue_const`: the value of a constant family.
* `ComparisonTheorems.TCPresentation.pointValue_map`: the value is natural in the multi-index.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat HigherCat.Bridge

namespace ComparisonTheorems.TCPresentation

/-- The value of a constant map at a vertex. -/
theorem const_app_vertex {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app _ x = y := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  rw [SSet.const_app]
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [h]
  exact congrArg (fun f => f y) (Y.map_id (op ⦋0⦌))

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {K K' : Fin (n + 1 + m) → SimplexCategory} {L : SSet.{u}}

/-- The value of a chain of maps into the first power of a row at the identity of `⟨1⟩`. -/
noncomputable def pointValue (y : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    chainDomain n m K ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K)) :=
  lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ levelValue (L := Δ[0]) (SSet.const y)

/-- The values of a family at the vertices. -/
theorem lift_const_comp_levelValue (x : L ⟶ ((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K))
    (l : L _⦋0⦌) : lift (𝟙 _) (SSet.const l) ≫ levelValue x = pointValue (x.app _ l) := by
  rw [pointValue, ← SSet.const_comp, levelValue_comp,
    CartesianMonoidalCategory.lift_whiskerLeft_assoc, SSet.const_comp, const_app_vertex]

/-- The value of a constant family. -/
theorem levelValue_const (y : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    levelValue (SSet.const y : L ⟶ _) = fst _ _ ≫ pointValue y := by
  have h : (SSet.const y : L ⟶ _) = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫
      (SSet.const y : Δ[0] ⟶ _) := rfl
  rw [h, levelValue_comp, pointValue]
  refine Eq.trans (congrArg (· ≫ levelValue (L := Δ[0]) (SSet.const y)) ?_) (Category.assoc _ _ _)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.comp_id]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The value is natural in the multi-index. -/
theorem pointValue_map (w : K' ⟶ K) (y : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    pointValue ((((rowsAmbient 𝒱 n).obj (1 : ℕ)).map w.op).app _ y) =
      chainDomainMap w ≫ pointValue y ≫ 𝒱.map ((dropFunctor (n + 1) m).map w).op := by
  rw [pointValue, ← SSet.const_comp, levelValue_map, pointValue]
  simp only [← Category.assoc]
  congr 2

end ComparisonTheorems.TCPresentation
