/-
Splitting arrows of the total simplicial space into their edges.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Restrict

/-!
# Splitting an arrow into its horizontal and its vertical edge

Two maps of simplices, the first at least the second in every vertex, map triangles to triangles.
Along the two degeneracies from `⦋2⦌` to `⦋1⦌` every arrow of the total simplicial space is so the
long side of a simplex whose first short side is its horizontal edge and whose second is its
vertical edge.

## Main definitions and results

* `FusionFieldTheory.Codiagonal.skewMap`: the map of total simplicial spaces of two maps.
* `FusionFieldTheory.Codiagonal.skewMap_restrict`: its restrictions.
* `FusionFieldTheory.Codiagonal.exists_edge_split`: every arrow is the composite of its edges.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Index part corep corepMap model vertexIndex Sub)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {n n' : SimplexCategory} (φ₀ φ₁ : n ⟶ n')

/-- The map of squares of two maps of simplices. -/
def skewHom : plane n ⟶ plane n'
  | 0 => φ₀
  | 1 => φ₁

variable (hφ : ∀ x, (φ₁.toOrderHom x).val ≤ (φ₀.toOrderHom x).val) (r : ℕ)

/-- The map of triangles of two maps of simplices. -/
def skewShape : (part (triangle r n)).toDiagram ⟶ (part (triangle r n')).toDiagram :=
  Sub.lift ((part (triangle r n)).ι ≫ corepMap (vertexIndex r (skewHom φ₀ φ₁)))
    (part (triangle r n')) fun {d _} z ↦ (mem_triangle_iff (d := d) _).2 fun x y ↦
      (φ₁.toOrderHom.monotone ((mem_triangle_iff (d := d) _).1 z.2 x y)).trans (hφ _)

/-- The map of total simplicial spaces of two maps of simplices. -/
def skewMap (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    (total C r).obj (op n') ⟶ (total C r).obj (op n) :=
  Canon.mapSpace.precomp (skewShape φ₀ φ₁ hφ r) (model C)

/-- A rectangle below is still below after the two maps. -/
theorem IsBelow.skew (hφ : ∀ x, (φ₁.toOrderHom x).val ≤ (φ₀.toOrderHom x).val)
    {a b : SimplexCategory} {f : a ⟶ n} {g : b ⟶ n} (h : IsBelow f g) :
    IsBelow (f ≫ φ₀) (g ≫ φ₁) :=
  fun x y ↦ le_trans (φ₁.toOrderHom.monotone (h x y)) (hφ _)

/-- The restrictions after the map of two maps. -/
theorem skewMap_restrict (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) {a b : SimplexCategory}
    (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    skewMap φ₀ φ₁ hφ r C ≫ restrict C r f g h =
      restrict C r (f ≫ φ₀) (g ≫ φ₁) (IsBelow.skew φ₀ φ₁ hφ h) := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫
    (CobordismLow.Local.evalModel C _).hom) ?_)
  refine (Canon.mapSpace.precomp_comp _ _ _).symm.trans
    (congrArg (fun u ↦ Canon.mapSpace.precomp u (model C)) ?_)
  refine (cancel_mono (part (triangle r n')).ι).1 ((Category.assoc _ _ _).trans ?_)
  change boxLift r f g h ≫ (part (triangle r n)).ι ≫
    corepMap (vertexIndex r (skewHom φ₀ φ₁)) = _
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [boxLift_ι f g h, boxLift_ι, CobordismLow.Local.corepMap_comp,
    CobordismLow.Local.vertexIndex_comp]
  congr 2
  funext i; fin_cases i <;> rfl

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- **Every arrow is its horizontal edge followed by its vertical one.** -/
theorem exists_edge_split (E : ((total C r) _⦋1⦌) _⦋0⦌) :
    ∃ S : ((total C r) _⦋2⦌) _⦋0⦌,
      ((total C r).δ (1 : Fin 3)).app (op ⦋0⦌) S = E ∧
      (horEdge C r).app (op ⦋0⦌) (((total C r).δ (2 : Fin 3)).app (op ⦋0⦌) S) =
        (horEdge C r).app (op ⦋0⦌) E ∧
      (verEdge C r).app (op ⦋0⦌) (((total C r).δ (2 : Fin 3)).app (op ⦋0⦌) S) =
        (levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app (op ⦋0⦌) ((horEdge C r).app (op ⦋0⦌) E) ∧
      (horEdge C r).app (op ⦋0⦌) (((total C r).δ (0 : Fin 3)).app (op ⦋0⦌) S) =
        (levMap C r (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) ((verEdge C r).app (op ⦋0⦌) E) ∧
      (verEdge C r).app (op ⦋0⦌) (((total C r).δ (0 : Fin 3)).app (op ⦋0⦌) S) =
        (verEdge C r).app (op ⦋0⦌) E := by
  have hle : ∀ x : Fin 3, ((SimplexCategory.σ (0 : Fin 2)).toOrderHom x).val ≤
      ((SimplexCategory.σ (1 : Fin 2)).toOrderHom x).val := by decide
  let K := skewMap (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.σ (0 : Fin 2)) hle r C
  have key : ∀ (j : Fin 3) {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌)
      (h : IsBelow f g) (f' : a ⟶ ⦋1⦌) (g' : b ⟶ ⦋1⦌) (h' : IsBelow f' g'),
      (f ≫ SimplexCategory.δ j) ≫ SimplexCategory.σ (1 : Fin 2) = f' →
      (g ≫ SimplexCategory.δ j) ≫ SimplexCategory.σ (0 : Fin 2) = g' →
      K ≫ (total C r).δ j ≫ restrict C r f g h = restrict C r f' g' h' := by
    intro j a b f g h f' g' h' hf hg
    rw [SimplicialObject.δ, map_restrict, skewMap_restrict]
    exact restrict_congr hf hg _
  have ev : ∀ {Z : SSet.{0}} {j : Fin 3} {R : (total C r) _⦋1⦌ ⟶ Z}
      {R' : (total C r) _⦋1⦌ ⟶ Z}, K ≫ (total C r).δ j ≫ R = R' →
      R.app (op ⦋0⦌) (((total C r).δ j).app (op ⦋0⦌) (K.app (op ⦋0⦌) E)) = R'.app (op ⦋0⦌) E :=
    fun h ↦ ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) E
  refine ⟨K.app (op ⦋0⦌) E, ?_, ev (key 2 _ _ _ _ _ _ (by decide) (by decide)), ?_, ?_,
    ev (key 0 _ _ _ _ _ _ (by decide) (by decide))⟩
  · refine (ev (R := 𝟙 _) (R' := 𝟙 _) ?_).trans rfl
    rw [Category.comp_id]
    refine ((isPullback_edge C r).hom_ext ?_ ?_)
    · rw [Category.id_comp, Category.assoc]
      exact key 1 _ _ _ _ _ _ (by decide) (by decide)
    · rw [Category.id_comp, Category.assoc]
      exact key 1 _ _ _ _ _ _ (by decide) (by decide)
  · exact ev (R' := horEdge C r ≫ _) ((key 2 _ _ _ _ _ ((isBelow_const_zero _ _).precomp _ _)
      (by decide) (by decide)).trans
      (restrict_levMap _ _ _ _ _).symm)
  · exact ev (R' := verEdge C r ≫ _) ((key 0 _ _ _ _ _ ((isBelow_const_last _ _).precomp _ _)
      (by decide) (by decide)).trans
      (restrict_levMap _ _ _ _ _).symm)

end FusionFieldTheory.Codiagonal
