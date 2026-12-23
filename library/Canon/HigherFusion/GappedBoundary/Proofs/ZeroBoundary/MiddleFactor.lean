/-
Arrows of a Segal space that pass through a vertex of two composable arrows.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowEdges
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowLifts
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.ZeroClass
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.NullArcs

/-!
# Arrows through a middle vertex

If an arrow is, up to paths, the long edge of two composable arrows and there is at most one
morphism from its source to their middle vertex, then it absorbs the endomorphisms of its source.

## Main results

* `HigherFusion.comp_eq_self_of_longEdge`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable (arrowClass exists_comp_arrowClass exists_iso_of_arrowClass_eq)

noncomputable section

namespace HigherFusion

/-- The selection of a vertex of two composable arrows. -/
abbrev twoVertex (j : Fin 3) : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋2⦌, zeroIndex 0) :=
  fun i => Fin.cases (SimplexCategory.const ⦋0⦌ ⦋2⦌ j) (fun l => l.elim0) i

variable {Z : NUpleSimplicialSpace.{0} 1}

/-- An end of an edge of two composable arrows is one of their vertices. -/
theorem zeroSlice_map_δ_eq_objZero (t : (Z.zeroSlice _⦋2⦌) _⦋0⦌) {i : Fin 2} {j k : Fin 3}
    (h : SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.δ j =
      SimplexCategory.const ⦋0⦌ ⦋2⦌ k) :
    (Z.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
        ((Z.zeroSlice.δ j).app (op ⦋0⦌) t) =
      Z.objZero ((Z.map (twoVertex k).op).app (op ⦋0⦌) t) := by
  refine (map_map_eq Z ((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 (zeroIndex 0)) :
      ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 0)))
    ((consFunctor 0).map ((SimplexCategory.δ j, 𝟙 (zeroIndex 0)) :
      ((⦋1⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋2⦌, zeroIndex 0)))
    ?_ t).trans (map_map_eq Z (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) (twoVertex k)
      rfl t).symm
  funext l
  fin_cases l
  exact h.trans ((congrArg (· ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ k)
    (Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _)).trans (Category.id_comp _)).symm

/-- **An arrow through a middle vertex with at most one morphism to it from the source absorbs
the endomorphisms of the source.** -/
theorem comp_eq_self_of_longEdge (hZ : IsCompleteNFoldSegal Z) {x z : Z.Obj}
    (φ : hoCat.mk x ⟶ hoCat.mk z) (t : (Z.zeroSlice _⦋2⦌) _⦋0⦌)
    (hφ : arrowClass hZ φ = SSet.π₀.mk ((Z.zeroSlice.δ 1).app (op ⦋0⦌) t))
    [Subsingleton (hoCat.mk x ⟶ hoCat.mk ((Z.map (twoVertex 1).op).app (op ⦋0⦌) t))]
    (s : hoCat.mk x ⟶ hoCat.mk x) : s ≫ φ = φ := by
  let y : Fin 3 → Z.Obj := fun k => (Z.map (twoVertex k).op).app (op ⦋0⦌) t
  obtain ⟨α, hα⟩ := exists_arrowClass_eq hZ (x := y 0) (y := y 1)
    ((Z.zeroSlice.δ 2).app (op ⦋0⦌) t) fun i => by
      fin_cases i
      · exact congrArg SSet.π₀.mk (zeroSlice_map_δ_eq_objZero t (k := 0) (by decide))
      · exact congrArg SSet.π₀.mk (zeroSlice_map_δ_eq_objZero t (k := 1) (by decide))
  obtain ⟨β, hβ⟩ := exists_arrowClass_eq hZ (x := y 1) (y := y 2)
    ((Z.zeroSlice.δ 0).app (op ⦋0⦌) t) fun i => by
      fin_cases i
      · exact congrArg SSet.π₀.mk (zeroSlice_map_δ_eq_objZero t (k := 1) (by decide))
      · exact congrArg SSet.π₀.mk (zeroSlice_map_δ_eq_objZero t (k := 2) (by decide))
  obtain ⟨w, hw⟩ := exists_comp_arrowClass hZ α β t hα hβ
  obtain ⟨i, j, rfl⟩ := exists_iso_of_arrowClass_eq hZ _ φ (hw.trans hφ.symm)
  have e : (s ≫ i.hom ≫ α : hoCat.mk x ⟶ hoCat.mk (y 1)) = i.hom ≫ α :=
    Subsingleton.elim (α := hoCat.mk x ⟶ hoCat.mk (y 1)) _ _
  simpa only [Category.assoc] using congrArg (fun r => r ≫ w.hom ≫ β ≫ j.hom) e

end HigherFusion

end
