import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.UniverseLift
import Canon.Lemmas.FoundationalLemmas.LittleCubes.ProjOperad
import Canon.Lemmas.FurtherNotions.LittleCubes.InertEdges

/-!
# The operads of little cubes over pointed finite sets

The ∞-operad of little `k`-cubes in any universe, over the nerve of pointed finite sets and pointed
maps.  Its inert edges are all edges over inert maps.

## Main definitions and results

* `ComplementaryLemmas.LittleCubesTower.proj`: the map to pointed finite sets.
* `ComplementaryLemmas.LittleCubesTower.isInfinityOperad_proj`: the little cubes form an ∞-operad.
* `ComplementaryLemmas.LittleCubesTower.isInertOver_proj_iff`: the inert edges.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.LittleCubesTower

variable {k : ℕ}

/-- The map of the little `k`-cubes to the nerve of pointed finite sets and pointed maps. -/
def proj (k : ℕ) : LittleCubesOperad.lift.{u} k ⟶ finPointedNerve.{u} :=
  LittleCubesOperad.liftProj k ≫ nfinHom

/-- The little `k`-cubes form an ∞-operad in every universe. -/
theorem isInfinityOperad_proj (k : ℕ) : SSet.IsInfinityOperad (proj.{u} k) := by
  have w : (Iso.refl (LittleCubesOperad k)).hom ≫ LittleCubesOperad.proj k ≫ nfinIso.hom =
    LittleCubesOperad.proj k ≫ nfinIso.hom := Category.id_comp _
  exact UniverseLift.isInfinityOperad ((and_congr (quasicategory_iff_innerFibrations _ w)
    (and_congr (inert_lift_iff _ w) (and_congr (relative_product_iff _ w)
      (segal_exists_iff _ w)))).1 (FoundationalLemmas.LittleCubes.isInfinityOperad_proj k))

/-- In the operad of little cubes the inert edges are the edges over inert maps. -/
theorem isInertOver_proj_iff (e : (LittleCubesOperad.lift.{u} k) _⦋1⦌) :
    IsInertOver (proj k) e ↔ FinPointed.inert ((proj k).app _ e).down.hom := by
  refine ⟨And.left, fun h => ⟨h, (UniverseLift.isCocartesianEdge_iff
    (p := LittleCubesOperad.proj k ≫ nfinIso.hom) UniverseLift.finPointedIso e.down).2 ?_⟩⟩
  have h₁ := ((FurtherNotions.SingleCube.isInertEdgeOver_liftProj_iff (n := k) ⟨e.down⟩).2
    ((inert_nfinIso_hom_iff ((LittleCubesOperad.liftProj.{1} k).app _ ⟨e.down⟩)).1 h)).2
  have w : SSet.uliftFunctor.{1, 0}.map (LittleCubesOperad.proj k) ≫ NFin.liftIso.{1}.hom =
    LittleCubesOperad.liftProj.{1} k := rfl
  rw [← w] at h₁
  refine isCocartesianEdge_of_iso (Iso.refl (LittleCubesOperad k)) nfinIso (Category.id_comp _)
    (isCoCartesianEdge_of_iso (p := LittleCubesOperad.proj k) (Iso.refl _) (Iso.refl _) (by simp)
      ((UniverseLift.isCocartesianEdge_iff NFin.liftIso.{1} e.down).1 ?_))
  exact isCocartesianEdge_of_iso (O₁ := LittleCubesOperad.lift.{1} k) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans (Category.comp_id _).symm) h₁

end ComplementaryLemmas.LittleCubesTower

end
