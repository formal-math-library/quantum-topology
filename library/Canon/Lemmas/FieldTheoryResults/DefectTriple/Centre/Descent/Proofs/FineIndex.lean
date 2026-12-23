/-
The index of a fine arrow.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.FineArrows

/-!
# The index of a fine arrow

Over pointed finite sets an arrow of little cubes is fine exactly if no two members have the same
image off the base point.

## Main results

* `FieldTheoryResults.DefectTriple.isFineArrow_iff`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite CoherentNerve
open SSet.coneSlice InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d : ℕ} {W U : (SimplicialNerve (CubeFam d)) _⦋0⦌}

/-- The index of the edge of a morphism is the index of the morphism. -/
theorem hom_proj_edgeOf (f : point W ⟶ point U) :
    ComposableArrows.hom ((LittleCubesOperad.proj d).app (op ⦋1⦌)
      (SSet.yonedaEquiv (edgeOf (W := W) (U := U) f))) = CubeFam.Hom.index f := by
  show (CubeFam.indexFunctor d).map
    ((underlying (SSet.yonedaEquiv (edgeOf (W := W) (U := U) f))).map _) = _
  refine congrArg (CubeFam.indexFunctor d).map ?_
  refine (underlying_map _ _).trans ?_
  refine (SimplicialCategory.homEquiv' _ _).symm_apply_eq.2 ?_
  exact constSimplex_zero f

variable {Q : (SimplicialNerve (CubeFam d)) _⦋0⦌ → Prop}

/-- An arrow is fine exactly if its index sends no two members to one point off the base
point. -/
theorem isFineArrow_iff (b : ((ihom (Δ[1] : SSet.{0})).obj
    ((SimplicialNerve (CubeFam d)).fullSubcomplex_o Q : SSet.{0})) _⦋0⦌) :
    let c : ComposableArrows FinPtd.{0} 1 := (LittleCubesOperad.proj d).app (op ⦋1⦌)
      (SSet.yonedaEquiv
        (SSet.sectionVertexMap b ≫ ((SimplicialNerve (CubeFam d)).fullSubcomplex_o Q).ι))
    IsFineArrow b ↔ ∀ i j : Fin (c.obj 0).card,
      ComposableArrows.hom c i = ComposableArrows.hom c j →
      ComposableArrows.hom c i ≠ none → i = j := by
  intro c
  let E := SSet.sectionVertexMap b ≫ ((SimplicialNerve (CubeFam d)).fullSubcomplex_o Q).ι
  obtain ⟨f, hf⟩ := exists_eq_edgeOf (W := E.app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
    (U := E.app _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) E rfl rfl
  have hiff : ∀ (W U : (SimplicialNerve (CubeFam d)) _⦋0⦌) (g : point W ⟶ point U),
      E = edgeOf g →
      ((∀ i j : Fin (c.obj 0).card, ComposableArrows.hom c i = ComposableArrows.hom c j →
        ComposableArrows.hom c i ≠ none → i = j) ↔ IsFineHom g) := fun W U g hg => by
    rw [show c = (LittleCubesOperad.proj d).app (op ⦋1⦌) (SSet.yonedaEquiv (edgeOf g)) from
      congrArg (fun e => (LittleCubesOperad.proj d).app (op ⦋1⦌) (SSet.yonedaEquiv e)) hg]
    rw [hom_proj_edgeOf]
    refine ⟨fun h i i' a hi hi' => h i i' (hi.trans hi'.symm) (by
      rw [hi]; exact Option.some_ne_none a), fun h i j hij hi => ?_⟩
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hi
    exact h i j a ha (hij.symm.trans ha)
  exact ⟨fun h => (hiff _ _ f hf).2 (h _ _ f hf), fun h W U g hg => (hiff W U g hg).1 h⟩

end FieldTheoryResults.DefectTriple
