import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.Reversal

/-!
# Reversed folded sections

A reversed folded section is the folded section read at the maps with every direction reversed.

## Main results

* `Canon.FoldGrid.reversedSection_eq_revSection`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

namespace FoldGrid

variable {S : SymmetricMonoidalQuasicategory.{u}} {k : MultiSimplex 2}
  (A : NerveSection (nerveMap count) S.diagram)
  (U : LowerSet (∀ i, Fin (((MultiSimplex.revAll 2).obj k i).len + 1)))

theorem inv_oneLabel_app (X : (MultiSimplex 2)ᵒᵖ) :
    (inv (S.oneLabel 2)).app X =
      S.diagram.map (SegalGamma.oneSmashInv ((SegalGamma.ofSimplices 2).obj X)) := by
  rw [NatIso.isIso_inv_app]
  refine IsIso.inv_eq_of_hom_inv_id ?_
  exact (S.diagram.map_comp _ _).symm.trans
    ((congrArg S.diagram.map (SegalGamma.oneSmash_inv _)).trans (S.diagram.map_id _))

/-- **A reversed folded section is the folded section, reversed.** -/
theorem reversedSection_eq_revSection :
    reversedSection A U = S.revSection (fun _ ↦ true) (foldedSection U A) := by
  refine NerveSection.ext (funext fun m ↦ funext fun c ↦ ?_)
  let d : (Over k)ᵒᵖ := ComposableArrows.right c
  let d' : (Over ((MultiSimplex.revAll 2).obj k))ᵒᵖ :=
    (Over.post (MultiSimplex.revAll 2)).op.obj d
  let a := A.app (m := m) (c ⋙ reversedGrids U)
  have hl : S.diagram.map ((reversedEdges U).app d) ≫ (inv (S.oneLabel 2)).app (op d.unop.left) =
      S.diagram.map ((foldEdges U).app d') ≫ (inv (S.oneLabel 2)).app (op d'.unop.left) ≫
        (S.revPush (fun _ ↦ true) (SegalGamma.mk 1)).app (op d.unop.left) := by
    rw [inv_oneLabel_app, inv_oneLabel_app]
    refine Eq.trans ((S.diagram.map_comp _ _).symm.trans
      (congrArg S.diagram.map (SegalGamma.Hom.ext (funext fun i ↦ ?_))))
      ((S.diagram.map_comp _ _).trans (congrArg (_ ≫ ·) (S.diagram.map_comp _ _)))
    show some _ = some _
    refine congrArg some (Fin.ext ?_)
    have h : ∀ {N : ℕ} (x : Fin N),
        (finProdFinEquiv.symm (Fin.cast (one_mul N).symm x)).2 = x :=
      fun x ↦ Fin.ext (Nat.mod_eq_of_lt x.2)
    simp [reversedEdge]
    exact (congrArg (fun x ↦ ((SegalGamma.revTuple d.unop.left x : Fin _) : ℕ)) (h _)).symm
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hl m) a

end FoldGrid

end Canon
