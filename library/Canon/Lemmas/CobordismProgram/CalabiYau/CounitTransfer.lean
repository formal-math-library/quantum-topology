import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.CobordismProgram.TwoObjectsLevels
import Canon.Lemmas.CobordismProgram.TwoObjectsMap
import Canon.Lemmas.HigherCat.AdjunctionNamed
import Canon.Lemmas.HigherCat.TensorComplete

/-!
# Products of targets and images of counits

The levelwise product of two symmetric monoidal complete `(∞,2)`-categories is one, and a map of
complete 2-fold Segal spaces takes the counit of an adjunction to the counit of an adjunction.

## Main results

* `CobordismProgram.isSymmetricMonoidalComplete_tensor`
* `CobordismProgram.IsCounitArrow.map`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat

noncomputable section

namespace CobordismProgram

section Tensor

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}

/-- The product of two symmetric monoidal complete 2-fold Segal spaces is one. -/
theorem isSymmetricMonoidalComplete_tensor (hA : IsSymmetricMonoidalComplete A)
    (hB : IsSymmetricMonoidalComplete B) : IsSymmetricMonoidalComplete (A ⊗ B) := by
  refine ⟨⟨fun m => isNFoldSegal_tensor (hA.1.1 m) (hB.1.1 m), fun m k => ?_⟩,
    fun m => (hA.2 m).tensor (hB.2 m)⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = op k' := ⟨k.unop, rfl⟩
  have := (hA.2 m).2.1 k
  have := (hB.2 m).2.1 k
  have := (hA.2 (1 : ℕ)).2.1 k
  have := (hB.2 (1 : ℕ)).2.1 k
  exact isWeakEquivalence_pi_lift_tensorHom
    (fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app (op k))
    (fun β : Fin m => (B.map (SegalGamma.segalMorphism m β)).app (op k))
    (hA.1.2 m (op k)) (hB.1.2 m (op k))

end Tensor

section Map

variable {Y Y' : NUpleSimplicialSpace.{0} (1 + 1)} (f : Y ⟶ Y')

/-- The map of pairs of levels. -/
abbrev pairLevelsMap : pairLevels Y ⟶ pairLevels Y' :=
  Functor.whiskerRight ((splitFirst 1).map f) _

/-- Forgetting the labels commutes with a map. -/
theorem twoObjectsMap_fst (a : Fin 2 → Y.Obj) :
    twoObjectsMap f (a := a) (fun _ => rfl) ≫ twoObjectsFst Y' (NUpleSimplicialSpace.objMap f ∘ a) =
      twoObjectsFst Y a ≫ pairLevelsMap f := by
  refine NatTrans.ext (funext fun i => NatTrans.ext (funext fun j => ?_))
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    twoObjectsFst_app_app, twoObjectsFst_app_app]
  exact hoPullback.map_fst _ _ _ (NatTrans.congr_app (uncurry_vertexMaps_comp f) _)
    (NatTrans.congr_app (uncurry_labelPowers_comp f fun _ => rfl) _)

/-- The image of a counit is a counit. -/
theorem IsCounitArrow.map (hY : IsCompleteNFoldSegal Y) (hY' : IsCompleteNFoldSegal Y')
    {t : ((pairLevels Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {e : HoArrow (pairLevels Y _⦋1⦌)}
    (h : IsCounitArrow Y hY t e) :
    IsCounitArrow Y' hY' ((((pairLevelsMap f).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t)
      (e.map ((pairLevelsMap f).app (op ⦋1⦌))) := by
  obtain ⟨htgt, a, ω, η, ε, W, v, hadj, hW, hs, ht, hv, hε⟩ := h
  let g := twoObjectsMap f (a := a) fun _ => rfl
  let p := pairLevelsMap f
  have hpt : ∀ (i : ℕ) (z : (((twoObjects Y a) _⦋i⦌) _⦋0⦌) _⦋0⦌),
      (((twoObjectsFst Y' (NUpleSimplicialSpace.objMap f ∘ a)).app (op ⦋i⦌)).app
          (op ⦋0⦌)).app (op ⦋0⦌) (((g.app (op ⦋i⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z) =
        ((p.app (op ⦋i⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          ((((twoObjectsFst Y a).app (op ⦋i⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z) := fun i z =>
    congrArg (fun t => ((t.app (op ⦋i⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z) (twoObjectsMap_fst f a)
  have he : (e.map (p.app (op ⦋1⦌))).tgt = edgeOf (pairLevels Y')
      (((p.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t) 2 2 := by
    rw [HoArrow.tgt_map, htgt]
    exact (edgeOf_map p t 2 2).symm
  refine ⟨he, _, _, _, _, W.map (p.app (op ⦋2⦌)), v.map (p.app (op ⦋1⦌)),
    UnitCounitCellOf.map g hadj, hW.map _, ?_, ?_, ?_, ?_⟩
  · rw [HoArrow.src_map, hs]
    refine (hpt 2 _).symm.trans (congrArg _ ?_)
    exact (triangleOf_map g ω 0 1 2).symm
  · rw [HoArrow.tgt_map, ht]
  · erw [HoArrow.map_map_op p (SimplexCategory.δ 1) W]
    exact hv.map _
  · rw [HoArrow.map_map_op p (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl) W,
      HoArrow.map_map, show g.app (op ⦋1⦌) ≫ (twoObjectsFst Y' _).app (op ⦋1⦌) = _ from
        congrArg (fun t => t.app (op ⦋1⦌)) (twoObjectsMap_fst f a)]
    rw [NatTrans.comp_app, ← HoArrow.map_map]
    exact hε.map _

end Map

end CobordismProgram
