import Canon.AlgebraicTopology.Quasicategory.Shape
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.RepresentableExamples
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge
import Canon.Lemmas.InfinityCat.UnderObjectsCorrespondence
import Canon.Lemmas.InfinityCat.UniversalArrowRestriction
import Canon.Lemmas.SSet.ConeSpaceInitial

/-!
# Zero objects among the pointed objects at a vertex

The arrows `t ⟶ x` out of a terminal object `t` have a zero object: every such arrow with a terminal
target is one.  It is final since its target is, and initial since it is invertible.

## Main results

* `ComplementaryLemmas.isStronglyFinal_underObjects`: objects under a vertex with final target are final.
* `ComplementaryLemmas.isZeroVertex_pointedObjects`: pointed objects with terminal underlying object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace ComplementaryLemmas

/-- An object under a vertex is final when its underlying object is. -/
theorem isStronglyFinal_underObjects {X : SSet.{u}} {t : X _⦋0⦌}
    {w : (underObjects (𝟙 X) t) _⦋0⦌}
    (hw : IsStronglyFinal ((underObjects.base (𝟙 X) t).app _ w)) : IsStronglyFinal w := by
  have hT := fun {Y : SSet.{u}} (f g : Y ⟶ Δ[0]) => stdSimplex.isTerminalObj₀.hom_ext f g
  intro n σ hσ
  obtain ⟨l, hl, -⟩ := underObjects.isFinalOver_postcompTo (π := stdSimplex.isTerminalObj₀.from X)
    rfl (w := w) (fun n σ _ _ hσ => (hw n σ hσ).imp fun _ hl => ⟨hl, hT _ _⟩) n σ
    (underObjects.mk (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _) (hT _ _)
      (hT _ _)) (underObjects.hom_ext (hT _ _) (hT _ _)) hσ
  exact ⟨l, hl⟩

/-- Every object is the underlying object of a pointed object when it is the base point. -/
theorem exists_forget_eq {X : SSet.{u}} (t : X _⦋0⦌) :
    ∃ v : (pointedObjects X t) _⦋0⦌, (pointedObjects.forget X t).app _ v = t := by
  obtain ⟨σ, -, hσe⟩ := exists_isIso_underObjects_to_comma (𝟙 X) t
  have h : σ ≫ pointedObjects.forget X t = underObjects.base (𝟙 X) t := by
    rw [pointedObjects.forget, reassoc_of% hσe, lift_snd]
  exact ⟨σ.app _ (underObjects.ofEdge (G := 𝟙 X) (Edge.id t)), (ConcreteCategory.congr_hom
    (NatTrans.congr_app h (op ⦋0⦌)) _).trans (underObjects.base_ofEdge _)⟩

/-- A pointed object with terminal underlying object is a zero object among the pointed objects. -/
theorem isZeroVertex_pointedObjects {X : SSet.{u}} [Quasicategory X] {t : X _⦋0⦌}
    (ht : IsHomTerminal X t) {v : (pointedObjects X t) _⦋0⦌}
    (hv : IsHomTerminal X ((pointedObjects.forget X t).app _ v)) :
    IsZeroVertex (pointedObjects X t) v := by
  obtain ⟨σ, hσ, hσe⟩ := exists_isIso_underObjects_to_comma (𝟙 X) t
  obtain ⟨w, rfl⟩ : ∃ w, σ.app _ w = v := ⟨(inv σ).app _ v,
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id σ) _) v⟩
  obtain ⟨d, e, rfl⟩ := underObjects.exists_ofEdge_eq w
  have hd : (pointedObjects.forget X t).app _ (σ.app _ (underObjects.ofEdge e)) = d := by
    have h : σ ≫ pointedObjects.forget X t = underObjects.base (𝟙 X) t := by
      rw [pointedObjects.forget, reassoc_of% hσe, lift_snd]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).trans
      (underObjects.base_ofEdge e)
  rw [hd] at hv
  have := underObjects.quasicategory (𝟙 X) t
  have : Quasicategory (pointedObjects X t) := quasicategory_of_iso (asIso σ)
  have hv' := (isStronglyFinal_iff_isHomTerminal _).2 hv
  refine ⟨IsStronglyInitial.isHomInitial ((isStronglyInitial_app_iff_of_isIso σ _).2
    (underObjects.isStronglyInitial_of_isUniversalArrow ?_)),
    (isHomTerminal_iff_of_iso (asIso σ) _).2 ((isStronglyFinal_iff_isHomTerminal _).1
      (isStronglyFinal_underObjects ((congrArg IsStronglyFinal (underObjects.base_ofEdge e)).mpr
        hv')))⟩
  exact (RepresentableExamples.isUniversalArrow_iso (Iso.refl X) t).of_isInvertibleEdge (d' := d) e
    (((isStronglyFinal_iff_isHomTerminal _).2 ht).isInvertibleEdge hv' e) (Edge.CompStruct.idComp e)

end ComplementaryLemmas
