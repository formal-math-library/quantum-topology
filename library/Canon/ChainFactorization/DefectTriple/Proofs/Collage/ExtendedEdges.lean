/-
Functors extended by colimits invert edges with cofinal slices.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Monoidal
import Canon.ChainFactorization.DefectTriple.Proofs.KanMembers
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver

/-!
# Functors extended by colimits invert edges with cofinal slices

A map extended by colimits from the vertices with a property takes at each vertex the colimit of
its values on the slice.  So it inverts an edge over an identity as soon as a family in the slice
over the edge is cofinal in the slices at both ends.

See more: Lurie, *Higher topos theory*, 4.3.2.13 and Proposition 4.1.1.8.

## Main results

* `FieldTheoryResults.DefectTriple.isEquivalenceEdge_app_of_hasSectionColimit`: colimit cocones at the
  two ends suffice.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification InfinityCat.DiskKanExtension HomologyTheories
open FactorizationHomology.Bridge (HasSectionColimit)
open Canon (SegalGamma)
open Canon.RelativeExtension

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {X V : SSet.{u}} {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop} {q : V ⟶ NFin.{u}}

/-- The chain under an edge over an identity is constant. -/
theorem exists_baseChain_map_eq_eqToHom {e : X _⦋1⦌} {v : NFin.{u} _⦋0⦌}
    (he : π.app _ e = NFin.σ 0 v) :
    ∃ r, (baseChain (π ≫ toSegalNerve) e).map (homOfLE (Fin.le_last (0 : Fin 2))) =
      eqToHom r := by
  have key : ∀ (b : ComposableArrows SegalGamma 1) (_ : b = (NFin.σ 0 v : ComposableArrows
      FinPtd.{u} 1) ⋙ FinPtd.toSegal),
      ∃ r, b.map (homOfLE (Fin.le_last (0 : Fin 2))) = eqToHom r := by
    rintro _ rfl
    exact ⟨rfl, (congrArg FinPtd.toSegal.map ((v : ComposableArrows FinPtd.{u} 0).map_id _)).trans
      (FinPtd.toSegal.map_id _)⟩
  exact key _ (congrArg (fun b : ComposableArrows FinPtd.{u} 1 ↦ b ⋙ FinPtd.toSegal) he)

/-- **A map with colimit cocones at both ends of an edge inverts it when its slices are
cofinal.** -/
theorem isEquivalenceEdge_app_of_hasSectionColimit (hq : InfinityCat.IsSymmetricMonoidal q)
    {F : X ⟶ V} {b : X ⟶ elements q}
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π)
    (hbF : AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) F) {e : X _⦋1⦌}
    (hcol : ∀ i : Fin 2, ¬ P (X.map (vertexMap i).op e) →
      HasSectionColimit P b hb (X.map (vertexMap i).op e)) {v : NFin.{u} _⦋0⦌}
    (he : π.app _ e = NFin.σ 0 v) {K : SSet.{u}} (T : K ⟶ overSimplex P e)
    (h₀ : SSet.IsCofinal (T ≫ toSlice P e 0)) (h₁ : SSet.IsCofinal (T ≫ toSlice P e 1)) :
    IsEquivalenceEdge_o (Edge.mk' (F.app _ e)) := by
  have hin : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  let Φ := sectionOfMap (b ≫ elementsToRelativeNerve q) hb
  have hΦ : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (b ≫ elementsToRelativeNerve q) (Φ.toMap ≫ (segalReindexIso (straighten q)).hom) := by
    have := quasicategory_relativeNerve_finPtd (straighten q)
      (fun _ ↦ quasicategory_straightenObj hq.isCoCartesianFibration _)
    have := innerFibration_of_quasicategory_nerve (relativeNerveBase (straighten q))
    have h : mapOfSection Φ = b ≫ elementsToRelativeNerve q := mapOfSection_sectionOfMap _ hb
    exact h ▸ AreNaturallyEquivalentOver.refl_of_quasicategory _ _
  have hcol' : ∀ (i : Fin 2) {c : SegalGamma}
      (h : vertexObj (π ≫ toSegalNerve) (X.map (vertexMap i).op e) ⟶ c),
      (∃ r, h = eqToHom r) → IsColimitCylinder
        (sliceCocone (π ≫ toSegalNerve) (P := P) Φ (X.map (vertexMap i).op e) h)
        (vertexValue (π ≫ toSegalNerve) Φ (X.map (vertexMap i).op e) h) := by
    rintro i c _ ⟨rfl, rfl⟩
    have : Quasicategory ((FinPtd.ofSegal.{u} ⋙ straighten q).obj
        (vertexObj (π ≫ toSegalNerve) (X.map (vertexMap i).op e))) :=
      quasicategory_straightenObj hq.isCoCartesianFibration _
    by_cases hx : P (X.map (vertexMap i).op e)
    · exact isColimitCylinder_sliceCocone_of_prop Φ hx _
    · exact hcol i hx
  have : Quasicategory ((FinPtd.ofSegal.{u} ⋙ straighten q).obj
      ((baseChain (π ≫ toSegalNerve) e).obj (Fin.last 1))) :=
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have hval := isEquivalenceEdge_val P Φ e (𝟙 _) T
    ((h₀.isColimitCylinder_precomp_iff (ι₁_comp_sliceCocone Φ _ _)).2 (hcol' _ _ (by
      obtain ⟨r, hr⟩ := exists_baseChain_map_eq_eqToHom he
      exact ⟨_, (Category.comp_id _).trans ((congrArg (eqToHom _ ≫ ·) hr).trans
        (eqToHom_trans _ _))⟩)))
    ((h₁.isColimitCylinder_precomp_iff (ι₁_comp_sliceCocone Φ _ _)).2 (hcol' _ _ (by
      obtain ⟨r, hr⟩ := exists_restrictHom_eq_eqToHom (p := π ≫ toSegalNerve)
        (vertexMap (1 : Fin 2)).op e rfl
      exact ⟨_, (Category.comp_id _).trans hr⟩)))
  have hcc : IsCoCartesianEdge q ((b ≫ elementsToTotal q).app _ e) :=
    (isCoCartesianEdge_iff_isEquivalenceEdge_val hq hΦ e).2 hval
  have hFe := (hbF.isCoCartesianEdge_app_iff hq.isCoCartesianFibration e).1 hcc
  refine hFe.isEquivalenceEdge hin (v := v) ?_
  have hbq : (b ≫ elementsToTotal q) ≫ q = π :=
    (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) ((elementsToTotal_comp (I := FinPtd.{u})
      (p := q)).trans (elementsToRelativeNerve_base (I := FinPtd.{u}) (p := q)).symm)).trans
        ((Category.assoc _ _ _).symm.trans hb))
  have hFq : F ≫ q = π := by
    obtain ⟨-, h, -, rfl, hhq, -⟩ := hbF
    rw [Category.assoc, hhq, ← Category.assoc ι₁, ι₁_fst, Category.id_comp, hbq]
  exact (congrArg (fun k : X ⟶ NFin.{u} ↦ k.app (op ⦋1⦌) e) hFq).trans he

end FieldTheoryResults.DefectTriple

end
