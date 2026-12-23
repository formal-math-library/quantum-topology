import Canon.Bridge.Proofs.InfinityCat.Presheaves.CorepresentedDensity
import Canon.Bridge.Proofs.InfinityCat.Presheaves.LocallySmallYoneda
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.ArrowSlices
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit
import Canon.Lemmas.InfinityCat.UniversalArrowFullPart
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.DiskSlices
import Canon.Lemmas.Quasicategory.EvalAtRestriction

/-!
# Density of a restricted Yoneda embedding

Let `i : D ⟶ C` be a fully faithful functor of ∞-categories.  An object `X` of `C` represents a
presheaf on `D`, with value `Map(i d, X)` at `d`.  It is the colimit of the presheaves represented
by the objects of `D` over `X`.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.3.

## Main results

* `InfinityCat.isColimitCocone_comp_ofSlim_iff`: colimits over the two forms of a slice.
* `InfinityCat.isColimitCocone_restrictedYoneda`: density.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits SSet InfinityFoundations

noncomputable section

namespace InfinityCat

section Slice

variable {C D E K K' : SSet.{w}} [Quasicategory C] [Quasicategory D] [Quasicategory E] {i : D ⟶ C}
  {X : C _⦋0⦌} {b : K ⟶ D} {a : K ⟶ overVertex X} {b' : K' ⟶ D}
  {a' : K' ⟶ altSliceOver (SSet.yonedaEquiv.symm X)}

/-- A functor carries the tautological cocone on a base change of the slice over `X` to a colimit
cocone exactly when it does so for the fat slice. -/
theorem isColimitCocone_comp_ofSlim_iff (sq : IsPullback b a i (overVertex.forget X))
    (sq' : IsPullback b' a' i (altSliceOver.forget _)) (F : C ⟶ E) :
    IsColimitCocone (a ▷ Δ[1] ≫ (overVertex.toConst X).h ≫ F) (F.app _ X) ↔
      IsColimitCocone (a' ▷ Δ[1] ≫ altSliceOver.cocone X ≫ F) (F.app _ X) := by
  let φ : K ⟶ K' := sq'.lift b (a ≫ altSliceOver.ofSlim X)
    (by rw [Category.assoc, altSliceOver.ofSlim_forget, sq.w])
  have hφ : φ ≫ a' = a ≫ altSliceOver.ofSlim X := sq'.lift_snd _ _ _
  have hc : InfinityCat.IsCofinal φ := (Export.isCofinal_iff_o _).2
    (FieldTheoryResults.DefectTriple.isCofinal_of_isEquivalence
      (Published3.Links.DiskSlices.isEquivalence_of_comp_ofSlim sq sq' φ (sq'.lift_fst _ _ _) hφ))
  rw [← hc.isColimitCocone_precomp_iff (by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, altSliceOver.ι₁_cocone, const_comp, comp_const]),
    ← comp_whiskerRight_assoc, hφ, comp_whiskerRight_assoc,
    ← Category.assoc (altSliceOver.ofSlim X ▷ Δ[1]), altSliceOver.ofSlim_cocone,
    slimCocone_eq_toConst]

end Slice

variable {C D : SSet.{w + 1}} [Quasicategory C] {y : C ⟶ presheaves.{w} C}

/-- The values at `d` of the presheaves represented by the objects of `C` are corepresented by
`i d`. -/
theorem exists_isUniversalArrow_restrictedYoneda (hy : IsYonedaEmbedding y) (i : D ⟶ C)
    (d : D.op _⦋0⦌) :
    ∃ (c : D _⦋0⦌) (η : Edge kanComplexNerve.point.{w}
        (((y ≫ (pre (opFunctor.map i)).app kanComplexNerve.{w}) ≫ evalAt kanComplexNerve.{w} d).app
          _ (i.app _ c))),
      IsUniversalArrow ((y ≫ (pre (opFunctor.map i)).app kanComplexNerve.{w}) ≫
        evalAt kanComplexNerve.{w} d) η := by
  obtain ⟨el, -, hel⟩ := hy.exists_elements
  obtain ⟨⟨η, -, hη⟩, -⟩ := hel ((opFunctor.map i).app _ d)
  rw [Category.assoc, pre_app_comp_evalAt]
  exact ⟨opObjEquiv d, η, hη⟩

/-- **Density.**  Let `i : D ⟶ C` be fully faithful.  Then the presheaf on `D` represented by an
object `X` of `C` is the colimit of the ones represented by the objects of `D` over `X`. -/
theorem isColimitCocone_restrictedYoneda [Quasicategory D] {i : D ⟶ C} (hi : IsFullyFaithful i)
    (hy : IsYonedaEmbedding y) {K : SSet.{w + 1}} (X : C _⦋0⦌)
    {a : K ⟶ altSliceOver (SSet.yonedaEquiv.symm X)} {b : K ⟶ D}
    (sq : IsPullback a b (altSliceOver.forget _) i) :
    IsColimitCocone (a ▷ Δ[1] ≫ altSliceOver.cocone X ≫
        y ≫ (pre (opFunctor.map i)).app kanComplexNerve.{w})
      ((y ≫ (pre (opFunctor.map i)).app kanComplexNerve.{w}).app _ X) := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  refine isColimitCocone_of_evalAt ?_ fun d ↦ ?_
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁, altSliceOver.ι₁_cocone, const_comp, comp_const]
  · obtain ⟨c, η, hη⟩ := exists_isUniversalArrow_restrictedYoneda hy i d
    obtain ⟨v, hcv, hv, hvη⟩ := exists_isStronglyInitial_of_isUniversalArrow (d := c)
      (G := i ≫ (y ≫ (pre (opFunctor.map i)).app kanComplexNerve.{w}) ≫
        evalAt kanComplexNerve.{w} d) η (hη.comp_fullyFaithful hi)
    rw [Category.assoc, Category.assoc]
    exact (isColimitCocone_comp_ofSlim_iff (baseChange.isPullback i _) sq.flip _).1
      (isColimitCocone_iff_isColimitCylinder.2 (isColimitCylinder_comma_comp
        (fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ) i _ hcv hv η hvη hη X))

end InfinityCat

end
