/-
Arrows between single cubes of dimension zero are fine.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.SingleCubesPoints
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.InertComparison

/-!
# Arrows between points

The families of single cubes of dimension zero are the nerve of the semi-inert maps of pointed
finite sets.  So every arrow out of a family of points is fine, and the fine part of the arrows is
the whole: restricting pointed actions to the fine part loses nothing, and keeps final members.

## Main results

* `FieldTheoryResults.DefectTriple.isFine_singleCubes_zero`
* `FieldTheoryResults.DefectTriple.isEquivalence_classRestrict_fineUsing_univ_zero`
* `FieldTheoryResults.DefectTriple.isStronglyFinal_iff_fineUsing_univ_zero`
* `FieldTheoryResults.DefectTriple.exists_isStronglyFinal_of_fineUsing_univ_zero`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat InfinityCat.SectionKan FactorizationHomology ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

open Squares (cells classSections)

/-- The index of an edge of families of points is semi-inert. -/
theorem semiInert_index_singleCubes_zero (e : (singleCubes.{u} 0 : SSet.{u}) _⦋1⦌) :
    FinPtd.semiInert (ComposableArrows.hom
      (((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0).app _ e)) := by
  have := isIso_toSinglePoints.{u}
  obtain ⟨x, rfl⟩ := ((isIso_iff_bijective (toSinglePoints.{u}.app (op ⦋1⦌))).1
    inferInstance).2 e
  rw [show ((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0).app _ (toSinglePoints.app _ x) =
      (nerveMap (subIncl FinPtd.semiInert.{u})).app _ x from
    (congrArg (fun φ => φ.app (op ⦋1⦌) x) pointFamilies_comp_proj :)]
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective x
  exact f.hom.2.2 b.property

variable {σ : (Δ[0] : SSet.{u}) ⟶ (singleCubes.{u} 0 : SSet.{u})}

/-- Every arrow out of a family of points is fine. -/
theorem isFine_singleCubes_zero (c : (Squares.cells (𝟙 _) σ) _⦋0⦌) :
    ArrowLabels.IsFine ((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0) c :=
  semiInert_index_singleCubes_zero _

variable (σ) in
/-- The fine part of the arrows out of a family of points is the whole. -/
theorem fineUsing_univ_singleCubes_zero :
    ArrowLabels.fineUsing ((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0) σ Set.univ = ⊤ :=
  top_le_iff.1 fun _ _ _ _ =>
    ⟨isFine_singleCubes_zero _, ArrowLabels.usesOnly_univ _⟩

variable (σ) in
/-- The inclusion of the fine part is invertible. -/
theorem exists_inverse_fineUsing_univ_zero :
    ∃ s : cells (𝟙 _) σ ⟶
        (ArrowLabels.fineUsing ((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0) σ Set.univ :
          SSet.{u}),
      s ≫ Subcomplex.ι _ = 𝟙 _ ∧ Subcomplex.ι _ ≫ s = 𝟙 _ := by
  let F := ArrowLabels.fineUsing ((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0) σ Set.univ
  let s : cells (𝟙 _) σ ⟶ (F : SSet.{u}) :=
    Subcomplex.lift (𝟙 _) (le_top.trans (fineUsing_univ_singleCubes_zero σ).ge)
  have hs : s ≫ F.ι = 𝟙 _ := Subcomplex.lift_ι _ _
  refine ⟨s, hs, ?_⟩
  rw [← cancel_mono F.ι, Category.assoc, hs, Category.comp_id, Category.id_comp]

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- **Restricting pointed actions to the fine arrows between points is an equivalence.** -/
theorem isEquivalence_classRestrict_fineUsing_univ_zero [InnerFibration q]
    {B : (cubeFamilies.{u} 0 : SSet.{u}) ⟶ V} (hB : B ≫ q = cubeFamilies.proj.{u} 0)
    (σ : (Δ[0] : SSet.{u}) ⟶ (singleCubes.{u} 0 : SSet.{u})) :
    IsEquivalence (classRestrict (L := cells (𝟙 _) σ) (t := altSlice.forget _)
      (u := nerve SmallFamily.{u} ◁ (singleCubes.{u} 0).ι ≫
        smashProj smallEnvelope (cubeFamilies.proj.{u} 0))
      (q := q) (m := nerveEquiv.symm smallModule.{u}) (B := (singleCubes.{u} 0).ι ≫ B)
      (P := IsPointedAction q (inertOver (cubeFamilies.proj.{u} 0)
        (altSlice.forget (σ ≫ 𝟙 _) ≫ (singleCubes.{u} 0).ι)) Set.univ)
      (P' := IsPointedAction q (inertOver (cubeFamilies.proj.{u} 0)
        (((ArrowLabels.fineUsing ((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0) σ Set.univ).ι ≫
          altSlice.forget _) ≫ (singleCubes.{u} 0).ι)) Set.univ)
      (ArrowLabels.fineUsing ((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0) σ Set.univ).ι rfl
      fun g _ hg => InertSlices.isPointedAction_pullback _ rfl g hg) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let F := ArrowLabels.fineUsing ((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0) σ Set.univ
  obtain ⟨s, hs, hs'⟩ := exists_inverse_fineUsing_univ_zero σ
  have hst : s ≫ F.ι ≫ altSlice.forget _ = altSlice.forget _ := by
    rw [reassoc_of% hs]
  have hfst : ∀ X : SSet.{u}, IsInvertibleTransformation (fst X Δ[1]) := fun X k => by
    have e := component_fst_comp (𝟙 X) k
    rw [Category.comp_id] at e
    exact isInvertibleEdge_of_edge_eq (f := Edge.id k) e.symm (isInvertibleEdge_id _)
  refine isEquivalence_classRestrict ?_ F.ι s rfl hst _
    (fun g _ hg => InertSlices.isPointedAction_pullback s hst g hg)
    (fst _ _) (ι₀_fst _) ((ι₁_fst _).trans hs.symm) rfl (hfst _)
    (fst _ _) (ι₀_fst _) ((ι₁_fst _).trans hs'.symm) rfl (hfst _)
  rw [Category.assoc, hB, lift_whiskerLeft_assoc, Category.id_comp]
  conv_lhs => rw [← smallModule_comp_smashProj (cubeFamilies.proj.{u} 0)]
  rw [comp_lift_assoc, Category.comp_id]
  exact congrArg (fun a => lift a _ ≫ smashProj smallEnvelope (cubeFamilies.proj.{u} 0))
    (comp_const _ _)

/-- Between points a pointed action is final exactly when its restriction to the fine arrows is. -/
theorem isStronglyFinal_iff_fineUsing_univ_zero [InnerFibration q]
    {B : (cubeFamilies.{u} 0 : SSet.{u}) ⟶ V} (hB : B ≫ q = cubeFamilies.proj.{u} 0)
    (σ : (Δ[0] : SSet.{u}) ⟶ (singleCubes.{u} 0 : SSet.{u}))
    (z : (classSections (nerve SmallFamily.{u} ◁ (singleCubes.{u} 0).ι ≫
        smashProj smallEnvelope (cubeFamilies.proj.{u} 0)) q
      (nerveEquiv.symm smallModule.{u}) ((singleCubes.{u} 0).ι ≫ B)
      (altSlice.forget (σ ≫ 𝟙 _))
      (IsPointedAction q (inertOver (cubeFamilies.proj.{u} 0)
        (altSlice.forget (σ ≫ 𝟙 _) ≫ (singleCubes.{u} 0).ι)) Set.univ) : SSet.{u}) _⦋0⦌)
    (w : (classSections (nerve SmallFamily.{u} ◁ (singleCubes.{u} 0).ι ≫
        smashProj smallEnvelope (cubeFamilies.proj.{u} 0)) q
      (nerveEquiv.symm smallModule.{u}) ((singleCubes.{u} 0).ι ≫ B)
      ((ArrowLabels.fineUsing ((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0) σ Set.univ).ι ≫
        altSlice.forget _)
      (IsPointedAction q (inertOver (cubeFamilies.proj.{u} 0)
        (((ArrowLabels.fineUsing ((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0) σ Set.univ).ι ≫
          altSlice.forget _) ≫ (singleCubes.{u} 0).ι)) Set.univ) : SSet.{u}) _⦋0⦌)
    (hw : lift (𝟙 _) (SSet.const w) ≫ uncurry (Subcomplex.ι _) =
      nerve SmallFamily.{u} ◁
          (ArrowLabels.fineUsing ((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0) σ Set.univ).ι ≫
        lift (𝟙 _) (SSet.const z) ≫ uncurry (Subcomplex.ι _)) :
    IsStronglyFinal w ↔ IsStronglyFinal z := by
  have hE := isEquivalence_classRestrict_fineUsing_univ_zero hB σ
  refine ⟨fun h => ?_, fun h => isStronglyFinal_of_classRestrict hE h hw⟩
  have hw' := relativeSections_ext (hw.trans (lift_classRestrict _ rfl
    (fun g _ hg => InertSlices.isPointedAction_pullback _ rfl g hg) z).symm)
  exact (isStronglyFinal_iff_isStronglyInitial_op _).2
    (hE.op.isStronglyInitial_of_app
      ((isStronglyFinal_iff_isStronglyInitial_op _).1 ((congrArg IsStronglyFinal hw').mp h)))

/-- Between points a final pointed action on the fine arrows gives one on all arrows. -/
theorem exists_isStronglyFinal_of_fineUsing_univ_zero [InnerFibration q]
    {B : (cubeFamilies.{u} 0 : SSet.{u}) ⟶ V} (hB : B ≫ q = cubeFamilies.proj.{u} 0)
    (σ : (Δ[0] : SSet.{u}) ⟶ (singleCubes.{u} 0 : SSet.{u}))
    (h : ∃ w : (classSections (nerve SmallFamily.{u} ◁ (singleCubes.{u} 0).ι ≫
        smashProj smallEnvelope (cubeFamilies.proj.{u} 0)) q
      (nerveEquiv.symm smallModule.{u}) ((singleCubes.{u} 0).ι ≫ B)
      ((ArrowLabels.fineUsing ((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0) σ Set.univ).ι ≫
        altSlice.forget _)
      (IsPointedAction q (inertOver (cubeFamilies.proj.{u} 0)
        (((ArrowLabels.fineUsing ((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0) σ Set.univ).ι ≫
          altSlice.forget _) ≫ (singleCubes.{u} 0).ι)) Set.univ) : SSet.{u}) _⦋0⦌,
      IsStronglyFinal w) :
    ∃ z : (classSections (nerve SmallFamily.{u} ◁ (singleCubes.{u} 0).ι ≫
        smashProj smallEnvelope (cubeFamilies.proj.{u} 0)) q
      (nerveEquiv.symm smallModule.{u}) ((singleCubes.{u} 0).ι ≫ B)
      (altSlice.forget (σ ≫ 𝟙 _))
      (IsPointedAction q (inertOver (cubeFamilies.proj.{u} 0)
        (altSlice.forget (σ ≫ 𝟙 _) ≫ (singleCubes.{u} 0).ι)) Set.univ) : SSet.{u}) _⦋0⦌,
      IsStronglyFinal z := by
  obtain ⟨w, hw⟩ := h
  let F := ArrowLabels.fineUsing ((singleCubes.{u} 0).ι ≫ cubeFamilies.proj.{u} 0) σ Set.univ
  obtain ⟨s, hs, hs'⟩ := exists_inverse_fineUsing_univ_zero σ
  have hst : s ≫ F.ι ≫ altSlice.forget _ = altSlice.forget _ := by rw [reassoc_of% hs]
  let z := (classRestrict s hst
    fun g _ hg => InertSlices.isPointedAction_pullback s hst g hg).app _ w
  refine ⟨z, (isStronglyFinal_iff_fineUsing_univ_zero hB σ z w ?_).1 hw⟩
  refine Eq.trans ?_ (congrArg (nerve SmallFamily.{u} ◁ F.ι ≫ ·)
    (lift_classRestrict s hst (fun g _ hg => InertSlices.isPointedAction_pullback s hst g hg)
      w)).symm
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hs', MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

end FieldTheoryResults.DefectTriple

end
