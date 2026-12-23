import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.StrictModelsTransformation
import Canon.Lemmas.InfinityCat.NerveAsSmall
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses
import Canon.Lemmas.InfinityCat.Proofs.TowerModelCriterion
import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.InfinityCat.TransformationComponents
import Canon.Lemmas.IntegralTransform.TotalisationConservative
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement

/-!
# Natural transformations of strict families as edges of coCartesian sections

A natural transformation of functors to semifree tuples that fixes algebras and positions gives an
edge between the coCartesian sections that have these functors as values.  It is invertible when
the edges of all its components are.

## Main results

* `DerivedGeometry.SemifreeTuples.exists_isInvertibleEdge_sectionsAt`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.sectionArrows (objPoint)

noncomputable section

namespace DerivedGeometry.SemifreeTuples

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]
  {F F' : C ⥤ SemifreeTuples k}

/-- **A transformation with invertible components joins the sections with these values by an
invertible edge.** -/
theorem exists_isInvertibleEdge_sectionsAt (τ : F ⟶ F')
    (hA : ∀ c, ∃ e : (SemifreeTuples.toAlgebra k).obj (F.obj c) =
      (SemifreeTuples.toAlgebra k).obj (F'.obj c),
        (SemifreeTuples.toAlgebra k).map (τ.app c) = eqToHom e)
    (hI : ∀ c, ∃ e : SemifreeTuple.index (F.obj c) = SemifreeTuple.index (F'.obj c),
      (τ.app c).hom.indexHom = eqToHom e)
    (hτ : ∀ c, (moduleFamily k).IsInvertibleEdge (edge (τ.app c))) {A : nerve C ⟶ DGAlgebra k}
    {a b : (sectionsAt (moduleFamilyProj k) (A ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) :
      SSet.{u + 1}) _⦋0⦌}
    (ha : sectionsAt.value (moduleFamilyProj k) (A ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) a =
      nerveMap F ≫ toFamily k)
    (hb : sectionsAt.value (moduleFamilyProj k) (A ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) b =
      nerveMap F' ≫ toFamily k) :
    ∃ ε : Edge a b, IsInvertibleEdge ε := by
  let S := nerveToAsSmall C
  let τ' : AsSmall.down ⋙ F ⟶ (AsSmall.down : AsSmall.{u + 1} C ⥤ C) ⋙ F' :=
    Functor.whiskerLeft AsSmall.down τ
  obtain ⟨η, hη, hη'⟩ := exists_transformationSection τ' (fun j => hA (AsSmall.down.obj j))
    fun j => hI (AsSmall.down.obj j)
  have hval : ∀ G : C ⥤ SemifreeTuples k, nerveMap G ≫ toFamily k =
      S ≫ CoherentNerve.nerveToCoherent ((AsSmall.down ⋙ G) ⋙ tupleConstantForms k) := fun G =>
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  rw [hval] at ha hb
  obtain ⟨m, hm, hm'⟩ := sectionArrows.exists_lift (q := moduleFamilyProj k)
    (a := sectionsAt.value (moduleFamilyProj k) (A ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) a)
    (b := sectionsAt.value (moduleFamilyProj k) (A ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) b)
    (𝟙 _) ((Δ[1] : SSet.{u + 1}) ◁ S ≫ sectionArrows.arrow η)
    ((endIncl_naturality_assoc 0 S (sectionArrows.arrow η)).symm.trans
      ((congrArg (S ≫ ·) ((sectionArrows.endIncl_zero_arrow η).trans ((reassoc_of% hη) _))).trans
        (ha.symm.trans (Category.id_comp _).symm)))
    ((endIncl_naturality_assoc 1 S (sectionArrows.arrow η)).symm.trans
      ((congrArg (S ≫ ·) ((sectionArrows.endIncl_one_arrow η).trans ((reassoc_of% hη) _))).trans
        (hb.symm.trans (Category.id_comp _).symm)))
    ((Category.assoc _ _ _).trans ((congrArg ((Δ[1] : SSet.{u + 1}) ◁ S ≫ ·)
      ((sectionArrows.arrow_comp_proj η).trans (congrArg (snd _ _ ≫ ·) ((reassoc_of% hη) _)))).trans
      ((whiskerLeft_snd_assoc _ _ _).trans (congrArg (snd _ _ ≫ ·)
        (by rw [Category.id_comp, ha]; exact (Category.assoc _ _ _).symm)))))
  obtain ⟨ε, hε⟩ := sectionsAt.exists_edge m hm
  have hcyl : ∀ c : C, (SSet.const (nerveEquiv.symm c) : Δ[0] ⟶ nerve C) ▷ Δ[1] ≫
      sectionsAt.cylinder ε = snd _ _ ≫ SSet.yonedaEquiv.symm (edge (τ.app c)) := by
    intro c
    have h₁ : sectionsAt.cylinder ε = S ▷ Δ[1] ≫ sectionArrows.cylinder η := by
      show _ = _ ≫ (β_ _ _).hom ≫ sectionArrows.arrow η
      rw [BraidedCategory.braiding_naturality_left_assoc, ← hm', hε.2,
        SymmetricCategory.symmetry_assoc]
    have hpt : (SSet.const (nerveEquiv.symm c) : Δ[0] ⟶ _) ≫ S = objPoint (AsSmall.up.obj c) :=
      (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
    rw [h₁, ← comp_whiskerRight_assoc, hpt]
    refine (congrArg (fun g => objPoint (AsSmall.up.obj c) ▷ Δ[1] ≫ (β_ _ _).hom ≫ g) hη').trans ?_
    refine (CoherentNerve.vertex_transformationCylinder _ (AsSmall.up.obj c)).trans ?_
    exact congrArg (fun x =>
      snd _ _ ≫ SSet.yonedaEquiv.symm ((CoherentNerve.ofNerve (moduleTuples k).Obj).app _ x))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hq := innerFibration_moduleFamilyProj k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  let c' := coCartesianSectionsProj (moduleFamilyProj k) (A ▷ NFin.{u + 1})
  have : InnerFibration c' := innerFibration_familiesProj hq
  have hproj : c'.app _ ε.edge.1 = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp c' (NFin.pt.{u + 1} 1)) _)
      ε.edge).trans (InfinityCat.const_app_one _ _)
  have hinv : (coCartesianSections (moduleFamilyProj k) (A ▷ NFin.{u + 1}) :
      SSet.{u + 1}).IsInvertibleEdge (ε.map (sectionsAt _ _ _).ι).edge := by
    refine isInvertibleEdge_coCartesianSections_of_forall (ε.map (sectionsAt _ _ _).ι) hproj
      fun z => ?_
    obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective z
    have h := congrArg
      (fun f => SSet.yonedaEquiv (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ f))
      (hcyl c)
    simp only [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply] at h
    refine Eq.mpr (congrArg (moduleFamily k).IsInvertibleEdge ?_) (hτ c)
    refine Eq.trans ?_ h
    rw [lift_whiskerRight_assoc, sectionsAt.cylinder, lift_whiskerLeft_assoc, Category.id_comp,
      show stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ SSet.const (nerveEquiv.symm c) =
        (SSet.const (nerveEquiv.symm c) : Δ[1] ⟶ nerve C) from rfl]
    have hl : ∀ {X : SSet.{u + 1}} (g : (Δ[1] : SSet.{u + 1}) ⟶ X),
        lift (SSet.const (nerveEquiv.symm c) : (Δ[1] : SSet.{u + 1}) ⟶ nerve C) g =
          g ≫ lift (SSet.const (nerveEquiv.symm c)) (𝟙 X) := fun g => rfl
    erw [hl, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  refine ⟨ε, (isInvertibleEdge_iff_edge _).2 ?_⟩
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre ε
    (isCoCartesianEdge_of_isInvertibleEdge ‹InnerFibration c'› (SSet.Edge.mk' ε.edge.1) hinv)
  exact ⟨I.ofEq rfl⟩

end DerivedGeometry.SemifreeTuples

end
