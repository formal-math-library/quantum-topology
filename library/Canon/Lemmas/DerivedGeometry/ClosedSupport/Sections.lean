import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.MarkedDescent.EquivalenceOverDescends
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverZero

/-!
# D-modules as sections over the loci of de Rham points

D-modules on `X` are the sections of the modules over the dg points of `X_dR`.  For a closed or
open immersion `i` the pullback `i^*` is restriction to the points in the locus of `i`, followed by
an equivalence, and the D-modules killed by the pullback to an open are the sections with zero
values at the points in it.  So a fully faithful left adjoint of restriction of sections, whose
essential image consists of the sections with zero values on the open, is one of `i^*` whose
essential image is the D-modules killed by `j^*`.

## Main results

* `DerivedGeometry.ClosedSupport.exists_isEquivalence_restriction_pullback`: the pullback.
* `DerivedGeometry.ClosedSupport.mem_dmodKilledBy_iff`: the D-modules killed by `j^*`.
* `DerivedGeometry.ClosedSupport.exists_isLeftAdjoint_of_sections`: the transfer.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits SSet
  AlgebraicGeometry InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace DerivedGeometry.ClosedSupport

open Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Prestack k}
  {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}

/-- The dg algebras of the dg points in a locus. -/
abbrev locusAlgebra (eX : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀) (T : Set X₀.left) :
    (InfinityCat.fullSubcomplex _ (pointLocus eX T) : SSet.{u + 1}) ⟶ DGAlgebra k :=
  (InfinityCat.fullSubcomplex _ (pointLocus eX T)).ι ≫ dgPoints.algebra (deRham X)

/-- The modules over semifree algebras. -/
abbrev modulesOne (k : Type u) [CommRing k] [Algebra ℚ k] : SSet.{u + 1} :=
  (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1})

variable {eX : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀}
  {Z : Prestack k} {Z₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {eZ : (classicalPoints Z.obj).left ⟶ schemePointsNerve Z₀} {i : Z ⟶ X} {i₀ : Z₀ ⟶ X₀}
  (hi : IsUnderlyingMap i.hom eZ eX i₀)

/-- With presentable stable module categories and base change left adjoint to restriction, every
algebra has a zero module and coCartesian edges keep zero modules. -/
theorem zero_modules [Quasicategory (DGAlgebra k)]
    (hM : IsCoCartesianFibration (moduleFamilyProj k))
    (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)
    (hst : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsStableCategory (moduleCategory R))
    (hadj : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
        (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
        IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
          F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
            (underlying (modProj (algebraVertex R))).ι ≫ F ∧
          ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
            Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
              (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
                (InducedCategory.homMk G))) :
    (∀ s, ∃ w, IsZeroVertex (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) w) ∧
      ∀ e : (modulesOne k) _⦋1⦌, IsCoCartesianEdge (moduleOneProj k) e →
        IsFibreZero (moduleOneProj k) ((modulesOne k).δ 1 e) →
          IsFibreZero (moduleOneProj k) ((modulesOne k).δ 0 e) :=
  ⟨fun s => (isStableCategory_moduleOne hst s).exists_zero,
    isFibreZero_of_isCoCartesianEdge (hM.of_isPullback isPullback_moduleOneProj) fun f =>
      let ⟨F, hF, _, hF₀⟩ := exists_isAssociatedFunctor_moduleOne hpres hM hst hadj f
      ⟨F, hF, hF₀⟩⟩

/-- An equivalence of the dg points of `Z_dR` with those in its locus is one over dg algebras. -/
theorem isEquivalenceOver_locusMap (he : IsEquivalence (locusMap eX hi)) :
    IsEquivalenceOver (dgPoints.algebra (deRham Z)) (locusAlgebra eX (Set.range i₀.left))
      (locusMap eX hi) := by
  have := quasicategory_dgAlgebra k
  have hf : ∀ Y : Prestack k, SSet.leftFibrations (dgPoints.algebra Y) := fun Y =>
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  exact he.isEquivalenceOver (isCoCartesianFibration_of_leftFibrations (hf _))
    (isCoCartesianFibration_of_leftFibrations (MorphismProperty.comp_mem
      SSet.leftHornInclusions.rlp _ _ (leftFibrations_pointLocus_ι eX _) (hf _)))
    (locusMap_algebra eX hi)

variable (hM : IsCoCartesianFibration (moduleFamilyProj k))

include hM in
/-- **The pullback along an immersion is restriction to its locus and an equivalence.** -/
theorem exists_isEquivalence_restriction_pullback (he : IsEquivalence (locusMap eX hi)) :
    ∃ ψ : sectionsOver (moduleOneProj k) (locusAlgebra eX (Set.range i₀.left)) ⟶
        (DMod Z : SSet.{u + 1}),
      IsEquivalence ψ ∧
        ψ = restriction (moduleOneProj k) (locusMap eX hi) (locusMap_algebra eX hi) ≫
          (sectionsIso hM (deRham Z)).hom ∧
        (sectionsIso hM (deRham X)).hom ≫ underlyingPullback (deRhamMap i) =
          restriction (moduleOneProj k)
            (InfinityCat.fullSubcomplex _ (pointLocus eX (Set.range i₀.left))).ι rfl ≫ ψ := by
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  refine ⟨_, ?_, rfl, ?_⟩
  · have h : Descends (moduleOneProj k) (locusAlgebra eX (Set.range i₀.left)) (locusMap eX hi) :=
      descends_of_isEquivalenceOver hq.1 (isEquivalenceOver_locusMap hi he)
    have := quasicategory_sectionsOver hq.1 (dgPoints.algebra (deRham Z))
    have := quasicategory_of_iso (sectionsIso hM (deRham Z))
    exact ((descends_iff_isEquivalence (locusMap_algebra eX hi)).1 h).comp
      (isEquivalence_of_isIso_map _)
  · rw [sectionsIso_hom_comp_underlyingPullback, ← Category.assoc, restriction_comp]
    rfl

variable {W : Prestack k} {j : W ⟶ X}

include hM in
/-- **The D-modules killed by `j^*`** are the sections with zero values at the images of the dg
points of `W_dR`. -/
theorem mem_dmodKilledBy_iff_values
    (hfib : ∀ s, ∃ w, IsZeroVertex (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) w)
    (hzero : ∀ e : (modulesOne k) _⦋1⦌, IsCoCartesianEdge (moduleOneProj k) e →
      IsFibreZero (moduleOneProj k) ((modulesOne k).δ 1 e) →
        IsFibreZero (moduleOneProj k) ((modulesOne k).δ 0 e))
    (x : (sectionsOver (moduleOneProj k) (dgPoints.algebra (deRham X))) _⦋0⦌) :
    (sectionsIso hM (deRham X)).hom.app _ x ∈ (dmodKilledBy j).obj (op ⦋0⦌) ↔
      ∀ y, IsFibreZero (moduleOneProj k)
        ((pointsSectionFamily (deRham X)).app _ ((dgPointsMap (deRhamMap j)).app _ y, x)) := by
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have hiso : ∀ {A B : SSet.{u + 1}} (φ : A ≅ B) {a : A _⦋0⦌},
      IsZeroVertex A a → IsZeroVertex B (φ.hom.app _ a) := fun {A B} φ {a} ha =>
    (⟨inferInstance, fun f _ => ⟨f ≫ φ.hom, by simp⟩⟩ :
      IsFullInclusion φ.inv).isZeroVertex_of_app (by rwa [Iso.hom_inv_id_app_apply])
  let r := restriction (moduleOneProj k) (dgPointsMap (deRhamMap j))
    (dgPointsMap_algebra (deRhamMap j))
  have hval : ∀ y, (pointsSectionFamily (deRham W)).app _ (y, r.app _ x) =
      (pointsSectionFamily (deRham X)).app _ ((dgPointsMap (deRhamMap j)).app _ y, x) := fun y =>
    congrArg (fun m => m.app (op ⦋0⦌) (y, x))
      (restriction_family (q := moduleOneProj k) (dgPointsMap (deRhamMap j))
        (dgPointsMap_algebra (deRhamMap j)))
  refine (vertex_mem_fullSubcomplex_iff _).trans ?_
  rw [Set.mem_ofPred_eq, show (underlyingPullback (deRhamMap j)).app _
      ((sectionsIso hM (deRham X)).hom.app _ x) =
    (sectionsIso hM (deRham W)).hom.app _ (r.app _ x) from congrArg (fun m => m.app (op ⦋0⦌) x)
      (sectionsIso_hom_comp_underlyingPullback hM (deRhamMap j))]
  refine Iff.trans ⟨fun h => ?_, hiso (sectionsIso hM (deRham W))⟩
    ((isZeroVertex_sectionsOver_iff hq hfib hzero _ _).trans
      (forall_congr' fun y => iff_of_eq (congrArg _ (hval y))))
  have h' := hiso (sectionsIso hM (deRham W)).symm h
  rwa [Iso.symm_hom, Iso.hom_inv_id_app_apply] at h'

variable {W₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {eW : (classicalPoints W.obj).left ⟶ schemePointsNerve W₀} {j₀ : W₀ ⟶ X₀}
  (hj : IsUnderlyingMap j.hom eW eX j₀)

include hM in
/-- **The D-modules killed by `j^*`** are the sections with zero values on the open. -/
theorem mem_dmodKilledBy_iff (he : IsEquivalence (locusMap eX hj))
    (hfib : ∀ s, ∃ w, IsZeroVertex (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) w)
    (hzero : ∀ e : (modulesOne k) _⦋1⦌, IsCoCartesianEdge (moduleOneProj k) e →
      IsFibreZero (moduleOneProj k) ((modulesOne k).δ 1 e) →
        IsFibreZero (moduleOneProj k) ((modulesOne k).δ 0 e))
    (x : (sectionsOver (moduleOneProj k) (dgPoints.algebra (deRham X))) _⦋0⦌) :
    (sectionsIso hM (deRham X)).hom.app _ x ∈ (dmodKilledBy j).obj (op ⦋0⦌) ↔
      ∀ b ∈ pointLocus eX (Set.range j₀.left),
        IsFibreZero (moduleOneProj k) ((pointsSectionFamily (deRham X)).app _ (b, x)) := by
  have := quasicategory_dgAlgebra k
  have key := mem_dmodKilledBy_iff_values hM (j := j) hfib hzero x
  refine key.trans ⟨fun h b hb => ?_, fun h y => h _ ?_⟩
  · obtain ⟨-, hY, g, -, hε⟩ := he
    let b' : (InfinityCat.fullSubcomplex _ (pointLocus eX (Set.range j₀.left)) :
        SSet.{u + 1}) _⦋0⦌ :=
      ⟨b, (vertex_mem_fullSubcomplex_iff _).2 hb⟩
    obtain ⟨e, -⟩ := hε.exists_edge b'
    let e' := e.map (InfinityCat.fullSubcomplex _ (pointLocus eX (Set.range j₀.left))).ι
    let E := (e'.edge, (sectionsOver (moduleOneProj k) (dgPoints.algebra (deRham X))).σ 0 x)
    have hE : IsCoCartesianEdge (moduleOneProj k) ((pointsSectionFamily (deRham X)).app (op ⦋1⦌) E) :=
      isCoCartesianEdge_sectionFamily e'.edge x
    have hnat : ∀ l : Fin 2, (modulesOne k).δ l ((pointsSectionFamily (deRham X)).app (op ⦋1⦌) E) =
        (pointsSectionFamily (deRham X)).app (op ⦋0⦌) ((dgPoints (deRham X) : SSet.{u + 1}).δ l e'.edge,
          (sectionsOver (moduleOneProj k) (dgPoints.algebra (deRham X))).δ l
            ((sectionsOver (moduleOneProj k) (dgPoints.algebra (deRham X))).σ 0 x)) :=
      fun l => (δ_naturality_apply (pointsSectionFamily (deRham X)) l E).symm
    have h₁ := hzero _ hE (by
      rw [hnat, e'.src_eq]
      exact (congrArg (fun z => IsFibreZero (moduleOneProj k)
        ((pointsSectionFamily (deRham X)).app (op ⦋0⦌) (_, z)))
        (δ_comp_σ_succ_apply (i := (0 : Fin 1)) x)).mpr (h (g.app _ b')))
    rw [hnat, e'.tgt_eq] at h₁
    exact (congrArg (fun z => IsFibreZero (moduleOneProj k)
      ((pointsSectionFamily (deRham X)).app (op ⦋0⦌) (_, z)))
      (δ_comp_σ_self_apply (i := (0 : Fin 1)) x)).mp h₁
  · exact (vertex_mem_fullSubcomplex_iff _).1 ((locusMap eX hj).app _ y).2

include hM in
/-- **Transfer to D-modules.**  A fully faithful left adjoint of restriction of sections to the
locus of `i`, with essential image the sections with zero values on the open, gives a fully
faithful left adjoint of `i^*` with essential image the D-modules killed by `j^*`. -/
theorem exists_isLeftAdjoint_of_sections (hei : IsEquivalence (locusMap eX hi))
    (hej : IsEquivalence (locusMap eX hj))
    (hfib : ∀ s, ∃ w, IsZeroVertex (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) w)
    (hzero : ∀ e : (modulesOne k) _⦋1⦌, IsCoCartesianEdge (moduleOneProj k) e →
      IsFibreZero (moduleOneProj k) ((modulesOne k).δ 1 e) →
        IsFibreZero (moduleOneProj k) ((modulesOne k).δ 0 e))
    {L' : sectionsOver (moduleOneProj k) (locusAlgebra eX (Set.range i₀.left)) ⟶
      sectionsOver (moduleOneProj k) (dgPoints.algebra (deRham X))}
    (hadj : IsLeftAdjoint L' (restriction (moduleOneProj k)
      (InfinityCat.fullSubcomplex _ (pointLocus eX (Set.range i₀.left))).ι rfl))
    (hff : InfinityCat.IsFullyFaithful L')
    (himg : essentialImage L' = InfinityCat.fullSubcomplex _
      {x | ∀ b ∈ pointLocus eX (Set.range j₀.left),
        IsFibreZero (moduleOneProj k) ((pointsSectionFamily (deRham X)).app _ (b, x))}) :
    ∃ L : (DMod Z : SSet.{u + 1}) ⟶ DMod X,
      IsLeftAdjoint L (underlyingPullback (deRhamMap i)) ∧ InfinityCat.IsFullyFaithful L ∧
        essentialImage L = dmodKilledBy j := by
  have := quasicategory_dgAlgebra k
  obtain ⟨ψ, hψ, -, hψG⟩ := exists_isEquivalence_restriction_pullback hi hM hei
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := quasicategory_sectionsOver hq.1 (dgPoints.algebra (deRham X))
  have := quasicategory_of_iso (sectionsIso hM (deRham X))
  obtain ⟨L, hL, hLff, hLimg⟩ := exists_isLeftAdjoint_isFullyFaithful_of_equivalence
    (isEquivalence_of_isIso_map (sectionsIso hM (deRham X)).inv) hψ hadj hff
    (G := underlyingPullback (deRhamMap i)) (by rw [← hψG, Iso.inv_hom_id_assoc])
  refine ⟨L, hL, hLff, hLimg.trans (congrArg (InfinityCat.fullSubcomplex _) (Set.ext fun M => ?_))⟩
  rw [Set.mem_ofPred_eq, himg]
  refine (vertex_mem_fullSubcomplex_iff _).trans ((mem_dmodKilledBy_iff hM hj hej hfib hzero
    ((sectionsIso hM (deRham X)).inv.app _ M)).symm.trans ?_)
  rw [Iso.inv_hom_id_app_apply]
  exact vertex_mem_fullSubcomplex_iff _

end DerivedGeometry.ClosedSupport

end
