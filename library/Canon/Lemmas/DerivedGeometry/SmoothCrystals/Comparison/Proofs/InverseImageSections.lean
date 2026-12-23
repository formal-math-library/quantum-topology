import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.PairSections
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.InverseImage
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.KProjective
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.LocalisationUniversal
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Sections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Inverse images commute with the crystals

Along a map of algebras `R → S` the restriction to the points of `S` of the crystal of a complex
of modules over the operators of `R` is, naturally in the homotopy category of coCartesian
sections, the crystal of the inverse image of its resolution: the crystal of a resolution of the
latter maps to it by quasi-isomorphisms at every point. Along a flat map it is the crystal of the
inverse image.

## Main results

* `DerivedGeometry.SmoothCrystals.PointModels.whiskerLeft_crystalSections_family`;
* `DerivedGeometry.SmoothCrystals.PointModels.nonempty_iso_crystalSections_resolvedInverseImage`;
* `DerivedGeometry.SmoothCrystals.PointModels.nonempty_iso_crystalSections_inverseImage`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open CochainComplex (SemifreeResolution.functor SemifreeResolution.augmentation)
open scoped TensorProduct

namespace InfinityCat

variable {X B K K' : SSet.{u}} {q : X ⟶ B} {g : K ⊗ NFin.{u} ⟶ B} {g₁ : K' ⊗ NFin.{u} ⟶ B}

/-- The family of restricted sections is the restricted family. -/
theorem whiskerLeft_underlyingMap_restrictTo_family (a : K' ⟶ K) (h : a ▷ NFin.{u} ≫ g = g₁) :
    K' ◁ underlyingMap (coCartesianSectionsRestrictTo q a h)
        (coCartesianSectionsRestrictTo_proj a h) ≫ sectionsAt.family q g₁ (NFin.pt.{u} 1) =
      a ▷ _ ≫ sectionsAt.family q g (NFin.pt.{u} 1) := by
  change _ ≫ K' ◁ (underlying (coCartesianSectionsProj q g₁)).ι ≫
    MonoidalClosed.uncurry ((coCartesianSections q g₁).ι ≫ fst _ _) =
    a ▷ _ ≫ K ◁ (underlying (coCartesianSectionsProj q g)).ι ≫
      MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalClosed.uncurry_natural_left,
    ← MonoidalClosed.uncurry_natural_left, Category.assoc, underlyingMap_ι_assoc,
    reassoc_of% (coCartesianSectionsRestrictTo_ι (q := q) a h), whiskerRight_fst,
    ← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, whisker_exchange_assoc, MonoidalClosed.uncurry_natural_left]
  simp only [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Composites of maps of pairs with invertible edges have invertible edges. -/
theorem SemifreePair.isInvertibleEdge_edge_comp {X Y Z : SemifreePair k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : (moduleFamily k).IsInvertibleEdge (edge f))
    (hg : (moduleFamily k).IsInvertibleEdge (edge g)) :
    (moduleFamily k).IsInvertibleEdge (edge (f ≫ g)) := by
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  have := innerFibration_moduleFamilyProj k
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  let G : SemifreePair k ⥤ hoFunctor.obj (moduleFamily k) :=
    nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map (toFamily k))
  have hG : ∀ {A B : SemifreePair k} (m : A ⟶ B),
      (moduleFamily k).IsInvertibleEdge (edge m) ↔ IsIso (G.map m) := fun m =>
    isInvertibleEdge_iff_isIso_homMk ((nerve.edgeMk m).map (toFamily k))
  have := (hG f).1 hf
  have := (hG g).1 hg
  refine (hG (f ≫ g)).2 ?_
  rw [G.map_comp]
  infer_instance

/-- An isomorphism of pairs has an invertible edge. -/
theorem SemifreePair.isInvertibleEdge_edge_of_isIso {X Y : SemifreePair k} (f : X ⟶ Y) [IsIso f] :
    (moduleFamily k).IsInvertibleEdge (edge f) := by
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  have := innerFibration_moduleFamilyProj k
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  let G : SemifreePair k ⥤ hoFunctor.obj (moduleFamily k) :=
    nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map (toFamily k))
  exact (isInvertibleEdge_iff_isIso_homMk ((nerve.edgeMk f).map (toFamily k))).2
    (inferInstanceAs (IsIso (G.map f)))

namespace SmoothCrystals

attribute [local instance] functionsModule

namespace PointModels

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]
  {Q : PointModels k R}

/-- The family of the crystals is the resolved comparison. -/
theorem whiskerLeft_crystalSections_family (hQ : Q.IsResolved) :
    nerve (ClassicalPoint k R) ◁ crystalSections hQ ≫
        sectionsAt.family (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) =
      pointPairs ≫ Q.resolvedComparison := by
  refine Eq.trans ?_ (exists_crystalTuples (Q := Q) hQ).choose_spec.1
  change _ ≫ _ ◁ (underlying (coCartesianSectionsProj (moduleFamilyProj k)
    (Q.pointAlgebras ▷ NFin.{u + 1}))).ι ≫ MonoidalClosed.uncurry
      ((coCartesianSections (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})).ι ≫ fst _ _) = _
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalClosed.uncurry_natural_left,
    crystalSections, Subcomplex.lift_ι]

/-- A map of points with a fixed complex goes to a coCartesian edge under the resolved crystal. -/
theorem isCoCartesianEdge_resolvedMap (hQ : Q.IsResolved)
    {p q : ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
    (f : p ⟶ q) [QuasiIso f.2] :
    IsCoCartesianEdge (moduleFamilyProj k) (SemifreePair.edge (Q.resolvedMap
      (((𝟭 (ClassicalPoint k R)).prod
        (SemifreeResolution.functor (differentialOperators k R))).map f))) := by
  let F := (𝟭 (ClassicalPoint k R)).prod
    (SemifreeResolution.functor (differentialOperators k R))
  have : CochainComplex.IsKProjective (F.obj p).2 :=
    CochainComplex.SemifreeResolution.isKProjective_complex p.2
  have : CochainComplex.IsKProjective (F.obj q).2 :=
    CochainComplex.SemifreeResolution.isKProjective_complex q.2
  have : QuasiIso (F.map f).2 := quasiIso_resolution_map f.2
  have := quasiIso_fibreComplexMap (F.obj q).1 (F.map f).2
  exact SemifreePair.isCoCartesianEdge_edge_proj _ (quasiIsomorphisms_resolvedMap (F.map f) hQ)

variable {S : Type u} [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [Algebra.FiniteType k S] [∀ n, Module.Finite S (PrincipalParts k S n)]
  [∀ n, Module.Projective S (PrincipalParts k S n)]

variable (k R S) in
/-- The inverse image of complexes. -/
abbrev inverseImageComplexes :
    CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
      CochainComplex (ModuleCat.{u} (differentialOperators k S)) ℤ :=
  (inverseImage k R S).mapHomologicalComplex (ComplexShape.up ℤ)

omit [Algebra ℚ k] in
/-- The crystal of the resolved inverse image is quasi-isomorphic to that of the inverse image of
a K-projective complex, at every point. -/
theorem quasiIso_fibreComplexMap_augmentation_inverseImage
    (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) [L.IsKProjective]
    (z : ClassicalPoint k S) :
    QuasiIso (fibreComplexMap z ((SemifreeResolution.augmentation (differentialOperators k S)).app
      ((inverseImageComplexes k R S).obj L))) := by
  let K := (inverseImageComplexes k R S).obj L
  let P := (SemifreeResolution.functor (differentialOperators k S)).obj K
  let π : P ⟶ K := (SemifreeResolution.augmentation (differentialOperators k S)).app K
  have : P.IsKProjective := CochainComplex.SemifreeResolution.isKProjective_complex K
  have : QuasiIso π := CochainComplex.SemifreeResolution.quasiIso_augmentation_app _ K
  let j := functionsHom k S
  let G := ModuleCat.restrictScalars.{u} (R := S) (S := differentialOperators k S) j
  have : Module.Projective S (G.obj (ModuleCat.of (differentialOperators k S)
      (differentialOperators k S))) := Module.Projective.of_equiv (operatorsEquiv k S)
  have := ModuleCat.isKProjective_restrictScalars j P
  let z₁ : ClassicalPoint k S := ClassicalPoint.universal k S
  have := isKProjective_fibreComplex (z₁.below (structureMap k R S)) L
  have : (fibreComplex z₁ K).IsKProjective :=
    CochainComplex.isKProjective_of_iso (fibreInverseImageIso L z₁).symm
  have : CochainComplex.IsKProjective ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    CochainComplex.isKProjective_of_iso ((fibreComplexIso z₁ K).symm ≪≫
      (NatIso.mapHomologicalComplex (Functor.isoWhiskerLeft G (ModuleCat.extendScalarsId S))
        (ComplexShape.up ℤ)).app K)
  have hT : ∀ T : ShortComplex (ModuleCat.{u} (differentialOperators k S)),
      T.Exact → (T.map G).Exact := fun T hT => by
    rw [ShortComplex.moduleCat_exact_iff] at hT ⊢
    exact hT
  have hexact : (∀ T : ShortComplex (ModuleCat.{u} (differentialOperators k S)), T.Exact →
      (T.map G).Exact) ↔ (Limits.PreservesFiniteLimits G ∧ Limits.PreservesFiniteColimits G) :=
    (Functor.exact_tfae _).out 1 3
  have : Limits.PreservesFiniteLimits G := (hexact.1 hT).1
  have : Limits.PreservesFiniteColimits G := (hexact.1 hT).2
  have h : QuasiIso (((G ⋙ ModuleCat.extendScalars.{u, u, u} z.pt.toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).map π) :=
    CochainComplex.IsKFlat.quasiIso_extendScalars z.pt.toRingHom
      (CochainComplex.isKFlat_of_isKProjective _) (CochainComplex.isKFlat_of_isKProjective _)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map π)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (fibreComplexIso z P)
    (fibreComplexIso z K) (fibreComplexIso_naturality z π).symm)).1 h

/-- The restriction of sections to the points of `S`. -/
abbrev comapSections (Q : PointModels k R) :
    Q.sections ⟶ (Q.comap (structureMap k R S)).sections :=
  InfinityCat.underlyingMap
    (p := coCartesianSectionsProj (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1}))
    (q := coCartesianSectionsProj (moduleFamilyProj k)
      ((Q.comap (structureMap k R S)).pointAlgebras ▷ NFin.{u + 1}))
    (coCartesianSectionsRestrictTo (moduleFamilyProj k) (g := Q.pointAlgebras ▷ NFin.{u + 1})
      (g₁ := (Q.comap (structureMap k R S)).pointAlgebras ▷ NFin.{u + 1})
      (nerveMap (ClassicalPoint.comap (structureMap k R S))) rfl)
    (coCartesianSectionsRestrictTo_proj _ _)

/-- Restricting a family of modules of two variables in the second variable. -/
theorem whiskerLeft_pairFamily {k : Type u} [CommRing k] {C E₁ E₂ E₃ : Type (u + 1)}
    [Category.{u} C] [Category.{u} E₁] [Category.{u} E₂] [Category.{u} E₃] (G : E₁ ⥤ E₂)
    (H : E₂ ⥤ E₃) (P : C × E₃ ⥤ DGModulePair k) {i : nerve C ⊗ nerve E₂ ⟶ nerve (C × E₂)}
    (hi : i = (nerveProdIso C E₂).inv) :
    nerve C ◁ nerveMap G ≫ i ≫ nerveMap ((𝟭 C).prod H) ≫ nerveMap (P ⋙ DGModulePair.model k) ≫
        CoherentNerve.ofNerve (moduleTuples k).Obj =
      DGModulePair.pairFamily ((𝟭 C).prod (G ⋙ H) ⋙ P) := by
  subst hi
  rfl

/-- **Restricting the crystals gives the crystals of the inverse images of the resolutions.** -/
theorem nonempty_iso_crystalSections_resolvedInverseImage (hQ : Q.IsResolved) :
    Nonempty (nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory
        ((truncation 2).map (crystalSections hQ ≫ comapSections (S := S) Q)) ≅
      (SemifreeResolution.functor (differentialOperators k R) ⋙ inverseImageComplexes k R S) ⋙
        nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory
          ((truncation 2).map (crystalSections (hQ.comap (structureMap k R S))))) := by
  let φ := structureMap k R S
  let Q' := Q.comap φ
  let Ψ := inverseImageComplexes k R S
  let F := SemifreeResolution.functor (differentialOperators k R)
  let F' := SemifreeResolution.functor (differentialOperators k S)
  let A := (𝟭 (ClassicalPoint k S)).prod F ⋙ Q.crystalComap
  let B := (𝟭 (ClassicalPoint k S)).prod (F ⋙ Ψ ⋙ F') ⋙ Q'.crystal
  have hBα : B ⋙ DGModulePair.toAlgebra k = CategoryTheory.Prod.fst _ _ ⋙ Q'.alg := rfl
  have hAc : ∀ (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)
      {z w : ClassicalPoint k S} (g : z ⟶ w), IsCoCartesianEdge (moduleFamilyProj k)
        (SemifreePair.edge ((DGModulePair.resolution k).map (A.map (Prod.mkHom g (𝟙 L))))) :=
    fun L z w g => by
      let f : ((z.below φ, L) : ClassicalPoint k R × _) ⟶ (w.below φ, L) :=
        Prod.mkHom ((ClassicalPoint.comap φ).map g) (𝟙 L)
      have : QuasiIso f.2 := inferInstanceAs (QuasiIso (𝟙 L))
      exact isCoCartesianEdge_resolvedMap hQ f
  have hBc : ∀ (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)
      {z w : ClassicalPoint k S} (g : z ⟶ w), IsCoCartesianEdge (moduleFamilyProj k)
        (SemifreePair.edge ((DGModulePair.resolution k).map (B.map (Prod.mkHom g (𝟙 L))))) :=
    fun L z w g => by
      let f : ((z, Ψ.obj (F.obj L)) : ClassicalPoint k S × _) ⟶ (w, Ψ.obj (F.obj L)) :=
        Prod.mkHom g (Ψ.map (F.map (𝟙 L)))
      have : QuasiIso f.2 := inferInstanceAs (QuasiIso (Ψ.map (F.map (𝟙 L))))
      exact isCoCartesianEdge_resolvedMap (hQ.comap φ) f
  let β : B ⟶ A :=
    Functor.whiskerRight
      (show (𝟭 (ClassicalPoint k S)).prod (F ⋙ Ψ ⋙ F') ⟶
          (𝟭 (ClassicalPoint k S)).prod (F ⋙ Ψ) from
        NatTrans.prod (𝟙 (𝟭 (ClassicalPoint k S)))
          (Functor.whiskerLeft (F ⋙ Ψ)
            (SemifreeResolution.augmentation (differentialOperators k S))))
      Q'.crystal ≫ Functor.whiskerLeft ((𝟭 (ClassicalPoint k S)).prod F)
        Q.crystalInverseImageIso.hom
  have hβ : ∀ x, (moduleFamily k).IsInvertibleEdge
      (SemifreePair.edge ((DGModulePair.resolution k).map (β.app x))) := by
    rintro ⟨z, L⟩
    let K := Ψ.obj (F.obj L)
    let f : ((z, F'.obj K) : ClassicalPoint k S × _) ⟶ (z, K) :=
      Prod.mkHom (𝟙 z) ((SemifreeResolution.augmentation (differentialOperators k S)).app K)
    have : CochainComplex.IsKProjective ((z, F'.obj K) : ClassicalPoint k S × _).2 :=
      CochainComplex.SemifreeResolution.isKProjective_complex K
    have : CochainComplex.IsKProjective (F.obj L) :=
      CochainComplex.SemifreeResolution.isKProjective_complex L
    have : QuasiIso (fibreComplexMap ((z, K) : ClassicalPoint k S × _).1 f.2) :=
      quasiIso_fibreComplexMap_augmentation_inverseImage (F.obj L) z
    rw [show β.app (z, L) = Q'.crystal.map f ≫ Q.crystalInverseImageIso.hom.app (z, F.obj L) from
      rfl, Functor.map_comp]
    refine SemifreePair.isInvertibleEdge_edge_comp _ _ ?_ ?_
    · exact SemifreePair.isInvertibleEdge_edge_of_eq_id (R := Q'.alg.obj z) (Q'.resolvedMap f)
        (congrArg (fun ψ : Q'.alg.obj z ⟶ Q'.alg.obj z => ψ.hom.hom) (Q'.alg.map_id z))
        (quasiIsomorphisms_resolvedMap f (hQ.comap φ))
    · exact SemifreePair.isInvertibleEdge_edge_of_isIso _
  have hβA : ∀ x, ∃ e : (DGModulePair.toAlgebra k).obj (B.obj x) =
      (DGModulePair.toAlgebra k).obj (A.obj x),
      (DGModulePair.toAlgebra k).map (β.app x) = eqToHom e := fun x =>
    ⟨rfl, InducedCategory.hom_ext ((InducedCategory.hom_ext (Category.comp_id _)).trans
      (congrArg (fun ψ : Q'.alg.obj x.1 ⟶ Q'.alg.obj x.1 => ψ.hom) (Q'.alg.map_id x.1)))⟩
  have ha : nerve (ClassicalPoint k S) ◁ (crystalSections hQ ≫ comapSections (S := S) Q) ≫
      sectionsAt.family (moduleFamilyProj k) (DGModulePair.algebrasMap Q'.alg ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) = DGModulePair.pairFamily A := by
    rw [MonoidalCategory.whiskerLeft_comp]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ◁ crystalSections hQ ≫ ·)
      (whiskerLeft_underlyingMap_restrictTo_family (q := moduleFamilyProj k)
        (nerveMap (ClassicalPoint.comap φ)) rfl)).trans ?_
    rw [whisker_exchange_assoc]
    refine (congrArg (nerveMap (ClassicalPoint.comap φ) ▷ _ ≫ ·)
      (whiskerLeft_crystalSections_family hQ)).trans ?_
    rfl
  have hb : nerve (ClassicalPoint k S) ◁ (nerveMap (F ⋙ Ψ) ≫ crystalSections (hQ.comap φ)) ≫
      sectionsAt.family (moduleFamilyProj k) (DGModulePair.algebrasMap Q'.alg ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) = DGModulePair.pairFamily B := by
    rw [MonoidalCategory.whiskerLeft_comp]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ◁ nerveMap (F ⋙ Ψ) ≫ ·)
      (whiskerLeft_crystalSections_family (hQ.comap φ))).trans ?_
    exact whiskerLeft_pairFamily (F ⋙ Ψ) F' Q'.crystal rfl
  obtain ⟨iβ⟩ := DGModulePair.nonempty_iso_nerveToHo B β hBα hβA hBc hAc hβ hb ha
  exact ⟨iβ.symm ≪≫ eqToIso ((congrArg (nerveToHo ⋙ ·) (congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp (nerveMap (F ⋙ Ψ)) (crystalSections (hQ.comap φ))))).trans
    (congrArg (· ⋙ SSet.Truncated.mapHomotopyCategory
      ((truncation 2).map (crystalSections (hQ.comap φ)))) (nerveToHo_comp_nerveMap (F ⋙ Ψ))))⟩

/-- **Restricting the crystals along a flat map gives the crystals of the inverse images.** -/
theorem nonempty_iso_crystalSections_inverseImage [Module.Flat R S] (hQ : Q.IsResolved) :
    Nonempty (nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory
        ((truncation 2).map (crystalSections hQ ≫ comapSections (S := S) Q)) ≅
      inverseImageComplexes k R S ⋙ nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory
        ((truncation 2).map (crystalSections (hQ.comap (structureMap k R S))))) := by
  obtain ⟨e⟩ := nonempty_iso_crystalSections_resolvedInverseImage (S := S) hQ
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  let c := coCartesianSectionsProj (moduleFamilyProj k)
    ((Q.comap (structureMap k R S)).pointAlgebras ▷ NFin.{u + 1})
  have : InnerFibration c := innerFibration_familiesProj (innerFibration_moduleFamilyProj k)
  have : Quasicategory (underlying c : SSet.{u + 1}) := quasicategory_fibre c (NFin.pt.{u + 1} 1)
  let Ψ := inverseImageComplexes k R S
  let L := nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory
    ((truncation 2).map (crystalSections (hQ.comap (structureMap k R S))))
  let α : (SemifreeResolution.functor (differentialOperators k R) ⋙ Ψ) ⋙ L ⟶ Ψ ⋙ L :=
    Functor.whiskerRight (SemifreeResolution.augmentation (differentialOperators k R)) (Ψ ⋙ L)
  have : IsIso α := by
    have : ∀ X, IsIso (α.app X) := fun X => by
      have : (inverseImage k R S).PreservesHomology := by
        obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := R) (S := S)
        infer_instance
      let π := (SemifreeResolution.augmentation (differentialOperators k R)).app X
      have : QuasiIso π := CochainComplex.SemifreeResolution.quasiIso_augmentation_app _ X
      have : QuasiIso (Ψ.map π) := inferInstance
      exact (isInvertibleEdge_iff_isIso_homMk _).1
        (isInvertibleEdge_crystalSections (hQ.comap (structureMap k R S)) (Ψ.map π))
    exact NatIso.isIso_of_isIso_app α
  exact ⟨e ≪≫ asIso α⟩

end PointModels

end SmoothCrystals

end DerivedGeometry

end
