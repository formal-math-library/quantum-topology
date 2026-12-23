import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.OriginEdge
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FamilyTransportTriangle
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.SectionKan.SlotTransport

/-!
# The value at the origin of the sections of complexes of representations

The value at the trivial torsor over the field of the sections of a tuple of complexes of
comodules is, naturally in the tuple and over the positions, the tuple of its semifree models
moved to the resolution of the field by an equivalence of symmetric monoidal infinity-categories
between the vector spaces and the modules over the resolution.

## Main results

* `DerivedGeometry.ComoduleTuple.exists_originComparison`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
open SSet (yonedaEquiv yonedaEquiv_comp)

noncomputable section

namespace DerivedGeometry

open TrivialTorsors

/-- The positions of semifree tuples in the family of modules. -/
theorem SemifreeTuples.toFamily_toNFin_app (k : Type u) [CommRing k] (d : SimplexCategoryᵒᵖ)
    (x : (nerve (SemifreeTuples k)).obj d) :
    (SemifreeTuples.toFamily k ≫ moduleFamilyToNFin k).app d x =
      x ⋙ tupleConstantForms k ⋙ moduleTuplesToFinPtd k :=
  CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
    d.unop.len (x ⋙ tupleConstantForms k)

namespace ComoduleTuple

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The map of algebras of the natural map is the map from the resolution to the field. -/
theorem originMap_algHom (X : ComoduleTuple k H) :
    ((originMap k H).app X).hom.algHom = resolvedToGround k := by
  refine congrArg (· ≫ toGround) ?_
  exact (congrArg ModuleTuple.Hom.algHom (ModuleTuple.replacementAlongMap_app (resolutionProjNat k)
    (extensionObj (origin k H) X))).trans (Category.id_comp _)

variable (k H)

/-- The algebras of the resolved base change at the origin are the resolution of the field. -/
theorem originTuples_toAlgebra :
    originTuples k H ⋙ SemifreeTuples.toAlgebra k ⋙ algebraConstantForms k =
      (Functor.const _).obj (show (semifreeAlgebras k).Obj from resolvedGround k) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
    ((congrArg (algebraConstantForms k).map ((resolutions k H).map_id (origin k H))).trans
      ((algebraConstantForms k).map_id _))

omit [CharZero k] in
/-- The algebras of the models are the ground ring. -/
theorem modelTuples_toAlgebra :
    modelTuples k H ⋙ SemifreeTuples.toAlgebra k ⋙ algebraConstantForms k =
      (Functor.const _).obj (show (semifreeAlgebras k).Obj from groundSemifree k) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ μ => heq_of_eq
    ((congrArg (algebraConstantForms k).map (InducedCategory.hom_ext
      (show ((models k H).map μ).1.algHom = 𝟙 _ from ((models k H).map μ).2))).trans
        ((algebraConstantForms k).map_id _))

/-- The natural map, as a transformation in the family of modules. -/
def originHomotopy : nerve (ComoduleTuple k H) ⊗ Δ[1] ⟶ moduleFamily k :=
  nerveHomotopy (originMap k H) ≫ SemifreeTuples.toFamily k

/-- The transformation starts at the value of the sections at the origin. -/
theorem ι₀_originHomotopy :
    ι₀ ≫ originHomotopy k H =
      (toSections k H ≫ sectionsValue k H) ≫ (Mod (algebraVertex (resolvedGround k))).ι := by
  refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (toSections k H ≫ ·)
    (show sectionsValue k H ≫ (Mod (algebraVertex (resolvedGround k))).ι = _ from
      Subcomplex.lift_ι _ _)).trans ?_))
  rw [coCartesianSectionsEval, comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left,
    uncurry_toSections, originHomotopy, ι₀_nerveHomotopy_assoc]
  have e : lift (SSet.const (originVertex k H)) (𝟙 (nerve (ComoduleTuple k H))) ≫ pairChains k H =
      nerveMap (Functor.prod' ((Functor.const (ComoduleTuple k H)).obj (origin k H))
        (𝟭 (ComoduleTuple k H)) : ComoduleTuple k H ⥤ TrivialTorsors k H × ComoduleTuple k H) := by
    ext d x
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  rw [torsorFamily, reassoc_of% e]
  rfl

/-- The transformation ends at the constant forms of the models. -/
theorem ι₁_originHomotopy :
    ι₁ ≫ originHomotopy k H =
      (nerveMap (models k H) ≫ constantForms (groundSemifree k)) ≫
        (Mod (algebraVertex (groundSemifree k))).ι := by
  rw [originHomotopy, ι₁_nerveHomotopy_assoc, Category.assoc, SemifreeOperators.constantForms_ι]
  rfl

/-- The transformation lies over the map from the resolution to the field. -/
theorem originHomotopy_toAlgebra :
    originHomotopy k H ≫ moduleFamilyToAlgebra k = snd _ _ ≫ yonedaEquiv.symm
      (algebraEdge (R := resolvedGround k) (S := groundSemifree k)
        (resolvedToGround k)).edge := by
  refine (Category.assoc _ _ _).trans ((congrArg (nerveHomotopy (originMap k H) ≫ ·)
    (show SemifreeTuples.toFamily k ≫ moduleFamilyToAlgebra k = _ from
      tupleConstantForms_toAlgebra (k := k))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
    ((nerveHomotopy_whiskerRight _ _).trans ((nerveHomotopy_congr
      (β := (Functor.const (ComoduleTuple k H)).map
      (algebraMapHom (R := resolvedGround k) (S := groundSemifree k) (resolvedToGround k)))
      (originTuples_toAlgebra k H) (modelTuples_toAlgebra k H)
      fun X => heq_of_eq (congrArg algebraMapHom (originMap_algHom X))).trans
        (nerveHomotopy_const_map _)))).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) (yonedaEquiv_symm_comp _ _))

/-- The positions stay fixed along the transformation. -/
theorem originHomotopy_toNFin :
    originHomotopy k H ≫ moduleFamilyToNFin k =
      fst _ _ ≫ ι₀ ≫ originHomotopy k H ≫ moduleFamilyToNFin k := by
  have hI : ∀ X : ComoduleTuple k H,
      ((originMap k H).app X).hom.indexHom = 𝟙 X.index := fun X =>
    ((Category.assoc _ _ _).trans (Category.id_comp _)).trans (Category.id_comp _)
  let P := tupleConstantForms k ⋙ moduleTuplesToFinPtd k
  have hmap : ∀ {A B : SemifreeTuples k} (F : A ⟶ B), P.map F = F.hom.indexHom := fun F =>
    tupleExtension_indexHom F.hom (op ⦋0⦌)
  have hmodel : ∀ {X Y : ComoduleTuple k H} (μ : X ⟶ Y),
      ((modelTuples k H).map μ).hom.indexHom = ((originTuples k H).map μ).hom.indexHom :=
    fun μ => (Category.id_comp _).trans (Category.comp_id _)
  have hfun : transformationFunctor (originMap k H) ⋙ P =
      CategoryTheory.Prod.snd (Fin 2) (ComoduleTuple k H) ⋙ originTuples k H ⋙ P := by
    refine CategoryTheory.Functor.hext (fun ⟨b, i⟩ => by fin_cases b <;> rfl) ?_
    rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨g, f⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    fin_cases b <;> fin_cases b'
    · exact heq_of_eq (congrArg P.map (Category.id_comp _))
    · exact heq_of_eq ((P.map_comp ((originMap k H).app i) ((modelTuples k H).map f)).trans
        ((congrArg₂ (· ≫ ·) ((hmap _).trans (hI i)) ((hmap _).trans (hmodel f))).trans
          ((Category.id_comp _).trans (hmap _).symm)))
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · refine heq_of_eq ((congrArg P.map (Category.id_comp _)).trans ?_)
      exact ((hmap _).trans (hmodel f)).trans (hmap _).symm
  rw [originHomotopy, Category.assoc, ι₀_nerveHomotopy_assoc]
  ext d ⟨σ, t⟩
  refine (SemifreeTuples.toFamily_toNFin_app k d _).trans (Eq.trans ?_
    (SemifreeTuples.toFamily_toNFin_app k d _).symm)
  exact congrArg ((SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' σ ⋙ ·) hfun

/-- The components of the transformation are coCartesian. -/
theorem isCoCartesianEdge_originHomotopy (z : (nerve (ComoduleTuple k H)) _⦋0⦌) :
    IsCoCartesianEdge (lift (moduleFamilyToAlgebra k) (moduleFamilyToNFin k))
      (yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ originHomotopy k H)) := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective z
  rw [originHomotopy, ← Category.assoc, yonedaEquiv_comp, component_nerveHomotopy]
  exact isCoCartesianEdge_originMap X

/-- **The value at the origin.** Transport along the map from the ground ring to the resolution of
the field is a symmetric monoidal equivalence of the vector spaces with the modules over the
resolution, and it takes the constant forms of the models of a tuple of complexes to the value of
its sections at the origin. -/
theorem exists_originComparison :
    ∃ B : (Vect k : SSet.{u + 1}) ⟶ Mod (algebraVertex (resolvedGround k)),
      IsAssociatedFunctor (moduleFamilyToAlgebra k)
          (algebraEdge (R := groundSemifree k) (S := resolvedGround k) (toResolvedGround k)) B ∧
        IsSymMonFunctor (vectProj k) (modProj (algebraVertex (resolvedGround k))) B ∧
        IsEquivalence B ∧
        AreNaturallyEquivalentOver (modProj (algebraVertex (resolvedGround k)))
          (toSections k H ≫ sectionsValue k H)
          (nerveMap (models k H) ≫ constantForms (groundSemifree k) ≫ B) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (lift (moduleFamilyToAlgebra k) (moduleFamilyToNFin k)) :=
    isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨GB, B, hB₁, hB₂, hB₀, hB, hBc⟩ := hq.exists_fibre_transport
    (algebraEdge (R := groundSemifree k) (S := resolvedGround k) (toResolvedGround k))
  obtain ⟨GP, P, hP₁, hP₂, hP₀, hP, hPc⟩ := hq.exists_fibre_transport
    (algebraEdge (R := resolvedGround k) (S := groundSemifree k) (resolvedToGround k))
  obtain ⟨x, y, ⟨x₂, x₀, x₁⟩, y₂, y₀, y₁⟩ := exists_inverse_triangles k
  have hBP := hq.areNaturallyEquivalentOver_comp_transport y y₂ y₀ y₁ (a := 𝟙 _) GB
    (hB₀.trans (Category.id_comp _).symm) hB hB₁ (by rw [hB₂, Category.id_comp]) hBc
    hP₁ hP₂ hP₀ hP hPc
  have hPB := hq.areNaturallyEquivalentOver_comp_transport x x₂ x₀ x₁ (a := 𝟙 _) GP
    (hP₀.trans (Category.id_comp _).symm) hP hP₁ (by rw [hP₂, Category.id_comp]) hPc
    hB₁ hB₂ hB₀ hB hBc
  have hfib : ∀ t, IsCoCartesianFibration
      ((fibre (moduleFamilyToAlgebra k) t).ι ≫ moduleFamilyToNFin k) := fun t =>
    hq.of_isPullback (isPullback_fibre_lift _ _ t)
  have hqc : ∀ t, Quasicategory (fibre (moduleFamilyToAlgebra k) t : SSet.{u + 1}) := fun t =>
    have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
    have := (hfib t).1
    quasicategory_of_innerFibration ((fibre (moduleFamilyToAlgebra k) t).ι ≫ moduleFamilyToNFin k)
  have hmain := hq.areNaturallyEquivalentOver_comp_transport x x₂ x₀ x₁
    (a := toSections k H ≫ sectionsValue k H)
    (b := nerveMap (models k H) ≫ constantForms (groundSemifree k)) (originHomotopy k H)
    (ι₀_originHomotopy k H) (ι₁_originHomotopy k H) (originHomotopy_toAlgebra k H)
    ((originHomotopy_toNFin k H).trans (by
      rw [← Category.assoc ι₀, ι₀_originHomotopy, Category.assoc]
      rfl))
    (isCoCartesianEdge_originHomotopy k H) hB₁ hB₂ hB₀ hB hBc
  obtain ⟨hA, hM⟩ := hq.isAssociatedFunctor_isSymMonFunctor_of_transport hB₁ hB₂ hB₀ hB hBc
  exact ⟨B, hA, hM, ⟨hqc _, hqc _, P, hBP.areNaturallyEquivalent,
    (CatTransfer.areNaturallyEquivalentOver_symm (hfib _) hPB).areNaturallyEquivalent⟩,
    Eq.mp (congrArg (AreNaturallyEquivalentOver (modProj (algebraVertex (resolvedGround k))) _)
      (Category.assoc (nerveMap (models k H)) (constantForms (groundSemifree k)) B)) hmain⟩

end ComoduleTuple

end DerivedGeometry
