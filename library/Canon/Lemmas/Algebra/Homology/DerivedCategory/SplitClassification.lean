import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.GradedObject

/-!
# The derived category of a split abelian category

Let `C` be an abelian category in which every monomorphism splits, for instance finite dimensional
graded vector spaces. Every epimorphism then splits, every acyclic cochain complex is contractible,
and every cochain complex receives a quasi-isomorphism from its cohomology with zero differentials.
Hence taking cohomology is an equivalence from the derived category of `C` to `GradedObject ℤ C`.

## Main results

* `CochainComplex.isKInjective_of_splitMonoCategory`: all complexes over `C` are K-injective.
* `CochainComplex.exists_quasiIso_from_homology`: a complex is quasi-isomorphic to its cohomology
  with zero differentials.
* `DerivedCategory.isEquivalence_gradedHomologyFunctor`: cohomology is an equivalence.
* `DerivedCategory.nonempty_iso_iff_homology`: isomorphism classes are determined by cohomology.
-/

universe w v u

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [SplitMonoCategory C]

/-- In a category in which every monomorphism splits, every object is injective. -/
theorem injective_of_splitMonoCategory (X : C) : Injective X where
  factors g f _ := by
    have := isSplitMono_of_mono f
    exact ⟨retraction f ≫ g, by simp⟩

variable [Abelian C]

/-- In an abelian category in which every monomorphism splits, every epimorphism splits. -/
theorem isSplitEpi_of_epi_of_splitMonoCategory {X Y : C} (f : X ⟶ Y) [Epi f] : IsSplitEpi f := by
  have := injective_of_splitMonoCategory (kernel f)
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel f) }
  exact IsSplitEpi.mk' ⟨hS.splittingOfInjective.s, hS.splittingOfInjective.s_g⟩

end CategoryTheory

namespace HomologicalComplex

variable (V : Type u) [Category.{v} V] [HasZeroMorphisms V] {ι : Type*} (c : ComplexShape ι)

/-- A graded object, seen as a complex with zero differentials. -/
def ofGradedObject : GradedObject ι V ⥤ HomologicalComplex V c where
  obj X := { X := X, d := fun _ _ => 0 }
  map f := { f := f }

@[simp]
theorem ofGradedObject_obj_d (X : GradedObject ι V) (i j : ι) :
    ((ofGradedObject V c).obj X).d i j = 0 := rfl

@[simp]
theorem ofGradedObject_obj_X (X : GradedObject ι V) (i : ι) :
    ((ofGradedObject V c).obj X).X i = X i := rfl

@[simp]
theorem ofGradedObject_map_f {X Y : GradedObject ι V} (f : X ⟶ Y) (i : ι) :
    ((ofGradedObject V c).map f).f i = f i := rfl

end HomologicalComplex

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

open HomologicalComplex

/-- The cohomology in degree `i` of a complex with zero differentials is its term in that
degree. -/
noncomputable def homologyIsoXOfZeroDifferential (K : CochainComplex C ℤ)
    (hK : ∀ i j, K.d i j = 0) (i : ℤ) : K.homology i ≅ K.X i :=
  (K.isoHomologyπ (i - 1) i (by simp) (hK _ _)).symm ≪≫ K.iCyclesIso i (i + 1) (by simp) (hK _ _)

@[reassoc]
theorem homologyπ_homologyIsoXOfZeroDifferential (K : CochainComplex C ℤ)
    (hK : ∀ i j, K.d i j = 0) (i : ℤ) :
    K.homologyπ i ≫ (homologyIsoXOfZeroDifferential K hK i).hom = K.iCycles i := by
  simp [homologyIsoXOfZeroDifferential]

@[reassoc]
theorem homologyIsoXOfZeroDifferential_naturality {K L : CochainComplex C ℤ}
    (hK : ∀ i j, K.d i j = 0) (hL : ∀ i j, L.d i j = 0) (f : K ⟶ L) (i : ℤ) :
    homologyMap f i ≫ (homologyIsoXOfZeroDifferential L hL i).hom =
      (homologyIsoXOfZeroDifferential K hK i).hom ≫ f.f i := by
  rw [← cancel_epi (K.homologyπ i), homologyπ_naturality_assoc,
    homologyπ_homologyIsoXOfZeroDifferential, cyclesMap_i,
    homologyπ_homologyIsoXOfZeroDifferential_assoc]

/-- The cohomology of a complex with zero differentials is the underlying graded object. -/
noncomputable def ofGradedObjectHomologyIso (i : ℤ) :
    ofGradedObject C (ComplexShape.up ℤ) ⋙ homologyFunctor C _ i ≅ GradedObject.eval i :=
  NatIso.ofComponents
    (fun X => homologyIsoXOfZeroDifferential
      ((ofGradedObject C (ComplexShape.up ℤ)).obj X) (fun _ _ => rfl) i)
    (fun f => homologyIsoXOfZeroDifferential_naturality _ _
      ((ofGradedObject C (ComplexShape.up ℤ)).map f) i)

variable [SplitMonoCategory C]

/-- For an acyclic complex, the map to the cycles induced by the differential splits. -/
theorem isSplitEpi_toCycles {K : CochainComplex C ℤ} (hK : K.Acyclic) (i j : ℤ) (h : i + 1 = j) :
    IsSplitEpi (K.toCycles i j) := by
  have : Epi (K.toCycles i j) :=
    Preadditive.epi_of_isZero_cokernel' _ (K.homologyIsCokernel i j (by subst h; simp))
      (hK j).isZero_homology
  exact isSplitEpi_of_epi_of_splitMonoCategory _

/-- Every acyclic complex over a split abelian category is contractible. -/
theorem nonempty_homotopy_id_zero {K : CochainComplex C ℤ} (hK : K.Acyclic) :
    Nonempty (Homotopy (𝟙 K) 0) := by
  classical
  let σ (j i : ℤ) : K.cycles i ⟶ K.X j :=
    if h : j + 1 = i then
      haveI := isSplitEpi_toCycles hK j i h
      section_ (K.toCycles j i)
    else 0
  have hσ (j i : ℤ) (h : j + 1 = i) : σ j i ≫ K.toCycles j i = 𝟙 _ := by
    have := isSplitEpi_toCycles hK j i h
    simp [σ, h]
  have hσd (j i : ℤ) (h : j + 1 = i) : σ j i ≫ K.d j i = K.iCycles i := by
    rw [← K.toCycles_i, ← Category.assoc, hσ j i h, Category.id_comp]
  let r (i : ℤ) : K.X i ⟶ K.cycles i :=
    K.liftCycles (𝟙 _ - K.toCycles i (i + 1) ≫ σ i (i + 1)) (i + 1) (by simp)
      (by simp [hσd i (i + 1) rfl])
  refine ⟨{ hom := fun i j => r i ≫ σ j i, zero := ?_, comm := ?_ }⟩
  · intro i j hij
    simp [σ, show ¬j + 1 = i from hij]
  · intro i
    have hr : K.d i (i + 1) ≫ r (i + 1) = K.toCycles i (i + 1) := by
      rw [← cancel_mono (K.iCycles (i + 1))]
      simp [r]
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
    rw [reassoc_of% hr, Category.assoc, hσd (i - 1) i (by omega)]
    simp [r]

/-- Over a split abelian category every complex is K-injective. -/
theorem isKInjective_of_splitMonoCategory (L : CochainComplex C ℤ) : L.IsKInjective where
  nonempty_homotopy_zero {K} f hK := by
    obtain ⟨h⟩ := nonempty_homotopy_id_zero hK
    exact ⟨((Homotopy.ofEq (by simp)).trans (h.compRight f)).trans (Homotopy.ofEq (by simp))⟩

/-- A complex over a split abelian category receives a quasi-isomorphism from its cohomology
equipped with zero differentials. -/
theorem exists_quasiIso_from_homology (K : CochainComplex C ℤ) :
    ∃ f : (ofGradedObject C (ComplexShape.up ℤ)).obj (fun i => K.homology i) ⟶ K,
      QuasiIso f := by
  let M := (ofGradedObject C (ComplexShape.up ℤ)).obj (fun i => K.homology i)
  have hM : ∀ i j, M.d i j = 0 := fun _ _ => rfl
  have hs : ∀ i : ℤ, ∃ s : M.X i ⟶ K.cycles i, s ≫ K.homologyπ i = 𝟙 (K.homology i) := fun i =>
    have := isSplitEpi_of_epi_of_splitMonoCategory (K.homologyπ i)
    let t := section_ (K.homologyπ i)
    ⟨t, IsSplitEpi.id (K.homologyπ i)⟩
  choose s hsπ using hs
  let f : M ⟶ K :=
    { f := fun i => s i ≫ K.iCycles i
      comm' := fun i j _ => by simp [hM] }
  refine ⟨f, ⟨fun i => ?_⟩⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hc : cyclesMap f i = M.iCycles i ≫ s i := by
    simp [← cancel_mono (K.iCycles i), f]
  let e : M.homology i ≅ K.homology i := homologyIsoXOfZeroDifferential M hM i
  have he : homologyMap f i = e.hom := by
    apply (cancel_epi (M.homologyπ i)).1
    refine Eq.trans ?_ (homologyπ_homologyIsoXOfZeroDifferential M hM i).symm
    rw [homologyπ_naturality, hc, Category.assoc]
    exact (congrArg (M.iCycles i ≫ ·) (hsπ i)).trans (Category.comp_id _)
  rw [he]
  infer_instance

end CochainComplex

namespace DerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open HomologicalComplex

/-- The cohomology of an object of the derived category, in all degrees at once. -/
noncomputable def gradedHomologyFunctor : DerivedCategory C ⥤ GradedObject ℤ C where
  obj X i := (homologyFunctor C i).obj X
  map f i := (homologyFunctor C i).map f
  map_id X := funext fun i => (homologyFunctor C i).map_id X
  map_comp f g := funext fun i => (homologyFunctor C i).map_comp f g

/-- The cohomology of a graded object, placed in the derived category with zero differentials,
is that graded object. -/
noncomputable def ofGradedObjectCompGradedHomologyIso :
    (ofGradedObject C (ComplexShape.up ℤ) ⋙ Q) ⋙ gradedHomologyFunctor C ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun X => GradedObject.isoMk _ _ fun i =>
      (homologyFunctorFactors C i).app _ ≪≫ (CochainComplex.ofGradedObjectHomologyIso i).app X)
    (fun {X Y} f => by
      funext i
      have h₁ := (homologyFunctorFactors C i).hom.naturality
        ((ofGradedObject C (ComplexShape.up ℤ)).map f)
      have h₂ := (CochainComplex.ofGradedObjectHomologyIso i).hom.naturality f
      simp only [Functor.comp_map] at h₁ h₂
      change (homologyFunctor C i).map (Q.map ((ofGradedObject C (ComplexShape.up ℤ)).map f)) ≫
          (homologyFunctorFactors C i).hom.app _ ≫
            (CochainComplex.ofGradedObjectHomologyIso i).hom.app Y =
        ((homologyFunctorFactors C i).hom.app _ ≫
            (CochainComplex.ofGradedObjectHomologyIso i).hom.app X) ≫ (GradedObject.eval i).map f
      rw [reassoc_of% h₁, h₂, Category.assoc])

variable [SplitMonoCategory C]

/-- Graded objects with zero differentials form the whole derived category of a split abelian
category, morphisms included. -/
theorem isEquivalence_ofGradedObject_comp_Q :
    (ofGradedObject C (ComplexShape.up ℤ) ⋙ Q).IsEquivalence where
  faithful := by
    have : ((ofGradedObject C (ComplexShape.up ℤ) ⋙ Q) ⋙ gradedHomologyFunctor C).Faithful :=
      Functor.Faithful.of_iso (ofGradedObjectCompGradedHomologyIso C).symm
    exact Functor.Faithful.of_comp _ (gradedHomologyFunctor C)
  full := ⟨fun {X Y} φ => by
    have := CochainComplex.isKInjective_of_splitMonoCategory
      ((ofGradedObject C (ComplexShape.up ℤ)).obj Y)
    obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective _ _).surjective
      ((quotientCompQhIso C).hom.app _ ≫ φ ≫ (quotientCompQhIso C).inv.app _)
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
    refine ⟨fun i => g.f i, ?_⟩
    have h := quotientCompQhIso_hom_naturality g
    rw [hg] at h
    simp only [Category.assoc, Iso.inv_hom_id_app, cancel_epi] at h
    exact h.symm.trans (Category.comp_id φ)⟩
  essSurj := ⟨fun X => by
    obtain ⟨f, hf⟩ := CochainComplex.exists_quasiIso_from_homology (Q.objPreimage X)
    exact ⟨_, ⟨asIso (Q.map f) ≪≫ Q.objObjPreimageIso X⟩⟩⟩

/-- Cohomology is an equivalence from the derived category of a split abelian category to graded
objects. -/
theorem isEquivalence_gradedHomologyFunctor : (gradedHomologyFunctor C).IsEquivalence := by
  have := isEquivalence_ofGradedObject_comp_Q C
  have : ((ofGradedObject C (ComplexShape.up ℤ) ⋙ Q) ⋙ gradedHomologyFunctor C).IsEquivalence :=
    Functor.isEquivalence_of_iso (ofGradedObjectCompGradedHomologyIso C).symm
  exact Functor.isEquivalence_of_comp_left (ofGradedObject C (ComplexShape.up ℤ) ⋙ Q) _

variable {C}

/-- Every object is the complex of its cohomology objects with zero differentials. -/
theorem nonempty_iso_ofGradedObject_homology (X : DerivedCategory C) :
    Nonempty (Q.obj ((ofGradedObject C (ComplexShape.up ℤ)).obj
      ((gradedHomologyFunctor C).obj X)) ≅ X) := by
  have := isEquivalence_gradedHomologyFunctor C
  exact ⟨(gradedHomologyFunctor C).preimageIso
    ((ofGradedObjectCompGradedHomologyIso C).app _)⟩

/-- Two objects of the derived category of a split abelian category are isomorphic exactly when
their cohomology objects are isomorphic in every degree. -/
theorem nonempty_iso_iff_homology (X Y : DerivedCategory C) :
    Nonempty (X ≅ Y) ↔
      ∀ i : ℤ, Nonempty ((homologyFunctor C i).obj X ≅ (homologyFunctor C i).obj Y) := by
  refine ⟨fun ⟨e⟩ i => ⟨(homologyFunctor C i).mapIso e⟩, fun h => ?_⟩
  have := isEquivalence_gradedHomologyFunctor C
  exact ⟨(gradedHomologyFunctor C).preimageIso
    (GradedObject.isoMk _ _ fun i => (h i).some)⟩

end DerivedCategory
