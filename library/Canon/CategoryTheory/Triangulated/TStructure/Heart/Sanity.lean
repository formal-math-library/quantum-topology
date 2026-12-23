import Canon.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

universe w

open CategoryTheory Limits Pretriangulated Triangulated

namespace TStructureHeartSanity

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

variable {t} in
/-- An object of the full subcategory `C^{≤n}` is `≤ n`. -/
instance isLE_obj {n : ℤ} (X : (t.le n).FullSubcategory) : t.IsLE X.obj n :=
  ⟨X.property⟩

variable {t} in
/-- An object of the full subcategory `C^{≤n}` is `≤ n` (through the inclusion functor). -/
instance isLE_ι_obj {n : ℤ} (X : (t.le n).FullSubcategory) : t.IsLE ((t.le n).ι.obj X) n :=
  ⟨X.property⟩

variable {t} in
/-- An object of the full subcategory `C^{≥n}` is `≥ n`. -/
instance isGE_obj {n : ℤ} (X : (t.ge n).FullSubcategory) : t.IsGE X.obj n :=
  ⟨X.property⟩

variable {t} in
/-- An object of the full subcategory `C^{≥n}` is `≥ n` (through the inclusion functor). -/
instance isGE_ι_obj {n : ℤ} (X : (t.ge n).FullSubcategory) : t.IsGE ((t.ge n).ι.obj X) n :=
  ⟨X.property⟩

/-- `τ^{≤n} : C → C^{≤n}` is right adjoint to the inclusion `C^{≤n} ⊂ C`.
Catalogue: rt-not-postnikov-truncation-functors. -/
theorem truncLEFunctor_adjunction (n : ℤ) : Nonempty ((t.le n).ι ⊣ t.truncLEFunctor n) :=
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun (f : X.obj ⟶ Y) => ObjectProperty.homMk (t.liftTruncLE f n)
          invFun := fun g => g.hom ≫ (t.truncLEι n).app Y
          left_inv := fun f => t.liftTruncLE_ι f n
          right_inv := fun g => ObjectProperty.hom_ext _
            (t.to_truncLE_obj_ext (t.liftTruncLE_ι (g.hom ≫ (t.truncLEι n).app Y) n)) }
      homEquiv_naturality_left_symm := fun _ _ => Category.assoc _ _ _
      homEquiv_naturality_right := fun {X Y Y'} f g => by
        apply ObjectProperty.hom_ext
        apply t.to_truncLE_obj_ext
        change t.liftTruncLE (f ≫ g) n ≫ (t.truncLEι n).app Y' =
          (t.liftTruncLE f n ≫ (t.truncLE n).map g) ≫ (t.truncLEι n).app Y'
        rw [t.liftTruncLE_ι, Category.assoc, (t.truncLEι n).naturality, t.liftTruncLE_ι_assoc,
          Functor.id_map] }⟩

/-- `τ^{≤n}` kills `C^{≥n+1}`: for `X` in `C^{≥n+1}`, `τ^{≤n} X` is a zero object of `C^{≤n}`.
Catalogue: rt-not-postnikov-truncation-functors. -/
theorem isZero_truncLEFunctor_obj_of_isGE (n : ℤ) (X : C) [t.IsGE X (n + 1)] :
    IsZero ((t.truncLEFunctor n).obj X) :=
  IsZero.of_full_of_faithful_of_isZero (t.le n).ι _ (t.isZero_truncLE_obj_of_isGE n (n + 1) rfl X)

/-- `τ^{≥n} : C → C^{≥n}` is left adjoint to the inclusion `C^{≥n} ⊂ C`.
Catalogue: rt-not-postnikov-truncation-functors. -/
theorem truncGEFunctor_adjunction (n : ℤ) : Nonempty (t.truncGEFunctor n ⊣ (t.ge n).ι) :=
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun g => (t.truncGEπ n).app X ≫ g.hom
          invFun := fun (f : X ⟶ Y.obj) => ObjectProperty.homMk (t.descTruncGE f n)
          left_inv := fun g => ObjectProperty.hom_ext _
            (t.from_truncGE_obj_ext (t.π_descTruncGE ((t.truncGEπ n).app X ≫ g.hom) n))
          right_inv := fun f => t.π_descTruncGE f n }
      homEquiv_naturality_left_symm := fun {X' X Y} f g => by
        apply ObjectProperty.hom_ext
        apply t.from_truncGE_obj_ext
        change (t.truncGEπ n).app X' ≫ t.descTruncGE (f ≫ g) n =
          (t.truncGEπ n).app X' ≫ (t.truncGE n).map f ≫ t.descTruncGE g n
        rw [t.π_descTruncGE]
        exact ((t.truncGEπ_naturality_assoc n f (t.descTruncGE g n)).trans
          (congrArg (f ≫ ·) (t.π_descTruncGE g n))).symm
      homEquiv_naturality_right := fun _ _ => (Category.assoc _ _ _).symm }⟩

/-- `τ^{≥n}` kills `C^{≤n-1}`: for `X` in `C^{≤n-1}`, `τ^{≥n} X` is a zero object of `C^{≥n}`.
Catalogue: rt-not-postnikov-truncation-functors. -/
theorem isZero_truncGEFunctor_obj_of_isLE (n : ℤ) (X : C) [t.IsLE X (n - 1)] :
    IsZero ((t.truncGEFunctor n).obj X) :=
  IsZero.of_full_of_faithful_of_isZero (t.ge n).ι _
    (t.isZero_truncGE_obj_of_isLE (n - 1) n (by omega) X)

open ZeroObject in
/-- Degenerate case: the zero object lies in the heart of every t-structure.
Catalogue: rt-def-heart-t-structure-3. -/
theorem zero_mem_heart : t.heart (0 : C) := by
  rw [t.mem_heart_iff]
  exact ⟨inferInstance, inferInstance⟩

variable (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory.{w} A]

/-- The heart of the canonical t-structure on the derived category `D(A)` of an abelian
category `A` (e.g. `A = R-mod`) is `A`. The functor `A → D(A)` placing an object in degree `0`
is full and faithful, and its essential image is the heart.
Catalogue: rt-def-heart-t-structure-3. -/
theorem heart_derivedCategory :
    (DerivedCategory.singleFunctor A 0).Full ∧ (DerivedCategory.singleFunctor A 0).Faithful ∧
      (DerivedCategory.TStructure.t : TStructure (DerivedCategory A)).heart =
        (DerivedCategory.singleFunctor A 0).essImage := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  funext X
  apply propext
  rw [TStructure.mem_heart_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
    exact (DerivedCategory.singleFunctor A 0).essImage.prop_of_iso e.symm
      ((DerivedCategory.singleFunctor A 0).obj_mem_essImage Y)
  · rintro ⟨Y, ⟨e⟩⟩
    exact ⟨DerivedCategory.TStructure.t.isLE_of_iso e 0,
      DerivedCategory.TStructure.t.isGE_of_iso e 0⟩

/-- Exclusion: an object of `A` placed in degree `1` of `D(A)` lies in the heart of the canonical
t-structure only if it is zero, so the heart is not `C^{≤1} ∩ C^{≥0}`.
Catalogue: rt-def-heart-t-structure-3. -/
theorem isZero_of_single_one_mem_heart (X : A)
    (hX : (DerivedCategory.TStructure.t : TStructure (DerivedCategory A)).heart
      ((DerivedCategory.singleFunctor A 1).obj X)) : IsZero X := by
  rw [TStructure.mem_heart_iff] at hX
  obtain ⟨h₁, -⟩ := hX
  exact (DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor A 1).obj X) 0 1
    (by norm_num)).of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso A 1).app X).symm

end TStructureHeartSanity
