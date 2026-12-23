import Canon.AlgebraicTopology.Quasicategory.Stable.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

universe w u

open CategoryTheory Limits Pretriangulated Triangulated Simplicial Opposite

noncomputable section

namespace StableTStructureSanity

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

variable {t} in
/-- An object of the full subcategory `D^{≤n}` is `≤ n`. -/
instance isLE_obj {n : ℤ} (X : (t.le n).FullSubcategory) : t.IsLE X.obj n :=
  ⟨X.property⟩

variable {t} in
/-- An object of the full subcategory `D^{≥n}` is `≥ n`. -/
instance isGE_obj {n : ℤ} (X : (t.ge n).FullSubcategory) : t.IsGE X.obj n :=
  ⟨X.property⟩

variable {t} in
/-- An object of the full subcategory `D^{≤n}` is `≤ n` (through the inclusion functor). -/
instance isLE_ι_obj {n : ℤ} (X : (t.le n).FullSubcategory) : t.IsLE ((t.le n).ι.obj X) n :=
  ⟨X.property⟩

variable {t} in
/-- An object of the full subcategory `D^{≥n}` is `≥ n` (through the inclusion functor). -/
instance isGE_ι_obj {n : ℤ} (X : (t.ge n).FullSubcategory) : t.IsGE ((t.ge n).ι.obj X) n :=
  ⟨X.property⟩

/-- `D_{≥n} = D_{≥0}[n]`: `X ∈ D_{≥n}` iff `X[-n] ∈ D_{≥0}`.
Catalogue: ht-not-shifted-truncation-notation-d-n-d-n-and-homological-indexing. -/
theorem homologicalGE_iff_shift (n : ℤ) (X : C) :
    t.homologicalGE n X ↔ t.homologicalGE 0 (X⟦-n⟧) := by
  simp only [TStructure.homologicalGE, neg_zero, t.le_iff_isLE]
  exact (t.isLE_shift_iff X (-n) (-n) 0 (by omega)).symm

/-- `D_{≤n} = D_{≤0}[n]`: `X ∈ D_{≤n}` iff `X[-n] ∈ D_{≤0}`.
Catalogue: ht-not-shifted-truncation-notation-d-n-d-n-and-homological-indexing. -/
theorem homologicalLE_iff_shift (n : ℤ) (X : C) :
    t.homologicalLE n X ↔ t.homologicalLE 0 (X⟦-n⟧) := by
  simp only [TStructure.homologicalLE, neg_zero, t.ge_iff_isGE]
  exact (t.isGE_shift_iff X (-n) (-n) 0 (by omega)).symm

/-- Homological direction: `D_{≥n+1} ⊆ D_{≥n}`.
Catalogue: ht-not-shifted-truncation-notation-d-n-d-n-and-homological-indexing. -/
theorem homologicalGE_succ_le (n : ℤ) : t.homologicalGE (n + 1) ≤ t.homologicalGE n :=
  t.le_monotone (by omega)

/-- Homological direction: `D_{≤n} ⊆ D_{≤n+1}`.
Catalogue: ht-not-shifted-truncation-notation-d-n-d-n-and-homological-indexing. -/
theorem homologicalLE_le_succ (n : ℤ) : t.homologicalLE n ≤ t.homologicalLE (n + 1) :=
  t.ge_antitone (by omega)

/-- HA 1.2.1.1 (1): `Hom(X, Y) = 0` for `X ∈ D_{≥0}` and `Y ∈ D_{≤-1}`.
Catalogue: ht-not-shifted-truncation-notation-d-n-d-n-and-homological-indexing. -/
theorem hom_eq_zero_of_homologicalGE_of_homologicalLE {X Y : C} (f : X ⟶ Y)
    (hX : t.homologicalGE 0 X) (hY : t.homologicalLE (-1) Y) : f = 0 :=
  t.zero' f (by simpa [TStructure.homologicalGE] using hX)
    (by simpa [TStructure.homologicalLE] using hY)

/-- `τ_{≤n} : D → D_{≤n}` is left adjoint to the inclusion `D_{≤n} ⊆ D`.
Catalogue: ht-not-truncation-functor. -/
theorem homologicalTruncLE_adjunction (n : ℤ) :
    Nonempty (t.homologicalTruncLE n ⊣ (t.ge (-n)).ι) :=
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun g => (t.truncGEπ (-n)).app X ≫ g.hom
          invFun := fun (f : X ⟶ Y.obj) => ObjectProperty.homMk (t.descTruncGE f (-n))
          left_inv := fun g => ObjectProperty.hom_ext _
            (t.from_truncGE_obj_ext (t.π_descTruncGE ((t.truncGEπ (-n)).app X ≫ g.hom) (-n)))
          right_inv := fun f => t.π_descTruncGE f (-n) }
      homEquiv_naturality_left_symm := fun {X' X Y} f g => by
        apply ObjectProperty.hom_ext
        apply t.from_truncGE_obj_ext
        change (t.truncGEπ (-n)).app X' ≫ t.descTruncGE (f ≫ g) (-n) =
          (t.truncGEπ (-n)).app X' ≫ (t.truncGE (-n)).map f ≫ t.descTruncGE g (-n)
        rw [t.π_descTruncGE]
        exact ((t.truncGEπ_naturality_assoc (-n) f (t.descTruncGE g (-n))).trans
          (congrArg (f ≫ ·) (t.π_descTruncGE g (-n)))).symm
      homEquiv_naturality_right := fun _ _ => (Category.assoc _ _ _).symm }⟩

/-- `τ_{≥n} : D → D_{≥n}` is right adjoint to the inclusion `D_{≥n} ⊆ D`.
Catalogue: ht-not-truncation-functor. -/
theorem homologicalTruncGE_adjunction (n : ℤ) :
    Nonempty ((t.le (-n)).ι ⊣ t.homologicalTruncGE n) :=
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun (f : X.obj ⟶ Y) => ObjectProperty.homMk (t.liftTruncLE f (-n))
          invFun := fun g => g.hom ≫ (t.truncLEι (-n)).app Y
          left_inv := fun f => t.liftTruncLE_ι f (-n)
          right_inv := fun g => ObjectProperty.hom_ext _
            (t.to_truncLE_obj_ext (t.liftTruncLE_ι (g.hom ≫ (t.truncLEι (-n)).app Y) (-n))) }
      homEquiv_naturality_left_symm := fun _ _ => Category.assoc _ _ _
      homEquiv_naturality_right := fun {X Y Y'} f g => by
        apply ObjectProperty.hom_ext
        apply t.to_truncLE_obj_ext
        change t.liftTruncLE (f ≫ g) (-n) ≫ (t.truncLEι (-n)).app Y' =
          (t.liftTruncLE f (-n) ≫ (t.truncLE (-n)).map g) ≫ (t.truncLEι (-n)).app Y'
        rw [t.liftTruncLE_ι, Category.assoc, (t.truncLEι (-n)).naturality, t.liftTruncLE_ι_assoc,
          Functor.id_map] }⟩

/-- `τ_{≤n}` kills `D_{≥n+1}`.
Catalogue: ht-not-truncation-functor. -/
theorem isZero_homologicalTruncLE_obj (n : ℤ) (X : C) (hX : t.homologicalGE (n + 1) X) :
    IsZero ((t.homologicalTruncLE n).obj X) :=
  have : t.IsLE X (-(n + 1)) := ⟨hX⟩
  IsZero.of_full_of_faithful_of_isZero (t.ge (-n)).ι _
    (t.isZero_truncGE_obj_of_isLE (-(n + 1)) (-n) (by omega) X)

/-- `θ : τ_{≤m} τ_{≥n} → τ_{≥n} τ_{≤m}` is an isomorphism (HA Prop. 1.2.1.10).
Catalogue: ht-con-the-natural-transformation-m-n-n-m. -/
theorem isIso_homologicalTruncComparison [IsTriangulated C] (m n : ℤ) :
    IsIso (t.homologicalTruncComparison m n) :=
  inferInstanceAs (IsIso (t.truncGELTToLTGE (-m) (-n + 1)))

/-- `θ` is compatible with `τ_{≥n} X → X → τ_{≤m} X`.
Catalogue: ht-con-the-natural-transformation-m-n-n-m. -/
theorem homologicalTruncComparison_app_pentagon [IsTriangulated C] (m n : ℤ) (X : C) :
    (t.truncGEπ (-m)).app ((t.truncLE (-n)).obj X) ≫ (t.homologicalTruncComparison m n).app X ≫
      (t.truncLEι (-n)).app ((t.truncGE (-m)).obj X) =
      (t.truncLEι (-n)).app X ≫ (t.truncGEπ (-m)).app X :=
  t.truncGELTToLTGE_app_pentagon (-m) (-n + 1) X

/-- `πₙ (X[n]) ≅ X` for `X` in the heart (`πₙ` shifts by `-n`).
Catalogue: ht-def-heart-of-a-t-structure. -/
theorem homotopyObject_obj_shift_iso [IsTriangulated C] (n : ℤ) (X : C) (hX : t.heart X) :
    Nonempty (((t.homotopyObject n).obj (X⟦n⟧)).obj ≅ X) := by
  obtain ⟨h₁, h₂⟩ := (t.mem_heart_iff X).1 hX
  exact ⟨(t.truncGELE 0 0).mapIso ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).app X) ≪≫
    (t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app X)) ≪≫ (asIso ((t.truncGEπ 0).app X)).symm⟩

/-- `π₀` kills `D_{≥1}`.
Catalogue: ht-def-heart-of-a-t-structure. -/
theorem isZero_homotopyObject_zero_obj [IsTriangulated C] (X : C) (hX : t.homologicalGE 1 X) :
    IsZero ((t.homotopyObject 0).obj X).obj :=
  have : t.IsLE X (-1) := ⟨hX⟩
  have : t.IsLE (X⟦-(0 : ℤ)⟧) (-1) := t.isLE_shift X (-1) (-0) (-1) (by omega)
  t.isZero_truncGE_obj_of_isLE (-1) 0 (by omega) ((t.truncLE 0).obj (X⟦-(0 : ℤ)⟧))

variable (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory.{w} A]

/-- The heart of the canonical t-structure on `D(A)` is `A`, placed in degree `0`.
Catalogue: ht-def-t-structure. -/
theorem derivedCategory_heart :
    Nonempty ((DerivedCategory.TStructure.t : TStructure (DerivedCategory A)).Heart A) :=
  ⟨{ ι := DerivedCategory.singleFunctor A 0
     essImage_eq_heart := by
       funext X
       apply propext
       rw [TStructure.mem_heart_iff]
       constructor
       · rintro ⟨Y, ⟨e⟩⟩
         exact ⟨DerivedCategory.TStructure.t.isLE_of_iso e 0,
           DerivedCategory.TStructure.t.isGE_of_iso e 0⟩
       · rintro ⟨h₁, h₂⟩
         obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
         exact ⟨Y, ⟨e.symm⟩⟩ }⟩

/-- The identity is right t-exact.
Catalogue: ht-def-t-exact-functor. -/
theorem isRightTExact_id : (𝟭 C).IsRightTExact t t :=
  ⟨inferInstance, fun _ h ↦ h⟩

/-- The identity is left t-exact.
Catalogue: ht-def-t-exact-functor. -/
theorem isLeftTExact_id : (𝟭 C).IsLeftTExact t t :=
  ⟨inferInstance, fun _ h ↦ h⟩

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A right t-exact functor carries `C_{≥n}` into `D_{≥n}` for every `n`.
Catalogue: ht-def-t-exact-functor. -/
theorem IsRightTExact.map_homologicalGE_of_shift {F : C ⥤ D} [F.CommShift ℤ] {t₁ : TStructure C}
    {t₂ : TStructure D} (h : F.IsRightTExact t₁ t₂) (n : ℤ) {X : C}
    (hX : t₁.homologicalGE n X) : t₂.homologicalGE n (F.obj X) :=
  (homologicalGE_iff_shift t₂ n (F.obj X)).2 ((t₂.le (-0)).prop_of_iso
    ((F.commShiftIso (-n)).app X) (h.le_zero _ ((homologicalGE_iff_shift t₁ n X).1 hX)))

/-- A left t-exact functor carries `C_{≤n}` into `D_{≤n}` for every `n`.
Catalogue: ht-def-t-exact-functor. -/
theorem IsLeftTExact.map_homologicalLE_of_shift {F : C ⥤ D} [F.CommShift ℤ] {t₁ : TStructure C}
    {t₂ : TStructure D} (h : F.IsLeftTExact t₁ t₂) (n : ℤ) {X : C} (hX : t₁.homologicalLE n X) :
    t₂.homologicalLE n (F.obj X) :=
  (homologicalLE_iff_shift t₂ n (F.obj X)).2 ((t₂.ge (-0)).prop_of_iso
    ((F.commShiftIso (-n)).app X) (h.ge_zero _ ((homologicalLE_iff_shift t₁ n X).1 hX)))

/-- The zero objects are closed under extensions.
Catalogue: ht-def-closed-under-extensions. -/
theorem isExtensionClosed_isZero : ObjectProperty.IsExtensionClosed (C := C) (fun X ↦ IsZero X) :=
  fun T hT h₁ h₃ ↦ Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃

/-- `D_{≥n}` is closed under extensions.
Catalogue: ht-def-closed-under-extensions. -/
theorem isExtensionClosed_homologicalGE (n : ℤ) : (t.homologicalGE n).IsExtensionClosed :=
  fun T hT h₁ h₃ ↦ (t.isLE₂ T hT (-n) ⟨h₁⟩ ⟨h₃⟩).le

/-- `D_{≤n}` is closed under extensions.
Catalogue: ht-def-closed-under-extensions. -/
theorem isExtensionClosed_homologicalLE (n : ℤ) : (t.homologicalLE n).IsExtensionClosed :=
  fun T hT h₁ h₃ ↦ (t.isGE₂ T hT (-n) ⟨h₁⟩ ⟨h₃⟩).ge

/-- Agreement: for an isomorphism-closed `P`, Mathlib's `IsTriangulatedClosed₂`.
Catalogue: ht-def-closed-under-extensions. -/
theorem isExtensionClosed_iff (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] :
    P.IsExtensionClosed ↔ P.IsTriangulatedClosed₂ := by
  constructor
  · intro h
    exact ⟨fun T hT h₁ h₃ ↦ P.le_isoClosure _ (h T hT h₁ h₃)⟩
  · intro h T hT h₁ h₃
    simpa only [P.isoClosure_eq_self] using ObjectProperty.IsTriangulatedClosed₂.ext₂' T hT h₁ h₃

end StableTStructureSanity

namespace StableTStructureSanity

open SSet

variable {X : SSet.{u}}

/-- A vertex lies in a full subcomplex iff it satisfies the predicate. -/
theorem mem_fullSubcomplex_obj_zero {P : X _⦋0⦌ → Prop} {y : X _⦋0⦌} :
    y ∈ (X.fullSubcomplex P).obj (op ⦋0⦌) ↔ P y := by
  refine ⟨fun h => ?_, fun h f => ?_⟩
  · have := h (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  · rwa [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]

variable {X : SSet.{u}} [Preadditive (hoFunctor.obj X)] [HasZeroObject (hoFunctor.obj X)]
  [HasShift (hoFunctor.obj X) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj X) n).Additive]
  [Pretriangulated (hoFunctor.obj X)]

/-- The suspension `y` of a vertex `x''` of `C_{≥0}` (a pushout with zero corners) is in `C_{≥1}`.
Catalogue: ht-def-t-structure-3. -/
theorem suspension_mem_subcomplexGE (t : X.StableTStructure) ⦃x'' x y'' y : X _⦋0⦌⦄
    ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄ ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) (hx : IsZeroVertex X x)
    (hy'' : IsZeroVertex X y'') (hpo : IsPushoutSquare τ₁ τ₂)
    (hx'' : x'' ∈ (t.subcomplexGE 0).obj (op ⦋0⦌)) : y ∈ (t.subcomplexGE 1).obj (op ⦋0⦌) := by
  obtain ⟨e⟩ := t.isHomotopyTriangulation.shift_iso τ₁ τ₂ hx hy'' hpo
  have h₀ : t.toTStructure.homologicalGE 0 (hoObj x'') := mem_fullSubcomplex_obj_zero.1 hx''
  exact mem_fullSubcomplex_obj_zero.2 ((t.toTStructure.le (-1)).prop_of_iso e
    (t.toTStructure.le_shift (-0) 1 (-1) (by omega) _ h₀))

/-- The suspension `y` of a vertex `x''` of `C_{≤0}` is in `C_{≤1}`.
Catalogue: ht-def-t-structure-3. -/
theorem suspension_mem_subcomplexLE (t : X.StableTStructure) ⦃x'' x y'' y : X _⦋0⦌⦄
    ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄ ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) (hx : IsZeroVertex X x)
    (hy'' : IsZeroVertex X y'') (hpo : IsPushoutSquare τ₁ τ₂)
    (hx'' : x'' ∈ (t.subcomplexLE 0).obj (op ⦋0⦌)) : y ∈ (t.subcomplexLE 1).obj (op ⦋0⦌) := by
  obtain ⟨e⟩ := t.isHomotopyTriangulation.shift_iso τ₁ τ₂ hx hy'' hpo
  have h₀ : t.toTStructure.homologicalLE 0 (hoObj x'') := mem_fullSubcomplex_obj_zero.1 hx''
  exact mem_fullSubcomplex_obj_zero.2 ((t.toTStructure.ge (-1)).prop_of_iso e
    (t.toTStructure.ge_shift (-0) 1 (-1) (by omega) _ h₀))

/-- `C_{≥1} ⊆ C_{≥0}` as full subcomplexes of `C`.
Catalogue: ht-def-t-structure-3. -/
theorem subcomplexGE_one_le_zero (t : X.StableTStructure) :
    t.subcomplexGE 1 ≤ t.subcomplexGE 0 :=
  fun _ _ hσ f ↦ homologicalGE_succ_le t.toTStructure 0 _ (hσ f)

end StableTStructureSanity

namespace StableTStructureSanity

section DerivedModel

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- `D(F)` carries `D^{≤n}` (cohomological) into `D^{≤n}` for an exact functor `F`. -/
theorem mapDerivedCategory_le (n : ℤ) {X : DerivedCategory A}
    (hX : (DerivedCategory.TStructure.t : TStructure (DerivedCategory A)).le n X) :
    (DerivedCategory.TStructure.t : TStructure (DerivedCategory B)).le n
      (F.mapDerivedCategory.obj X) := by
  obtain ⟨K, e, hK⟩ := hX
  refine ⟨(F.mapHomologicalComplex _).obj K,
    F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K, ?_⟩
  exact (CochainComplex.isStrictlyLE_iff _ n).2 fun i hi =>
    F.map_isZero (K.isZero_of_isStrictlyLE n i hi)

/-- `D(F)` carries `D^{≥n}` (cohomological) into `D^{≥n}` for an exact functor `F`. -/
theorem mapDerivedCategory_ge (n : ℤ) {X : DerivedCategory A}
    (hX : (DerivedCategory.TStructure.t : TStructure (DerivedCategory A)).ge n X) :
    (DerivedCategory.TStructure.t : TStructure (DerivedCategory B)).ge n
      (F.mapDerivedCategory.obj X) := by
  obtain ⟨K, e, hK⟩ := hX
  refine ⟨(F.mapHomologicalComplex _).obj K,
    F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K, ?_⟩
  exact (CochainComplex.isStrictlyGE_iff _ n).2 fun i hi =>
    F.map_isZero (K.isZero_of_isStrictlyGE n i hi)

end DerivedModel

section RatIntModel

/-- The derived category of `ℚ`-modules, by the standard localization. -/
local instance hasDerivedCategoryRat : HasDerivedCategory (ModuleCat.{0} ℚ) :=
  HasDerivedCategory.standard _

/-- The derived category of `ℤ`-modules, by the standard localization. -/
local instance hasDerivedCategoryInt : HasDerivedCategory (ModuleCat.{0} ℤ) :=
  HasDerivedCategory.standard _

/-- The exact functor `ℚ-Mod ⥤ ℤ-Mod`, restriction of scalars along `ℤ → ℚ`. -/
abbrev restrictRatInt : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (algebraMap ℤ ℚ)

/-- Example: `D(ℚ) ⥤ D(ℤ)`, induced by the exact restriction of scalars, is right t-exact for
the canonical t-structures (an exact functor of abelian categories induces a t-exact functor,
BBD 1.3.17).
Catalogue: ht-def-t-exact-functor. -/
theorem ratInt_rightTExact :
    (restrictRatInt.mapDerivedCategory).IsRightTExact
      DerivedCategory.TStructure.t DerivedCategory.TStructure.t :=
  ⟨inferInstance, fun _ h => mapDerivedCategory_le restrictRatInt _ h⟩

/-- Example: `D(ℚ) ⥤ D(ℤ)`, induced by the exact restriction of scalars, is left t-exact for
the canonical t-structures.
Catalogue: ht-def-t-exact-functor. -/
theorem ratInt_leftTExact :
    (restrictRatInt.mapDerivedCategory).IsLeftTExact
      DerivedCategory.TStructure.t DerivedCategory.TStructure.t :=
  ⟨inferInstance, fun _ h => mapDerivedCategory_ge restrictRatInt _ h⟩

end RatIntModel

end StableTStructureSanity

namespace StableTStructureSanity

open SSet MonoidalCategory CartesianMonoidalCategory MonoidalClosed

section Point

/-- The homotopy category `h(Δ⁰)` of the point. -/
abbrev PointHo : Type := hoFunctor.obj (Δ[0] : SSet.{0})

/-- `h(Δ⁰)` has one object. -/
local instance pointHo_unique : Unique PointHo :=
  inferInstanceAs (Unique ((truncation.{0} 2).obj Δ[0]).HomotopyCategory)

/-- `h(Δ⁰)` has subsingleton hom-sets. -/
local instance pointHo_subsingleton_hom (X Y : PointHo) : Subsingleton (X ⟶ Y) :=
  IsDiscrete.subsingleton (C := ((truncation.{0} 2).obj Δ[0]).HomotopyCategory) X Y

/-- `h(Δ⁰)` has a unique map between any two objects. -/
local instance pointHo_unique_hom (X Y : PointHo) : Unique (X ⟶ Y) where
  default := eqToHom (Subsingleton.elim X Y)
  uniq _ := Subsingleton.elim _ _

/-- The (zero) preadditive structure on `h(Δ⁰)`. -/
local instance pointHo_preadditive : Preadditive PointHo where
  homGroup X Y := Equiv.addCommGroup (Equiv.ofUnique (X ⟶ Y) PUnit.{1})
  add_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_add _ _ _ _ _ _ := Subsingleton.elim _ _

/-- The object of `h(Δ⁰)` is a zero object. -/
local instance pointHo_hasZeroObject : HasZeroObject PointHo :=
  ⟨⟨default, ⟨fun _ => ⟨inferInstance⟩, fun _ => ⟨inferInstance⟩⟩⟩⟩

/-- The trivial shift by `ℤ` on `h(Δ⁰)`, every shift the identity. -/
local instance pointHo_hasShift : HasShift PointHo ℤ :=
  hasShiftMk PointHo ℤ
    { F := fun _ => 𝟭 PointHo
      zero := Iso.refl _
      add := fun _ _ => Iso.refl _
      assoc_hom_app := fun _ _ _ _ => Subsingleton.elim _ _
      zero_add_hom_app := fun _ _ => Subsingleton.elim _ _
      add_zero_hom_app := fun _ _ => Subsingleton.elim _ _ }

/-- The shifts of `h(Δ⁰)` are additive. -/
local instance pointHo_shift_additive (n : ℤ) : (shiftFunctor PointHo n).Additive :=
  ⟨Subsingleton.elim _ _⟩

/-- `h(Δ⁰)` is pretriangulated, every triangle distinguished. -/
local instance pointHo_pretriangulated : Pretriangulated PointHo where
  distinguishedTriangles := Set.univ
  isomorphic_distinguished _ _ _ _ := trivial
  contractible_distinguished _ := trivial
  distinguished_cocone_triangle _ := ⟨default, default, default, trivial⟩
  rotate_distinguished_triangle _ := iff_of_true trivial trivial
  complete_distinguished_triangle_morphism _ _ _ _ _ _ _ :=
    ⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- `Y` is subterminal: any two maps into `Y` agree. -/
def Subterminal (Y : SSet.{0}) : Prop := ∀ ⦃Z : SSet.{0}⦄ (a b : Z ⟶ Y), a = b

/-- `Δ⁰` is subterminal. -/
theorem subterminal_point : Subterminal (Δ[0] : SSet.{0}) :=
  fun _ a b => stdSimplex.isTerminalObj₀.hom_ext a b

/-- Internal homs into a subterminal object are subterminal. -/
theorem subterminal_ihom {A Y : SSet.{0}} (hY : Subterminal Y) : Subterminal ((ihom A).obj Y) :=
  fun _ _ _ => uncurry_injective (hY _ _)

/-- Products of subterminal objects are subterminal. -/
theorem subterminal_tensor {A B : SSet.{0}} (hA : Subterminal A) (hB : Subterminal B) :
    Subterminal (A ⊗ B) :=
  fun _ _ _ => CartesianMonoidalCategory.hom_ext _ _ (hA _ _) (hB _ _)

/-- Pullbacks of subterminal objects are subterminal. -/
theorem subterminal_pullback {A B C : SSet.{0}} {f : A ⟶ C} {g : B ⟶ C} (hA : Subterminal A)
    (hB : Subterminal B) : Subterminal (pullback f g) :=
  fun _ _ _ => pullback.hom_ext (hA _ _) (hB _ _)

/-- The constant vertex of `Fun(A, Y)` at a point of `Y`. -/
def ptIhom {A Y : SSet.{0}} (p : Δ[0] ⟶ Y) : Δ[0] ⟶ (ihom A).obj Y :=
  curry (stdSimplex.isTerminalObj₀.from _ ≫ p)

/-- A pointed subterminal simplicial set is a trivial fibration over the point. -/
theorem trivialFibrations_toUnit {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) :
    trivialFibrations (toUnit Y) := by
  intro A B i _
  exact ⟨fun {_ _} _ =>
    ⟨⟨⟨stdSimplex.isTerminalObj₀.from B ≫ p, hY _ _, toUnit_unique _ _⟩⟩⟩⟩

/-- Every vertex of a pointed subterminal simplicial set is terminal and initial. -/
theorem terminal_initial {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) (v : Y _⦋0⦌) :
    IsHomTerminal Y v ∧ IsHomInitial Y v := by
  have hs (v w : Y _⦋0⦌) : Subterminal (homSpace Y v w) := by
    unfold homSpace; exact subterminal_pullback (subterminal_ihom hY) subterminal_point
  have pt (v w : Y _⦋0⦌) : Δ[0] ⟶ homSpace Y v w := by
    unfold homSpace; exact pullback.lift (ptIhom p) (𝟙 _) (subterminal_tensor hY hY _ _)
  exact ⟨fun w => trivialFibrations_toUnit (hs w v) (pt w v),
    fun w => trivialFibrations_toUnit (hs v w) (pt v w)⟩

/-- A subterminal simplicial set has at most one `n`-simplex. -/
theorem simplex_eq_of_subterminal {X : SSet.{0}} (hX : Subterminal X) {n : ℕ} (a b : X _⦋n⦌) :
    a = b :=
  SSet.yonedaEquiv.symm.injective (hX _ _)

/-- Every square of `Δ⁰` is a pullback square. -/
theorem isPullbackSquare_point {x'' x y'' y : (Δ[0] : SSet.{0}) _⦋0⦌} {f'' : Edge x'' y''}
    {g : Edge y'' y} {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y}
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) : IsPullbackSquare τ₁ τ₂ := by
  have hY := subterminal_point
  have hs : Subterminal (coneSpace (hornCospan f g)) :=
    subterminal_pullback (subterminal_ihom (subterminal_ihom hY)) hY
  have pt : Δ[0] ⟶ coneSpace (hornCospan f g) := pullback.lift (ptIhom (ptIhom (𝟙 _))) (𝟙 _)
    (subterminal_tensor (subterminal_ihom (subterminal_ihom hY))
      (subterminal_ihom (subterminal_ihom hY)) _ _)
  exact ⟨SSet.yonedaEquiv pt, simplex_eq_of_subterminal hY _ _,
    simplex_eq_of_subterminal hY _ _, simplex_eq_of_subterminal hY _ _,
    simplex_eq_of_subterminal hY _ _, (terminal_initial hs pt _).1⟩

/-- Every square of `Δ⁰` is a pushout square. -/
theorem isPushoutSquare_point {x'' x y'' y : (Δ[0] : SSet.{0}) _⦋0⦌} {f'' : Edge x'' y''}
    {g : Edge y'' y} {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y}
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) : IsPushoutSquare τ₁ τ₂ := by
  have hY := subterminal_point
  have hs : Subterminal (coconeSpace (hornSpan g'' f'')) :=
    subterminal_pullback (subterminal_ihom (subterminal_ihom hY)) hY
  have pt : Δ[0] ⟶ coconeSpace (hornSpan g'' f'') :=
    pullback.lift (ptIhom (ptIhom (𝟙 _))) (𝟙 _)
      (subterminal_tensor (subterminal_ihom (subterminal_ihom hY))
        (subterminal_ihom (subterminal_ihom hY)) _ _)
  exact ⟨SSet.yonedaEquiv pt, simplex_eq_of_subterminal hY _ _,
    simplex_eq_of_subterminal hY _ _, simplex_eq_of_subterminal hY _ _,
    simplex_eq_of_subterminal hY _ _, (terminal_initial hs pt _).2⟩

/-- The vertex of `Δ⁰` is a zero object. -/
theorem isZeroVertex_point (v : (Δ[0] : SSet.{0}) _⦋0⦌) : IsZeroVertex Δ[0] v :=
  ⟨(terminal_initial subterminal_point (𝟙 _) v).2,
    (terminal_initial subterminal_point (𝟙 _) v).1⟩

/-- `Δ⁰` (a point) is a stable ∞-category. -/
theorem isStableCategory_point : IsStableCategory (Δ[0] : SSet.{0}) where
  quasicategory := ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, subterminal_point _ _⟩⟩
  exists_zero := ⟨SSet.yonedaEquiv (𝟙 _), isZeroVertex_point _⟩
  exists_fiber := fun ⦃x _⦄ f => ⟨x, x, .id x, f, .id x, f, .idComp f, .idComp f,
    isZeroVertex_point _, isPullbackSquare_point _ _⟩
  exists_cofiber := fun ⦃x'' x⦄ g'' => ⟨x'', x, .id x'', g'', .id x, g'', .idComp g'',
    .compId g'', isZeroVertex_point _, isPushoutSquare_point _ _⟩
  pullback_iff_pushout := fun ⦃_ _ _ _⦄ ⦃_ _ _ _ _⦄ τ₁ τ₂ _ =>
    iff_of_true (isPullbackSquare_point τ₁ τ₂) (isPushoutSquare_point τ₁ τ₂)

/-- Degenerate: the triangulated structure of `h(Δ⁰)` is that of the zero stable ∞-category. -/
theorem isHoTriangulation_point : IsHomotopyTriangulation (Δ[0] : SSet.{0}) where
  isStableCategory := isStableCategory_point
  shift_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ := ⟨⟨default, default, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩⟩
  distinguished _ _ _ _ _ _ _ _ _ _ _ _ _ := ⟨default, trivial⟩

/-- The (unique) t-structure on `h(Δ⁰)`, every object in every `D^{≤n}`, `D^{≥n}`. -/
def pointHoTStructure : TStructure PointHo where
  le _ := ⊤
  ge _ := ⊤
  le_shift _ _ _ _ _ _ := trivial
  ge_shift _ _ _ _ _ _ := trivial
  zero' _ _ _ _ _ := Subsingleton.elim _ _
  le_zero_le _ _ := trivial
  ge_one_le _ _ := trivial
  exists_triangle_zero_one _ :=
    ⟨default, default, trivial, trivial, default, default, default, trivial⟩

/-- Degenerate: the t-structure on the zero stable ∞-category `Δ⁰`. -/
def stableTStructure_point : StableTStructure (Δ[0] : SSet.{0}) where
  isHomotopyTriangulation := isHoTriangulation_point
  toTStructure := pointHoTStructure

end Point

end StableTStructureSanity

