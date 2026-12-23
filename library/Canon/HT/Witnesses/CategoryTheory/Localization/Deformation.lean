import Canon.CategoryTheory.Localization.Deformation
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Homology.QuasiIso

open CategoryTheory MorphismProperty HomotopicalAlgebra Limits

namespace HT.Witnesses.CategoryTheory.Localization.Deformation

section Homotopical

/-- The category of cochain complexes of abelian groups (`ℤ`-modules), indexed by `ℤ`. -/
abbrev ChZ : Type 1 := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- The inverse image of the isomorphisms under any functor has the 2-of-6 property. -/
theorem inverseImage_isomorphisms_hasTwoOutOfSixProperty {C : Type*} [Category* C]
    {D : Type*} [Category* D] (F : C ⥤ D) :
    ((isomorphisms D).inverseImage F).HasTwoOutOfSixProperty where
  of_twoOutOfSix f g h hfg hgh := by
    have hfg' : IsIso (F.map f ≫ F.map g) := by rw [← F.map_comp]; exact hfg
    have hgh' : IsIso (F.map g ≫ F.map h) := by rw [← F.map_comp]; exact hgh
    have hg : IsIso (F.map g) := by
      have : IsSplitMono (F.map g) :=
        IsSplitMono.mk' ⟨F.map h ≫ inv (F.map g ≫ F.map h), by
          rw [← Category.assoc, IsIso.hom_inv_id]⟩
      have : Epi (F.map g) := epi_of_epi (F.map f) (F.map g)
      exact isIso_of_epi_of_isSplitMono _
    have hf : IsIso (F.map f) := IsIso.of_isIso_comp_right (F.map f) (F.map g)
    have hh : IsIso (F.map h) := IsIso.of_isIso_comp_left (F.map g) (F.map h)
    refine ⟨hf, hg, hh, ?_⟩
    change IsIso (F.map (f ≫ g ≫ h))
    rw [F.map_comp, F.map_comp]
    infer_instance

/-- The quasi-isomorphisms of cochain complexes of abelian groups have the 2-of-6 property
(each cohomology functor inverts them, and the isomorphisms have 2-of-6). -/
theorem quasiIsoZ_hasTwoOutOfSixProperty :
    (HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).HasTwoOutOfSixProperty
    where
  of_twoOutOfSix f g h hfg hgh := by
    have key : ∀ {X Y : ChZ} (u : X ⟶ Y),
        HomologicalComplex.quasiIso _ _ u ↔ ∀ i, (isomorphisms _).inverseImage
          (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) i) u := by
      intro X Y u
      rw [HomologicalComplex.mem_quasiIso_iff, quasiIso_iff]
      refine forall_congr' fun i => ?_
      rw [quasiIsoAt_iff_isIso_homologyMap]
      rfl
    rw [key] at hfg hgh
    have H := fun i => (inverseImage_isomorphisms_hasTwoOutOfSixProperty
      (HomologicalComplex.homologyFunctor _ _ i)).of_twoOutOfSix f g h (hfg i) (hgh i)
    exact ⟨(key _).2 fun i => (H i).1, (key _).2 fun i => (H i).2.1,
      (key _).2 fun i => (H i).2.2.1, (key _).2 fun i => (H i).2.2.2⟩

/-- Cochain complexes of abelian groups with the quasi-isomorphisms as weak equivalences form a
homotopical category (Riehl, Categorical Homotopy Theory, §2.1). -/
@[instance_reducible] noncomputable def quasiIsoZHomotopical : HomotopicalCategory ChZ where
  weakEquivalences := HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
  isMultiplicative := inferInstance
  twoOutOfSix := quasiIsoZ_hasTwoOutOfSixProperty

/-- Abelian groups with the isomorphisms as weak equivalences. -/
@[instance_reducible] noncomputable def isoZHomotopical :
    HomotopicalCategory (ModuleCat.{0} ℤ) where
  weakEquivalences := isomorphisms _
  isMultiplicative := inferInstance
  twoOutOfSix := by
    simpa using inverseImage_isomorphisms_hasTwoOutOfSixProperty (𝟭 (ModuleCat.{0} ℤ))

end Homotopical

section Cylinder

open HomologicalComplex

/-- Every index of `ComplexShape.up ℤ` has a predecessor. -/
lemma up_hasPred : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j :=
  fun j => ⟨j - 1, by simp⟩

/-- The map `K ⟶ K ⊞ K` whose homotopy cofiber is the cylinder `Cyl K`. -/
noncomputable abbrev cylBase (K : ChZ) : K ⟶ K ⊞ K := biprod.lift (𝟙 K) (-𝟙 K)

/-- A map of complexes, as a map of the arrows `cylBase`. -/
noncomputable def cylArrowHom {K L : ChZ} (f : K ⟶ L) :
    Arrow.mk (cylBase K) ⟶ Arrow.mk (cylBase L) :=
  Arrow.homMk f (biprod.map f f) (by apply biprod.hom_ext <;> simp)

/-- The cylinder functor `K ↦ Cyl K` on cochain complexes of abelian groups. -/
noncomputable def cylinderFunctor : ChZ ⥤ ChZ where
  obj K := K.cylinder
  map f := homotopyCofiber.mapArrowHom _ _ up_hasPred (cylArrowHom f)
  map_id K := by
    have : cylArrowHom (𝟙 K) = 𝟙 _ :=
      Arrow.hom_ext _ _ (by simp [cylArrowHom])
        (by dsimp [cylArrowHom]; apply biprod.hom_ext' <;> simp)
    rw [this, homotopyCofiber.mapArrowHom_id]
  map_comp f g := by
    have : cylArrowHom (f ≫ g) = cylArrowHom f ≫ cylArrowHom g :=
      Arrow.hom_ext _ _ (by simp [cylArrowHom])
        (by dsimp [cylArrowHom]; apply biprod.hom_ext' <;> simp)
    rw [this, homotopyCofiber.mapArrowHom_comp]

/-- The fold map `K ⊞ K ⟶ K` is natural in `K`. -/
lemma biprod_map_desc_id {K L : ChZ} (f : K ⟶ L) (i : ℤ) :
    (biprod.map f f).f i ≫ (biprod.desc (𝟙 L) (𝟙 L)).f i =
      (biprod.desc (𝟙 K) (𝟙 K)).f i ≫ f.f i := by
  rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f]
  congr 1
  apply biprod.hom_ext' <;> simp

/-- The projection `π : Cyl K ⟶ K` is natural in `K`. -/
lemma cylinderFunctor_map_π {K L : ChZ} (f : K ⟶ L) :
    cylinderFunctor.map f ≫ cylinder.π L = cylinder.π K ≫ f := by
  ext i : 1
  show (cylinderFunctor.map f).f i ≫ (cylinder.π L).f i = (cylinder.π K).f i ≫ f.f i
  by_cases hi : (ComplexShape.up ℤ).Rel i ((ComplexShape.up ℤ).next i)
  · refine homotopyCofiber.ext_from_X (cylBase K) _ i hi ?_ ?_
    · simp [cylinderFunctor, homotopyCofiber.mapArrowHom, cylArrowHom,
        homotopyCofiber.inrCompHomotopy_hom _ _ _ _ hi]
    · simp [cylinderFunctor, homotopyCofiber.mapArrowHom, cylArrowHom, biprod_map_desc_id]
  · exact homotopyCofiber.ext_from_X' (cylBase K) i hi
      (by simp [cylinderFunctor, homotopyCofiber.mapArrowHom, cylArrowHom, biprod_map_desc_id])

/-- The inclusion `ι₀ : K ⟶ Cyl K` is natural in `K`. -/
lemma ι₀_cylinderFunctor_map {K L : ChZ} (f : K ⟶ L) :
    cylinder.ι₀ K ≫ cylinderFunctor.map f = f ≫ cylinder.ι₀ L := by
  simp [cylinderFunctor, homotopyCofiber.mapArrowHom, cylArrowHom, cylinder.ι₀]

/-- The natural projection `π : Cyl ⟶ 𝟭`. -/
noncomputable def cylinderπ : cylinderFunctor ⟶ 𝟭 ChZ where
  app K := cylinder.π K
  naturality _ _ f := cylinderFunctor_map_π f

/-- The natural inclusion `ι₀ : 𝟭 ⟶ Cyl`. -/
noncomputable def cylinderι₀ : 𝟭 ChZ ⟶ cylinderFunctor where
  app K := cylinder.ι₀ K
  naturality _ _ f := (ι₀_cylinderFunctor_map f).symm

attribute [local instance] quasiIsoZHomotopical isoZHomotopical

/-- `π : Cyl K ⟶ K` is a quasi-isomorphism (a homotopy equivalence). -/
lemma weakEquivalence_π (K : ChZ) : weakEquivalences ChZ (cylinder.π K) :=
  homotopyEquivalences_le_quasiIso _ _ _ ⟨cylinder.homotopyEquiv K up_hasPred, rfl⟩

/-- `ι₀ : K ⟶ Cyl K` is a quasi-isomorphism (a homotopy equivalence). -/
lemma weakEquivalence_ι₀ (K : ChZ) : weakEquivalences ChZ (cylinder.ι₀ K) :=
  homotopyEquivalences_le_quasiIso _ _ _ ⟨(cylinder.homotopyEquiv K up_hasPred).symm, rfl⟩

/-- `Cyl` sends quasi-isomorphisms to quasi-isomorphisms (2-of-3 on the naturality square of
`π`). -/
lemma cylinderFunctor_map_weakEquivalence {K L : ChZ} (f : K ⟶ L)
    (hf : weakEquivalences ChZ f) : weakEquivalences ChZ (cylinderFunctor.map f) := by
  have h1 : weakEquivalences ChZ (cylinderFunctor.map f ≫ cylinder.π L) := by
    rw [cylinderFunctor_map_π]
    exact (weakEquivalences ChZ).comp_mem _ _ (weakEquivalence_π K) hf
  exact MorphismProperty.of_postcomp
    (W := HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))
    (W' := HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))
    _ _ (weakEquivalence_π L) h1

/-- The cylinder deformation `(Cyl, π)` of `(Ch(ℤ), quasi-isomorphisms)`. -/
noncomputable def cylinderLeftDeformation : LeftDeformation ChZ where
  functor := cylinderFunctor
  ι := cylinderπ
  weakEquivalence_ι_app := weakEquivalence_π

/-- The cylinders, `{K | ∃ L, K = Cyl L}`. -/
def cylinders : ObjectProperty ChZ := fun K => ∃ L : ChZ, K = L.cylinder

/-- MODEL: the right deformation `(Cyl, ι₀)` of `(Ch(ℤ), quasi-isomorphisms)`: `R K = Cyl K`
and `r = ι₀ : K ⟶ Cyl K`, a homotopy equivalence (hence a quasi-isomorphism) that is not an
isomorphism (Riehl, Categorical Homotopy Theory, p. 20, dual of Definition 2.2.1).
Catalogue: ht-def-right-deformation. -/
noncomputable def cylinderRightDeformation : RightDeformation ChZ where
  functor := cylinderFunctor
  ι := cylinderι₀
  weakEquivalence_ι_app := weakEquivalence_ι₀

/-- MODEL: the `0`-th cohomology functor `H⁰ : Ch(ℤ) ⥤ Ab` (target: isomorphisms as weak
equivalences) with the right deformation `(Cyl, ι₀)` and the cylinders as fibrant objects: `H⁰`
sends quasi-isomorphisms to isomorphisms (Riehl, Categorical Homotopy Theory, p. 20).
Catalogue: ht-def-deformable-adjunction. -/
noncomputable def homologyZeroRightDeformation :
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).RightDeformation
    where
  deformation := cylinderRightDeformation
  fibrantObjects := cylinders
  isFibrantObjects K := ⟨K, rfl⟩
  map_weakEquivalence f _ _ hf := by
    have : QuasiIso f := hf
    change IsIso (homologyMap f 0)
    infer_instance

/-- MODEL: `(Ch(ℤ), quasi-isomorphisms)` with the cylinder deformation `(Cyl, π)` and the
cylinders as cofibrant objects, an object of `LDef` (Riehl, Categorical Homotopy Theory, p. 19).
Catalogue: ht-con-the-2-category-ldef-of-homotopical-categories-with-specified. -/
noncomputable def ldefCylinder : LDef.{0, 1} where
  carrier := ChZ
  deformation := cylinderLeftDeformation
  cofibrantObjects := cylinders
  isCofibrantObjects K := ⟨K, rfl⟩

/-- MODEL: the cylinder functor as a 1-cell `ldefCylinder ⟶ ldefCylinder` of `LDef`: it sends
cylinders to cylinders and quasi-isomorphisms to quasi-isomorphisms (Riehl, p. 19).
Catalogue: ht-con-the-2-category-ldef-of-homotopical-categories-with-specified. -/
noncomputable def ldefCylinderHom : LDef.Hom ldefCylinder ldefCylinder where
  functor := cylinderFunctor
  map_cofibrant {X} _ := ⟨X, rfl⟩
  map_weakEquivalence f _ _ hf := cylinderFunctor_map_weakEquivalence f hf

/-- `(Ch(ℤ), quasi-isomorphisms)` as a deformable category: left deformation `(Cyl, π)`,
right deformation `(Cyl, ι₀)`, the cylinders as both cofibrant and fibrant objects; `R = Cyl`
preserves cylinders (Riehl, Categorical Homotopy Theory, p. 21).
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
noncomputable def derCylinder : Der.{0, 1} where
  toLDef := ldefCylinder
  rightDeformation := cylinderRightDeformation
  fibrantObjects := cylinders
  isFibrantObjects K := ⟨K, rfl⟩
  compatible := Or.inl fun X _ => ⟨X, rfl⟩

/-- MODEL: the cylinder functor as a horizontal 1-cell `derCylinder ⟶ derCylinder` of `Der`: it
preserves the fibrant objects (cylinders) and quasi-isomorphisms (Riehl, p. 21).
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
noncomputable def derCylinderHorizontal : derCylinder.HorizontalHom derCylinder where
  functor := cylinderFunctor
  map_fibrant {X} _ := ⟨X, rfl⟩
  map_weakEquivalence f _ _ hf := cylinderFunctor_map_weakEquivalence f hf

/-- The square of `Der` with top the horizontal 1-cell `Cyl`, bottom the horizontal
identity, identity vertical sides, and 2-cell `π : Cyl ⋙ 𝟭 ⟶ 𝟭 ⋙ 𝟭` (Riehl, p. 21).
Catalogue: ht-con-the-double-category-der-of-deformable-categories. -/
noncomputable def derCylinderSquare :
    Der.FramedSquare derCylinderHorizontal (Der.HorizontalHom.id derCylinder) where
  left := 𝟙 derCylinder
  right := 𝟙 derCylinder
  cell := TwoSquare.mk _ _ _ _ cylinderπ

end Cylinder

end HT.Witnesses.CategoryTheory.Localization.Deformation

