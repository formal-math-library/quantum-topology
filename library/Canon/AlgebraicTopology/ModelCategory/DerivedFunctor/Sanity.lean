import Canon.AlgebraicTopology.ModelCategory.DerivedFunctor
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Homology.QuasiIso

universe v v' u u'

open CategoryTheory HomotopicalAlgebra Functor

namespace CategoryTheory.Functor.DerivedFunctorSanity

variable {M : Type u} [Category.{v} M] [HomotopicalCategory M]
  {N : Type u'} [Category.{v'} N] [HomotopicalCategory N]

/-- For homotopical `F` and `LF`, `(LF, λ)` is a point-set left derived functor of `F` iff
`δ(λ_X)` is an isomorphism in `HoN` for every `X`. -/
theorem isPointSetLeftDerivedFunctor_iff_of_homotopical {F LF : M ⥤ N}
    (hF : weakEquivalences M ≤ (weakEquivalences N).inverseImage F)
    (hLF : weakEquivalences M ≤ (weakEquivalences N).inverseImage LF) (ε : LF ⟶ F) :
    LF.IsPointSetLeftDerivedFunctor ε ↔
      ∀ X : M, IsIso ((weakEquivalences N).Q.map (ε.app X)) := by
  have hFi : (weakEquivalences M).IsInvertedBy (F ⋙ (weakEquivalences N).Q) :=
    fun _ _ f hf => (weakEquivalences N).Q_inverts _ (hF f hf)
  constructor
  · intro h X
    have h' := h.isLeftDerivedFunctor
    rw [isLeftDerivedFunctor_iff_of_inverts _ _ hFi, isIso_comp_left_iff] at h'
    exact (inferInstance : IsIso ((whiskerRight ε (weakEquivalences N).Q).app X))
  · intro h
    refine ⟨hLF, ?_⟩
    rw [isLeftDerivedFunctor_iff_of_inverts _ _ hFi]
    have : ∀ X, IsIso ((whiskerRight ε (weakEquivalences N).Q).app X) := h
    have : IsIso (whiskerRight ε (weakEquivalences N).Q) := NatIso.isIso_of_isIso_app _
    infer_instance

/-- A homotopical functor is its own point-set left derived functor, with `λ = 1_F`. -/
theorem isPointSetLeftDerivedFunctor_id {F : M ⥤ N}
    (hF : weakEquivalences M ≤ (weakEquivalences N).inverseImage F) :
    F.IsPointSetLeftDerivedFunctor (𝟙 F) :=
  (isPointSetLeftDerivedFunctor_iff_of_homotopical hF hF (𝟙 F)).2 fun X => by
    rw [NatTrans.id_app, Functor.map_id]
    infer_instance

/-- For homotopical `F` and `RF`, `(RF, ρ)` is a point-set right derived functor of `F` iff
`δ(ρ_X)` is an isomorphism in `HoN` for every `X`. -/
theorem isPointSetRightDerivedFunctor_iff_of_homotopical {F RF : M ⥤ N}
    (hF : weakEquivalences M ≤ (weakEquivalences N).inverseImage F)
    (hRF : weakEquivalences M ≤ (weakEquivalences N).inverseImage RF) (η : F ⟶ RF) :
    RF.IsPointSetRightDerivedFunctor η ↔
      ∀ X : M, IsIso ((weakEquivalences N).Q.map (η.app X)) := by
  have hFi : (weakEquivalences M).IsInvertedBy (F ⋙ (weakEquivalences N).Q) :=
    fun _ _ f hf => (weakEquivalences N).Q_inverts _ (hF f hf)
  constructor
  · intro h X
    have h' := h.isRightDerivedFunctor
    rw [isRightDerivedFunctor_iff_of_inverts _ _ hFi, isIso_comp_right_iff] at h'
    exact (inferInstance : IsIso ((whiskerRight η (weakEquivalences N).Q).app X))
  · intro h
    refine ⟨hRF, ?_⟩
    rw [isRightDerivedFunctor_iff_of_inverts _ _ hFi]
    have : ∀ X, IsIso ((whiskerRight η (weakEquivalences N).Q).app X) := h
    have : IsIso (whiskerRight η (weakEquivalences N).Q) := NatIso.isIso_of_isIso_app _
    infer_instance

/-- A homotopical functor is its own point-set right derived functor, with `ρ = 1_F`. -/
theorem isPointSetRightDerivedFunctor_id {F : M ⥤ N}
    (hF : weakEquivalences M ≤ (weakEquivalences N).inverseImage F) :
    F.IsPointSetRightDerivedFunctor (𝟙 F) :=
  (isPointSetRightDerivedFunctor_iff_of_homotopical hF hF (𝟙 F)).2 fun X => by
    rw [NatTrans.id_app, Functor.map_id]
    infer_instance

end CategoryTheory.Functor.DerivedFunctorSanity

namespace CategoryTheory.Functor.DerivedFunctorSanity

namespace PrepWitness

open MorphismProperty Limits

section Homotopical

/-- The category of cochain complexes of abelian groups (`ℤ`-modules), indexed by `ℤ`. -/
abbrev ChZ : Type 1 := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- The inverse image of the isomorphisms under any functor has the 2-of-6 property. -/
theorem inverseImage_isomorphisms_twoOutOfSix {C : Type*} [Category* C]
    {D : Type*} [Category* D] (F : C ⥤ D) :
    ((isomorphisms D).inverseImage F).HasTwoOutOfSixProperty where
  of_twoOutOfSix f g h hfg hgh := by
    have hfg' : IsIso (F.map f ≫ F.map g) := by rw [← F.map_comp]; exact hfg
    have hgh' : IsIso (F.map g ≫ F.map h) := by rw [← F.map_comp]; exact hgh
    have hg : IsIso (F.map g) := by
      have : IsSplitMono (F.map g) :=
        IsSplitMono.mk' ⟨F.map h ≫ CategoryTheory.inv (F.map g ≫ F.map h), by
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
theorem quasiIsoZ_twoOutOfSix :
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
    have H := fun i => (inverseImage_isomorphisms_twoOutOfSix
      (HomologicalComplex.homologyFunctor _ _ i)).of_twoOutOfSix f g h (hfg i) (hgh i)
    exact ⟨(key _).2 fun i => (H i).1, (key _).2 fun i => (H i).2.1,
      (key _).2 fun i => (H i).2.2.1, (key _).2 fun i => (H i).2.2.2⟩

/-- Cochain complexes of abelian groups with the quasi-isomorphisms as weak equivalences form a
homotopical category (Riehl, Categorical Homotopy Theory, §2.1). -/
@[instance_reducible] noncomputable def quasiIsoZHomotopicalCat : HomotopicalCategory ChZ where
  weakEquivalences := HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
  isMultiplicative := inferInstance
  twoOutOfSix := quasiIsoZ_twoOutOfSix

/-- Abelian groups with the isomorphisms as weak equivalences. -/
@[instance_reducible] noncomputable def isoZHomotopicalCat :
    HomotopicalCategory (ModuleCat.{0} ℤ) where
  weakEquivalences := isomorphisms _
  isMultiplicative := inferInstance
  twoOutOfSix := by
    simpa using inverseImage_isomorphisms_twoOutOfSix (𝟭 (ModuleCat.{0} ℤ))

end Homotopical

section Cylinder

open HomologicalComplex

/-- Every index of `ComplexShape.up ℤ` has a predecessor. -/
lemma up_hasPred' : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j :=
  fun j => ⟨j - 1, by simp⟩

/-- The map `K ⟶ K ⊞ K` whose homotopy cofiber is the cylinder `Cyl K`. -/
noncomputable abbrev cylBaseMap (K : ChZ) : K ⟶ K ⊞ K := biprod.lift (𝟙 K) (-𝟙 K)

/-- A map of complexes, as a map of the arrows `cylBaseMap`. -/
noncomputable def cylBaseArrowHom {K L : ChZ} (f : K ⟶ L) :
    Arrow.mk (cylBaseMap K) ⟶ Arrow.mk (cylBaseMap L) :=
  Arrow.homMk f (biprod.map f f) (by apply biprod.hom_ext <;> simp)

/-- The cylinder functor `K ↦ Cyl K` on cochain complexes of abelian groups. -/
noncomputable def cylFunctor : ChZ ⥤ ChZ where
  obj K := K.cylinder
  map f := homotopyCofiber.mapArrowHom _ _ up_hasPred' (cylBaseArrowHom f)
  map_id K := by
    have : cylBaseArrowHom (𝟙 K) = 𝟙 _ :=
      Arrow.hom_ext _ _ (by simp [cylBaseArrowHom])
        (by dsimp [cylBaseArrowHom]; apply biprod.hom_ext' <;> simp)
    rw [this, homotopyCofiber.mapArrowHom_id]
  map_comp f g := by
    have : cylBaseArrowHom (f ≫ g) = cylBaseArrowHom f ≫ cylBaseArrowHom g :=
      Arrow.hom_ext _ _ (by simp [cylBaseArrowHom])
        (by dsimp [cylBaseArrowHom]; apply biprod.hom_ext' <;> simp)
    rw [this, homotopyCofiber.mapArrowHom_comp]

/-- The fold map `K ⊞ K ⟶ K` is natural in `K`. -/
lemma biprod_map_desc_id_f {K L : ChZ} (f : K ⟶ L) (i : ℤ) :
    (biprod.map f f).f i ≫ (biprod.desc (𝟙 L) (𝟙 L)).f i =
      (biprod.desc (𝟙 K) (𝟙 K)).f i ≫ f.f i := by
  rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f]
  congr 1
  apply biprod.hom_ext' <;> simp

/-- The projection `π : Cyl K ⟶ K` is natural in `K`. -/
lemma cylFunctor_map_π {K L : ChZ} (f : K ⟶ L) :
    cylFunctor.map f ≫ cylinder.π L = cylinder.π K ≫ f := by
  ext i : 1
  show (cylFunctor.map f).f i ≫ (cylinder.π L).f i = (cylinder.π K).f i ≫ f.f i
  by_cases hi : (ComplexShape.up ℤ).Rel i ((ComplexShape.up ℤ).next i)
  · refine homotopyCofiber.ext_from_X (cylBaseMap K) _ i hi ?_ ?_
    · simp [cylFunctor, homotopyCofiber.mapArrowHom, cylBaseArrowHom,
        homotopyCofiber.inrCompHomotopy_hom _ _ _ _ hi]
    · simp [cylFunctor, homotopyCofiber.mapArrowHom, cylBaseArrowHom, biprod_map_desc_id_f]
  · exact homotopyCofiber.ext_from_X' (cylBaseMap K) i hi
      (by simp [cylFunctor, homotopyCofiber.mapArrowHom, cylBaseArrowHom,
        biprod_map_desc_id_f])

/-- The inclusion `ι₀ : K ⟶ Cyl K` is natural in `K`. -/
lemma ι₀_cylFunctor_map {K L : ChZ} (f : K ⟶ L) :
    cylinder.ι₀ K ≫ cylFunctor.map f = f ≫ cylinder.ι₀ L := by
  simp [cylFunctor, homotopyCofiber.mapArrowHom, cylBaseArrowHom, cylinder.ι₀]

/-- The natural projection `π : Cyl ⟶ 𝟭`. -/
noncomputable def cylπ : cylFunctor ⟶ 𝟭 ChZ where
  app K := cylinder.π K
  naturality _ _ f := cylFunctor_map_π f

/-- The natural inclusion `ι₀ : 𝟭 ⟶ Cyl`. -/
noncomputable def cylι₀ : 𝟭 ChZ ⟶ cylFunctor where
  app K := cylinder.ι₀ K
  naturality _ _ f := (ι₀_cylFunctor_map f).symm

attribute [local instance] quasiIsoZHomotopicalCat isoZHomotopicalCat

/-- `π : Cyl K ⟶ K` is a quasi-isomorphism (a homotopy equivalence). -/
lemma weakEquivalence_cylπ (K : ChZ) : weakEquivalences ChZ (cylinder.π K) :=
  homotopyEquivalences_le_quasiIso _ _ _ ⟨cylinder.homotopyEquiv K up_hasPred', rfl⟩

/-- `ι₀ : K ⟶ Cyl K` is a quasi-isomorphism (a homotopy equivalence). -/
lemma weakEquivalence_cylι₀ (K : ChZ) : weakEquivalences ChZ (cylinder.ι₀ K) :=
  homotopyEquivalences_le_quasiIso _ _ _ ⟨(cylinder.homotopyEquiv K up_hasPred').symm, rfl⟩

/-- `Cyl` sends quasi-isomorphisms to quasi-isomorphisms (2-of-3 on the naturality square of
`π`). -/
lemma cylFunctor_map_weakEquivalence {K L : ChZ} (f : K ⟶ L)
    (hf : weakEquivalences ChZ f) : weakEquivalences ChZ (cylFunctor.map f) := by
  have h1 : weakEquivalences ChZ (cylFunctor.map f ≫ cylinder.π L) := by
    rw [cylFunctor_map_π]
    exact (weakEquivalences ChZ).comp_mem _ _ (weakEquivalence_cylπ K) hf
  exact MorphismProperty.of_postcomp
    (W := HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))
    (W' := HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))
    _ _ (weakEquivalence_cylπ L) h1

/-- The `0`-th cohomology functor `H⁰ : Ch(ℤ) ⥤ Ab`. -/
noncomputable abbrev homologyZero : ChZ ⥤ ModuleCat.{0} ℤ :=
  HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0

/-- `H⁰` sends quasi-isomorphisms to isomorphisms. -/
lemma homologyZero_homotopical :
    weakEquivalences ChZ ≤ (weakEquivalences (ModuleCat.{0} ℤ)).inverseImage homologyZero := by
  intro K L f hf
  have : QuasiIso f := hf
  change IsIso (HomologicalComplex.homologyMap f 0)
  infer_instance

/-- `H⁰ ∘ Cyl` sends quasi-isomorphisms to isomorphisms. -/
lemma cylHomologyZero_homotopical :
    weakEquivalences ChZ ≤ (weakEquivalences (ModuleCat.{0} ℤ)).inverseImage
      (cylFunctor ⋙ homologyZero) :=
  fun _ _ f hf => homologyZero_homotopical _ (cylFunctor_map_weakEquivalence f hf)

end Cylinder

end PrepWitness

open PrepWitness

attribute [local instance] quasiIsoZHomotopicalCat isoZHomotopicalCat

/-- `(H⁰ ∘ Cyl, H⁰π)` is a point-set left derived functor of `H⁰ : Ch(ℤ) ⥤ Ab`, for the
quasi-isomorphisms of `Ch(ℤ)` and the isomorphisms of `Ab`: `(Cyl, π)` is a left deformation
for `H⁰` (Riehl, Categorical Homotopy Theory, Definition 2.1.19 and Theorem 2.2.8). The
comparison `H⁰(π_K)` is an isomorphism, while `π_K` itself is not.
Catalogue: ht-def-left-derived-functor-3. -/
theorem cylinderH0Left_prepWitness :
    (cylFunctor ⋙ homologyZero).IsPointSetLeftDerivedFunctor
      (F := homologyZero) (Functor.whiskerRight cylπ homologyZero) :=
  (isPointSetLeftDerivedFunctor_iff_of_homotopical
    homologyZero_homotopical cylHomologyZero_homotopical _).2 fun K =>
      (weakEquivalences _).Q_inverts _ (homologyZero_homotopical _ (weakEquivalence_cylπ K))

/-- `(H⁰ ∘ Cyl, H⁰ι₀)` is a point-set right derived functor of `H⁰ : Ch(ℤ) ⥤ Ab`, for the
quasi-isomorphisms of `Ch(ℤ)` and the isomorphisms of `Ab`: `(Cyl, ι₀)` is a right deformation
for `H⁰` (Riehl, Categorical Homotopy Theory, p. 20, dual of Definition 2.1.19 and of
Theorem 2.2.8). The comparison `H⁰(ι₀ K)` is an isomorphism, while `ι₀ K` itself is not.
Catalogue: ht-def-right-derived-functor-2. -/
theorem cylinderH0Right_prepWitness :
    (cylFunctor ⋙ homologyZero).IsPointSetRightDerivedFunctor
      (F := homologyZero) (Functor.whiskerRight cylι₀ homologyZero) :=
  (isPointSetRightDerivedFunctor_iff_of_homotopical
    homologyZero_homotopical cylHomologyZero_homotopical _).2 fun K =>
      (weakEquivalences _).Q_inverts _ (homologyZero_homotopical _ (weakEquivalence_cylι₀ K))

/-- Mathlib's `CategoryWithWeakEquivalences C` is exactly Kan's ⸢homotopy theory⸣ `(C, W)`: the
structure is determined by, and can be built from, an arbitrary class `W` of morphisms of `C`,
with no identity, composition or saturation condition (Dugger, *A primer on homotopy colimits*,
Part 3). The map `I ↦ weakEquivalences C` is a bijection onto `MorphismProperty C`.
Catalogue: ht-def-relative-category. -/
theorem categoryWithWeakEquivalences_agreement (C : Type u) [Category.{v} C] :
    Function.Bijective
      (fun I : CategoryWithWeakEquivalences C => @weakEquivalences C _ I) := by
  refine ⟨fun I J h => ?_, fun W => ⟨⟨W⟩, rfl⟩⟩
  cases I
  cases J
  cases h
  rfl

end CategoryTheory.Functor.DerivedFunctorSanity
