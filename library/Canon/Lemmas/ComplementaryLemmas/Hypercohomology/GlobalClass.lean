import Canon.Lemmas.ComplementaryLemmas.Hypercohomology.QuasiIso
import Canon.Lemmas.MicrolocalSheaf.KInjectiveHom
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Hypercohomology classes of closed global sections

The hypercohomology of a complex `L` of sheaves of `R`-modules in degree `i` consists of the
morphisms from the constant sheaf `R` to `L[i]` in the derived category.

## Main definitions

* `ComplementaryLemmas.Hypercohomology.globalClass`: the class of a closed global section.

## Main results

* `ComplementaryLemmas.Hypercohomology.globalClass_surjective`,
  `ComplementaryLemmas.Hypercohomology.globalClass_eq_zero_iff`: the hypercohomology of a K-injective
  complex is the cohomology of its global sections.
* `ComplementaryLemmas.Hypercohomology.globalClass_surjective_of_isStrictlyGE`: in lowest degree the
  hypercohomology consists of the classes of closed global sections.
-/

universe w u v

open CategoryTheory Limits TopologicalSpace Opposite TopCat.SheafComplex

noncomputable section

namespace ComplementaryLemmas.Hypercohomology

section Derived

open DerivedCategory CochainComplex.HomComplex.Cocycle

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {S : C} {L : CochainComplex C ℤ} {i : ℤ}

/-- The class of a sum of morphisms to the cycles. -/
theorem homClass_add (f g : S ⟶ L.X i) (hf : f ≫ L.d i (i + 1) = 0) (hg : g ≫ L.d i (i + 1) = 0) :
    homClass (f + g) (by rw [Preadditive.add_comp, hf, hg, add_zero]) =
      homClass f hf + homClass g hg := by
  have h := (congrArg equivHomShift.symm
    (fromSingleMk_add f g (zero_add i) (i + 1) rfl hf hg)).trans (map_add equivHomShift.symm _ _)
  exact (congrArg (fun t => Q.map t ≫ (Q.commShiftIso i).hom.app L) h).trans
    ((congrArg (· ≫ (Q.commShiftIso i).hom.app L) Q.map_add).trans
      (Preadditive.add_comp _ _ _ _ _ _))

/-- The class of a multiple of a morphism to the cycles. -/
theorem homClass_smul {R : Type*} [Ring R] [Linear R C] (r : R) (f : S ⟶ L.X i)
    (hf : f ≫ L.d i (i + 1) = 0) :
    homClass (r • f) (by rw [Linear.smul_comp, hf, smul_zero]) = r • homClass f hf := by
  have h := map_comp_homClass (r • 𝟙 S) f hf
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp] at h
  rw [h]
  congr 1
  rw [Linear.smul_comp, Category.id_comp]

end Derived

/-- Sheaves of modules are a linear category. -/
@[instance_reducible]
def linearSheaf (R : Type u) [CommRing R] (X : TopCat.{u}) :
    Linear R (TopCat.Sheaf (ModuleCat.{u} R) X) :=
  inferInstanceAs (Linear R (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)))

attribute [local instance] linearSheaf

variable {R : Type u} [CommRing R] {X : TopCat.{u}}

variable (R X) in
/-- The constant sheaf `R`. -/
abbrev unitSheaf : TopCat.Sheaf (ModuleCat.{u} R) X :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj (ModuleCat.of R R)

/-- The global section given by a morphism from the constant sheaf `R`, the image of `1`. -/
def evalOne (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    (unitSheaf R X ⟶ F) →ₗ[R] F.obj.obj (op ⊤) where
  toFun f := (f.hom.app (op ⊤)).hom (((constantSheafAdj (Opens.grothendieckTopology X)
    (ModuleCat.{u} R) (isTerminalTop (α := Opens X))).unit.app (ModuleCat.of R R)).hom (1 : R))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Morphisms from the constant sheaf `R` are global sections. -/
theorem bijective_evalOne (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    Function.Bijective (evalOne F) := by
  let adj := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} R)
    (isTerminalTop (α := Opens X))
  change Function.Bijective ((fun g : ModuleCat.of R R ⟶ F.obj.obj (op ⊤) => g.hom (1 : R)) ∘
    adj.homEquiv (ModuleCat.of R R) F)
  refine Function.Bijective.comp ⟨fun g g' e => ?_, fun y => ?_⟩ (Equiv.bijective _)
  · exact ModuleCat.hom_ext (LinearMap.ext_ring e)
  · exact ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton R _ y), one_smul R y⟩

variable {F G : TopCat.Sheaf (ModuleCat.{u} R) X}

/-- The morphism from the constant sheaf `R` given by a global section. -/
def ofSection : F.obj.obj (op ⊤) ≃ₗ[R] (unitSheaf R X ⟶ F) :=
  (LinearEquiv.ofBijective _ (bijective_evalOne F)).symm

theorem evalOne_ofSection (y : F.obj.obj (op ⊤)) : evalOne F (ofSection y) = y :=
  (LinearEquiv.ofBijective _ (bijective_evalOne F)).apply_symm_apply y

theorem ofSection_comp (f : F ⟶ G) (y : F.obj.obj (op ⊤)) :
    ofSection y ≫ f = ofSection ((f.hom.app (op ⊤)).hom y) := by
  refine (bijective_evalOne G).1 ?_
  rw [evalOne_ofSection]
  exact congrArg (f.hom.app (op ⊤)).hom (evalOne_ofSection y)

variable (I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) (i : ℤ)

theorem ofSection_comp_d (y : LinearMap.ker (diff I i (i + 1) ⊤)) :
    ofSection (F := I.X i) y.1 ≫ I.d i (i + 1) = 0 := by
  rw [ofSection_comp]
  exact (congrArg _ (LinearMap.mem_ker.1 y.2)).trans (map_zero _)

variable [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- The hypercohomology class of a closed global section. -/
def globalClass : LinearMap.ker (diff I i (i + 1) ⊤) →ₗ[R]
    ((DerivedCategory.singleFunctor _ 0).obj (unitSheaf R X) ⟶ (DerivedCategory.Q.obj I)⟦i⟧) where
  toFun y := DerivedCategory.homClass (ofSection (F := I.X i) y.1) (ofSection_comp_d I i y)
  map_add' y z := by
    rw [← homClass_add]
    congr 1
    exact map_add _ _ _
  map_smul' r y := by
    rw [RingHom.id_apply, ← homClass_smul]
    congr 1
    exact map_smul _ _ _

/-- Every hypercohomology class of a K-injective complex is that of a closed global section. -/
theorem globalClass_surjective [I.IsKInjective] : Function.Surjective (globalClass I i) :=
    fun c => by
  obtain ⟨f, hf, rfl⟩ := DerivedCategory.homClass_surjective c
  refine ⟨⟨evalOne _ f, ?_⟩, ?_⟩
  · exact (congrArg (evalOne (I.X (i + 1))) hf).trans (map_zero (evalOne (I.X (i + 1))))
  · change DerivedCategory.homClass _ _ = _
    congr 1
    exact (LinearEquiv.ofBijective _ (bijective_evalOne (I.X i))).symm_apply_apply f

/-- In a K-injective complex the class of a closed global section vanishes if and only if the
section is a differential. -/
theorem globalClass_eq_zero_iff [I.IsKInjective] (y : LinearMap.ker (diff I i (i + 1) ⊤)) :
    globalClass I i y = 0 ↔ ∃ t : sec I (i - 1) ⊤, diff I (i - 1) i ⊤ t = y.1 := by
  refine (DerivedCategory.homClass_eq_zero_iff _ _).trans ⟨fun ⟨g, hg⟩ => ⟨evalOne _ g, ?_⟩,
    fun ⟨t, ht⟩ => ⟨ofSection t, ?_⟩⟩
  · exact (congrArg (evalOne (I.X i)) hg).trans (evalOne_ofSection y.1)
  · rw [ofSection_comp]
    exact congrArg _ ht

/-- A map of complexes acts on classes through global sections. -/
theorem globalClass_comp_map {J : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ} (φ : I ⟶ J)
    (y : LinearMap.ker (diff I i (i + 1) ⊤)) (z : LinearMap.ker (diff J i (i + 1) ⊤))
    (h : sectionsHom φ i ⊤ y.1 = z.1) :
    globalClass I i y ≫ (DerivedCategory.Q.map φ)⟦i⟧' = globalClass J i z := by
  refine (DerivedCategory.homClass_comp_map φ _ _).trans ?_
  change DerivedCategory.homClass _ _ = DerivedCategory.homClass _ _
  congr 1
  rw [ofSection_comp]
  exact congrArg _ h

/-- In lowest degree every hypercohomology class is that of a closed global section. -/
theorem globalClass_surjective_of_isStrictlyGE [I.IsStrictlyGE i] :
    Function.Surjective (globalClass I i) := fun x => by
  obtain ⟨J, φ, _, hJ, _⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective I i
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective _ i
  obtain ⟨y, hy⟩ :=
    globalClass_surjective J i (x ≫ (shiftFunctor _ i).map (DerivedCategory.Q.map φ))
  obtain ⟨z, hz, hzy⟩ := exists_sectionsHom_eq (φ := φ) (i := i - 1) (by ring) rfl
    (I.isZero_of_isStrictlyGE i _ (by omega)) (J.isZero_of_isStrictlyGE i _ (by omega))
    (LinearMap.mem_ker.1 y.2)
  refine ⟨⟨z, hz⟩, (cancel_mono ((shiftFunctor _ i).map (DerivedCategory.Q.map φ))).1 ?_⟩
  rw [globalClass_comp_map I i φ ⟨z, hz⟩ y hzy, hy]

/-- For a part `T` of a complex `L` that begins in degree `i` and is everything in the degrees `i`
and `i + 1`, the image of the hypercohomology of `T` consists of the classes of closed global
sections. -/
theorem exists_comp_eq_iff {T L : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ} (f : T ⟶ L)
    (i : ℤ) [T.IsStrictlyGE i] [IsIso (f.f i)] [IsIso (f.f (i + 1))]
    (x : (DerivedCategory.singleFunctor _ 0).obj (unitSheaf R X) ⟶ (DerivedCategory.Q.obj L)⟦i⟧) :
    (∃ y, y ≫ (DerivedCategory.Q.map f)⟦i⟧' = x) ↔ ∃ z, globalClass L i z = x := by
  have hf (j : ℤ) [IsIso (f.f j)] : Function.Bijective (sectionsHom f j ⊤) := by
    have h : IsIso ((f.f j).hom.app (op ⊤)) := by
      have : IsIso (f.f j).hom := inferInstanceAs (IsIso ((TopCat.Sheaf.forget _ X).map (f.f j)))
      infer_instance
    exact ConcreteCategory.bijective_of_isIso ((f.f j).hom.app (op ⊤))
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := globalClass_surjective_of_isStrictlyGE T i y
    refine ⟨⟨sectionsHom f i ⊤ z.1, ?_⟩, (globalClass_comp_map T i f z _ rfl).symm⟩
    rw [LinearMap.mem_ker, diff_sectionsHom]
    exact (congrArg _ (LinearMap.mem_ker.1 z.2)).trans (map_zero _)
  · rintro ⟨z, rfl⟩
    obtain ⟨y, hy⟩ := (hf i).2 z.1
    refine ⟨globalClass T i ⟨y, (hf (i + 1)).1 ?_⟩, globalClass_comp_map T i f _ z hy⟩
    rw [← diff_sectionsHom, hy, map_zero]
    exact LinearMap.mem_ker.1 z.2

end ComplementaryLemmas.Hypercohomology
