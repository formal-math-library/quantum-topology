import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Morphisms from an object to a complex are effaceable

Let `f` be a morphism from an object `X`, placed in degree `n`, to a complex. If `f` is zero on
cohomology, then it becomes zero after composition with an epimorphism `A ⟶ X`. In general there is
such an epimorphism to the kernel of a morphism from `X` to the cohomology of the complex.
-/

open CategoryTheory Limits Pretriangulated

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The cohomology of a complex in degree `n` is a quotient of an object that maps to the complex
in this degree. -/
theorem exists_epi_homology_map (n : ℤ) (K : DerivedCategory C) :
    ∃ (A : C) (i : (singleFunctor C n).obj A ⟶ K), Epi ((homologyFunctor C n).map i) := by
  let L := Q.objPreimage K
  let j : (HomologicalComplex.single C (.up ℤ) n).obj (L.cycles n) ⟶ L :=
    HomologicalComplex.mkHomFromSingle (L.iCycles n) fun k _ ↦ L.iCycles_d n k
  have h₁ : HomologicalComplex.cyclesMap j n =
      (HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) n (L.cycles n)).hom := by
    rw [← cancel_mono (L.iCycles n), HomologicalComplex.cyclesMap_i,
      HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.singleObjCyclesSelfIso_hom,
      Category.assoc]
  have h₂ : Epi (HomologicalComplex.homologyMap j n) := by
    have := HomologicalComplex.homologyπ_naturality j n
    rw [h₁] at this
    exact epi_of_epi_fac this
  have h₃ : Epi ((homologyFunctor C n).map (Q.map j)) :=
    ((MorphismProperty.epimorphisms C).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso (homologyFunctorFactors C n)).app (Arrow.mk j))).2 h₂
  refine ⟨_, (singleFunctorIsoCompQ C n).hom.app _ ≫ Q.map j ≫ (Q.objObjPreimageIso K).hom, ?_⟩
  rw [Functor.map_comp, Functor.map_comp]
  exact epi_comp' inferInstance (epi_comp' h₃ inferInstance)

/-- **Morphisms from an object to a complex are effaceable**: a morphism from an object `X` in
degree `n` to a complex vanishes after composition with an epimorphism to the kernel of a morphism
from `X` to the cohomology of the complex. -/
theorem exists_epi_kernel_singleFunctor_map_comp_eq_zero {n : ℤ} {X : C} {K : DerivedCategory C}
    (f : (singleFunctor C n).obj X ⟶ K) :
    ∃ (ζ : X ⟶ (homologyFunctor C n).obj K) (A : C) (p : A ⟶ kernel ζ), Epi p ∧
      (singleFunctor C n).map (p ≫ kernel.ι ζ) ≫ f = 0 := by
  let e := singleFunctorCompHomologyFunctorIso C n
  let ζ : X ⟶ (homologyFunctor C n).obj K := e.inv.app X ≫ (homologyFunctor C n).map f
  let f' := (singleFunctor C n).map (kernel.ι ζ) ≫ f
  have hf : (homologyFunctor C n).map f' = 0 := by
    rw [Functor.map_comp, ← cancel_epi (e.inv.app _), comp_zero]
    exact (e.inv.naturality_assoc (kernel.ι ζ) ((homologyFunctor C n).map f)).symm.trans
      (kernel.condition ζ)
  obtain ⟨L, g, h, hT⟩ := distinguished_cocone_triangle₁ f'
  obtain ⟨A, i, hi⟩ := exists_epi_homology_map n L
  have : Epi ((homologyFunctor C n).map g) :=
    ((homologyFunctor C n).map_distinguished_exact _ hT).epi_f hf
  let p := (singleFunctor C n).preimage (i ≫ g)
  have hp : (singleFunctor C n).map p = i ≫ g := (singleFunctor C n).map_preimage _
  refine ⟨ζ, A, p, ?_, ?_⟩
  · have : Epi ((homologyFunctor C n).map ((singleFunctor C n).map p)) := by
      rw [hp, Functor.map_comp]
      exact epi_comp _ _
    exact ((MorphismProperty.epimorphisms C).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso e).app (Arrow.mk p))).1 this
  · have h₀ : g ≫ f' = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [Functor.map_comp, Category.assoc, hp, Category.assoc, h₀, comp_zero]

/-- A morphism `s` from an object `B` to a complex is zero after applying an exact functor `F`, if
`s` vanishes on `A` for a morphism `A ⟶ B` that `F` makes a split epimorphism. -/
theorem mapDerivedCategory_map_eq_zero {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {A B : C}
    {p : A ⟶ B} {ψ : F.obj B ⟶ F.obj A} (hψ : ψ ≫ F.map p = 𝟙 _) {n : ℤ} {P : DerivedCategory C}
    {s : (singleFunctor C n).obj B ⟶ P} (hs : (singleFunctor C n).map p ≫ s = 0) :
    F.mapDerivedCategory.map s = 0 := by
  let e := F.mapDerivedCategorySingleFunctor n
  have h := e.inv.naturality_assoc p (F.mapDerivedCategory.map s)
  dsimp at h
  rw [← F.mapDerivedCategory.map_comp, hs, F.mapDerivedCategory.map_zero, comp_zero] at h
  have h' : (singleFunctor D n).map ψ ≫ (singleFunctor D n).map (F.map p) = 𝟙 _ := by
    rw [← Functor.map_comp, hψ, CategoryTheory.Functor.map_id]
  rw [← cancel_epi (e.inv.app B), comp_zero]
  exact (((congrArg (· ≫ _) h').trans (Category.id_comp _)).symm.trans (Category.assoc _ _ _)).trans
    ((congrArg _ h).trans comp_zero)

end DerivedCategory
