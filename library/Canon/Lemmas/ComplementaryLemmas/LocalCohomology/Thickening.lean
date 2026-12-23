import Canon.Lemmas.ComplementaryLemmas.LocalCohomology.Supported
import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunction
import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedKInjective
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Direct image from an infinitesimal thickening

Let `f₁, …, fₘ` be elements of a commutative ring `R` whose images in an `R`-algebra `A` are
nilpotent, for example `A = R ⧸ (f₁ⁿ, …, fₘⁿ)`. Restriction of scalars takes complexes of
`A`-modules to complexes of `R`-modules with cohomology supported on `V(f₁, …, fₘ)`, and as a
functor to these it has a right adjoint, derived `Hom` out of `A`.

## Main definitions

* `ComplementaryLemmas.LocalCohomology.directImage`: restriction of scalars to complexes with supported
  cohomology.

## Main results

* `ComplementaryLemmas.LocalCohomology.isLeftAdjoint_directImage`: it has a right adjoint.
* `ComplementaryLemmas.LocalCohomology.exists_isTriangulated`: the right adjoint is triangulated.
* `ComplementaryLemmas.LocalCohomology.not_isZero_rightAdjoint_int`: the right adjoint is not the functor
  of elements killed by the ideal.
-/

universe w w' u

open CategoryTheory Limits Pretriangulated DerivedCategory

noncomputable section

namespace ComplementaryLemmas.LocalCohomology

variable {R A : Type u} [CommRing R] [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- Restriction of scalars on derived categories has a right adjoint, derived `Hom` out of the
algebra. -/
theorem isLeftAdjoint_restrictScalars (φ : R →+* A) :
    (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.IsLeftAdjoint := by
  obtain ⟨I, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u} (ModuleCat.{u} R)
  have := isLeftAdjoint_Qh fun K => ⟨I.obj K, η.app K, (h K).2.2.1, (h K).2.1⟩
  have := (ModuleCat.restrictCoextendScalarsAdj.{u, u, u} φ).right_adjoint_additive
  exact (ModuleCat.restrictCoextendScalarsAdj.{u, u, u} φ).mapDerivedCategory.isLeftAdjoint

/-- Restriction of scalars from an algebra in which the members of a family are nilpotent gives
complexes with supported cohomology. -/
theorem supportedComplexes_restrictScalars {ι : Type*} {f : ι → R} {φ : R →+* A}
    (h : ∀ i, IsNilpotent (φ (f i))) (K : DerivedCategory (ModuleCat.{u} A)) :
    supportedComplexes f ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.obj K) := by
  intro i n
  refine isTorsion_of_iso (((ModuleCat.restrictScalars.{u} φ).mapDerivedHomologyIso n).app K).symm
    fun x => ?_
  obtain ⟨k, hk⟩ := h i
  refine ⟨⟨f i ^ k, k, rfl⟩, ?_⟩
  have hx (y : (homologyFunctor (ModuleCat.{u} A) n).obj K) : φ (f i ^ k) • y = 0 := by
    rw [map_pow, hk, zero_smul]
  exact hx x

/-- Restriction of scalars from an algebra in which the members of a family are nilpotent, as a
functor to the complexes with supported cohomology. -/
def directImage {ι : Type*} {f : ι → R} {φ : R →+* A} (h : ∀ i, IsNilpotent (φ (f i))) :
    DerivedCategory (ModuleCat.{u} A) ⥤ (supportedComplexes (R := R) f).FullSubcategory :=
  (supportedComplexes f).lift (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory
    (supportedComplexes_restrictScalars h)

/-- The direct image to the complexes with supported cohomology has a right adjoint. -/
theorem isLeftAdjoint_directImage {ι : Type*} {f : ι → R} {φ : R →+* A}
    (h : ∀ i, IsNilpotent (φ (f i))) : (directImage h).IsLeftAdjoint := by
  have := isLeftAdjoint_restrictScalars φ
  exact ((Adjunction.ofIsLeftAdjoint
    (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory).restrictFullyFaithful (.id _)
      (supportedComplexes f).fullyFaithfulι (R := (supportedComplexes f).ι ⋙ Functor.rightAdjoint _)
        (Iso.refl _) (Iso.refl _)).isLeftAdjoint

/-- The right adjoint of restriction of scalars is triangulated. -/
theorem exists_isTriangulated {φ : R →+* A}
    {G : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A)}
    (adj : (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory ⊣ G) :
    ∃ _ : G.CommShift ℤ, G.IsTriangulated := by
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  exact ⟨inferInstance, adj.isTriangulated_rightAdjoint⟩

/-- If the right adjoint of restriction of scalars kills a module, extensions of modules over the
algebra by it split. -/
theorem exists_section_of_isZero {φ : R →+* A}
    {G : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A)}
    (adj : (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory ⊣ G)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) {N : ModuleCat.{u} A}
    (e : S.X₃ ≅ (ModuleCat.restrictScalars.{u} φ).obj N)
    (h : IsZero (G.obj ((singleFunctor _ 0).obj S.X₁))) : ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 _ := by
  obtain ⟨_, _⟩ := exists_isTriangulated adj
  have h1 : IsZero (G.obj (((singleFunctor _ 0).obj S.X₁)⟦(1 : ℤ)⟧)) :=
    ((shiftFunctor _ (1 : ℤ)).map_isZero h).of_iso ((G.commShiftIso (1 : ℤ)).app _)
  have h2 (f g : (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.obj
      ((singleFunctor _ 0).obj N) ⟶ ((singleFunctor _ 0).obj S.X₁)⟦(1 : ℤ)⟧) : f = g :=
    (adj.homEquiv _ _).injective (h1.eq_of_tgt _ _)
  let i : (singleFunctor _ 0).obj S.X₃ ≅
      (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.obj ((singleFunctor _ 0).obj N) :=
    (singleFunctor _ 0).mapIso e ≪≫
      ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategorySingleFunctor 0).symm.app N
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ hS.singleTriangle_distinguished (𝟙 _) (by
    exact (cancel_epi i.inv).1 (h2 _ _))
  obtain ⟨s, rfl⟩ := (singleFunctor (ModuleCat.{u} R) 0).map_surjective s
  exact ⟨s, (singleFunctor (ModuleCat.{u} R) 0).map_injective
    (((singleFunctor (ModuleCat.{u} R) 0).map_comp _ _).trans
      (hs.symm.trans ((singleFunctor (ModuleCat.{u} R) 0).map_id _).symm))⟩

/-- The right adjoint of restriction of scalars from `ℤ/2` does not kill `ℤ`, though no non-zero
element of `ℤ` is killed by `2`. -/
theorem not_isZero_rightAdjoint_int [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)]
    [HasDerivedCategory.{w'} (ModuleCat.{0} (ZMod 2))]
    {G : DerivedCategory (ModuleCat.{0} ℤ) ⥤ DerivedCategory (ModuleCat.{0} (ZMod 2))}
    (adj : (ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod 2))).mapDerivedCategory ⊣ G) :
    ¬ IsZero (G.obj ((singleFunctor _ 0).obj (ModuleCat.of ℤ ℤ))) := by
  let F := ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod 2))
  let a : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom (LinearMap.mulLeft ℤ (2 : ℤ))
  let b : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
    ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hb (x : ℤ) : b x = 0 ↔ ∃ y, a y = x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).trans
    ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
  let S := ShortComplex.mk a b (by
    ext
    exact (hb _).2 ⟨_, rfl⟩)
  have hS : S.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff S).2 fun x hx => (hb x).1 hx
      mono_f := (ModuleCat.mono_iff_injective a).2 fun x y h => mul_left_cancel₀ two_ne_zero h
      epi_g := (ModuleCat.epi_iff_surjective b).2 fun x => ZMod.intCast_surjective (n := 2) x }
  let e : ModuleCat.of ℤ (ZMod 2) ≅ F.obj (ModuleCat.of (ZMod 2) (ZMod 2)) :=
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat).preimageIso (Iso.refl (AddCommGrpCat.of (ZMod 2)))
  intro hG
  obtain ⟨s, hs⟩ := exists_section_of_isZero adj hS e hG
  have h1 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  have h2 : (2 : ℤ) * s (1 : ZMod 2) = 0 :=
    (s.hom.map_smul (2 : ℤ) (1 : ZMod 2)).symm.trans ((congrArg s.hom h1).trans s.hom.map_zero)
  have h3 : b (s (1 : ZMod 2)) = (1 : ZMod 2) := congrArg (fun g => g.hom (1 : ZMod 2)) hs
  have h4 : s (1 : ZMod 2) = (0 : ℤ) := by simpa using h2
  have h5 : (1 : ZMod 2) = 0 := h3.symm.trans ((congrArg b h4).trans b.hom.map_zero)
  exact one_ne_zero h5

end ComplementaryLemmas.LocalCohomology
