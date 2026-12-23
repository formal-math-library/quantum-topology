import Canon.Lemmas.ComplementaryLemmas.LocalCohomology.Supported
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Sections with support and the first local cohomology

The derived functor of sections with support in `V(f₁, …, fₘ)` takes a complex in degrees `≥ m` to
a complex in degrees `≥ m`, and in degree `m` it takes the elements killed by powers of every `fᵢ`.
It is not the functor that takes these elements in each degree: for the module `ℤ` and the element
`2` there are none, but the first cohomology is not zero.

## Main results

* `ComplementaryLemmas.LocalCohomology.homology_lowest`: the value in the lowest degree.
* `ComplementaryLemmas.LocalCohomology.not_isZero_homology_one_int`: the first cohomology for `ℤ` and `2`.
-/

universe w v u

open CategoryTheory Limits Pretriangulated DerivedCategory

namespace ComplementaryLemmas.LocalCohomology

variable {R : Type u} [CommRing R] [Small.{v} R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- The lowest cohomology of the universal complex with supported cohomology consists of the
elements killed by powers of every member of the family. -/
theorem homology_lowest {ι : Type*} [Finite ι] {f : ι → R} {X K : DerivedCategory (ModuleCat.{v} R)}
    {p : X ⟶ K} (hp : IsCoreflection (supportedComplexes f) p) (m : ℤ) [hK : K.IsGE m] :
    X.IsGE m ∧ Function.Injective ((homologyFunctor (ModuleCat.{v} R) m).map p) ∧
      LinearMap.range ((homologyFunctor (ModuleCat.{v} R) m).map p).hom =
        ⨅ i, Submodule.torsion' R ((homologyFunctor (ModuleCat.{v} R) m).obj K)
          (Submonoid.powers (f i)) := by
  obtain ⟨X', p', hp', h⟩ := exists_isCoreflection f K
  obtain ⟨hX, hi, hr⟩ := h m hK
  obtain ⟨e, he⟩ := hp.exists_iso hp'
  let H := homologyFunctor (ModuleCat.{v} R) m
  have he' : Function.Bijective (H.map e.hom) := ConcreteCategory.bijective_of_isIso _
  have hc : ⇑(H.map p) = H.map p' ∘ H.map e.hom := by
    rw [← he, H.map_comp]
    rfl
  refine ⟨TStructure.t.isGE_of_iso e.symm m, ?_, ?_⟩
  · change Function.Injective (H.map p)
    rw [hc]
    exact hi.comp he'.injective
  · rw [← hr]
    refine SetLike.ext' ?_
    change Set.range (H.map p) = Set.range (H.map p')
    rw [hc, he'.surjective.range_comp]

omit [Small.{v} R] [HasDerivedCategory.{w} (ModuleCat.{v} R)] in
/-- If a module maps onto its localization at the powers of `g`, every element of the module is a
multiple of `g` up to a power of `g`. -/
theorem exists_pow_smul_eq_of_surjective {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (φ : M →ₗ[R] N) (g : R) [IsLocalizedModule (Submonoid.powers g) φ]
    (h : Function.Surjective φ) (x : M) : ∃ (k : ℕ) (y : M), g ^ k • x = g ^ (k + 1) • y := by
  let a : Submonoid.powers g := ⟨g, Submonoid.mem_powers g⟩
  obtain ⟨y, hy⟩ := h (IsLocalizedModule.mk' φ x a)
  have h' : φ x = φ (g • y) := by
    rw [map_smul, hy]
    exact (IsLocalizedModule.mk'_cancel' φ x a).symm
  obtain ⟨⟨_, k, rfl⟩, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers g) h'
  exact ⟨k, y, hc.trans (by simp [Submonoid.smul_def, smul_smul, pow_succ])⟩

/-- If the first cohomology with support in `g = 0` of a module vanishes, every element of the
module is a multiple of `g` up to a power of `g`. -/
theorem exists_pow_smul_eq (g : R) (M : ModuleCat.{v} R) {X : DerivedCategory (ModuleCat.{v} R)}
    {p : X ⟶ (singleFunctor (ModuleCat.{v} R) 0).obj M}
    (hp : IsCoreflection (supportedComplexes fun _ : Unit => g) p)
    (h : IsZero ((homologyFunctor (ModuleCat.{v} R) 1).obj X)) (x : M) :
    ∃ (k : ℕ) (y : M), g ^ k • x = g ^ (k + 1) • y := by
  let S := Submonoid.powers g
  let : HasDerivedCategory (ModuleCat.{v} (Localization S)) := HasDerivedCategory.standard _
  let K := (singleFunctor (ModuleCat.{v} R) 0).obj M
  let H := homologyFunctor (ModuleCat.{v} R) 0
  obtain ⟨X', p', δ, hT, hp'⟩ := exists_triangle_of_adjunction (derivedAdjunction S) K
  have hS : supportedComplexes (fun _ : Unit => g) = fun T : DerivedCategory (ModuleCat.{v} R) =>
      IsZero ((ModuleCat.localizedModuleFunctor.{v} S).mapDerivedCategory.obj T) := by
    ext T
    rw [isZero_localization_iff]
    exact ⟨fun h => h (), fun h _ => h⟩
  obtain ⟨e, he⟩ := (hS ▸ hp).exists_iso hp'
  have h' : IsZero ((homologyFunctor (ModuleCat.{v} R) 1).obj X') :=
    h.of_iso ((homologyFunctor (ModuleCat.{v} R) 1).mapIso e.symm)
  have hL := isLocalizedModule_homology S K 0
  have hs : Function.Surjective (H.map ((derivedAdjunction S).unit.app K)) := by
    rw [← ModuleCat.epi_iff_surjective]
    exact (HomologySequence.epi_homologyMap_mor₂_iff _ hT 0 1).2 (h'.eq_of_tgt _ _)
  let i := (singleFunctorCompHomologyFunctorIso (ModuleCat.{v} R) 0).app M
  obtain ⟨k, y, hy⟩ := exists_pow_smul_eq_of_surjective
    (H.map ((derivedAdjunction S).unit.app K)).hom g hs (i.inv x)
  have hi (c : R) (z) : i.hom (c • z) = c • i.hom z := i.hom.hom.map_smul c z
  exact ⟨k, i.hom y, by rw [← hi, ← hy, hi, Iso.inv_hom_id_apply]⟩

/-- The first cohomology of `ℤ` with support in `2 = 0` is not zero. -/
theorem not_isZero_homology_one_int [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)]
    {X : DerivedCategory (ModuleCat.{0} ℤ)}
    {p : X ⟶ (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)}
    (hp : IsCoreflection (supportedComplexes fun _ : Unit => (2 : ℤ)) p) :
    ¬ IsZero ((homologyFunctor (ModuleCat.{0} ℤ) 1).obj X) := fun h => by
  obtain ⟨k, y, hy⟩ := exists_pow_smul_eq (2 : ℤ) _ hp h (1 : ℤ)
  have hy' : (2 : ℤ) ^ k * 1 = 2 ^ k * (2 * y) := by
    rw [← mul_assoc, ← pow_succ]
    exact hy
  have := mul_left_cancel₀ (pow_ne_zero k two_ne_zero) hy'
  lia

end ComplementaryLemmas.LocalCohomology
