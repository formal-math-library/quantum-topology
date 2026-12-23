import Canon.AlgebraicGeometry.Perverse.Perversity
import Canon.Lemmas.Algebra.Homology.DerivedCategory.TopTriangle
import Canon.Lemmas.MicrolocalSheaf.Derived.Cut

/-!
# Sheaves and complexes on a stratified space

A sheaf that is zero along every stratum is zero. The classes `ᵖD^{≤0}` and `ᵖD^{≥0}` of a
perversity `p` are described in terms of restrictions of cohomology sheaves, so they do not depend
on the choice of the functors `i_S^*`, `i_{S!}` and `i_S^!`.

## Main results

* `ComplementaryLemmas.isZero_of_isZero_restrictSubset`
* `ComplementaryLemmas.perverseLE_iff`, `ComplementaryLemmas.perverseGE_iff`: the classes without the functors.
* `ComplementaryLemmas.perverseLE_const_iff`: the constant perversities.
* `ComplementaryLemmas.perverseLE_iLowerShriek_iff`: complexes that live on one stratum.
* `ComplementaryLemmas.exists_perverseLE_iff`: the class `ᵖD^{≤0}` determines `p` on nonempty strata.
-/

universe w u

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal Triangulated

namespace ComplementaryLemmas

variable {X : TopCat.{u}} {𝒮 : X.Stratification} {R : Type u} [Ring R]

/-- A sheaf of modules that is zero along every stratum is zero. -/
theorem isZero_of_isZero_restrictSubset {G : X.Sheaf (ModuleCat.{u} R)}
    (h : ∀ S, IsZero (G.restrictSubset (𝒮.stratum S))) : IsZero G :=
  isZero_of_isSupportedIn_empty fun x _ ↦ by
    obtain ⟨S, hS⟩ := Set.mem_iUnion.1 (𝒮.iUnion_eq ▸ Set.mem_univ x)
    let i : TopCat.of (𝒮.stratum S) ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    exact ((moduleStalk R (X := TopCat.of (𝒮.stratum S)) ⟨x, hS⟩).map_isZero (h S)).of_iso
      ((pullbackStalkIso i ⟨x, hS⟩).symm.app G)

variable [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [∀ S, HasDerivedCategory.{w} ((TopCat.of (𝒮.stratum S)).Sheaf (ModuleCat.{u} R))]
  (F : 𝒮.StrataFunctors R)

/-- The class `ᵖD^{≤0}` consists of the complexes whose `n`-th cohomology sheaf is zero along the
strata `S` with `p(S) < n`. -/
theorem perverseLE_iff (p : 𝒮.ι → ℤ) (K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :
    F.perverseLE p K ↔ ∀ S n, p S < n →
      IsZero (((DerivedCategory.homologyFunctor _ n).obj K).restrictSubset (𝒮.stratum S)) := by
  simp only [TopCat.Stratification.StrataFunctors.perverseLE, TStructure.le_iff_isLE,
    DerivedCategory.isLE_iff]
  exact forall₃_congr fun S n _ ↦ (F.homologyIso S n K).isZero_iff

/-- The class `ᵖD^{≤0}` of a constant perversity `a` is `D^{≤a}`. -/
theorem perverseLE_const_iff (a : ℤ) (K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :
    F.perverseLE (fun _ ↦ a) K ↔ DerivedCategory.TStructure.t.le a K := by
  simp only [perverseLE_iff, TStructure.le_iff_isLE, DerivedCategory.isLE_iff]
  exact ⟨fun h n hn ↦ isZero_of_isZero_restrictSubset fun S ↦ h S n hn,
    fun h S n hn ↦ (TopCat.Sheaf.pullback _ _).map_isZero (h n hn)⟩

/-- A complex extended by zero from a stratum `S` lies in `ᵖD^{≤0}` if and only if it is in degrees
at most `p(S)`. -/
theorem perverseLE_iLowerShriek_iff (p : 𝒮.ι → ℤ) (S : 𝒮.ι)
    (G : DerivedCategory ((TopCat.of (𝒮.stratum S)).Sheaf (ModuleCat.{u} R))) :
    F.perverseLE p ((F.iLowerShriek S).obj G) ↔ DerivedCategory.TStructure.t.le (p S) G := by
  refine ⟨fun h ↦ (DerivedCategory.TStructure.t.le _).prop_of_iso
    ((F.iLowerShriekCompIso S).app G) (h S), fun h T ↦ ?_⟩
  by_cases hT : S = T
  · subst hT
    exact (DerivedCategory.TStructure.t.le _).prop_of_iso ((F.iLowerShriekCompIso S).symm.app G) h
  · exact (DerivedCategory.TStructure.t.isLE_of_isZero
      (F.isZero_iUpperStar_iLowerShriek hT G) _).le

/-- A nonzero sheaf in degree `n`, extended by zero from a stratum `S`, lies in `ᵖD^{≤0}` if and
only if `n ≤ p(S)`. -/
theorem perverseLE_single_iff (p : 𝒮.ι → ℤ) (S : 𝒮.ι) (n : ℤ)
    {M : (TopCat.of (𝒮.stratum S)).Sheaf (ModuleCat.{u} R)} (hM : ¬ IsZero M) :
    F.perverseLE p ((F.iLowerShriek S).obj ((DerivedCategory.singleFunctor _ n).obj M)) ↔
      n ≤ p S := by
  rw [perverseLE_iLowerShriek_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ (DerivedCategory.TStructure.t.isLE_of_le _ n (p S) h).le⟩
  by_contra! hn
  have : ((DerivedCategory.singleFunctor _ n).obj M).IsLE (p S) := ⟨h⟩
  exact hM ((DerivedCategory.isZero_of_isLE _ (p S) n hn).of_iso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).symm.app M))

open Classical in
/-- For every nonempty stratum `S` and every `n` some complex lies in `ᵖD^{≤0}` if and only if
`n ≤ p(S)`. -/
theorem exists_perverseLE_iff [Nontrivial R] {S : 𝒮.ι} (hS : (𝒮.stratum S).Nonempty) (n : ℤ) :
    ∃ K, ∀ p : 𝒮.ι → ℤ, F.perverseLE p K ↔ n ≤ p S := by
  obtain ⟨x, hx⟩ := hS
  let x' : TopCat.of (𝒮.stratum S) := ⟨x, hx⟩
  refine ⟨_, fun p ↦ perverseLE_single_iff F p S n (M := skyscraperSheaf x' (.of R R)) fun h ↦ ?_⟩
  exact not_subsingleton R (ModuleCat.subsingleton_of_isZero
    (((moduleStalk R x').map_isZero h).of_iso
      (skyscraperPresheafStalkOfSpecializes x' (ModuleCat.of R R) specializes_rfl).symm))

/-- The class `ᵖD^{≥0}` consists of the bounded below complexes `K` that receive only the zero map
from the complexes which live on one stratum `S`, in degrees less than `p(S)`. -/
theorem perverseGE_iff (p : 𝒮.ι → ℤ) (K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :
    F.perverseGE p K ↔ (∃ n : ℤ, DerivedCategory.TStructure.t.ge n K) ∧
      ∀ S (L : DerivedCategory (X.Sheaf (ModuleCat.{u} R))), (∀ T n, (T = S → p S ≤ n) →
        IsZero (((DerivedCategory.homologyFunctor _ n).obj L).restrictSubset (𝒮.stratum T))) →
          ∀ f : L ⟶ K, f = 0 := by
  refine and_congr_right fun _ ↦ forall_congr' fun S ↦ ⟨fun h L hL f ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨G, ⟨e⟩⟩ := F.exists_iLowerShriek_iso S L fun T hT ↦
      (DerivedCategory.isZero_iff_homology _).2 fun n ↦
        (hL T n fun h ↦ (hT h).elim).of_iso (F.homologyIso T n L)
    have : DerivedCategory.TStructure.t.IsLE G (p S - 1) :=
      (DerivedCategory.isLE_iff _ _).2 fun n hn ↦ (hL S n fun _ ↦ by omega).of_iso
        ((DerivedCategory.homologyFunctor _ n).mapIso ((F.iLowerShriekCompIso S).symm.app G ≪≫
          (F.iUpperStar S).mapIso e) ≪≫ F.homologyIso S n L)
    have : DerivedCategory.TStructure.t.IsGE ((F.iUpperShriek S).obj K) (p S) := ⟨h⟩
    rw [← cancel_epi e.hom, comp_zero]
    refine ((F.adjShriek S).homEquiv G K).injective ?_
    exact (DerivedCategory.TStructure.t.zero _ (p S - 1) (p S) (by omega)).trans
      (DerivedCategory.TStructure.t.zero _ (p S - 1) (p S) (by omega)).symm
  · refine ((DerivedCategory.TStructure.t.isGE_iff_orthogonal (p S - 1) (p S) (by omega) _).2
      fun Y g hY ↦ ?_).ge
    have h₀ (f : (F.iLowerShriek S).obj Y ⟶ K) : f = 0 := h _ (fun T n hn ↦ by
      refine IsZero.of_iso ?_ (F.homologyIso T n _).symm
      by_cases hT : T = S
      · subst hT
        exact (DerivedCategory.isZero_of_isLE Y (p T - 1) n (by have := hn rfl; omega)).of_iso
          ((DerivedCategory.homologyFunctor _ n).mapIso ((F.iLowerShriekCompIso T).app Y))
      · exact (DerivedCategory.homologyFunctor _ n).map_isZero
          (F.isZero_iUpperStar_iLowerShriek (Ne.symm hT) Y)) f
    exact ((F.adjShriek S).homEquiv Y K).symm.injective ((h₀ _).trans (h₀ _).symm)

end ComplementaryLemmas
