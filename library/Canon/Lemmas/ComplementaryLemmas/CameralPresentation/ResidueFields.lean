import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.RingTheory.LaurentSeries

/-!
# Morphisms into a scheme that need not be separated

* `hom_ext_of_residueFields`: two morphisms out of a reduced scheme are equal if they agree on the
  spectra of its residue fields.
* `constantCoeff_comp_eq`: a curve `Spec K[[t]] → Z` that is constant where `t` is invertible is
  constant.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace ComplementaryLemmas.CameralPresentation

/-- Two morphisms out of a reduced scheme are equal if they agree on the spectra of its residue
fields. The target need not be separated. -/
theorem hom_ext_of_residueFields {Y Z : Scheme.{u}} [IsReduced Y] {f g : Y ⟶ Z}
    (h : ∀ y, Y.fromSpecResidueField y ≫ f = Y.fromSpecResidueField y ≫ g) : f = g := by
  have hs : Surjective (equalizer.ι f g) := ⟨fun y => ⟨equalizer.lift _ (h y) default, by
    rw [← Scheme.Hom.comp_apply, equalizer.lift_ι, Scheme.fromSpecResidueField_apply]⟩⟩
  have : IsClosedImmersion (equalizer.ι f g) := by
    refine IsClosedImmersion.of_isPreimmersion _ ?_
    rw [hs.surj.range_eq]
    exact isClosed_univ
  have := isIso_of_isClosedImmersion_of_surjective (equalizer.ι f g)
  exact eq_of_epi_equalizer

/-- A curve `γ : Spec K[[t]] → Z` that is the constant `z` at the generic point passes through `z`
at `t = 0`. The target need not be separated. -/
theorem constantCoeff_comp_eq {K : Type u} [Field K] {Z : Scheme.{u}}
    {γ : Spec (.of (PowerSeries K)) ⟶ Z} {z : Spec (.of K) ⟶ Z}
    (h : Spec.map (CommRingCat.ofHom
        (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)))) ≫ γ =
      Spec.map (CommRingCat.ofHom (algebraMap K (FractionRing (PowerSeries K)))) ≫ z) :
    Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K))) ≫ γ = z := by
  let F := FractionRing (PowerSeries K)
  let ι : Spec (.of F) ⟶ Spec (.of (PowerSeries K)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) F))
  let π : Spec (.of (PowerSeries K)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (PowerSeries K)))
  have hι : IsDominant ι := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 (by
    change RingHom.ker (algebraMap (PowerSeries K) F) ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective _ F)]
    exact bot_le)⟩
  have e : ι ≫ γ = ι ≫ π ≫ z := by
    rw [h, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := γ (IsLocalRing.closedPoint (PowerSeries K))) (U := ⊤) trivial
  have hγ (y) : γ y ∈ U := by
    have : γ ⁻¹ᵁ U = ⊤ := (IsLocalRing.closedPoint_mem_iff _).1 hx
    exact this.ge (Set.mem_univ y)
  have hz (y) : (π ≫ z) y ∈ U := by
    have hy : π y = (ι ≫ π) default := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, Category.assoc, ← e,
      Scheme.Hom.comp_apply]
    exact hγ _
  have hγ' : Set.range γ ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact Set.range_subset_iff.2 hγ
  have hz' : Set.range (π ≫ z) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact Set.range_subset_iff.2 hz
  have hUa : IsAffine U := hU
  have key : IsOpenImmersion.lift U.ι γ hγ' = IsOpenImmersion.lift U.ι (π ≫ z) hz' := by
    refine ext_of_isDominant_of_isSeparated (terminal.from _) (terminal.hom_ext _ _) ι ?_
    rw [← cancel_mono U.ι]
    simpa using e
  have key' := key =≫ U.ι
  rw [IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac] at key'
  have hc : (PowerSeries.constantCoeff (R := K)).comp (algebraMap K (PowerSeries K)) =
      RingHom.id K := RingHom.ext fun a => PowerSeries.constantCoeff_C a
  rw [key', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hc,
    CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

end ComplementaryLemmas.CameralPresentation
