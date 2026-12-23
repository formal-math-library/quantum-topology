import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Sections
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# The quotient of a stable affine open by a finite group

For a stable affine open `U` the spectrum of its invariant sections receives a surjective map from
`U` whose fibres are the orbits. Smaller stable affine opens give open subschemes of it.

## Main results

* `AlgebraicGeometry.Scheme.IsStableOpen.toInvariantSpec_eq_iff`: the fibres are the orbits.
* `AlgebraicGeometry.Scheme.IsStableOpen.isOpenImmersion_invariantSpecMap`.
-/

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.IsStableOpen

variable {X : Scheme.{u}} {G : Type*} [Group G] {σ : G →* Aut X} {U V : X.Opens}

/-- The map from a stable open to the spectrum of its invariant sections. -/
noncomputable def toInvariantSpec (hU : IsStableOpen σ U) :
    U.toScheme ⟶ Spec (.of hU.invariantSections) :=
  U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom hU.invariantSections.subtype)

/-- The inclusion of a stable open between the spectra of invariant sections. -/
noncomputable def invariantSpecMap (hU : IsStableOpen σ U) (hV : IsStableOpen σ V) (hle : U ≤ V) :
    Spec (.of hU.invariantSections) ⟶ Spec (.of hV.invariantSections) :=
  Spec.map (CommRingCat.ofHom (resInvariant hV hU hle))

@[reassoc]
theorem homOfLE_toInvariantSpec (hU : IsStableOpen σ U) (hV : IsStableOpen σ V) (hle : U ≤ V) :
    X.homOfLE hle ≫ hV.toInvariantSpec = hU.toInvariantSpec ≫ invariantSpecMap hU hV hle := by
  simp only [toInvariantSpec, invariantSpecMap, Category.assoc, ← Spec.map_comp,
    ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc]
  rfl

/-- The map to the spectrum of invariant sections is invariant. -/
@[reassoc]
theorem resLE_toInvariantSpec (hU : IsStableOpen σ U) (g : G) :
    (σ g).hom.resLE U U (hU g) ≫ hU.toInvariantSpec = hU.toInvariantSpec := by
  simp only [toInvariantSpec, ← Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, ← Spec.map_comp]
  congr 2
  ext ⟨s, hs⟩
  exact mem_invariantSections.1 hs g

theorem toInvariantSpec_apply (hU : IsStableOpen σ U) (hUa : IsAffineOpen U) (x : U) :
    hU.toInvariantSpec x =
      PrimeSpectrum.comap hU.invariantSections.subtype (hUa.primeIdealOf x) := by
  simp only [toInvariantSpec, IsAffineOpen.primeIdealOf, IsAffineOpen.isoSpec_hom]
  rfl

/-- The map to the spectrum of invariant sections detects invariant basic opens. -/
theorem toInvariantSpec_mem_basicOpen_iff (hU : IsStableOpen σ U) (hUa : IsAffineOpen U) (x : U)
    (f : hU.invariantSections) :
    f ∉ (hU.toInvariantSpec x).asIdeal ↔ (x : X) ∈ X.basicOpen (f : Γ(X, U)) := by
  rw [toInvariantSpec_apply hU hUa]
  exact (mem_basicOpen_iff_notMem_primeIdealOf hUa x _).symm

variable [Finite G]

/-- The fibres of the map to the spectrum of invariant sections are the orbits. -/
theorem toInvariantSpec_eq_iff (hU : IsStableOpen σ U) (hUa : IsAffineOpen U) (x y : U) :
    hU.toInvariantSpec x = hU.toInvariantSpec y ↔ ∃ g : G, (σ g).hom x = (y : X) := by
  constructor
  · intro h
    let := hU.sectionsAction
    have := hU.isInvariant_invariantSections
    have := hU.smulCommClass_invariantSections
    rw [toInvariantSpec_apply hU hUa, toInvariantSpec_apply hU hUa] at h
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq hU.invariantSections Γ(X, U) G
      (hUa.primeIdealOf x).asIdeal (hUa.primeIdealOf y).asIdeal
      (congrArg PrimeSpectrum.asIdeal h)
    refine ⟨g, ?_⟩
    have key : hUa.primeIdealOf y = hUa.primeIdealOf ⟨(σ g).hom x, hU g x.2⟩ := by
      rw [← IsAffineOpen.comap_primeIdealOf_appLE U hUa U hUa (hU g) x.2]
      refine PrimeSpectrum.ext (hg.trans ?_)
      ext s
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        show g⁻¹ • s = hU.translate g⁻¹⁻¹ s from rfl, inv_inv]
      rfl
    rw [← hUa.fromSpec_primeIdealOf y, key, hUa.fromSpec_primeIdealOf]
  · rintro ⟨g, hg⟩
    have : y = (σ g).hom.resLE U U (hU g) x := Subtype.ext <| hg.symm.trans
      (congrArg (fun φ : U.toScheme ⟶ X => φ x) (Scheme.Hom.resLE_comp_ι _ (hU g))).symm
    rw [this]
    exact (congrArg (fun φ : U.toScheme ⟶ _ => φ x) (hU.resLE_toInvariantSpec g)).symm

/-- The map to the spectrum of invariant sections is surjective. -/
theorem toInvariantSpec_surjective (hU : IsStableOpen σ U) (hUa : IsAffineOpen U) :
    Function.Surjective hU.toInvariantSpec := by
  let := hU.sectionsAction
  have := hU.isInvariant_invariantSections
  have := hU.smulCommClass_invariantSections
  have := Algebra.IsInvariant.isIntegral hU.invariantSections Γ(X, U) G
  intro p
  obtain ⟨q, hq⟩ := Algebra.IsIntegral.comap_surjective hU.invariantSections Γ(X, U) p
  refine ⟨hUa.isoSpec.inv q, (toInvariantSpec_apply hU hUa _).trans ?_⟩
  refine Eq.trans (congrArg (PrimeSpectrum.comap hU.invariantSections.subtype) ?_) hq
  exact congrArg (fun φ : Spec Γ(X, U) ⟶ Spec Γ(X, U) => φ q) hUa.isoSpec.inv_hom_id

/-- The spectrum of invariant sections on an invariant basic open is open in the larger one. -/
theorem isOpenImmersion_invariantSpecMap_basicOpen (hV : IsStableOpen σ V) (hVa : IsAffineOpen V)
    (f : hV.invariantSections) (hU : IsStableOpen σ U) (hle : U ≤ V)
    (hUf : U = X.basicOpen (f : Γ(X, V))) :
    IsOpenImmersion (invariantSpecMap hU hV hle) := by
  subst hUf
  let := (resInvariant hV hU hle).toAlgebra
  have : IsLocalization.Away f hU.invariantSections :=
    isLocalization_invariantSections hV hVa f
  exact IsOpenImmersion.of_isLocalization (R := hV.invariantSections)
    (S := hU.invariantSections) f

/-- Smaller stable affine opens give open subschemes of the spectrum of invariant sections. -/
theorem isOpenImmersion_invariantSpecMap (hU : IsStableOpen σ U) (hUa : IsAffineOpen U)
    (hV : IsStableOpen σ V) (hVa : IsAffineOpen V) (hle : U ≤ V) :
    IsOpenImmersion (invariantSpecMap hU hV hle) := by
  refine IsOpenImmersion.of_forall_source_exists _ (fun p q hpq => ?_) fun p => ?_
  · obtain ⟨x, rfl⟩ := hU.toInvariantSpec_surjective hUa p
    obtain ⟨y, rfl⟩ := hU.toInvariantSpec_surjective hUa q
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← homOfLE_toInvariantSpec,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hpq
    obtain ⟨g, hg⟩ := (hV.toInvariantSpec_eq_iff hVa _ _).1 hpq
    exact (hU.toInvariantSpec_eq_iff hUa x y).2 ⟨g, (congrArg (σ g).hom
      (Scheme.homOfLE_apply hle x)).symm.trans (hg.trans (Scheme.homOfLE_apply hle y))⟩
  obtain ⟨x, rfl⟩ := hU.toInvariantSpec_surjective hUa p
  obtain ⟨f, hf, hxf, hfU⟩ := hV.exists_invariant_basicOpen_le hVa hU (hle x.2) x.2
  have hres : X.basicOpen f = X.basicOpen (X.presheaf.map (homOfLE hle).op f) := by
    rw [Scheme.basicOpen_res, inf_eq_right.2 hfU]
  have hW : IsStableOpen σ (X.basicOpen f) := hV.basicOpen hf
  have hi : IsOpenImmersion (invariantSpecMap hW hU hfU) :=
    isOpenImmersion_invariantSpecMap_basicOpen hU hUa
      ⟨_, res_mem_invariantSections hV hU hle hf⟩ hW hfU hres
  refine ⟨_, invariantSpecMap hW hU hfU, hi,
    ⟨hW.toInvariantSpec ⟨x.1, hxf⟩, ?_⟩, ?_⟩
  · refine ((congrArg (fun φ : (X.basicOpen f).toScheme ⟶ _ => φ ⟨x.1, hxf⟩)
      (homOfLE_toInvariantSpec hW hU hfU)).symm).trans ?_
    exact congrArg hU.toInvariantSpec (Subtype.ext (Scheme.homOfLE_apply ..))
  · rw [invariantSpecMap, invariantSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have heq : (resInvariant hU hW hfU).comp (resInvariant hV hU hle) =
        resInvariant hV hW (hfU.trans hle) := RingHom.ext fun s => Subtype.ext <| by
      simp only [RingHom.coe_comp, Function.comp_apply, coe_resInvariant,
        ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    rw [heq]
    exact isOpenImmersion_invariantSpecMap_basicOpen hV hVa ⟨f, hf⟩ hW _ rfl

end AlgebraicGeometry.Scheme.IsStableOpen
