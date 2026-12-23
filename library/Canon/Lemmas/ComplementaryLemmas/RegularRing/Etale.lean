import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Regular local rings and étale morphisms

Regularity of a Noetherian local ring passes up and down along a flat local homomorphism under
which the maximal ideals correspond, so the local rings at corresponding points of an étale
morphism are regular together.
-/

open IsLocalRing

namespace ComplementaryLemmas

section FlatLocal

variable {A C : Type*} [CommRing A] [CommRing C] [IsLocalRing A] [IsLocalRing C] [Algebra A C]
  [IsNoetherianRing A] [IsNoetherianRing C] [Module.Flat A C]

include A in
/-- A flat local homomorphism `A → C` of Noetherian local rings with `𝔪_A C = 𝔪_C` keeps the
dimension. -/
theorem ringKrullDim_eq_of_flat (h : (maximalIdeal A).map (algebraMap A C) = maximalIdeal C) :
    ringKrullDim C = ringKrullDim A := by
  have hlies : (maximalIdeal C).LiesOver (maximalIdeal A) := by
    refine ⟨((maximalIdeal.isMaximal A).eq_of_le ?_ ?_)⟩
    · exact (Ideal.IsPrime.under A (maximalIdeal C)).ne_top
    · rw [← h]; exact Ideal.le_comap_map
  have := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (maximalIdeal C)
  have hz : (⊥ : Ideal (C ⧸ maximalIdeal C)).height = 0 := by
    have : IsDomain (C ⧸ maximalIdeal C) := inferInstance
    exact Ideal.height_bot
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim, this, h,
    Ideal.map_quotient_self, hz, add_zero]

/-- A flat local homomorphism `A → C` of Noetherian local rings with `𝔪_A C = 𝔪_C` keeps the
least number of generators of the maximal ideal. -/
theorem spanFinrank_maximalIdeal_eq_of_flat
    (h : (maximalIdeal A).map (algebraMap A C) = maximalIdeal C) :
    (maximalIdeal C).spanFinrank = (maximalIdeal A).spanFinrank := by
  have hloc : IsLocalHom (algebraMap A C) :=
    ((local_hom_TFAE (algebraMap A C)).out 0 2).2 h.le
  have : Module.FaithfullyFlat A C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have fg := (maximalIdeal A).fg_of_isNoetherianRing
  refine le_antisymm ?_ ?_
  · have hs : Ideal.span (algebraMap A C '' (maximalIdeal A).generators) = maximalIdeal C := by
      rw [← Ideal.map_span, ← h]
      congr 1
      exact (maximalIdeal A).span_generators
    rw [← hs]
    have fin := Submodule.FG.finite_generators fg
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (fin.image _)).trans
      ((Set.ncard_image_le fin).trans (Submodule.FG.generators_ncard fg).le)
  · have hmem (x : maximalIdeal A) : algebraMap A C x ∈ maximalIdeal C :=
      h ▸ Ideal.mem_map_of_mem _ x.2
    let w : maximalIdeal A → maximalIdeal C := fun x ↦ ⟨algebraMap A C x, hmem x⟩
    obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (ResidueField C)
      (fun x ↦ (maximalIdeal C).toCotangent (w x))
    have htop : Submodule.span C (Set.range w) = ⊤ := by
      refine Submodule.map_injective_of_injective (maximalIdeal C).injective_subtype ?_
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
      conv_rhs => rw [← h]
      refine congrArg _ (Set.ext fun y ↦ ?_)
      simp [w]
    have htop' : Submodule.span (ResidueField C)
        (Set.range fun x ↦ (maximalIdeal C).toCotangent (w x)) = ⊤ := by
      have := CotangentSpace.span_image_eq_top_iff.2 htop
      rwa [← Set.range_comp] at this
    rw [htop'] at hsp
    have hspan : Ideal.span (Set.range fun i ↦ (a i : A)) = maximalIdeal A := by
      have h1 : Submodule.span C (Set.range (w ∘ a)) = ⊤ := by
        refine CotangentSpace.span_image_eq_top_iff.1 ?_
        rw [← Set.range_comp]
        exact hsp
      have h2 : (Ideal.span (Set.range fun i ↦ (a i : A))).map (algebraMap A C) =
          maximalIdeal C := by
        have := congrArg (Submodule.map (maximalIdeal C).subtype) h1
        rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
          Submodule.range_subtype] at this
        rw [Ideal.map_span, ← Set.range_comp]
        exact this
      rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := C)
        (Ideal.span (Set.range fun i ↦ (a i : A))), h2, ← h,
        Ideal.comap_map_eq_self_of_faithfullyFlat]
    have : Finite κ := hli.finite
    have : Fintype κ := Fintype.ofFinite κ
    rw [← hspan, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
      Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge)]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    rw [← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_image_le Set.finite_univ

/-- Regularity of a Noetherian local ring passes up and down along a flat local homomorphism
`A → C` with `𝔪_A C = 𝔪_C`, for instance along the local rings of an étale morphism. -/
theorem isRegularLocalRing_iff_of_flat
    (h : (maximalIdeal A).map (algebraMap A C) = maximalIdeal C) :
    IsRegularLocalRing C ↔ IsRegularLocalRing A := by
  rw [isRegularLocalRing_iff, isRegularLocalRing_iff, ringKrullDim_eq_of_flat h,
    spanFinrank_maximalIdeal_eq_of_flat h]

end FlatLocal

universe u

open AlgebraicGeometry CategoryTheory

/-- The local rings at corresponding points of an étale morphism are regular together. -/
theorem isRegularLocalRing_stalk_iff {U X : Scheme.{u}} (φ : U ⟶ X) [Etale φ]
    [IsLocallyNoetherian X] (y : U) :
    IsRegularLocalRing (U.presheaf.stalk y) ↔ IsRegularLocalRing (X.presheaf.stalk (φ y)) := by
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian φ
  algebraize [(φ.stalkMap y).hom]
  have : IsLocalHom (algebraMap (X.presheaf.stalk (φ y)) (U.presheaf.stalk y)) :=
    inferInstanceAs <| IsLocalHom (φ.stalkMap y).hom
  have : Algebra.EssFiniteType (X.presheaf.stalk (φ y)) (U.presheaf.stalk y) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap φ y
  have : Algebra.FormallyUnramified (X.presheaf.stalk (φ y)) (U.presheaf.stalk y) := by
    rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
    exact FormallyUnramified.stalkMap φ y
  have : Module.Flat (X.presheaf.stalk (φ y)) (U.presheaf.stalk y) := Flat.stalkMap φ y
  exact isRegularLocalRing_iff_of_flat Algebra.FormallyUnramified.map_maximalIdeal

/-- The local rings of the spectrum of a regular ring are regular. -/
theorem isRegularLocalRing_stalk_spec (A : Type u) [CommRing A] [IsRegularRing A]
    (x : Spec (.of A)) : IsRegularLocalRing ((Spec (.of A)).presheaf.stalk x) := by
  have := x.isPrime
  exact IsRegularLocalRing.of_ringEquiv (Spec.stalkIso (.of A) x).symm.commRingCatIsoToRingEquiv

/-- A Noetherian ring is regular if the local rings of its spectrum are. -/
theorem isRegularRing_of_forall_stalk (A : Type u) [CommRing A] [IsNoetherianRing A]
    (h : ∀ x : Spec (.of A), IsRegularLocalRing ((Spec (.of A)).presheaf.stalk x)) :
    IsRegularRing A := by
  rw [isRegularRing_iff]
  intro p hp
  have := h ⟨p, hp⟩
  exact IsRegularLocalRing.of_ringEquiv (Spec.stalkIso (.of A) ⟨p, hp⟩).commRingCatIsoToRingEquiv

end ComplementaryLemmas
