import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Properties
import Canon.Lemmas.RingTheory.FreeAction.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Quotients by free actions of finite groups

A finite group acts freely on a scheme when no point with values in a field is fixed by an element
other than the identity. The quotient by a free action is finite and étale, and two points with
values in a field have the same image exactly when they differ by a unique group element.

## Main results

* `AlgebraicGeometry.Scheme.IsFreeAction`: freeness.
* `AlgebraicGeometry.Scheme.IsInvariantQuotient.isFinite_of_isFreeAction`.
* `AlgebraicGeometry.Scheme.IsInvariantQuotient.etale_of_isFreeAction`.
* `AlgebraicGeometry.Scheme.IsInvariantQuotient.existsUnique_comp_hom_eq`: points in one fibre.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {G : Type*} [Group G] {σ : G →* Aut X}

variable (σ) in
/-- An action is free when only the identity fixes a point with values in a field. -/
def IsFreeAction : Prop :=
  ∀ g : G, g ≠ 1 → ∀ (K : Type u) [Field K] (p : Spec (.of K) ⟶ X), p ≫ (σ g).hom ≠ p

/-- On a stable affine open a free action moves sections enough to generate the unit ideal. -/
theorem IsFreeAction.span_smul_sub_eq_top (hσ : IsFreeAction σ) {U : X.Opens}
    (hU : IsStableOpen σ U) (hUa : IsAffineOpen U) :
    letI := hU.sectionsAction
    ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : Γ(X, U) => g • b - b) = ⊤ := by
  let := hU.sectionsAction
  intro g hg
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let := Ideal.Quotient.field m
  let π : Γ(X, U) ⟶ CommRingCat.of (Γ(X, U) ⧸ m) := CommRingCat.ofHom (Ideal.Quotient.mk m)
  refine hσ g⁻¹ (inv_ne_one.2 hg) _ (Spec.map π ≫ hUa.fromSpec) ?_
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec _ hUa hUa (hU g⁻¹),
    ← Spec.map_comp_assoc]
  congr 2
  ext s
  exact Ideal.Quotient.eq.2 (hle (Ideal.subset_span ⟨s, rfl⟩))

namespace IsInvariantQuotient

variable {q : X ⟶ Y} (hq : IsInvariantQuotient σ q)

include hq

/-- The sections of the quotient map as the inclusion of an invariant ring. -/
theorem isInvariant_app (W : Y.Opens) :
    letI := (hq.isStableOpen W).sectionsAction
    letI := (q.app W).hom.toAlgebra
    SMulCommClass G Γ(Y, W) Γ(X, q ⁻¹ᵁ W) ∧ Algebra.IsInvariant Γ(Y, W) Γ(X, q ⁻¹ᵁ W) G ∧
      FaithfulSMul Γ(Y, W) Γ(X, q ⁻¹ᵁ W) := by
  let := (hq.isStableOpen W).sectionsAction
  let := (q.app W).hom.toAlgebra
  refine ⟨⟨fun g t s => ?_⟩, ⟨fun s hs => ?_⟩,
    (faithfulSMul_iff_algebraMap_injective _ _).2 (hq.injective_app W)⟩
  · change (hq.isStableOpen W).translate g⁻¹ (q.app W t * s) =
      q.app W t * (hq.isStableOpen W).translate g⁻¹ s
    rw [map_mul, IsStableOpen.mem_invariantSections.1 (hq.app_mem_invariantSections W t) g⁻¹]
  · obtain ⟨a, ha⟩ := (hq.isStableOpen W).isInvariant_invariantSections.isInvariant s hs
    exact hq.exists_app_eq W s (ha ▸ a.2)

variable [Finite G] (hσ : IsFreeAction σ)

include hσ

/-- The quotient by a free action is finite. -/
theorem isFinite_of_isFreeAction : IsFinite q := by
  have := hq.isAffineHom
  refine ⟨fun W hW => ?_⟩
  let := (hq.isStableOpen W).sectionsAction
  let := (q.app W).hom.toAlgebra
  obtain ⟨_, _, _⟩ := hq.isInvariant_app W
  exact Algebra.IsInvariant.finite_of_free Γ(Y, W)
    (hσ.span_smul_sub_eq_top (hq.isStableOpen W) (hq.isAffineOpen_preimage hW))

/-- The quotient by a free action is étale. -/
theorem etale_of_isFreeAction : Etale q := by
  refine (HasRingHomProperty.iff_exists_appLE (P := @Etale)
    (RingHom.Etale.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      fun R S _ _ _ r _ => RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway r)).1).2
        fun x => ?_
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := q x) (U := ⊤) trivial
  refine ⟨⟨W, hW⟩, ⟨q ⁻¹ᵁ W, hq.isAffineOpen_preimage hW⟩, hxW, le_rfl, ?_⟩
  rw [← Scheme.Hom.app_eq_appLE]
  let := (hq.isStableOpen W).sectionsAction
  let := (q.app W).hom.toAlgebra
  obtain ⟨_, _, _⟩ := hq.isInvariant_app W
  exact RingHom.etale_algebraMap.2 (Algebra.IsInvariant.etale_of_free Γ(Y, W)
    (hσ.span_smul_sub_eq_top (hq.isStableOpen W) (hq.isAffineOpen_preimage hW)))

/-- Two points with values in a field in one fibre differ by a unique group element. -/
theorem existsUnique_comp_hom_eq {K : Type u} [Field K] (p p' : Spec (.of K) ⟶ X)
    (h : p ≫ q = p' ≫ q) : ∃! g : G, p ≫ (σ g).hom = p' := by
  have huniq (g g' : G) (e : p ≫ (σ g).hom = p ≫ (σ g').hom) : g = g' := by
    by_contra hne
    refine hσ (g' * g⁻¹) (fun e' => hne (mul_inv_eq_one.1 e').symm) K (p ≫ (σ g).hom) ?_
    rw [Category.assoc, ← hom_map_mul, inv_mul_cancel_right]
    exact e.symm
  suffices ∃ g : G, p ≫ (σ g).hom = p' from
    this.elim fun g hg => ⟨g, hg, fun g' hg' => huniq g' g (hg'.trans hg.symm)⟩
  let z : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (x := q (p z)) (U := ⊤) trivial
  have hzW' : q (p' z) ∈ W := by
    rwa [← Scheme.Hom.comp_apply, ← h]
  have hU := hq.isAffineOpen_preimage hW
  have htop (r : Spec (.of K) ⟶ X) (hr : r z ∈ q ⁻¹ᵁ W) : ⊤ ≤ r ⁻¹ᵁ (q ⁻¹ᵁ W) := fun y _ => by
    rwa [show y = z from Subsingleton.elim y z]
  let φ (r : Spec (.of K) ⟶ X) (hr : r z ∈ q ⁻¹ᵁ W) : Γ(X, q ⁻¹ᵁ W) ⟶ CommRingCat.of K :=
    r.appLE _ ⊤ (htop r hr) ≫ (Scheme.ΓSpecIso _).hom
  have hfac (r : Spec (.of K) ⟶ X) (hr : r z ∈ q ⁻¹ᵁ W) :
      Spec.map (φ r hr) ≫ hU.fromSpec = r := by
    rw [Spec.map_comp, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec r hU (isAffineOpen_top _) (htop r hr)]
    simp [IsAffineOpen.fromSpec_top]
  let := (hq.isStableOpen W).sectionsAction
  let := (q.app W).hom.toAlgebra
  obtain ⟨_, _, _⟩ := hq.isInvariant_app W
  have hcomp : q.app W ≫ φ p hzW = q.app W ≫ φ p' hzW' := by
    simp only [φ, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE_assoc, h]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_forall_eq_apply_smul Γ(Y, W)
    (hσ.span_smul_sub_eq_top (hq.isStableOpen W) hU) (φ p hzW).hom (φ p' hzW').hom
    (congrArg CommRingCat.Hom.hom hcomp)
  refine ⟨g⁻¹, ?_⟩
  have e : (hq.isStableOpen W).translate g⁻¹ ≫ φ p hzW = φ p' hzW' := by
    ext b
    exact (hg b).symm
  conv_lhs => rw [← hfac p hzW]
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec _ hU hU ((hq.isStableOpen W) g⁻¹),
    ← Spec.map_comp_assoc]
  exact (congrArg (fun f => Spec.map f ≫ hU.fromSpec) e).trans (hfac p' hzW')

end IsInvariantQuotient

end AlgebraicGeometry.Scheme
