import Canon.AlgebraicGeometry.DModule.DeRhamStack
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
Two graphs without common points have comaximal ideals, and the functions on an affine scheme
restrict surjectively to its reduction.
-/

universe u

open CategoryTheory TensorProduct AlgebraicGeometry AlgebraicGeometry.AffineScheme

namespace ComplementaryLemmas

open Algebra.TensorProduct in
theorem sup_ker_productMap_eq_top {k R B C : Type u} [CommRing k] [CommRing R] [CommRing B]
    [CommRing C] [Algebra k R] [Algebra k B] [Algebra k C] (a b : R →ₐ[k] C) {π : B →ₐ[k] C}
    (hπ : Function.Surjective π)
    (h : ∀ (K : Type u) [Field K] (g : C →+* K), g.comp (a : R →+* C) ≠ g.comp (b : R →+* C)) :
    RingHom.ker (productMap a π) ⊔ RingHom.ker (productMap b π) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let _ := Ideal.Quotient.field m
  have key (c : R →ₐ[k] C) (hc : RingHom.ker (productMap c π) ≤ m) :
      ∃ g : C →+* (R ⊗[k] B) ⧸ m, ∀ x, g (productMap c π x) = Ideal.Quotient.mk m x := by
    have hs : Function.Surjective (productMap c π : R ⊗[k] B →+* C) := fun y => by
      obtain ⟨s, rfl⟩ := hπ y
      exact ⟨1 ⊗ₜ s, by simp⟩
    have hk : RingHom.ker (productMap c π : R ⊗[k] B →+* C) ≤
        RingHom.ker (Ideal.Quotient.mk m) := by
      rw [Ideal.mk_ker]
      exact hc
    exact ⟨RingHom.liftOfSurjective _ hs ⟨_, hk⟩, fun x =>
      RingHom.liftOfSurjective_comp_apply _ hs ⟨_, hk⟩ x⟩
  obtain ⟨g, hg⟩ := key a (le_sup_left.trans hle)
  obtain ⟨g', hg'⟩ := key b (le_sup_right.trans hle)
  have e : g = g' := RingHom.ext fun y => by
    obtain ⟨s, rfl⟩ := hπ y
    have h₁ := hg (1 ⊗ₜ s)
    have h₂ := hg' (1 ⊗ₜ s)
    rw [productMap_apply_tmul, map_one, one_mul] at h₁ h₂
    exact h₁.trans h₂.symm
  subst e
  refine h _ g (RingHom.ext fun r => ?_)
  have h₁ := hg (r ⊗ₜ 1)
  have h₂ := hg' (r ⊗ₜ 1)
  rw [productMap_apply_tmul, map_one, mul_one] at h₁ h₂
  exact h₁.trans h₂.symm

theorem surjective_appTop_fromReduction (S : AffineScheme.{u}) :
    Function.Surjective (forgetToScheme.map (fromReduction.app S)).appTop := by
  have h : IsClosedImmersion (Spec.map (CommRingCat.toReduction.app
      (equivCommRingCat.functor.obj S).unop)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have h₂ : IsIso (forgetToScheme.map (equivCommRingCat.unitIso.inv.app S)) := inferInstance
  have h₃ : IsClosedImmersion (forgetToScheme.map (equivCommRingCat.unitIso.inv.app S)) :=
    inferInstance
  have h' : IsClosedImmersion (forgetToScheme.map (fromReduction.app S)) :=
    @IsClosedImmersion.comp _ _ _ _ (forgetToScheme.map (equivCommRingCat.unitIso.inv.app S)) h h₃
  have : IsAffine (forgetToScheme.obj ((𝟭 AffineScheme).obj S)) := isAffine_affineScheme S
  exact (IsClosedImmersion.isAffine_surjective_of_isAffine _).2

end ComplementaryLemmas
