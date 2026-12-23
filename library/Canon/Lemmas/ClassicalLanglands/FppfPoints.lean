/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.AffineFppf
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Fppf coverings of the spectrum of an algebraically closed field

Over an algebraically closed field `k` every fppf covering sieve of `Spec k` is the whole sieve:
by the Nullstellensatz every flat cover of finite presentation has a rational point.  Hence
sheafification for the fppf topology does not change the values of a presheaf at `k`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped Classical

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A prime over a rational point of an algebra of finite presentation is refined by a rational
point. -/
theorem exists_algHom_of_mem_range {R S : Type u} [CommRing R] [CommRing S] [Algebra k R]
    [Algebra k S] (φ : R →ₐ[k] S) (hφ : φ.toRingHom.FinitePresentation) (ψ : R →ₐ[k] k)
    (q : PrimeSpectrum S) (hq : q.asIdeal.comap φ.toRingHom = RingHom.ker ψ) :
    ∃ χ : S →ₐ[k] k, χ.comp φ = ψ := by
  obtain ⟨m, hm, hqm⟩ := q.asIdeal.exists_le_maximal q.isPrime.ne_top
  let : Field (S ⧸ m) := Ideal.Quotient.field m
  let q' : S →ₐ[k] S ⧸ m := Ideal.Quotient.mkₐ k m
  have hkill : ∀ r, q' (φ r) = algebraMap k (S ⧸ m) (ψ r) := by
    intro r
    have : φ (r - algebraMap k R (ψ r)) ∈ m := hqm (by
      show r - algebraMap k R (ψ r) ∈ q.asIdeal.comap φ.toRingHom
      rw [hq, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, sub_self])
    have h0 : q' (φ (r - algebraMap k R (ψ r))) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 this
    rwa [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, sub_eq_zero] at h0
  have : Algebra.FiniteType k (S ⧸ m) := by
    obtain ⟨s, hs⟩ := RingHom.FiniteType.of_finitePresentation hφ
    let := φ.toRingHom.toAlgebra
    refine ⟨⟨s.image q', eq_top_iff.2 fun x _ => ?_⟩⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k m x
    have hy : y ∈ Algebra.adjoin R (s : Set S) := by rw [hs]; trivial
    refine Algebra.adjoin_induction (fun y hy => Algebra.subset_adjoin ?_) (fun r => ?_)
      (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun a b _ _ ha hb => by rw [map_mul]; exact mul_mem ha hb) hy
    · rw [Finset.coe_image]
      exact ⟨y, hy, rfl⟩
    · exact (hkill r).symm ▸ Subalgebra.algebraMap_mem _ _
  have := finite_of_finite_type_of_isJacobsonRing k (S ⧸ m)
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := S ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m)) hbij
  refine ⟨e.symm.toAlgHom.comp q', AlgHom.ext fun r => ?_⟩
  show e.symm (q' (φ r)) = ψ r
  rw [hkill r]
  exact e.symm_apply_apply (ψ r)

/-- Every fppf covering sieve of an affine scheme contains all its rational points. -/
theorem mem_of_mem_affineFppfTopology {X : (CommAlgCat.{u} k)ᵒᵖ} {S : Sieve X}
    (hS : S ∈ affineFppfTopology (CommRingCat.of k) X)
    (x : op (CommAlgCat.of k k) ⟶ X) : S x := by
  change Precoverage.Saturate _ X S at hS
  induction hS with
  | of X P hP =>
    rw [Precoverage.mem_comap_iff] at hP
    let F := algSpec (CommRingCat.of k) ⋙ Over.forget (Spec (CommRingCat.of k))
    obtain ⟨Y, g, hg, hp⟩ := hP.1 (F.map x (IsLocalRing.closedPoint k))
    obtain ⟨hg⟩ := hg
    obtain @⟨Y, f, hf⟩ := hg
    obtain ⟨q, hq⟩ := hp
    have hfp : (f.unop.hom.toRingHom).FinitePresentation :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).1
        (hP.2 (Presieve.map.of hf)).2
    obtain ⟨χ, hχ⟩ := exists_algHom_of_mem_range f.unop.hom hfp x.unop.hom q (by
      refine (congrArg PrimeSpectrum.asIdeal hq).trans ?_
      show Ideal.comap x.unop.hom.toRingHom (IsLocalRing.maximalIdeal k) = _
      rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
      rfl)
    exact ⟨Y, (CommAlgCat.ofHom χ).op, f, hf, by
      rw [← Quiver.Hom.op_unop f, ← op_comp]
      exact (congrArg Quiver.Hom.op (CommAlgCat.hom_ext hχ)).trans (Quiver.Hom.op_unop x)⟩
  | top X => trivial
  | pullback X S _ Y f ih => exact ih (x ≫ f)
  | transitive X S R _ _ ih₁ ih₂ =>
    simpa using ih₂ (ih₁ x) (𝟙 _)

/-- Sheafification for the fppf topology does not change the values at an algebraically closed
field. -/
theorem bijective_toSheafify_app_point
    (P : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1)) :
    Function.Bijective ((toSheafify (affineFppfTopology (CommRingCat.of k)) P).app
      (op (op (CommAlgCat.of k k)))) := by
  set J := affineFppfTopology (CommRingCat.of k)
  constructor
  · intro a b h
    have := mem_of_mem_affineFppfTopology
      (Presheaf.equalizerSieve_mem J (toSheafify J P) a b h) (𝟙 _)
    simpa [Presheaf.equalizerSieve] using this
  · intro b
    obtain ⟨a, ha⟩ := mem_of_mem_affineFppfTopology
      (Presheaf.imageSieve_mem J (toSheafify J P) b) (𝟙 _)
    exact ⟨a, by simpa using ha⟩

end AlgebraicGeometry
