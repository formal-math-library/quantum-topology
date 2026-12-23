/-
Quotients of symplectic varieties by reductive groups with zero moment map.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.InvariantQuotient
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Nondegenerate
import Canon.Lemmas.Hopf.ReductiveLinearlyReductive

/-!
# Quotients by reductive groups with zero moment map

When a reductive group acts with zero moment map on a reduced Poisson variety with finitely many
symplectic leaves, the functions that it fixes are those on a variety of the same kind.

## Main results

* `ComplementaryLemmas.Hamiltonian.isHolonomic_quotient`: the quotient has finitely many leaves.
* `ComplementaryLemmas.Hamiltonian.isHolomorphicSymplecticVariety_quotient`: the quotient is symplectic.
-/

noncomputable section

open HopfAlgebra RightComodule GarsideBaxter.MooreTachikawa

namespace ComplementaryLemmas.Hamiltonian

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B} {H : ComplexAlgebraicGroup} {f : B →ₐ[ℂ] A}

/-- The quotient of a variety with finitely many symplectic leaves by a reductive group with zero
moment map has finitely many symplectic leaves. -/
theorem isHolonomic_quotient (hH : IsReductive ℂ H.functions) [Algebra.FiniteType ℂ A]
    (hP : IsHolonomic P) (d : HamiltonianAction P H) (h0 : d.comoment = 0)
    (hf : Function.Injective f) (hfix : ∀ x, x ∈ f.range ↔ ∀ g, d.act g x = x)
    (hb : ∀ a b, f (Q.bracket a b) = P.bracket (f a) (f b)) :
    Algebra.FiniteType ℂ B ∧ IsHolonomic Q := by
  have := hH.1
  have : Nontrivial H.functions :=
    (Bialgebra.counitAlgHom ℂ H.functions).toRingHom.domain_nontrivial
  obtain ⟨μ, hμ⟩ := RightComodule.exists_isNormalizedIntegral hH.hasStableComplements
  let e : B ≃ₐ[ℂ] f.range := AlgEquiv.ofInjective f hf
  have he : ∀ x : f.range, f (e.symm x) = x := fun x ↦
    congrArg Subtype.val (e.apply_symm_apply x)
  constructor
  · have hS : f.range = d.isAlgebraCoaction.invariantSubalgebra := SetLike.ext fun x ↦
      ((hfix x).trans ⟨fun h ↦ d.mem_invariants h, fun h g ↦ by
        rw [d.act_eq_reynolds, reynolds_point_of_mem_invariants _ g h]⟩).trans
          d.isAlgebraCoaction.mem_invariantSubalgebra.symm
    have : Algebra.FiniteType ℂ f.range := hS ▸
      (Subalgebra.fg_iff_finiteType _).1 (fg_invariantSubalgebra d.isAlgebraCoaction hμ)
    exact Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  · refine hP.invariantQuotient hμ d hfix (I := ⊥) (fun g x hx ↦ ?_) (fun ξ ↦ ?_)
      (π := e.symm.toAlgHom) ⟨e.symm.surjective, fun x ↦ ?_⟩ fun x y ↦ ?_
    · rw [Ideal.mem_bot] at hx ⊢
      rw [hx, map_zero]
    · rw [h0]
      exact Submodule.zero_mem _
    · exact (map_eq_zero_iff e.symm e.symm.injective).trans
        (Subtype.ext_iff.trans Ideal.mem_bot.symm)
    · refine ⟨e (Q.bracket (e.symm x) (e.symm y)), ?_, e.symm_apply_apply _⟩
      exact (hb _ _).trans (by rw [he, he])

/-- The quotient of a reduced variety with finitely many symplectic leaves by a reductive group with
zero moment map is a holomorphic symplectic variety. -/
theorem isHolomorphicSymplecticVariety_quotient (hH : IsReductive ℂ H.functions)
    [Algebra.FiniteType ℂ A] [IsReduced A] (hP : IsHolonomic P) (d : HamiltonianAction P H)
    (h0 : d.comoment = 0) (hf : Function.Injective f)
    (hfix : ∀ x, x ∈ f.range ↔ ∀ g, d.act g x = x)
    (hb : ∀ a b, f (Q.bracket a b) = P.bracket (f a) (f b)) :
    Q.IsHolomorphicSymplecticVariety := by
  obtain ⟨_, hQ⟩ := isHolonomic_quotient hH hP d h0 hf hfix hb
  have : IsReduced B := isReduced_of_injective f hf
  exact hQ.isHolomorphicSymplecticVariety

end ComplementaryLemmas.Hamiltonian
