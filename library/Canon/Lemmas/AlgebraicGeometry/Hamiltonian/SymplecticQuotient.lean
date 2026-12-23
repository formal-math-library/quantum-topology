/-
Stable symplectic closed subschemes of Hamiltonian Poisson algebras.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.InvariantTheory.Comodule.PoissonReduction

/-!
# Restriction to a symplectic subscheme

Let `I` be an ideal stable under a Hamiltonian action such that every class modulo `I` has a
representative whose Hamiltonian derivation maps `I` into itself.  These representatives form a
subalgebra closed under the bracket, so the quotient inherits a bracket, and with it the action
and the classes of the comoment map.

## Main results

* `HamiltonianAction.exists_restriction`: the restricted Hamiltonian action.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule

namespace HamiltonianAction

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
  {G : ComplexAlgebraicGroup}

/-- The elements whose Hamiltonian derivation maps the ideal into itself. -/
def tangentSubalgebra (P : PoissonAlgebra ℂ A) (I : Ideal A) : Subalgebra ℂ A where
  carrier := {a | ∀ i ∈ I, P.bracket a i ∈ I}
  add_mem' {a b} ha hb i hi := by
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ha i hi) (hb i hi)
  mul_mem' {a b} ha hb i hi := by
    rw [P.bracket_swap, P.leibniz, P.bracket_swap i a, P.bracket_swap i b, neg_mul, mul_neg,
      neg_add, neg_neg, neg_neg]
    exact add_mem (I.mul_mem_right _ (ha i hi)) (I.mul_mem_left _ (hb i hi))
  algebraMap_mem' r i _ := by
    have h : P.bracket i 1 = 0 := by simpa using P.leibniz i 1 1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, P.bracket_swap, h,
      neg_zero, smul_zero]
    exact I.zero_mem

variable [Algebra.Smooth ℂ G.functions]

/-- A stable ideal with tangent representatives gives a Hamiltonian action on the quotient. -/
theorem exists_restriction (d : HamiltonianAction P G) (I : Ideal A)
    (hI : ∀ g, ∀ x ∈ I, d.act g x ∈ I)
    (hT : ∀ z, ∃ a, a - z ∈ I ∧ ∀ i ∈ I, P.bracket a i ∈ I) :
    ∃ (Q : PoissonAlgebra ℂ (A ⧸ I)) (c : HamiltonianAction Q G),
      (∀ a, (∀ i ∈ I, P.bracket a i ∈ I) → ∀ b, Ideal.Quotient.mk I (P.bracket a b) =
        Q.bracket (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b)) ∧
      (∀ g a, c.act g (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (d.act g a)) ∧
      ∀ ξ, c.comoment ξ = Ideal.Quotient.mk I (d.comoment ξ) := by
  have hst : d.coaction.IsStable (I.restrictScalars ℂ) :=
    isStable_of_forall_point fun g m hm ↦ by
      rw [← act_eq_reynolds]
      exact hI g m hm
  let R := d.isAlgebraCoaction.quotient I hst
  have hR : ∀ φ z, R.reynolds φ (Ideal.Quotient.mk I z) =
      Ideal.Quotient.mk I (d.coaction.reynolds φ z) :=
    fun φ z ↦ ((d.isAlgebraCoaction.isEquivariant_mk _ hst).reynolds_apply φ z).symm
  let S := tangentSubalgebra P I
  let π : S →ₐ[ℂ] A ⧸ I := (Ideal.Quotient.mkₐ ℂ I).comp S.val
  have hπ : Function.Surjective π := fun x ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, ha, ha'⟩ := hT z
    exact ⟨⟨a, ha'⟩, Ideal.Quotient.eq.mpr ha⟩
  obtain ⟨Q, hQ⟩ := P.exists_mapOfSurjective S
    (fun a ha b hb i hi ↦ by
      rw [show P.bracket (P.bracket a b) i =
        P.bracket a (P.bracket b i) - P.bracket b (P.bracket a i) by
          rw [P.jacobi a b i, add_sub_cancel_right]]
      exact sub_mem (ha _ (hb i hi)) (hb _ (ha i hi)))
    π hπ fun a b hb ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (a.2 b (Ideal.Quotient.eq_zero_iff_mem.mp hb))
  have hbr : ∀ a, (∀ i ∈ I, P.bracket a i ∈ I) → ∀ b, Ideal.Quotient.mk I (P.bracket a b) =
      Q.bracket (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) := by
    intro a ha b
    obtain ⟨b', hb, hb'⟩ := hT b
    rw [show Ideal.Quotient.mk I b = π ⟨b', hb'⟩ from (Ideal.Quotient.eq.mpr hb).symm,
      show Ideal.Quotient.mk I a = π ⟨a, ha⟩ from rfl, hQ]
    refine (Ideal.Quotient.eq.mpr ?_).symm
    change P.bracket a b' - P.bracket a b ∈ I
    rw [← map_sub]
    exact ha _ hb
  have hμ : ∀ ξ, ∀ i ∈ I, P.bracket (d.comoment ξ) i ∈ I := fun ξ i hi ↦ by
    rw [bracket_comoment_eq_infinitesimal, ← Ideal.Quotient.eq_zero_iff_mem]
    refine (hR _ i).symm.trans ?_
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hi, map_zero]
  let μ : G.LieAlg →ₗ[ℂ] A ⧸ I := (Ideal.Quotient.mkₐ ℂ I).toLinearMap ∘ₗ d.comoment
  have hq := d.isAlgebraCoaction.isAlgebraCoaction_quotient I hst
  refine ⟨Q, ⟨R, hq.coact_one, hq.coact_mul, fun g x y ↦ ?_, μ, fun ξ η ↦ ?_, fun g ξ ↦ ?_,
    fun ξ x ↦ ?_⟩, hbr, fun g a ↦ ?_, fun ξ ↦ rfl⟩
  · obtain ⟨a, rfl⟩ := hπ x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hga : ∀ i ∈ I, P.bracket (d.act g a) i ∈ I := fun i hi ↦ by
      obtain ⟨j, hj, rfl⟩ : ∃ j ∈ I, d.act g j = i := by
        exact ⟨d.act (pointInv g) i, hI _ _ hi, d.act_act_pointInv g i⟩
      rw [← act_bracket_apply]
      exact hI g _ (a.2 j hj)
    change R.reynolds g.toLinearMap (Q.bracket (Ideal.Quotient.mk I a.1) (Ideal.Quotient.mk I b)) =
      Q.bracket (R.reynolds g.toLinearMap (Ideal.Quotient.mk I a.1))
        (R.reynolds g.toLinearMap (Ideal.Quotient.mk I b))
    rw [← hbr _ a.2, hR, hR, hR, ← act_eq_reynolds, ← act_eq_reynolds, ← act_eq_reynolds,
      act_bracket_apply, hbr _ hga]
  · change Ideal.Quotient.mk I (d.comoment ⁅ξ, η⁆) = _
    rw [d.comoment_lie, hbr _ (hμ ξ)]
    rfl
  · change R.reynolds g.toLinearMap (Ideal.Quotient.mk I (d.comoment ξ)) = _
    rw [hR, ← act_eq_reynolds, act_comoment_adjoint]
    rfl
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Q.bracket (Ideal.Quotient.mk I (d.comoment ξ)) (Ideal.Quotient.mk I z) = _
    rw [← hbr _ (hμ ξ), bracket_comoment_eq_infinitesimal]
    exact (hR _ z).symm
  · rw [act_eq_reynolds, act_eq_reynolds]
    exact hR _ a

end HamiltonianAction
