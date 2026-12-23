import Canon.Other.Proofs.Skein.Marked.MullerAlgebra
import Canon.Other.Proofs.Skein.Marked.QuantumAlgebra

/-!
# Change of coefficients for the Muller algebra

A homomorphism of commutative rings that sends one square root of the parameter to another gives
a homomorphism of the Muller algebras that fixes the classes of links. So an identity between
classes of links over `ℤ[q^(±1/2)]` holds over every ring and unit.

## Main results

* `Canon.MarkedSurface.MullerAlgebra.exists_coeffChange`;
* `Canon.MarkedSurface.exists_eval_halfVariable`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.MarkedSurface

/-- A homomorphism of rings `f` with `f v = v'` extends to the Muller algebras, links to links. -/
theorem MullerAlgebra.exists_coeffChange (S : MarkedSurface) {R R' : Type*} [CommRing R]
    [CommRing R'] (f : R →+* R') {v : Rˣ} {v' : R'ˣ} (hf : f v = v') :
    ∃ Φ : MullerAlgebra S R v →+* MullerAlgebra S R' v',
      (∀ (r : R) (x : MullerAlgebra S R v), Φ (r • x) = f r • Φ x) ∧
        ∀ L, Φ (MullerAlgebra.mk R v L) = MullerAlgebra.mk R' v' L := by
  let _ : Algebra R (MullerAlgebra S R' v') :=
    ((algebraMap R' (MullerAlgebra S R' v')).comp f).toAlgebra'
      fun r x => Algebra.commutes (f r) x
  have hsmul : ∀ (r : R) (x : MullerAlgebra S R' v'), r • x = f r • x := fun r x => by
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  have hz : ∀ n : ℤ, f ((v ^ n : Rˣ) : R) = ((v' ^ n : R'ˣ) : R') := fun n => by
    have h : Units.map (f : R →* R') v = v' := Units.ext hf
    rw [← h, ← map_zpow]
    rfl
  let g : FreeAlgebra R (Link S) →ₐ[R] MullerAlgebra S R' v' :=
    FreeAlgebra.lift R fun L => MullerAlgebra.mk R' v' L
  have hg : ∀ L, g (FreeAlgebra.ι R L) = MullerAlgebra.mk R' v' L :=
    fun L => FreeAlgebra.lift_ι_apply _ L
  let π := RingQuot.mkAlgHom R' (mullerRelation S R' v')
  have hr : ∀ a b, mullerRelation S R v a b → g a = g b := by
    have hπ : ∀ {a b}, mullerRelation S R' v' a b → π a = π b :=
      fun h => RingQuot.mkAlgHom_rel R' h
    rintro a b (⟨L, L', h, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨X, Y, L, h, rfl, rfl⟩ |
      ⟨L, L', h, rfl, rfl⟩ | ⟨L, LA, LB, h, rfl, rfl⟩ | ⟨L, L', h, rfl, rfl⟩ | ⟨L, h, rfl, rfl⟩)
    · rw [hg, hg]
      exact hπ (.inl ⟨L, L', h, rfl, rfl⟩)
    · rw [hg, map_one]
      exact (hπ (.inr (.inl ⟨rfl, rfl⟩))).trans (map_one π)
    · rw [map_mul, hg, hg, hg]
      exact (map_mul π _ _).symm.trans (hπ (.inr (.inr (.inl ⟨X, Y, L, h, rfl, rfl⟩))))
    · rw [map_smul, hg, hg, hsmul, hz]
      exact (hπ (.inr (.inr (.inr (.inl ⟨L, L', h, rfl, rfl⟩))))).trans (map_smul π _ _)
    · rw [map_add, map_smul, map_smul, hg, hg, hg, hsmul, hsmul, hz, hz]
      refine (hπ (.inr (.inr (.inr (.inr (.inl ⟨L, LA, LB, h, rfl, rfl⟩)))))).trans ?_
      rw [map_add, map_smul, map_smul]
      rfl
    · rw [map_smul, hg, hg, hsmul, map_sub, map_neg, hz, hz]
      exact (hπ (.inr (.inr (.inr (.inr (.inr (.inl ⟨L, L', h, rfl, rfl⟩))))))).trans
        (map_smul π _ _)
    · rw [hg, map_zero]
      exact (hπ (.inr (.inr (.inr (.inr (.inr (.inr ⟨L, h, rfl, rfl⟩))))))).trans (map_zero π)
  refine ⟨(RingQuot.liftAlgHom R ⟨g, fun a b h => hr a b h⟩).toRingHom, fun r x => ?_, fun L => ?_⟩
  · exact (map_smul (RingQuot.liftAlgHom R ⟨g, fun a b h => hr a b h⟩) r x).trans (hsmul _ _)
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (hg L)

/-- The evaluation of Laurent polynomials at a unit sends `q^(1/2)` to the unit. -/
theorem exists_eval_halfVariable {R : Type*} [CommRing R] (v : Rˣ) :
    ∃ f : ℤ[T;T⁻¹] →+* R, f halfVariable = v :=
  ⟨LaurentPolynomial.eval₂ (Int.castRingHom R) v, by simp [halfVariable]⟩

end Canon.MarkedSurface
