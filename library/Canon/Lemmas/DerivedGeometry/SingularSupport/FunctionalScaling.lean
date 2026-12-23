import Canon.DerivedGeometry.SingularityFunctional
import Canon.Lemmas.DerivedGeometry.SingularSupport.HomogeneousLocus

/-!
# Scaling the points of the singularities

The multiplicative group acts on the singularities by scaling the functionals.  Conic closed sets
are stable under it.

## Main results

* `DerivedGeometry.DG.mem_functionalPoint_smul_iff`: homogeneous functions at a multiple.
* `DerivedGeometry.DG.functionalPoint_smul_mem_iff`: conic closed sets.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)] {K : Type u} [CommRing K] [IsDomain K]
  {ev : CommDGAlgCat.zeroHomology R →+* K} (A : singularityFunctionals ev) {c : K}

/-- A homogeneous function vanishes at a non-zero multiple of a functional exactly when it vanishes
at the functional. -/
theorem mem_functionalPoint_smul_iff [Fact (IsSemifree R)] (hc : c ≠ 0) {p : ℕ} {f : SingularityRing R}
    (hf : f ∈ degreePart R p) :
    f ∈ (functionalPoint ev (c • A)).asIdeal ↔ f ∈ (functionalPoint ev A).asIdeal := by
  let _ : Algebra (CommDGAlgCat.zeroHomology R) K := ev.toAlgebra
  let l (B : singularityFunctionals ev) : DegreeTwoClass R →ₗ[CommDGAlgCat.zeroHomology R] K :=
    { toFun := B.1, map_add' := map_add B.1, map_smul' := B.2 }
  let L (B : singularityFunctionals ev) : SingularityRing R →ₐ[CommDGAlgCat.zeroHomology R] K :=
    SymmetricAlgebra.lift (l B)
  have h : L (c • A) f = c ^ p * L A f := by
    induction hf using Submodule.pow_induction_on_left' with
    | algebraMap r => simp only [AlgHom.commutes, pow_zero, one_mul]
    | add x y i hx hy ex ey => rw [map_add, ex, ey, map_add, mul_add]
    | mem_mul m hm i x hx ex =>
      obtain ⟨ξ, rfl⟩ := hm
      have hξ : L (c • A) (SymmetricAlgebra.ι _ _ ξ) = c * L A (SymmetricAlgebra.ι _ _ ξ) :=
        (SymmetricAlgebra.lift_ι_apply (l (c • A)) ξ).trans
          (congrArg (c * ·) (SymmetricAlgebra.lift_ι_apply (l A) ξ).symm)
      rw [map_mul, ex, hξ, map_mul, Nat.succ_eq_add_one]
      ring
  show L (c • A) f = 0 ↔ L A f = 0
  rw [h, mul_eq_zero, or_iff_right (pow_ne_zero p hc)]

/-- **Conic closed sets are stable under scaling**: they contain the point of a non-zero multiple of
a functional exactly when they contain the point of the functional. -/
theorem functionalPoint_smul_mem_iff [Fact (IsSemifree R)] (hc : c ≠ 0) {N : Set (PrimeSpectrum (SingularityRing R))}
    (hN : IsConicClosed N) :
    functionalPoint ev (c • A) ∈ N ↔ functionalPoint ev A ∈ N := by
  have key (q : PrimeSpectrum (SingularityRing R)) : q ∈ N ↔
      ∀ f ∈ PrimeSpectrum.vanishingIdeal N, ∀ p, f ∈ degreePart R p → f ∈ q.asIdeal := by
    refine ⟨fun hq f hf _ _ => (PrimeSpectrum.mem_vanishingIdeal _ _).1 hf q hq, fun h => ?_⟩
    rw [← hN.1.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      PrimeSpectrum.mem_zeroLocus]
    refine (hN.2.trans (Ideal.span_le.2 ?_))
    rintro f ⟨hf, p, hp⟩
    exact h f hf p hp
  rw [key, key]
  exact forall₄_congr fun f _ p hp => mem_functionalPoint_smul_iff A hc hp

end DerivedGeometry.DG
