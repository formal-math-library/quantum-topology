import Canon.Lemmas.DerivedGeometry.SingularSupport.HomogeneousLocus

/-!
# The grading of the functions on the singularities

* `DerivedGeometry.DG.isInternal_degreePart`: the singularity ring is the direct sum of its parts of
  each weight.
-/

universe u

open DirectSum Polynomial

namespace DerivedGeometry.DG

/-- A map that records the parts of the elements of an algebra as coefficients of a polynomial gives
a grading. -/
theorem isInternal_of_coeff {H A : Type*} [CommRing H] [CommRing A] [Algebra H A]
    {P : ℕ → Submodule H A} (w : A →+ A[X]) (hw : ∀ p, ∀ f ∈ P p, w f = C f * X ^ p)
    (hmem : ∀ f n, (w f).coeff n ∈ P n) (heval : ∀ f, (w f).eval 1 = f) :
    DirectSum.IsInternal P := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => DirectSum.ext fun n => Subtype.ext ?_,
    fun f => ?_⟩
  · have h : ∀ x : ⨁ p, P p, (w (DirectSum.coeAddMonoidHom P x)).coeff n = x n := fun x => by
      induction x using DirectSum.induction_on with
      | zero => simp
      | of p f =>
        rw [DirectSum.coeAddMonoidHom_of, hw p _ f.2, coeff_C_mul_X_pow]
        obtain rfl | hn := eq_or_ne n p
        · simp
        · rw [if_neg hn, DirectSum.of_eq_of_ne _ _ _ hn]; rfl
      | add x y hx hy => simp [hx, hy]
    simpa [hx] using (h x).symm
  · refine ⟨∑ p ∈ (w f).support, DirectSum.of (fun p => P p) p ⟨_, hmem f p⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    conv_rhs => rw [← heval f, eval_eq_sum]
    simp [Polynomial.sum]

/-- **The functions on the singularities are graded** by weight. -/
theorem isInternal_degreePart {k : Type u} [CommRing k] (R : CommDGAlgCat.{u} k)
    [Fact (IsSemifree R)] :
    DirectSum.IsInternal (degreePart R) :=
  isInternal_of_coeff (weightHom R).toRingHom.toAddMonoidHom
    (fun _ _ => weightHom_of_mem_degreePart R) (coeff_weightHom_mem R) (eval_one_weightHom R)

end DerivedGeometry.DG
