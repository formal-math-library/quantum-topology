/-
A linear change of the integrated colours.
-/
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianIteration

/-!
# A linear change of the colours of a Gaussian integral

Replacing every colour `s` that is integrated by `∑ t, U s t • t` turns a Gaussian with the matrix
`L` into one with the matrix `Uᵀ L U`, and for an invertible `U` it does not change the integral.

## Main results

* `DiagramSpace.mix_strut`, `JacobiSeries.mix_expStruts`: the change of struts.
* `FiniteTypeFoundations.IsGaussianAlong.mix_blockColours`: the new Gaussian.
* `FiniteTypeFoundations.gaussianIntegralAlong_mix_blockColours`: the integral is the same.
-/

open Matrix

noncomputable section

namespace FiniteTypeFoundations

universe u

variable {C D S T : Type}

namespace DiagramSpace

variable {k : Type u} [CommRing k]

/-- A linear change of the colours of a strut. -/
theorem mix_strut [Fintype D] (M : C → D → k) (a b : C) :
    mix M (strut k a b) = ∑ p, ∑ q, (M a p * M b q) • strut k p q := by
  classical
  let e : D × D ≃ (Unit ⊕ Unit → D) :=
    ⟨fun p => strutColours p.1 p.2, fun f => (f (Sum.inl ()), f (Sum.inr ())), fun p => rfl,
      fun f => funext fun i => by rcases i with u | u <;> rfl⟩
  rw [strut_eq, show mix M (of k (strutsGraph Unit) (strutColours a b)) =
      mixHom M (of k (strutsGraph Unit) (strutColours a b)) from rfl,
    mixHom_of, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp [e, strut_eq, strutColours, Fintype.prod_sum_type]

/-- A linear change of the colours of the struts of a matrix pulls the matrix forward. -/
theorem mix_strutsOfMatrix [Fintype C] [Fintype D] (M : Matrix C D k) (A : Matrix C C k) :
    mix M (strutsOfMatrix k A) = strutsOfMatrix k (Mᵀ * A * M) := by
  simp only [strutsOfMatrix, map_sum, map_smul,
    Matrix.mul_apply, transpose_apply, Finset.sum_mul, Finset.sum_smul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_ :
    _ = ∑ i, ∑ j, ∑ p, ∑ q, (A i j * (M i p * M j q)) • strut k p q) ?_
  · refine (congrArg (fun z => A i j • z) (mix_strut M i j)).trans ?_
    simp only [Finset.smul_sum, smul_smul]
  calc _ = ∑ i, ∑ p, ∑ j, ∑ q, (A i j * (M i p * M j q)) • strut k p q :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ j, ∑ q, (A i j * (M i p * M j q)) • strut k p q := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun p _ => by
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans
        (Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => ?_))
      ring_nf

end DiagramSpace

namespace JacobiSeries

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A linear change of the colours of an exponential of struts. -/
theorem mix_expStruts [Fintype C] [Fintype D] (M : Matrix C D k) (A : Matrix C C k) :
    mix M (expStruts k A) = expStruts k (Mᵀ * A * M) := by
  rw [expStruts, expStruts]
  refine (GradedCompletion.map_exp (DiagramSpace.mix M)
    (DiagramSpace.mix_mem_degreePart M) _).trans ?_
  · refine congrArg GradedCompletion.exp ?_
    refine GradedCompletion.ext fun d => ?_
    rw [GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous,
      GradedCompletion.component_ofHomogeneous]
    split_ifs with h
    · exact DiagramSpace.mix_strutsOfMatrix M A
    · exact map_zero _

/-- The matrix of the inclusion of the second set of colours. -/
def inrMatrix (C T : Type) [DecidableEq (C ⊕ T)] : Matrix T (C ⊕ T) k :=
  Matrix.of fun t => Pi.single (Sum.inr t) 1

omit [Algebra ℚ k] in
/-- A change of a block of colours after the inclusion of the block. -/
theorem blockColours_comp_inr [DecidableEq (C ⊕ T)] [Fintype T] (U : Matrix S T k) :
    Matrix.of (DiagramSpace.blockColours (C := C) U ∘ Sum.inr) = U * inrMatrix C T := by
  ext s d
  rcases d with c | t
  · simp [inrMatrix, DiagramSpace.blockColours, Matrix.mul_apply]
  · classical
    simp [inrMatrix, DiagramSpace.blockColours, Matrix.mul_apply, Pi.single_apply]

omit [Algebra ℚ k] in
/-- The inclusion of a set of colours, as a linear change. -/
theorem recolour_inr_eq_mix [DecidableEq (C ⊕ T)] [Fintype C] [Fintype T]
    (x : JacobiSeries k T) : recolour k Sum.inr x = mix (inrMatrix (k := k) C T) x := by
  classical
  refine (mix_single (D := C ⊕ T) Sum.inr x).symm.trans ?_
  refine congrArg (fun m => mix m x) (funext fun t => funext fun d => ?_)
  simp [inrMatrix, Pi.single_apply]

/-- Such an exponential in one set of colours, changed on that set alone. -/
theorem mix_blockColours_recolour_expStruts [Fintype C] [Fintype S] [Fintype T] (U : Matrix S T k)
    (A : Matrix S S k) :
    mix (DiagramSpace.blockColours (C := C) U) (recolour k Sum.inr (expStruts k A)) =
      recolour k Sum.inr (expStruts k (Uᵀ * A * U)) := by
  classical
  refine (mix_recolour _ _ _).trans
    ((mix_expStruts (Matrix.of (DiagramSpace.blockColours (C := C) U ∘ Sum.inr)) A).trans ?_)
  rw [recolour_inr_eq_mix, mix_expStruts, blockColours_comp_inr, transpose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

end JacobiSeries

variable [Fintype C] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] {L : Matrix S S ℚ}
  {G : JacobiSeries ℚ (C ⊕ S)}

omit [DecidableEq S] [DecidableEq T] in
/-- The remainder of the changed series. -/
theorem gaussianRemainder_mix_blockColours (U : Matrix S T ℚ) :
    gaussianRemainder (Uᵀ * L * U) (JacobiSeries.mix (DiagramSpace.blockColours U) G) =
      JacobiSeries.mix (DiagramSpace.blockColours U) (gaussianRemainder L G) := by
  rw [gaussianRemainder, gaussianRemainder, map_mul,
    JacobiSeries.mix_blockColours_recolour_expStruts, Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq S] [DecidableEq T] in
/-- **A linear change of the integrated colours keeps a series Gaussian.** -/
theorem IsGaussianAlong.mix_blockColours (hG : IsGaussianAlong L G) (U : Matrix S T ℚ) :
    IsGaussianAlong (Uᵀ * L * U) (JacobiSeries.mix (DiagramSpace.blockColours U) G) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hG.1.eq, Matrix.mul_assoc]
  · rw [gaussianRemainder_mix_blockColours]
    refine JacobiSeries.mix_mem_substantial _ ?_ hG.2
    rintro (c | s) hc d ⟨t, rfl⟩
    · simp [DiagramSpace.blockColours]
    · exact absurd ⟨s, rfl⟩ hc

/-- **An invertible linear change of the integrated colours keeps the integral.** -/
theorem gaussianIntegralAlong_mix_blockColours (hG : IsGaussianAlong L G) {U : Matrix S S ℚ}
    (hU : U.det ≠ 0) :
    gaussianIntegralAlong (Uᵀ * L * U) (JacobiSeries.mix (DiagramSpace.blockColours U) G) =
      gaussianIntegralAlong L G := by
  have hL' : (Uᵀ * L * U).IsSymm := (hG.mix_blockColours U).1
  rw [gaussianIntegralAlong_eq_wick hL', gaussianIntegralAlong_eq_wick hG.1,
    gaussianRemainder_mix_blockColours]
  refine (JacobiSeries.wick_mix_blockColours (C := C) U _ hG.2).trans ?_
  refine congrArg (fun w => JacobiSeries.wick w _) (funext fun z => ?_)
  induction z using Sym2.ind with
  | h a b =>
    have hu : IsUnit U.det := Ne.isUnit hU
    have hut : IsUnit Uᵀ.det := by rwa [det_transpose]
    have hinv : U * (Uᵀ * L * U)⁻¹ * Uᵀ = L⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_nonsing_inv_cancel_left _ _ hu,
        Matrix.mul_assoc, nonsing_inv_mul _ hut, Matrix.mul_one]
    refine (DiagramSpace.mixWeight_mk (fun x y => U x y) _ a b).trans ?_
    rw [gaussianWeight_mk hG.1, ← hinv]
    simp only [gaussianWeight_mk hL', Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring

end FiniteTypeFoundations

end
