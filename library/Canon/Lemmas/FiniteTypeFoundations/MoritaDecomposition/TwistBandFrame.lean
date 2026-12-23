import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.SplittingForm
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistAlexander
import Canon.Lemmas.FiniteTypeFoundations.Regluing.DehnTwistBand
import Canon.Lemmas.FiniteTypeFoundations.Regluing.SurfaceLoops
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The twist band and the projection in the frame of a twist

A twist of a band in a small surface, extended by the identity, is the twist of the band in the
surface of a splitting.  When frames differ by an element `G` of the stabiliser of the surface
word, `G⁻¹ L G` is the projection in the new frame, and its Seifert matrix on the first handles is
that of `ω L` on the columns of `G`.

## Main results

* `FiniteTypeFoundations.isTwistBand_classExtend`: the band twist;
* `FiniteTypeFoundations.exists_projection_in_frame`: the projection in the new frame.
-/

open Set Topology Function FundamentalGroup
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FiniteTypeFoundations

open MoritaCore Regluing BandTwist

/-- The class matrix of an element of the stabiliser preserves the form. -/
theorem transpose_mul_omega_mul_classMatrix {g : ℕ} (G : Surface.Johnson.wordStabilizer g) :
    (classMatrix (G : MoritaCore.Aut g))ᵀ * omegaMatrix g *
      classMatrix (G : MoritaCore.Aut g) = omegaMatrix g := by
  have h := SymplecticGroup.transpose_mem (classMatrix_mem_symplecticGroup G)
  rw [SymplecticGroup.mem_iff, Matrix.transpose_transpose] at h
  rw [omegaMatrix, Matrix.mul_neg, Matrix.neg_mul, h]

variable {M : Type} [TopologicalSpace M] [T2Space M] {H₁ H₂ : Set M}
  {S : Type} [TopologicalSpace S] {e : S → M}

omit [T2Space M] in
/-- **The projection in the frame of a twist.** -/
theorem exists_projection_in_frame (he : IsEmbedding e) (he' : range e ⊆ H₁ ∩ H₂) {x₀ : S}
    {n m : ℕ} (G : Surface.Johnson.wordStabilizer (n + m))
    (E E' : FundamentalGroup S x₀ ≃* FreeGroup (Fin (n + m) ⊕ Fin (n + m)))
    (hG : ∀ u, (G : MoritaCore.Aut (n + m)) u = E (E'.symm u))
    {L : Matrix (Fin (n + m) ⊕ Fin (n + m)) (Fin (n + m) ⊕ Fin (n + m)) ℤ}
    (hL : omegaMatrix (n + m) * L + Lᵀ * omegaMatrix (n + m) = omegaMatrix (n + m))
    (hchar : ∀ (A : Type) [AddCommGroup A] (χ : Vec (n + m) →+ A),
      (∃ s₁ : FundamentalGroup ↥H₁ (pieceMap he (he'.trans inter_subset_left) x₀) →*
          Multiplicative A, ∀ x,
        s₁ (FundamentalGroup.map (pieceMap he (he'.trans inter_subset_left)) x₀ (E.symm x)) =
          Multiplicative.ofAdd (χ (cl x - L *ᵥ cl x))) ∧
      ∃ s₂ : FundamentalGroup ↥H₂ (pieceMap he (he'.trans inter_subset_right) x₀) →*
          Multiplicative A, ∀ x,
        s₂ (FundamentalGroup.map (pieceMap he (he'.trans inter_subset_right)) x₀ (E.symm x)) =
          Multiplicative.ofAdd (χ (L *ᵥ cl x))) :
    ∃ L' : Matrix (Fin (n + m) ⊕ Fin (n + m)) (Fin (n + m) ⊕ Fin (n + m)) ℤ,
      omegaMatrix (n + m) * L' + L'ᵀ * omegaMatrix (n + m) = omegaMatrix (n + m) ∧
      (∀ (A : Type) [AddCommGroup A] (χ : Vec (n + m) →+ A),
        (∃ s₁ : FundamentalGroup ↥H₁ (pieceMap he (he'.trans inter_subset_left) x₀) →*
            Multiplicative A, ∀ x,
          s₁ (FundamentalGroup.map (pieceMap he (he'.trans inter_subset_left)) x₀ (E'.symm x)) =
            Multiplicative.ofAdd (χ (cl x - L' *ᵥ cl x))) ∧
        ∃ s₂ : FundamentalGroup ↥H₂ (pieceMap he (he'.trans inter_subset_right) x₀) →*
            Multiplicative A, ∀ x,
          s₂ (FundamentalGroup.map (pieceMap he (he'.trans inter_subset_right)) x₀ (E'.symm x)) =
            Multiplicative.ofAdd (χ (L' *ᵥ cl x))) ∧
      (seifertCorner n m L').map (Int.cast : ℤ → ℚ) =
        (((classMatrix (G : MoritaCore.Aut (n + m))).submatrix id (firstIndex n m)).map
            (Int.cast : ℤ → ℚ))ᵀ * (omegaMatrix (n + m) * L).map (Int.cast : ℤ → ℚ) *
          ((classMatrix (G : MoritaCore.Aut (n + m))).submatrix id (firstIndex n m)).map
            (Int.cast : ℤ → ℚ) := by
  set K := classMatrix (G : MoritaCore.Aut (n + m)) with hK
  set K' := classMatrix ((G : MoritaCore.Aut (n + m))⁻¹) with hK'
  have hK'K : K' * K = 1 := by
    rw [hK, hK', ← classMatrix_mul, inv_mul_cancel, classMatrix_one]
  have hKK' : K * K' = 1 := mul_eq_one_comm.1 hK'K
  have hΩ : omegaMatrix (n + m) * K' = Kᵀ * omegaMatrix (n + m) := by
    calc omegaMatrix (n + m) * K' = Kᵀ * omegaMatrix (n + m) * K * K' := by
          rw [hK, transpose_mul_omega_mul_classMatrix]
      _ = Kᵀ * omegaMatrix (n + m) := by rw [Matrix.mul_assoc, hKK', Matrix.mul_one]
  have hΩL : omegaMatrix (n + m) * (K' * L * K) = Kᵀ * (omegaMatrix (n + m) * L) * K := by
    simp only [← Matrix.mul_assoc, hΩ]
  refine ⟨K' * L * K, ?_, fun A _ χ => ?_, ?_⟩
  · have h1 : (K' * L * K)ᵀ * omegaMatrix (n + m) = Kᵀ * (Lᵀ * omegaMatrix (n + m)) * K := by
      rw [← neg_inj, ← Matrix.mul_neg, ← omegaMatrix_transpose, ← Matrix.transpose_mul, hΩL]
      simp [Matrix.transpose_mul, omegaMatrix_transpose, Matrix.mul_assoc]
    rw [hΩL, h1, ← Matrix.add_mul, ← Matrix.mul_add, hL, hK, transpose_mul_omega_mul_classMatrix]
  · obtain ⟨⟨s₁, hs₁⟩, s₂, hs₂⟩ := hchar A (χ.comp K'.mulVecLin.toAddMonoidHom)
    have hE : ∀ x, E'.symm x = E.symm ((G : MoritaCore.Aut (n + m)) x) := fun x => by
      rw [hG, MulEquiv.symm_apply_apply]
    refine ⟨⟨s₁, fun x => ?_⟩, s₂, fun x => ?_⟩
    · rw [hE, hs₁, cl_apply]
      refine congrArg (fun v => Multiplicative.ofAdd (χ v)) ?_
      show K' *ᵥ (K *ᵥ _ - L *ᵥ K *ᵥ _) = _
      simp [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hK'K, Matrix.mul_assoc]
    · rw [hE, hs₂, cl_apply]
      refine congrArg (fun v => Multiplicative.ofAdd (χ v)) ?_
      show K' *ᵥ (L *ᵥ K *ᵥ _) = _
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [seifertCorner, hΩL]
    ext i j
    simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]

variable [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {g : ℕ} {b : Circle × Icc (0 : ℝ) 1 → S}

/-- A twist of the band, extended by the identity, is the twist of the band in the large
surface. -/
theorem isTwistBand_classExtend {o : Manifold.Orientation (𝓡∂ 2) S}
    (he' : range e ⊆ H₁ ∩ H₂) (hH : Manifold3.IsHeegaardSplitting g H₁ H₂) (he : IsEmbedding e)
    (hb : IsEmbedding b) {f : Surface.diffeoGroup o (∅ : Set S)} {k : ℤˣ}
    (hfb : ∀ p, (f : S ≃ₜ S) (b p) = b (Surface.AnnulusTwist.twist ((k : ℤ) : ℝ) p))
    (hfo : ∀ x, x ∉ range b → (f : S ≃ₜ S) x = x) :
    IsTwistBand (surfaceMap he' ∘ b) k (classExtend hH he he' f) := by
  have hb' : IsEmbedding (surfaceMap he' ∘ b) :=
    (isClosedEmbedding_surfaceMap he' he).isEmbedding.comp hb
  refine ⟨hb', isOpen_image_openBand hH hb', fun p => Subtype.ext ?_, fun y hy => ?_⟩
  · exact (classExtend_apply hH he he' f _ (b p) rfl).trans (congrArg e (hfb p))
  · by_cases hye : (y : M) ∈ range e
    · obtain ⟨x, hx⟩ := hye
      obtain rfl : surfaceMap he' x = y := Subtype.ext hx
      refine Subtype.ext ((classExtend_apply hH he he' f _ x rfl).trans (congrArg e ?_))
      exact hfo x fun ⟨p, hp⟩ => hy ⟨p, congrArg (surfaceMap he') hp⟩
    · exact classExtend_of_notMem hH he he' f y hye

end FiniteTypeFoundations
