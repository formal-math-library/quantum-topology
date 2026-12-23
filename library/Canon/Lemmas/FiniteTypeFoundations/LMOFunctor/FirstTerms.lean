import Canon.FiniteTypeFoundations.LMOFunctor.Normalization
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SmallPairings
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BCHLowDegree
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClaspGaussian
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TGenusKernel
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.UnitTerms
import Canon.Lemmas.Jacobi.VertexFree

/-!
# The first terms of the series of the LMO functor

The series of the normalisation and the values of the Kontsevich–LMO invariant begin with the
empty diagram, and the struts of `T(x₊, x₋)` are the strut between its two colours.

## Main results

* `FiniteTypeFoundations.FirstTerms.component_zero_tSeries`,
  `FirstTerms.component_zero_of_isSurgeryValue`.
* `FiniteTypeFoundations.FirstTerms.isGaussianAlong_tSeries`.
-/

noncomputable section

namespace FiniteTypeFoundations.FirstTerms

open StrandChord Jacobi DiagramSpace LMOExamples
open scoped Matrix

/-- The inverses of the series `U±` begin with the empty diagram. -/
theorem component_zero_inverse_unknotFactor (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1) (ε : ℤ) :
    GradedCompletion.component _ 0 (Ring.inverse (unknotFactor Φ ε)) = 1 := by
  have h : GradedCompletion.component _ 0 (unknotFactor Φ ε) = 1 :=
    LMOExamples.component_zero_unknotIntegral Φ h0 ε
  have e := congrArg (GradedCompletion.component _ 0)
    (Ring.mul_inverse_cancel _ (GradedCompletion.isUnit_of_component_zero_eq_one _ h))
  rwa [GradedCompletion.component_zero_mul, h, one_mul, GradedCompletion.component_zero_one] at e

/-- The unit series begins with the empty diagram. -/
theorem component_zero_bchOpen : GradedCompletion.component _ 0 bchOpen = 1 := by
  have h := BCHLowDegree.component_zero
  rw [bchOpen, component_ofOpenSeries]
  change ofOpenSpace _ (GradedCompletion.component (TangleSpace.degreePart ℚ (colourKinds 3)) 0 bchSeries) = 1
  rw [h, show (1 : TangleSpace ℚ (colourKinds 3)) =
    TangleSpace.of ℚ _ (TangleDiagram.empty _) from rfl]
  erw [ofOpenSpace_of]
  have : IsEmpty (TangleDiagram.empty (Colour 3)).V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (TangleDiagram.empty (Colour 3)).L := inferInstanceAs (IsEmpty Empty)
  exact FiniteTypeFoundations.SmallPairings.of_eq_one _ _

/-- The clasp begins with the empty diagram. -/
theorem component_zero_claspSeries (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1) :
    GradedCompletion.component _ 0 (claspSeries Φ) = 1 := by
  rw [claspSeries, JacobiSeries.recolour, GradedCompletion.component_map]
  erw [component_zero_openSeries]
  · exact map_one _
  rw [QTangleDecomposition.integralNu, completedChordsToJacobi_apply, LMOExamples.component_zero_withNu _ Φ h0]
  rfl

/-- **`T(x₊, x₋)` begins with the empty diagram.** -/
theorem component_zero_tSeries (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1) :
    GradedCompletion.component _ 0 (tSeries Φ) = 1 := by
  have hinv := component_zero_inverse_unknotFactor Φ h0
  have hp : GradedCompletion.component _ 0 (JacobiSeries.pairing ℚ ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) Empty
      (Fin 2) bchPair (claspSeries Φ)) = 1 := by
    rw [JacobiSeries.component_pairing]
    simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_one]
    rw [component_zero_claspSeries Φ h0, bchPair, GradedCompletion.component_zero_mul,
      JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.recolour,
      GradedCompletion.component_map, component_zero_bchOpen,
      map_one (DiagramSpace.recolour ℚ _), map_one (DiagramSpace.recolour ℚ _), one_mul,
      SmallPairings.pairing_one_one, DiagramSpace.one_def, DiagramSpace.degreeProj_of,
      if_pos (by simp)]
  rw [tSeries, GradedCompletion.component_zero_mul, JacobiSeries.recolour,
    GradedCompletion.component_map, GradedCompletion.component_zero_mul, hinv, hinv, one_mul,
    map_one (DiagramSpace.recolour ℚ _), one_mul, component_zero_gaussianIntegralAlong]
  rw [JacobiSeries.recolour, GradedCompletion.component_map, hp,
    map_one (DiagramSpace.recolour ℚ _)]

/-- **Every value of the Kontsevich–LMO invariant begins with the empty diagram.** -/
theorem component_zero_of_isSurgeryValue {g f k : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)} {Lk : Matrix (Fin k) (Fin k) ℤ}
    {z : JacobiSeries ℚ (ArcIndex g f)} (hz : IsSurgeryValue Φ D Lk z) :
    GradedCompletion.component _ 0 z = 1 := by
  obtain ⟨-, G, hG, -, rfl⟩ := hz
  have hG0 : G.1 0 ∈ Submodule.span ℚ {TangleSpace.of ℚ (fun _ => SiteKind.asterisk)
      (TangleDiagram.empty (ArcIndex g f ⊕ Fin k))} := by
    refine (Submodule.span_le.2 ?_) (G.2 0)
    rintro - ⟨E, hE, rfl⟩
    refine Submodule.subset_span (Set.mem_singleton_iff.2 ?_)
    obtain ⟨r, hr⟩ := DiagramSpace.even_card_vertices E.graph
    rw [TangleDiagram.degree] at hE
    have : IsEmpty E.V := Fintype.card_eq_zero_iff.1 (by omega)
    have : IsEmpty E.L := Fintype.card_eq_zero_iff.1 (by omega)
    refine TangleSpace.of_iso ⟨Equiv.equivOfIsEmpty Empty E.V, Equiv.equivOfIsEmpty Empty E.L,
      Jacobi.Diagram.ext fun a => ?_, fun x => ?_⟩
    · rcases a with ⟨v, -⟩ | l
      · exact isEmptyElim v
      · exact isEmptyElim l
    · have hx : E.legs x = [] := List.eq_nil_iff_forall_not_mem.2 fun l => isEmptyElim l
      rw [hx]
      exact List.Perm.refl _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hG0
  have h := hG 0
  rw [← hc, map_smul, symmetrizeClose_of _ _ fun _ => Nat.zero_le _, QTangleDecomposition.integralNu,
    completedChordsToJacobi_apply, LMOExamples.component_zero_withNu _ Φ h0] at h
  have he := isSymmetrizedLift_emptySeries D.closed 0
  rw [completedChordsToJacobi_apply, GradedCompletion.component_zero_one,
    show (emptySeries _).1 0 = TangleSpace.of ℚ _ (TangleDiagram.empty _) from rfl,
    symmetrizeClose_of _ _ fun _ => Nat.zero_le _] at he
  rw [← he] at h
  obtain rfl : c = 1 := by
    have := congrArg (TangleSpace.vertexFree ℚ _ 0) h
    simpa [TangleSpace.vertexFree_of, TangleDiagram.empty] using this
  have hinv := component_zero_inverse_unknotFactor Φ h0
  have hpow : ∀ (ε : ℤ) (n : ℕ),
      GradedCompletion.component _ 0 (Ring.inverse (unknotFactor Φ ε) ^ n) = 1 := fun ε n => by
    induction n with
    | zero => rw [pow_zero]; exact GradedCompletion.component_zero_one
    | succ n ih => rw [pow_succ, GradedCompletion.component_zero_mul, ih, hinv, mul_one]
  rw [GradedCompletion.component_zero_mul, JacobiSeries.recolour, GradedCompletion.component_map,
    signatureFactor, GradedCompletion.component_zero_mul, hpow, hpow, one_mul, map_one (DiagramSpace.recolour ℚ _),
    one_mul, component_zero_gaussianIntegralAlong]
  rw [component_ofOpenSeries, ← hc, one_smul, ofOpenSpace_of]
  have : IsEmpty (TangleDiagram.empty (ArcIndex g f ⊕ Fin k)).V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (TangleDiagram.empty (ArcIndex g f ⊕ Fin k)).L := inferInstanceAs (IsEmpty Empty)
  exact FiniteTypeFoundations.SmallPairings.of_eq_one _ _

/-- **The struts of `T(x₊, x₋)` are those of the identity**: `T` is the exponential of the strut
from `x₊` to `x₋` times a series without struts. -/
theorem isGaussianAlong_tSeries {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) :
    IsGaussianAlong (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)
      (JacobiSeries.recolour ℚ (Sum.inr ∘ Sum.elim (fun _ => 0) fun _ => 1) (tSeries Φ) :
        JacobiSeries ℚ (Empty ⊕ Fin 2)) := by
  have hQ := TKernel.isGaussianAlong_claspSeries hA hG
  let e : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := Sum.elim (Sum.elim Sum.inr fun _ => Sum.inl 1) fun _ => Sum.inl 0
      invFun := Sum.elim ![Sum.inr 0, Sum.inl (Sum.inr 0)] fun r => Sum.inl (Sum.inl r)
      left_inv := by decide
      right_inv := by decide }
  have hsub : (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℚ) 1 (1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ
      TKernel.claspMatrix).submatrix e e = TKernel.kernelMatrix TKernel.claspMatrix := by
    ext a b
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
      simp [e, TKernel.kernelMatrix, TKernel.minusStruts, TKernel.plusStruts, Matrix.one_apply,
        eq_comm]
  have h := isGaussianAlong_schur (IsGaussianAlong.recolour
    (id : Empty → Empty) e (by rw [hsub]; exact TKernel.isGaussianAlong_kernel hQ))
  have hinv : TKernel.claspMatrix⁻¹ = TKernel.claspMatrix := Matrix.inv_eq_right_inv (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [TKernel.claspMatrix])
  have hm : (0 : Matrix (Fin 2) (Fin 2) ℚ) - 1 * TKernel.claspMatrix⁻¹ *
      (1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ = !![0, 1; 1, 0] := by
    rw [hinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, TKernel.claspMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hm] at h
  have hg := gaussianIntegralAlong_recolour
    (Sum.elim (Sum.elim Sum.inl fun _ => Sum.inr 1) fun _ => Sum.inr 0 :
      (Empty ⊕ Fin 1) ⊕ Fin 1 → Empty ⊕ Fin 2) (Equiv.refl (Fin 2))
    (show IsGaussianAlong (TKernel.claspMatrix.submatrix (Equiv.refl _) (Equiv.refl _))
      (JacobiSeries.recolour ℚ MiddleIntegral.integratedColours (TKernel.kernel Φ)) by
      rw [Equiv.coe_refl, Matrix.submatrix_id_id]
      exact TKernel.isGaussianAlong_kernel_integratedColours hQ)
  rw [Equiv.coe_refl, Matrix.submatrix_id_id, JacobiSeries.recolour_recolour_apply] at hg
  rw [JacobiSeries.recolour_recolour_apply] at h
  rw [TKernel.tSeries_eq_integral hQ rfl, JacobiSeries.recolour_recolour_apply]
  refine (congrArg (IsGaussianAlong _) ?_).mp h
  refine Eq.trans ?_ (hg.trans (congrArg (fun u => JacobiSeries.recolour ℚ u _) ?_))
  · refine congrArg (fun u => gaussianIntegralAlong _ (JacobiSeries.recolour ℚ u (TKernel.kernel Φ)))
      (funext fun x => ?_)
    rcases x with x | (x | x) | x <;> rfl
  · funext x
    rcases x with (x | x) | x
    · exact x.elim
    all_goals rfl

end FiniteTypeFoundations.FirstTerms

end
