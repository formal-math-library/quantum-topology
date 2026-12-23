import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianPairingBoth
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianProduct
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.MiddleIntegral

/-!
# The integral along the surgery link of a composite

The surgery link of a composite consists of the links `K`, `J` of the two parts and of the middle
`R`. Integrating along all three is integrating each part along its own link, pairing the two
integrals with the kernel of the middle, and integrating along the middle.

## Main definitions and results

* `CompositeIntegral.matrix`, `CompositeIntegral.integrand`.
* `CompositeIntegral.gaussianIntegralAlong_integrand`: the theorem.
-/

open Matrix

noncomputable section

namespace FiniteTypeFoundations

namespace CompositeIntegral

open Jacobi

variable {C D E R G H K J : Type} [Fintype R] [Fintype G] [Fintype H] [Fintype K] [Fintype J]

/-- The matrix along the middle and the two links. -/
def matrix (L : Matrix R R ℚ) (B₁ : Matrix R G ℚ) (B₂ : Matrix R H ℚ) (LK : Matrix K K ℚ)
    (BK : Matrix K G ℚ) (UM : Matrix G G ℚ) (LJ : Matrix J J ℚ) (BJ : Matrix J H ℚ)
    (UN : Matrix H H ℚ) : Matrix (R ⊕ (K ⊕ J)) (R ⊕ (K ⊕ J)) ℚ :=
  pairBothMatrix L (fromCols B₁ B₂) (fromBlocks LK 0 0 LJ) (fromBlocks BK 0 0 BJ)
    (fromBlocks UM 0 0 UN)

/-- The series of the two parts as one, with the links and the glued colours to be integrated. -/
def parts (GM : JacobiSeries ℚ (D ⊕ (K ⊕ G))) (GN : JacobiSeries ℚ (E ⊕ (J ⊕ H))) :
    JacobiSeries ℚ ((D ⊕ E) ⊕ ((K ⊕ J) ⊕ (G ⊕ H))) :=
  JacobiSeries.recolour ℚ (Sum.map id (Equiv.sumSumSumComm K G J H))
    (JacobiSeries.recolour ℚ (Sum.map Sum.inl Sum.inl) GM *
      JacobiSeries.recolour ℚ (Sum.map Sum.inr Sum.inr) GN)

/-- The pairing of the kernel with the series of the two parts, before integration. -/
def integrand (A : JacobiSeries ℚ (C ⊕ ((R ⊕ G) ⊕ H))) (GM : JacobiSeries ℚ (D ⊕ (K ⊕ G)))
    (GN : JacobiSeries ℚ (E ⊕ (J ⊕ H))) :
    JacobiSeries ℚ ((C ⊕ (D ⊕ E)) ⊕ (R ⊕ (K ⊕ J))) :=
  pairBoth (JacobiSeries.recolour ℚ (Sum.map id (Equiv.sumAssoc R G H)) A) (parts GM GN)

/-- The colours of a part with those of its link to be integrated. -/
def linkColours : D ⊕ (K ⊕ G) → (D ⊕ G) ⊕ K :=
  Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))

variable {L : Matrix R R ℚ} {B₁ : Matrix R G ℚ} {B₂ : Matrix R H ℚ} {LK : Matrix K K ℚ}
  {BK : Matrix K G ℚ} {UM : Matrix G G ℚ} {LJ : Matrix J J ℚ} {BJ : Matrix J H ℚ}
  {UN : Matrix H H ℚ} {A : JacobiSeries ℚ (C ⊕ ((R ⊕ G) ⊕ H))}
  {GM : JacobiSeries ℚ (D ⊕ (K ⊕ G))} {GN : JacobiSeries ℚ (E ⊕ (J ⊕ H))}

/-- The series of the two parts are Gaussian along the links and the glued colours. -/
theorem isGaussianAlong_parts (hM : IsGaussianAlong (fromBlocks LK BK BKᵀ UM) GM)
    (hN : IsGaussianAlong (fromBlocks LJ BJ BJᵀ UN) GN) :
    IsGaussianAlong (fromBlocks (fromBlocks LK 0 0 LJ) (fromBlocks BK 0 0 BJ)
      (fromBlocks BK 0 0 BJ)ᵀ (fromBlocks UM 0 0 UN)) (parts GM GN) := by
  refine IsGaussianAlong.recolour id (Equiv.sumSumSumComm K G J H) ?_
  have h : (fromBlocks (fromBlocks LK 0 0 LJ) (fromBlocks BK 0 0 BJ)
      (fromBlocks BK 0 0 BJ)ᵀ (fromBlocks UM 0 0 UN)).submatrix
        (Equiv.sumSumSumComm K G J H) (Equiv.sumSumSumComm K G J H) =
      fromBlocks (fromBlocks LK BK BKᵀ UM) 0 0 (fromBlocks LJ BJ BJᵀ UN) := by
    ext a b
    rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;> simp
  rw [h]
  exact IsGaussianAlong.mul _ _ hM hN

variable [DecidableEq K] [DecidableEq G]

omit [DecidableEq K] [DecidableEq G] in
/-- A part is Gaussian along its link. -/
theorem isGaussianAlong_linkColours (hM : IsGaussianAlong (fromBlocks LK BK BKᵀ UM) GM) :
    IsGaussianAlong LK (JacobiSeries.recolour ℚ linkColours GM) := by
  rw [linkColours, ← recolour_sumAssoc_sumComm]
  exact isGaussianAlong_block hM.swap

/-- The integral of a part along its link is Gaussian with the Schur complement. -/
theorem isGaussianAlong_integral [Fintype D]
    (hM : IsGaussianAlong (fromBlocks LK BK BKᵀ UM) GM) :
    IsGaussianAlong (UM - BKᵀ * LK⁻¹ * BK)
      (gaussianIntegralAlong LK (JacobiSeries.recolour ℚ linkColours GM)) := by
  rw [linkColours, ← recolour_sumAssoc_sumComm]
  have h := isGaussianAlong_schur hM.swap
  rwa [transpose_transpose] at h

variable [DecidableEq R] [DecidableEq H] [DecidableEq J] [Fintype C] [Fintype D] [Fintype E]

/-- **The integral along the link of a composite** is the integral along the middle of the
pairing of the kernel with the integrals of the two parts. -/
theorem gaussianIntegralAlong_integrand
    (hA : IsGaussianAlong (fromBlocks (fromBlocks L B₁ B₁ᵀ 0) (fromRows B₂ 0)
      (fromRows B₂ (0 : Matrix G H ℚ))ᵀ 0) A)
    (hM : IsGaussianAlong (fromBlocks LK BK BKᵀ UM) GM)
    (hN : IsGaussianAlong (fromBlocks LJ BJ BJᵀ UN) GN)
    (hL : L.det ≠ 0) (hB : B₂ᵀ * L⁻¹ * B₂ = 0) (hK : LK.det ≠ 0) (hJ : LJ.det ≠ 0)
    (hUM : UM - BKᵀ * LK⁻¹ * BK = 0) :
    IsGaussianAlong (matrix L B₁ B₂ LK BK UM LJ BJ UN) (integrand A GM GN) ∧
      (matrix L B₁ B₂ LK BK UM LJ BJ UN).det ≠ 0 ∧
      gaussianIntegralAlong (matrix L B₁ B₂ LK BK UM LJ BJ UN) (integrand A GM GN) =
        gaussianIntegralAlong (L + B₂ * (UN - BJᵀ * LJ⁻¹ * BJ) * B₂ᵀ)
          (MiddleIntegral.integrand A
            (gaussianIntegralAlong LK (JacobiSeries.recolour ℚ linkColours GM))
            (gaussianIntegralAlong LJ (JacobiSeries.recolour ℚ linkColours GN))) := by
  set x := JacobiSeries.recolour ℚ (Sum.map id (Equiv.sumAssoc R G H)) A with hx
  have hsub : (fromBlocks L (fromCols B₁ B₂) (fromCols B₁ B₂)ᵀ
      (0 : Matrix (G ⊕ H) (G ⊕ H) ℚ)).submatrix (Equiv.sumAssoc R G H) (Equiv.sumAssoc R G H) =
      fromBlocks (fromBlocks L B₁ B₁ᵀ 0) (fromRows B₂ 0) (fromRows B₂ (0 : Matrix G H ℚ))ᵀ 0 := by
    ext a b
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> simp
  have hxg : IsGaussianAlong (fromBlocks L (fromCols B₁ B₂) (fromCols B₁ B₂)ᵀ 0) x :=
    IsGaussianAlong.recolour id (Equiv.sumAssoc R G H) (by rw [hsub]; exact hA)
  have hy := isGaussianAlong_parts hM hN
  have hMdet : (fromBlocks LK 0 0 LJ).det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁]
    exact mul_ne_zero hK hJ
  have hQ : fromBlocks UM 0 0 UN - (fromBlocks BK 0 0 BJ)ᵀ * (fromBlocks LK 0 0 LJ)⁻¹ *
      fromBlocks BK 0 0 BJ = fromBlocks 0 0 0 (UN - BJᵀ * LJ⁻¹ * BJ) := by
    have hinv : (fromBlocks LK 0 0 LJ)⁻¹ = fromBlocks LK⁻¹ 0 0 LJ⁻¹ := by
      refine inv_eq_right_inv ?_
      simp [fromBlocks_multiply, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hK),
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ)]
    rw [hinv, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg,
      fromBlocks_neg, fromBlocks_add]
    simp [← sub_eq_add_neg, hUM]
  have hσ : L + fromCols B₁ B₂ * (fromBlocks UM 0 0 UN - (fromBlocks BK 0 0 BJ)ᵀ *
      (fromBlocks LK 0 0 LJ)⁻¹ * fromBlocks BK 0 0 BJ) * (fromCols B₁ B₂)ᵀ =
      L + B₂ * (UN - BJᵀ * LJ⁻¹ * BJ) * B₂ᵀ := by
    rw [hQ, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]
    simp
  have hz : gaussianIntegralAlong LK (JacobiSeries.recolour ℚ linkColours GM) ∈
      JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
    isGaussianAlong_zero_iff.mp (hUM ▸ isGaussianAlong_integral hM)
  have hw := isGaussianAlong_integral hN
  obtain ⟨-, hmid, -⟩ :=
    MiddleIntegral.gaussianIntegralAlong_integrand hA hw hL hB hz
  obtain ⟨hdet, hint⟩ := gaussianIntegralAlong_pairing_both hxg hy hMdet (by rw [hσ]; exact hmid)
  refine ⟨isGaussianAlong_pairBoth hxg hy, hdet, ?_⟩
  rw [hσ] at hint
  rw [matrix, integrand, hint]
  refine congrArg (gaussianIntegralAlong _) ?_
  have hparts : gaussianIntegralAlong (fromBlocks LK 0 0 LJ) (JacobiSeries.recolour ℚ
      (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) (parts GM GN)) =
      JacobiSeries.recolour ℚ (Sum.map Sum.inl Sum.inl)
          (gaussianIntegralAlong LK (JacobiSeries.recolour ℚ linkColours GM)) *
        JacobiSeries.recolour ℚ (Sum.map Sum.inr Sum.inr)
          (gaussianIntegralAlong LJ (JacobiSeries.recolour ℚ linkColours GN)) := by
    rw [← gaussianIntegralAlong_mul (C := (D ⊕ E) ⊕ (G ⊕ H)) _ _
      (isGaussianAlong_linkColours hM) (isGaussianAlong_linkColours hN) hK hJ]
    refine congrArg (gaussianIntegralAlong _) ?_
    simp only [parts, map_mul, JacobiSeries.recolour_recolour_apply]
    congr 2 <;>
      exact congrArg (JacobiSeries.recolour ℚ)
        (funext fun z => by rcases z with z | z | z <;> rfl)
  rw [hparts, MiddleIntegral.integrand]
  refine congrArg (fun q => JacobiSeries.recolour ℚ _ (JacobiSeries.pairing ℚ (C ⊕ R) (D ⊕ E)
    (G ⊕ H) q _)) ?_
  rw [hx, JacobiSeries.recolour_recolour_apply]
  refine congrArg (fun f => JacobiSeries.recolour ℚ f A) (funext fun z => ?_)
  rcases z with z | (z | z) | z <;> rfl

end CompositeIntegral

end FiniteTypeFoundations

end
