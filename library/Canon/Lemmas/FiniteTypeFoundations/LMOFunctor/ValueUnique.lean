import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.LinkInvariance
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CanonicalLift
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CompositeIntegrand

/-!
# The value computed from one diagram

A diagram has at most one Kontsevich–LMO value, which depends only on the series of the diagram.
If the chords in degree one read a symmetric block matrix whose block of the link is invertible,
it has one; if moreover the Schur complement vanishes on the top arcs, the value is
top-substantial.

## Main results

* `FiniteTypeFoundations.IsSurgeryValue.eq`, `IsSurgeryValue.of_eq`.
* `FiniteTypeFoundations.isGaussianAlong_lowerColours`, `isGaussianAlong_upperColours`.
* `FiniteTypeFoundations.exists_isSurgeryValue`.
-/

noncomputable section

namespace FiniteTypeFoundations

open CompositeKernel Jacobi Matrix StrandChord

variable {g f k : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}
  {D D' : QTangleDecomposition (ArcIndex g f ⊕ Fin k)} {Lk : Matrix (Fin k) (Fin k) ℤ}
  {z z' : JacobiSeries ℚ (ArcIndex g f)}

/-- **A diagram has at most one value**, whatever the representative of `χ⁻¹`. -/
theorem IsSurgeryValue.eq (hc : D.closed = Sum.isRight)
    (h : IsSurgeryValue Φ D Lk z) (h' : IsSurgeryValue Φ D Lk z') : z = z' := by
  obtain ⟨hdet, G, hG, hgG, rfl⟩ := h
  obtain ⟨-, G', hG', hgG', rfl⟩ := h'
  refine congrArg (_ * ·) (gaussianIntegralAlong_eq_of_symmetrizeClose_eq hdet hgG hgG' fun d => ?_)
  have hd := (hG d).trans (hG' d).symm
  rwa [hc] at hd

/-- The value depends only on the series of the diagram. -/
theorem IsSurgeryValue.of_eq (hc : D'.closed = D.closed)
    (he : completedChordsToJacobi ℚ D.closed
        (D.withNu Φ fun x => D.numMinima x + if Sum.isRight x then 1 else 0) =
      completedChordsToJacobi ℚ D.closed
        (D'.withNu Φ fun x => D'.numMinima x + if Sum.isRight x then 1 else 0))
    (h : IsSurgeryValue Φ D Lk z) : IsSurgeryValue Φ D' Lk z := by
  obtain ⟨hdet, G, hG, hgG, rfl⟩ := h
  refine ⟨hdet, G, ?_, hgG, rfl⟩
  rw [QTangleDecomposition.integralNu, hc, ← he]
  exact hG

/-- The colours of a lower part as components. -/
def lowerEquiv (g f : ℕ) (K : Type) : ArcIndex g f ⊕ K ≃ Fin f ⊕ (K ⊕ Fin g) where
  toFun := lowerColours
  invFun := Sum.elim (Sum.inl ∘ Sum.inr) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))
  left_inv := by rintro ((i | i) | a) <;> rfl
  right_inv := by rintro (i | a | i) <;> rfl

/-- The colours of an upper part as components. -/
def upperEquiv (h g : ℕ) (J : Type) : ArcIndex h g ⊕ J ≃ Fin h ⊕ (J ⊕ Fin g) where
  toFun := upperColours
  invFun := Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))
  left_inv := by rintro ((i | i) | a) <;> rfl
  right_inv := by rintro (i | a | i) <;> rfl

section lift

variable {a : CompletedChordAlgebra ℚ (ArcIndex g f ⊕ Fin k)}
  (hZ : CompletedChordAlgebra.IsComulSquare ℚ a)
  {U : Matrix (ArcIndex g f) (ArcIndex g f) ℚ} {C : Matrix (ArcIndex g f) (Fin k) ℚ}
  (hU : U.IsSymm) (hLk : Lk.IsSymm) (closed : ArcIndex g f ⊕ Fin k → Bool)
  (h1 : ∀ x y, TangleSpace.chordCount ℚ (skeletonKinds closed) x y
    ((completedChordsToJacobi ℚ closed a).1 1) =
      (if x = y then (1 / 2 : ℚ) else 1) * fromBlocks U C Cᵀ (Lk.map (↑)) x y)
include hZ hU hLk h1

/-- The lift is Gaussian along the link. -/
theorem isGaussianAlong_link :
    IsGaussianAlong (Lk.map ((↑) : ℤ → ℚ))
      (ofOpenSeries (ArcIndex g f ⊕ Fin k) (canonicalLift a)) := by
  have h := isGaussianAlong_canonicalLift_part hZ
    (hU.fromBlocks rfl (hLk.map _)) closed h1 (Equiv.refl _)
  rwa [Equiv.refl_symm, Equiv.coe_refl, submatrix_id_id, toBlocks_fromBlocks₂₂,
    JacobiSeries.recolour_id_apply] at h

/-- The lift is Gaussian along the link and the top arcs. -/
theorem isGaussianAlong_lowerColours :
    IsGaussianAlong
      (fromBlocks (Lk.map ((↑) : ℤ → ℚ)) (Cᵀ.submatrix id Sum.inl)
        (Cᵀ.submatrix id Sum.inl)ᵀ (U.submatrix Sum.inl Sum.inl))
      (JacobiSeries.recolour ℚ lowerColours (ofOpenSeries _ (canonicalLift a))) := by
  refine (congrArg (fun M => IsGaussianAlong M _) ?_).mp
    (isGaussianAlong_canonicalLift_part hZ (hU.fromBlocks rfl (hLk.map _))
      closed h1 (lowerEquiv g f (Fin k)))
  ext (x | x) (y | y) <;> rfl

/-- The lift is Gaussian along the link and the bottom arcs. -/
theorem isGaussianAlong_upperColours :
    IsGaussianAlong
      (fromBlocks (Lk.map ((↑) : ℤ → ℚ)) (Cᵀ.submatrix id Sum.inr)
        (Cᵀ.submatrix id Sum.inr)ᵀ (U.submatrix Sum.inr Sum.inr))
      (JacobiSeries.recolour ℚ upperColours (ofOpenSeries _ (canonicalLift a))) := by
  refine (congrArg (fun M => IsGaussianAlong M _) ?_).mp
    (isGaussianAlong_canonicalLift_part hZ (hU.fromBlocks rfl (hLk.map _))
      closed h1 (upperEquiv g f (Fin k)))
  ext (x | x) (y | y) <;> rfl

/-- The integral along the link has no strut between top arcs if the Schur complement has none. -/
theorem gaussianIntegralAlong_mem_topSubstantial
    (htop : ∀ i j, (U - C * (Lk.map ((↑) : ℤ → ℚ))⁻¹ * Cᵀ) (Sum.inl i) (Sum.inl j) = 0) :
    gaussianIntegralAlong (Lk.map ((↑) : ℤ → ℚ)) (ofOpenSeries _ (canonicalLift a)) ∈
      topSubstantial ℚ g f := by
  have hM := isGaussianAlong_lowerColours hZ hU hLk closed h1
  have h0 : U.submatrix Sum.inl Sum.inl - (Cᵀ.submatrix id Sum.inl)ᵀ *
      (Lk.map ((↑) : ℤ → ℚ))⁻¹ * Cᵀ.submatrix id Sum.inl = 0 := by
    ext i j
    simpa [Matrix.mul_apply] using htop i j
  have hG := isGaussianAlong_zero_iff.mp (h0 ▸ CompositeIntegral.isGaussianAlong_integral hM)
  have hl := CompositeIntegral.isGaussianAlong_linkColours hM
  have hr := gaussianIntegralAlong_recolour (L := Lk.map ((↑) : ℤ → ℚ))
    (Sum.swap : Fin f ⊕ Fin g → ArcIndex g f) (Equiv.refl (Fin k))
    (by rw [Equiv.coe_refl, submatrix_id_id]; exact hl)
  rw [Equiv.coe_refl, submatrix_id_id, JacobiSeries.recolour_recolour_apply,
    JacobiSeries.recolour_recolour_apply,
    show (Sum.map Sum.swap id ∘ CompositeIntegral.linkColours) ∘ lowerColours = id from
      funext fun x => by rcases x with (i | i) | b <;> rfl,
    JacobiSeries.recolour_id_apply] at hr
  rw [hr]
  refine JacobiSeries.recolour_mem_substantial _ ?_ hG
  rintro (i | i) ⟨x, hx⟩ <;> simp at hx ⊢

end lift

/-- A scalar series times a top-substantial one is top-substantial. -/
theorem recolour_elim_mul_mem_topSubstantial (c : JacobiSeries ℚ Empty)
    {u : JacobiSeries ℚ (ArcIndex g f)} (hu : u ∈ topSubstantial ℚ g f) :
    JacobiSeries.recolour ℚ Empty.elim c * u ∈ topSubstantial ℚ g f :=
  JacobiSeries.mul_mem_substantial
    (JacobiSeries.recolour_mem_substantial (T := ∅) _ (fun x => x.elim)
      (JacobiSeries.mem_substantial.mpr fun _ => DiagramSpace.mem_substantialPart_empty _)) hu

/-- **A value exists and is top-substantial**, when the chords in degree one read linking numbers
whose Schur complement vanishes on the top arcs. -/
theorem exists_isSurgeryValue (hΦ : IsGroupLike Φ)
    {U : Matrix (ArcIndex g f) (ArcIndex g f) ℚ} {C : Matrix (ArcIndex g f) (Fin k) ℚ}
    (hU : U.IsSymm) (hLk : Lk.IsSymm) (hdet : (Lk.map ((↑) : ℤ → ℚ)).det ≠ 0)
    (h1 : ∀ x y, TangleSpace.chordCount ℚ (skeletonKinds D.closed) x y
      ((D.integralNu Φ Sum.isRight).1 1) =
        (if x = y then (1 / 2 : ℚ) else 1) * fromBlocks U C Cᵀ (Lk.map (↑)) x y)
    (htop : ∀ i j, (U - C * (Lk.map ((↑) : ℤ → ℚ))⁻¹ * Cᵀ) (Sum.inl i) (Sum.inl j) = 0) :
    ∃ z : TsA ℚ g f, IsSurgeryValue Φ D Lk z.1 := by
  have hZ := D.isComulSquare_withNu hΦ.component_zero hΦ.comul_component
    fun x => D.numMinima x + if Sum.isRight x then 1 else 0
  exact ⟨⟨_, recolour_elim_mul_mem_topSubstantial _
      (gaussianIntegralAlong_mem_topSubstantial hZ hU hLk D.closed h1 htop)⟩,
    hdet, _, isSymmetrizedLift_canonicalLift _ _,
    isGaussianAlong_link hZ hU hLk D.closed h1, rfl⟩

end FiniteTypeFoundations

end
