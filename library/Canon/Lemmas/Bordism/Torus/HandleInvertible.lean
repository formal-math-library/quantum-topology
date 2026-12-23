import Canon.Lemmas.Bordism.Torus.HandleSide
import Canon.Lemmas.Bordism.Torus.ProductCuts

/-!
# Invertible handles at each index

In the coordinates `ℝ^j × (ℝ × ℝ^l)` of a critical point with both signs the solid torus is the
region of an invertible handle, its product side being invertible.  When all signs agree a ball
beyond the window of the slab is one, its side being empty.

## Main definitions

* `HigherBord.TorusHandle.ballRegion`: the function of the ball.

## Main results

* `HigherBord.TorusHandle.invVert_cell_torusHandle`,
  `HigherBord.TorusHandle.invVert_cell_ballHandle`: the handles are invertible.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

noncomputable section

namespace HigherBord.TorusHandle

variable {i m l : ℕ} {σ : ℝ}

/-- The times of the side `r` of a handle. -/
def sideTimes (r : Fin 2) : IntSimplex 0 0 := handleCuts.select (𝟙 _) (SimplexCategory.δ r) 1

theorem select_handleCuts (r : Fin 2) :
    handleCuts.select (𝟙 _) (SimplexCategory.δ r) = Cuts.mk handleStrips (sideTimes r) := by
  refine Cuts.ext_ends ?_ ?_ <;> exact Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩

/-- The side on which `-σ t ≥ 1/2`. -/
def negSide (σ : ℝ) : Fin 2 := if σ = 1 then 1 else 0

theorem le_of_mem_negSide (hσ : σ = 1 ∨ σ = -1) {t : ℝ}
    (ht : t ∈ Icc ((sideTimes (negSide σ)).a 0 (ExtSimplex.vertex 0))
      ((sideTimes (negSide σ)).b 0 (ExtSimplex.vertex 0))) : 1 / 2 ≤ -σ * t := by
  rcases hσ with rfl | rfl
  · rw [negSide, if_pos rfl] at ht
    obtain ⟨-, h₂⟩ : (-1 : ℝ) ≤ t ∧ t ≤ -(1 / 2) := ht
    linarith
  · rw [negSide, if_neg (by norm_num)] at ht
    obtain ⟨h₁, -⟩ : (1 / 2 : ℝ) ≤ t ∧ t ≤ 1 := ht
    linarith

/-- The coordinates of the solid torus round the pole. -/
def torusCoordEquiv (i m : ℕ) :
    (EuclideanSpace ℝ (Fin (i + 1)) × (ℝ × EuclideanSpace ℝ (Fin (m + 1)))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (i + 1)) × (ℝ × ℝ × EuclideanSpace ℝ (Fin m)) :=
  (ContinuousLinearEquiv.refl ℝ _).prodCongr
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (headTail m))

theorem torusRegion_eq :
    (torusRegion (i := i) (m := m)) = handleG ∘ torusCoordEquiv i m := rfl

theorem poleQuadratic_eq (σ : ℝ) :
    poleQuadratic (j := i + 1) (l := m + 1) σ = handleQ σ ∘ torusCoordEquiv i m :=
  funext (poleQuadratic_eq_handleQ σ)

theorem lt_torusRegion (y : EuclideanSpace ℝ (Fin (i + 1)) × (ℝ × EuclideanSpace ℝ (Fin (m + 1)))) :
    -3 < torusRegion y :=
  lt_of_lt_of_le (by norm_num) (neg_half_le_handleG _)

theorem torusRegion_zero : torusRegion (i := i) (m := m) 0 = -(1 / 2) := by
  simp only [torusRegion, handleG, Prod.fst_zero, norm_zero, zero_smul]
  rw [flatHeight, Real.smoothTransition.zero_of_nonpos (by simp [ringHeight])]
  simp

theorem isCompact_torusHandle (hσ : σ = 1 ∨ σ = -1) :
    IsCompact {y : EuclideanSpace ℝ (Fin (i + 1)) × (ℝ × EuclideanSpace ℝ (Fin (m + 1))) |
      |poleQuadratic σ y| ≤ 1 ∧ torusRegion y ≤ 1} := by
  have h := (torusCoordEquiv i m).toHomeomorph.isCompact_preimage.2
    (isCompact_handleRegion (U := EuclideanSpace ℝ (Fin (i + 1)))
      (W := EuclideanSpace ℝ (Fin m)) (σ := σ) (by rcases hσ with rfl | rfl <;> norm_num))
  rw [torusRegion_eq, poleQuadratic_eq]
  exact h

theorem surjective_torusHandle (hσ : σ = 1 ∨ σ = -1)
    {y : EuclideanSpace ℝ (Fin (i + 1)) × (ℝ × EuclideanSpace ℝ (Fin (m + 1)))}
    (h : |torusRegion y| ≤ 1 / 4) :
    Surjective ((fderiv ℝ torusRegion y).prod (fderiv ℝ (poleQuadratic σ) y)) := by
  rw [torusRegion_eq, poleQuadratic_eq, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearEquiv.comp_right_fderiv]
  exact (surjective_handle (by rcases hσ with rfl | rfl <;> norm_num) h).comp
    (torusCoordEquiv i m).surjective

/-- The ball beyond the window. -/
def ballRegion (y : EuclideanSpace ℝ (Fin 0) × (ℝ × EuclideanSpace ℝ (Fin l))) : ℝ :=
  ‖y.1‖ ^ 2 + (y.2.1 ^ 2 + ‖y.2.2‖ ^ 2) - 2

theorem contDiff_ballRegion : ContDiff ℝ ∞ (ballRegion (l := l)) :=
  ((contDiff_fst.norm_sq ℝ).add
    ((contDiff_snd.fst.pow 2).add (contDiff_snd.snd.norm_sq ℝ))).sub contDiff_const

theorem poleQuadratic_eq_ballRegion
    (y : EuclideanSpace ℝ (Fin 0) × (ℝ × EuclideanSpace ℝ (Fin l))) :
    poleQuadratic σ y = σ * (ballRegion y + 2) := by
  rw [poleQuadratic, ballRegion, Subsingleton.elim y.1 0]
  simp

theorem lt_ballRegion (y : EuclideanSpace ℝ (Fin 0) × (ℝ × EuclideanSpace ℝ (Fin l))) :
    -3 < ballRegion y := by
  unfold ballRegion
  nlinarith [sq_nonneg ‖y.1‖, sq_nonneg y.2.1, sq_nonneg ‖y.2.2‖]

theorem ballRegion_zero : ballRegion (l := l) 0 = -2 := by simp [ballRegion]

theorem isCompact_ballHandle :
    IsCompact {y : EuclideanSpace ℝ (Fin 0) × (ℝ × EuclideanSpace ℝ (Fin l)) |
      |poleQuadratic σ y| ≤ 1 ∧ ballRegion y ≤ 1} := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 0) × (ℝ × EuclideanSpace ℝ (Fin l)))
    2).of_isClosed_subset ((isClosed_le (contDiff_poleQuadratic σ).continuous.abs
      continuous_const).inter (isClosed_le contDiff_ballRegion.continuous continuous_const)) ?_
  rintro y ⟨-, hy⟩
  simp only [ballRegion] at hy
  rw [mem_closedBall_zero_iff, norm_prod_le_iff, norm_prod_le_iff, Real.norm_eq_abs]
  refine ⟨?_, abs_le_of_sq_le_sq ?_ zero_le_two, ?_⟩ <;>
    nlinarith [sq_nonneg ‖y.1‖, sq_nonneg y.2.1, sq_nonneg ‖y.2.2‖, norm_nonneg y.1,
      norm_nonneg y.2.2]

theorem surjective_ballHandle (hσ : σ = 1 ∨ σ = -1)
    {y : EuclideanSpace ℝ (Fin 0) × (ℝ × EuclideanSpace ℝ (Fin l))}
    (hQ : |poleQuadratic σ y| ≤ 1) (h : |ballRegion y| ≤ 1 / 4) :
    Surjective ((fderiv ℝ ballRegion y).prod (fderiv ℝ (poleQuadratic σ) y)) := by
  rw [poleQuadratic_eq_ballRegion, abs_le] at hQ
  rw [abs_le] at h
  exfalso
  rcases hσ with rfl | rfl <;> linarith

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **The solid torus handle is invertible.** -/
theorem invVert_cell_torusHandle (hC : IsSymmetricMonoidalComplete C) (hσ : σ = 1 ∨ σ = -1)
    (hn : n = i + m + 3)
    (hP : ∀ (ι : Type) [Fintype ι] (a : ι → ℕ), ∑ k, a k = i + m + 2 →
      Torus.ClosedInvertible Z a)
    (hM : Torus.MiddleInvertible Z (sideDims i) (m + 1))
    (M : StructuredSubset F E n
      (EuclideanSpace ℝ (Fin (i + 1)) × (ℝ × EuclideanSpace ℝ (Fin (m + 1)))))
    (hM' : M.carrier = univ)
    (h : M.Fits (fun y => ![torusRegion y, poleQuadratic σ y]) handleCuts) :
    InvVert C Z (M.cell _ (contDiff_pair contDiff_torusRegion (contDiff_poleQuadratic σ)) _ h) := by
  refine invVert_cell_poleRegion hC (show n = (i + 1) + (m + 1) + 1 by omega)
    (fun ι _ a ha => hP ι a (by omega)) hσ contDiff_torusRegion lt_torusRegion
    (by rw [torusRegion_zero]; norm_num) (isCompact_torusHandle hσ)
    (fun y _ hy => surjective_torusHandle hσ hy) (negSide σ) (fun N hN hN' => ?_) M hM' h
  have hsel := hN'.select (𝟙 _) (SimplexCategory.δ (negSide σ))
  have hmk : N.Fits (fun y => ![torusRegion y, poleQuadratic σ y])
      (Cuts.mk handleStrips (sideTimes (negSide σ))) := select_handleCuts (negSide σ) ▸ hsel
  rw [Cell.vertFace, N.reindex_cell _ hN', N.cell_congr hsel hmk rfl (select_handleCuts _)]
  exact invHor_cell_torusSide hC hσ hn
    (hP _ _ (by simp [Torus.withCircles, sideDims]; omega)) hM hN
    (fun t ht => le_of_mem_negSide hσ ht) hmk

/-- **The ball handle is invertible.** -/
theorem invVert_cell_ballHandle (hC : IsSymmetricMonoidalComplete C) (hσ : σ = 1 ∨ σ = -1)
    (hn : n = l + 1)
    (hP : ∀ (ι : Type) [Fintype ι] (a : ι → ℕ), ∑ k, a k = l → Torus.ClosedInvertible Z a)
    (M : StructuredSubset F E n (EuclideanSpace ℝ (Fin 0) × (ℝ × EuclideanSpace ℝ (Fin l))))
    (hM' : M.carrier = univ)
    (h : M.Fits (fun y => ![ballRegion y, poleQuadratic σ y]) handleCuts) :
    InvVert C Z (M.cell _ (contDiff_pair contDiff_ballRegion (contDiff_poleQuadratic σ)) _ h) := by
  refine invVert_cell_poleRegion hC (show n = 0 + l + 1 by omega)
    (fun ι _ a ha => hP ι a (by omega)) hσ contDiff_ballRegion lt_ballRegion
    (by rw [ballRegion_zero]; norm_num) isCompact_ballHandle
    (fun y hQ hy => surjective_ballHandle hσ hQ hy) (negSide σ) (fun N hN hN' => ?_) M hM' h
  rw [Cell.vertFace, N.reindex_cell _ hN']
  refine N.invHor_cell_of_forall_not_inBox hC _ _ fun y _ hy => ?_
  rw [select_handleCuts] at hy
  obtain ⟨h₁, h₂⟩ := hy 1
  have ht := le_of_mem_negSide hσ ⟨le_of_lt h₁, le_of_lt h₂⟩
  change 1 / 2 ≤ -σ * poleQuadratic σ y at ht
  rw [poleQuadratic_eq_ballRegion] at ht
  have h0 : 0 ≤ ballRegion y + 2 := by
    simp only [ballRegion, sub_add_cancel]
    positivity
  rcases hσ with rfl | rfl <;> linarith

end HigherBord.TorusHandle
