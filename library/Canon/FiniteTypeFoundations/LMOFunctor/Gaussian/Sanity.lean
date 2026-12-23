/-
Tests of the formal Gaussian integral along some of the colours.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Gaussian
import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianChange
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianForm
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianIteration
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SmallPairings
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.LiftLinking

/-!
# Sanity checks: Gaussian integration along a set of variables

A series is Gaussian exactly when it is `[L/2]` times a substantial series, and a strut on the
integrated colours is Gaussian for no matrix. The pure Gaussian is Gaussian with exactly one matrix
and has integral one; on one integrated colour with matrix `(2)` two struts to a free colour are
joined through a strut of weight `-1/4`.

A Gaussian may have struts between a free and an integrated colour. Integrating the pure Gaussian
of a block matrix leaves the Schur complement, with an off-diagonal example; the integral of a
non-degenerate Gaussian does not depend on the matrix, is unchanged when colours are negated, and
may be taken in two steps.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace GaussianSanity

open Jacobi DiagramSpace SmallPairings

variable {C S : Type} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
/-- Taking the struts of `L` out of `[L/2] ⊔ P` leaves `P`. -/
theorem gaussianRemainder_gaussian (L : Matrix S S ℚ) (P : JacobiSeries ℚ (C ⊕ S)) :
    gaussianRemainder L
      (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L)) * P) = P := by
  rw [gaussianRemainder, ← mul_assoc, ← map_mul, expStruts_mul_expStruts_neg _ _ ?_, map_one,
    one_mul]
  rw [← add_smul]
  norm_num

omit [DecidableEq S] in
/-- **The form of the source**: `G` is Gaussian in `S` with the matrix `L` exactly when `L` is
symmetric and `G = [L/2] ⊔ P` for an `S`-substantial series `P`. -/
theorem isGaussianAlong_iff_product {L : Matrix S S ℚ} {G : JacobiSeries ℚ (C ⊕ S)} :
    IsGaussianAlong L G ↔ L.IsSymm ∧ ∃ P ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr),
      G = JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L)) * P :=
  isGaussianAlong_iff_exists

omit [DecidableEq S] in
/-- The pure Gaussian `[L/2]` is Gaussian in `S`. -/
theorem isGaussianAlong_gaussian {L : Matrix S S ℚ} (hL : L.IsSymm) :
    IsGaussianAlong L (C := C)
      (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L))) := by
  refine ⟨hL, ?_⟩
  have h := gaussianRemainder_gaussian (C := C) L 1
  rw [mul_one] at h
  rw [h]
  exact JacobiSeries.one_mem_substantial _

/-- **The covariance matrix is determined by the series**: of a series that begins with the empty
diagram there is at most one, and the pure Gaussian `[L/2]` has the matrix `L` and no other. -/
theorem covariance_unique {L : Matrix S S ℚ} (hL : L.IsSymm) :
    (∀ {G : JacobiSeries ℚ (C ⊕ S)} {L₁ L₂ : Matrix S S ℚ},
      GradedCompletion.component _ 0 G = 1 → IsGaussianAlong L₁ G → IsGaussianAlong L₂ G →
        L₁ = L₂) ∧
    ∀ L' : Matrix S S ℚ, IsGaussianAlong L' (C := C)
      (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L))) → L' = L := by
  refine ⟨fun h0 h h' => h.matrix_eq h0 h', fun L' h =>
    h.matrix_eq ?_ (isGaussianAlong_gaussian hL)⟩
  rw [JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.expStruts,
    GradedCompletion.component_zero_exp, map_one (DiagramSpace.recolour ℚ _)]

/-- The term of `[A]` of positive degree pairs to zero with the empty diagram. -/
theorem pairing_one_component_expStruts (A : Matrix S S ℚ) {j : ℕ} (hj : j ≠ 0) :
    pairing ℚ C Empty S 1 (GradedCompletion.component _ j
      (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ A))) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.expStruts,
    GradedCompletion.component_exp_ofHomogeneous_one, map_smul, map_smul, pow_succ']
  refine smul_eq_zero_of_right _ ?_
  simp only [strutsOfMatrix, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul,
    pairing_one_strut_mul, smul_zero, Finset.sum_const_zero]

/-- The integral of the pure Gaussian is one. -/
theorem gaussianIntegralAlong_gaussian (L : Matrix S S ℚ) :
    gaussianIntegralAlong L (C := C)
      (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L))) = 1 := by
  have h := gaussianRemainder_gaussian (C := C) L 1
  rw [mul_one] at h
  rw [gaussianIntegralAlong, h]
  set E := JacobiSeries.recolour ℚ (Sum.inr (α := Empty))
    (JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • L⁻¹)) with hE
  have hone : JacobiSeries.pairing ℚ C Empty S 1 E = 1 := GradedCompletion.ext fun n => by
    rw [JacobiSeries.component_pairing, Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · rw [GradedCompletion.component_zero_one, hE, JacobiSeries.recolour,
          GradedCompletion.component_map, JacobiSeries.expStruts,
          GradedCompletion.component_zero_exp, map_one (DiagramSpace.recolour ℚ Sum.inr),
          pairing_one_one, one_def, degreeProj_of,
          GradedCompletion.component_one]
        by_cases hn : n = 0
        · simp [hn, one_def]
        · simp [hn]
      · intro j _ hj
        rw [GradedCompletion.component_zero_one, hE]
        exact pairing_one_component_expStruts _ hj
      · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [hone, map_one]

/-- The matrix `(2)`. -/
def two : Matrix Unit Unit ℚ := Matrix.of fun _ _ => 2

/-- Half the square of the strut from the free colour to the integrated one. -/
def twoStruts : JacobiSeries ℚ (Unit ⊕ Unit) :=
  GradedCompletion.ofHomogeneous _ (1 + 1)
    ⟨(1 / 2 : ℚ) • (strut ℚ (Sum.inl ()) (Sum.inr ()) * strut ℚ (Sum.inl ()) (Sum.inr ())),
      Submodule.smul_mem _ _ (SetLike.mul_mem_graded (strut_mem_degreePart _ _)
        (strut_mem_degreePart _ _))⟩

/-- `∫ [L/2] ⊔ (c—s)²/2` for `L = (2)` has the term `-(1/4) (c—c)` in degree one. -/
theorem component_one_twoStruts :
    GradedCompletion.component _ 1 (gaussianIntegralAlong two
      (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • two)) * twoStruts)) =
      (-1 / 4 : ℚ) • strut ℚ () () := by
  have hinv : two⁻¹ = Matrix.of fun _ _ => (1 / 2 : ℚ) :=
    Matrix.inv_eq_right_inv (by ext i j; simp [two, Matrix.mul_apply])
  rw [gaussianIntegralAlong, gaussianRemainder_gaussian, hinv, JacobiSeries.recolour,
    GradedCompletion.component_map, JacobiSeries.component_pairing]
  rw [Finset.sum_eq_single 2, Finset.sum_eq_single 1]
  · rw [twoStruts, GradedCompletion.component_ofHomogeneous_self, JacobiSeries.recolour,
      GradedCompletion.component_map, JacobiSeries.expStruts,
      GradedCompletion.component_exp_ofHomogeneous_one]
    simp only [strutsOfMatrix, Fintype.sum_unique, pow_one, map_smul, LinearMap.smul_apply,
      smul_smul]
    erw [recolour_of]
    erw [show pairing ℚ Unit Empty Unit _ (of ℚ oneStrut strutCol) = _ from pairing_two]
    rw [map_smul, map_smul, smul_smul]
    have hp : degreeProj 1 (strut ℚ (Sum.inl () : Unit ⊕ Empty) (Sum.inl ())) =
        strut ℚ (Sum.inl ()) (Sum.inl ()) := (degreeProj_of 1 _ _).trans (if_pos rfl)
    rw [hp]
    erw [recolour_of]
    congr 1
    norm_num
  · intro j _ hj
    rw [twoStruts, GradedCompletion.component_ofHomogeneous_self, JacobiSeries.recolour,
      GradedCompletion.component_map, JacobiSeries.expStruts,
      GradedCompletion.component_exp_ofHomogeneous_one]
    simp only [strutsOfMatrix, Fintype.sum_unique, smul_pow, map_smul, LinearMap.smul_apply,
      pairing_pow_eq_zero hj, smul_zero]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [twoStruts, GradedCompletion.component_ofHomogeneous, if_neg hi, map_zero,
      LinearMap.zero_apply]
  · simp

/-- Non-example: one strut on the integrated colour is not Gaussian with the matrix zero. -/
theorem not_isGaussianAlong_strut : ¬ IsGaussianAlong (0 : Matrix Unit Unit ℚ)
    (GradedCompletion.ofHomogeneous _ 1 ⟨strut ℚ (Sum.inr () : Unit ⊕ Unit) (Sum.inr ()),
      strut_mem_degreePart _ _⟩) := by
  intro h
  have hmem := JacobiSeries.mem_substantial.mp h.2 1
  have h0 : JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • (0 : Matrix Unit Unit ℚ)) = 1 := by
    rw [JacobiSeries.expStruts, show (⟨_, strutsOfMatrix_mem_degreePart _⟩ : degreePart ℚ Unit 1) = 0
      from Subtype.ext (by simp [strutsOfMatrix]), map_zero, GradedCompletion.exp_zero]
  rw [gaussianRemainder, h0, map_one, one_mul, GradedCompletion.component_ofHomogeneous_self] at hmem
  have hfix : ∀ x ∈ substantialPart ℚ (Set.range (Sum.inr : Unit → Unit ⊕ Unit)),
      keep ℚ (isSubstantial_stable (Set.range (Sum.inr : Unit → Unit ⊕ Unit))) x = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, m, G, col, hG, rfl⟩ := hx
      rw [keep_of, if_pos hG]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | smul r a _ ha => rw [map_smul, ha]
  have hne : strut ℚ (Sum.inr () : Unit ⊕ Unit) (Sum.inr ()) ≠ 0 :=
    show of ℚ oneStrut _ ≠ 0 by
      rw [DiagramSpace.of_eq]
      exact BasedSpace.of_ne_zero_of_isEmpty _ (inferInstanceAs (IsEmpty Empty))
  refine hne ((hfix _ hmem).symm.trans ((keep_of _ _ _).trans (if_neg fun hs => ?_)))
  exact hs (0 : Fin 2) (1 : Fin 2) rfl ⟨⟨(), rfl⟩, ⟨(), rfl⟩⟩

omit [DecidableEq S] in
/-- A strut with both ends on integrated colours is Gaussian for no matrix at all. -/
theorem not_isGaussianAlong_strut_of_matrix (L : Matrix S S ℚ) (s t : S) : ¬ IsGaussianAlong L
    (GradedCompletion.ofHomogeneous _ 1 ⟨strut ℚ (Sum.inr s : C ⊕ S) (Sum.inr t),
      strut_mem_degreePart _ _⟩) :=
  not_isGaussianAlong_strut_inr L s t

/-- Struts on the free colour do not disturb: `[c—c]` is Gaussian in `S` with the matrix zero. -/
theorem isGaussianAlong_free : IsGaussianAlong (0 : Matrix Unit Unit ℚ)
    (GradedCompletion.ofHomogeneous _ 1 ⟨strut ℚ (Sum.inl () : Unit ⊕ Unit) (Sum.inl ()),
      strut_mem_degreePart _ _⟩) := by
  refine ⟨Matrix.isSymm_zero, ?_⟩
  rw [gaussianRemainder, show ((-1 / 2 : ℚ) • (0 : Matrix Unit Unit ℚ)) = 0 from smul_zero _,
    JacobiSeries.expStruts, show (⟨_, strutsOfMatrix_mem_degreePart _⟩ : degreePart ℚ Unit 1) = 0
      from Subtype.ext (by simp [strutsOfMatrix]), map_zero, GradedCompletion.exp_zero, map_one,
    one_mul, JacobiSeries.mem_substantial]
  intro d
  rw [GradedCompletion.component_ofHomogeneous]
  split_ifs
  · refine of_mem_substantialPart fun l l' _ hl => ?_
    obtain ⟨⟨a, ha⟩, -⟩ := hl
    fin_cases l <;> exact Sum.inr_ne_inl ha
  · exact Submodule.zero_mem _

omit [Fintype S] [DecidableEq S] in
/-- The colours `T ⊕ S` among the kept colours `C ⊕ T` and the integrated colours `S`. -/
theorem recolour_sumAssoc_inr {T : Type} (x : JacobiSeries ℚ (T ⊕ S)) :
    JacobiSeries.recolour ℚ (Equiv.sumAssoc C T S).symm (JacobiSeries.recolour ℚ Sum.inr x) =
      JacobiSeries.recolour ℚ (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr : T ⊕ S → (C ⊕ T) ⊕ S) x := by
  rw [JacobiSeries.recolour_recolour_apply]
  refine congrArg (fun f => JacobiSeries.recolour ℚ f x) (funext fun z => ?_)
  rcases z with t | s <;> rfl

variable {T : Type} [Fintype T] [DecidableEq T] {A : Matrix T T ℚ} {B : Matrix T S ℚ}
  {D : Matrix S S ℚ}

omit [DecidableEq S] [DecidableEq T] in
/-- **Struts between a free and an integrated colour are allowed**: the pure Gaussian of a block
matrix is Gaussian along `S` with the block on `S`, whatever the mixed block `B`. -/
theorem isGaussianAlong_mixed (hA : A.IsSymm) (hD : D.IsSymm) :
    IsGaussianAlong D (JacobiSeries.recolour ℚ
      (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr : T ⊕ S → (C ⊕ T) ⊕ S)
      (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • Matrix.fromBlocks A B B.transpose D))) := by
  classical
  rw [← recolour_sumAssoc_inr]
  exact isGaussianAlong_block (isGaussianAlong_gaussian (hA.fromBlocks rfl hD))

omit [DecidableEq T] in
/-- **The formula for two sets of colours**: integrating `S` out of the pure Gaussian of a block
matrix leaves the pure Gaussian of `A - B D⁻¹ Bᵀ`. -/
theorem gaussianIntegralAlong_twoColour [Fintype C] (hA : A.IsSymm) (hD : D.IsSymm) :
    gaussianIntegralAlong D (JacobiSeries.recolour ℚ
      (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr : T ⊕ S → (C ⊕ T) ⊕ S)
      (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • Matrix.fromBlocks A B B.transpose D))) =
      JacobiSeries.recolour ℚ Sum.inr
        (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • (A - B * D⁻¹ * B.transpose))) := by
  classical
  have hL := hA.fromBlocks (B := B) (C := B.transpose) rfl hD
  have hG := isGaussianAlong_gaussian (C := C) hL
  have hone : blockRemainder A B D (JacobiSeries.recolour ℚ Sum.inr
      (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • Matrix.fromBlocks A B B.transpose D))) =
      (1 : JacobiSeries ℚ ((C ⊕ T) ⊕ S)) := by
    have h := gaussianRemainder_gaussian (C := C) (Matrix.fromBlocks A B B.transpose D) 1
    rw [mul_one] at h
    rw [blockRemainder, h, map_one]
  have hw : JacobiSeries.wick (gaussianWeight D) (1 : JacobiSeries ℚ ((C ⊕ T) ⊕ S)) = 1 := by
    have h := gaussianRemainder_gaussian (C := C ⊕ T) D 1
    rw [mul_one] at h
    have h' := gaussianIntegralAlong_gaussian (C := C ⊕ T) D
    rwa [gaussianIntegralAlong_eq_wick hD, h] at h'
  rw [← recolour_sumAssoc_inr, gaussianIntegralAlong_block hG, hone, map_one, hw, mul_one]

/-- A matrix with off-diagonal entries: `(1 2; 2 1)`, with inverse `(-1/3 2/3; 2/3 -1/3)`. -/
def offDiagonal : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 2, 1]

/-- The linking row `(1 1)`. -/
def onesRow : Matrix Unit (Fin 2) ℚ := Matrix.of fun _ _ => 1

/-- **An off-diagonal matrix**: linked once to each of two colours with matrix `(1 2; 2 1)`, a
free colour gets `exp (-(1/3) (c—c))`. The entrywise reciprocals would give `-3/2` for `-1/3`. -/
theorem gaussianIntegralAlong_offDiagonal :
    gaussianIntegralAlong offDiagonal (JacobiSeries.recolour ℚ
        (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr : Unit ⊕ Fin 2 → (Empty ⊕ Unit) ⊕ Fin 2)
        (JacobiSeries.expStruts ℚ
          ((1 / 2 : ℚ) • Matrix.fromBlocks 0 onesRow onesRow.transpose offDiagonal))) =
      JacobiSeries.recolour ℚ Sum.inr
        (JacobiSeries.expStruts ℚ (Matrix.of fun _ _ => (-1 / 3 : ℚ) : Matrix Unit Unit ℚ)) := by
  have hD : offDiagonal.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [offDiagonal]
  have hinv : offDiagonal⁻¹ = !![-1 / 3, 2 / 3; 2 / 3, -1 / 3] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [offDiagonal, Matrix.mul_apply,
      Fin.sum_univ_two]
  rw [gaussianIntegralAlong_twoColour Matrix.isSymm_zero hD, hinv]
  refine congrArg (fun m => JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ m)) ?_
  ext i j
  norm_num [onesRow, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The source's notion**: on series that begin with the empty diagram the matrix is not an
extra choice, so the integral of a non-degenerate Gaussian is a function of the series alone. -/
theorem gaussianIntegralAlong_well_defined {G : JacobiSeries ℚ (C ⊕ S)} {L L' : Matrix S S ℚ}
    (h0 : GradedCompletion.component _ 0 G = 1) (h : IsGaussianAlong L G ∧ IsUnit L.det)
    (h' : IsGaussianAlong L' G ∧ IsUnit L'.det) :
    gaussianIntegralAlong L G = gaussianIntegralAlong L' G := by
  rw [h.1.matrix_eq h0 h'.1]

/-- **Scaling the integrated colours**, in particular negating them as a change of orientation of
components does, changes the matrix by the factors and leaves the integral. -/
theorem gaussianIntegralAlong_rescale [Fintype C] {L : Matrix S S ℚ} {G : JacobiSeries ℚ (C ⊕ S)}
    (hG : IsGaussianAlong L G) (ε : S → ℚˣ) :
    gaussianIntegralAlong (Matrix.diagonal (fun s => (ε s : ℚ)) * L *
          Matrix.diagonal fun s => (ε s : ℚ))
        (JacobiSeries.mix (DiagramSpace.blockColours (Matrix.diagonal fun s => (ε s : ℚ))) G) =
      gaussianIntegralAlong L G := by
  have h := gaussianIntegralAlong_mix_blockColours hG
    (U := Matrix.diagonal fun s => (ε s : ℚ))
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun s _ => (ε s).ne_zero)
  rwa [Matrix.diagonal_transpose] at h

/-- **Integration in two steps**: along `S` and then, with the Schur complement, along `T`. -/
theorem gaussianIntegralAlong_twoSteps [Fintype C] {G : JacobiSeries ℚ (C ⊕ (T ⊕ S))}
    (hG : IsGaussianAlong (Matrix.fromBlocks A B B.transpose D) G)
    (hL : (Matrix.fromBlocks A B B.transpose D).det ≠ 0) (hD : D.det ≠ 0) :
    IsGaussianAlong (A - B * D⁻¹ * B.transpose)
        (gaussianIntegralAlong D (JacobiSeries.recolour ℚ (Equiv.sumAssoc C T S).symm G)) ∧
      gaussianIntegralAlong (A - B * D⁻¹ * B.transpose)
          (gaussianIntegralAlong D (JacobiSeries.recolour ℚ (Equiv.sumAssoc C T S).symm G)) =
        gaussianIntegralAlong (Matrix.fromBlocks A B B.transpose D) G :=
  ⟨isGaussianAlong_schur hG, gaussianIntegralAlong_iterate hG hL hD⟩

end GaussianSanity

end FiniteTypeFoundations

end
