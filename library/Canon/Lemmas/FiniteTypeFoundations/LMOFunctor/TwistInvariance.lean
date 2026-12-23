import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianIteration
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PartialIntegral
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.FirstTerms
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.LiftLinking
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueUnique
import Canon.Lemmas.Lescop.BlowDownInertia

/-!
# A circle that integrates to `U±` may be left out

If one component of the link of a diagram with framing `ε = ±1` integrates away to `U±` times the
series of a second diagram, the two diagrams have the same values: the integral is computed in
two steps, the rest of the link gets the Schur complement, and the signature changes by `ε`.

## Main results

* `FiniteTypeFoundations.isSurgeryValue_iff_of_symm`: values read on any representative series.
* `FiniteTypeFoundations.isSurgeryValue_iff_of_integratesTo`: the circle may be left out.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi Matrix
open StrandChord.CompletedChordAlgebra (pull IsComulSquare)

section Counts

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The count of chords does not see the order of the two sites. -/
theorem chordCount_comm (κ : X → SiteKind) (a b : X) :
    TangleSpace.chordCount ℚ κ a b = TangleSpace.chordCount ℚ κ b a := by
  unfold TangleSpace.chordCount
  rw [show TangleSpace.chordFeet a b = TangleSpace.chordFeet b a from
      funext fun z => Nat.add_comm _ _]

variable {C S : Type} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

/-- A series whose coproduct is its square is Gaussian along the circles with the matrix that its
chords between circles read. -/
theorem isGaussianAlong_canonicalLift_of_counts {a : CompletedChordAlgebra ℚ (C ⊕ S)}
    (ha : IsComulSquare ℚ a) {M : Matrix S S ℚ}
    (hM : ∀ i j, TangleSpace.chordCount ℚ (skeletonKinds Sum.isRight) (.inr i) (.inr j)
      ((completedChordsToJacobi ℚ Sum.isRight a).1 1) = (if i = j then 1 / 2 else 1) * M i j) :
    IsGaussianAlong M (ofOpenSeries (C ⊕ S) (canonicalLift a)) := by
  let t := (completedChordsToJacobi ℚ Sum.isRight a).1 1
  let Λ : Matrix (C ⊕ S) (C ⊕ S) ℚ := Matrix.of fun x y =>
    (if x = y then 2 else 1) * TangleSpace.chordCount ℚ (skeletonKinds Sum.isRight) x y t
  have hΛ : Λ.IsSymm := Matrix.IsSymm.ext fun x y => by
    simp only [Λ, Matrix.of_apply, chordCount_comm _ x y, eq_comm (a := x)]
  have h := isGaussianAlong_canonicalLift_right ha hΛ Sum.isRight fun x y => by
    simp only [Λ, Matrix.of_apply, t]
    split_ifs <;> ring
  convert h using 1
  ext i j
  simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Λ, t, hM]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

end Counts

variable {g f k : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}
  {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)} {Lk E : Matrix (Fin k) (Fin k) ℤ}
  {z : JacobiSeries ℚ (ArcIndex g f)} {a : CompletedChordAlgebra ℚ (ArcIndex g f ⊕ Fin k)}

/-- **Values read on any representative series** with coproduct its square, when the chords
between circles read the integral matrix `E`: there is a value exactly when `E` is invertible,
and then with the matrix `E` alone. -/
theorem isSurgeryValue_iff_of_symm (hc : D.closed = Sum.isRight) (ha : IsComulSquare ℚ a)
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (ArcIndex g f ⊕ Fin k)) 0 a = 1)
    (he : completedChordsToJacobi ℚ Sum.isRight a = completedChordsToJacobi ℚ Sum.isRight
      (D.withNu Φ fun x => D.numMinima x + if Sum.isRight x then 1 else 0))
    (hE : ∀ i j, TangleSpace.chordCount ℚ (skeletonKinds Sum.isRight) (.inr i) (.inr j)
      ((completedChordsToJacobi ℚ Sum.isRight a).1 1) =
        (if i = j then 1 / 2 else 1) * (E i j : ℚ)) :
    IsSurgeryValue Φ D Lk z ↔ Lk = E ∧ (E.map ((↑) : ℤ → ℚ)).det ≠ 0 ∧
      z = JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ E) *
        gaussianIntegralAlong (E.map ((↑) : ℤ → ℚ))
          (ofOpenSeries (ArcIndex g f ⊕ Fin k) (canonicalLift a)) := by
  have hgauss : IsGaussianAlong (E.map ((↑) : ℤ → ℚ))
      (ofOpenSeries (ArcIndex g f ⊕ Fin k) (canonicalLift a)) :=
    isGaussianAlong_canonicalLift_of_counts ha hE
  have hlift : IsSymmetrizedLift D.closed (D.integralNu Φ Sum.isRight) (canonicalLift a) := by
    rw [QTangleDecomposition.integralNu, hc, ← he]
    exact isSymmetrizedLift_canonicalLift _ a
  constructor
  · rintro ⟨hdet, G, hG, hGg, rfl⟩
    have hZ : (D.integralNu Φ Sum.isRight).1 0 = chordsToJacobi ℚ D.closed 1 := by
      rw [QTangleDecomposition.integralNu, hc, ← he, completedChordsToJacobi_apply, h0]
    have hLE : Lk = E := by
      ext i j
      have h := chordCount_eq_of_isGaussianAlong hG hZ hGg i j
      rw [QTangleDecomposition.integralNu, hc, ← he, hE] at h
      have h' := (mul_left_cancel₀ (by split_ifs <;> norm_num) h).symm
      rw [Matrix.map_apply] at h'
      exact_mod_cast h'
    subst hLE
    refine ⟨rfl, hdet, congrArg (_ * ·)
      (gaussianIntegralAlong_eq_of_symmetrizeClose_eq hdet hGg hgauss fun d => ?_)⟩
    have hd := (hG d).trans (hlift d).symm
    rwa [hc] at hd
  · rintro ⟨rfl, hdet, rfl⟩
    exact ⟨hdet, canonicalLift a, hlift, hgauss, rfl⟩

variable {D' : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
  {D₁ : QTangleDecomposition (ArcIndex g f ⊕ Fin (k + 1))} {ε : ℤ}
  {Y : CompletedChordAlgebra ℚ ((ArcIndex g f ⊕ Fin k) ⊕ Fin 1)}
  {y : CompletedChordAlgebra ℚ (ArcIndex g f ⊕ Fin k)}

/-- **A circle that integrates away to `U±` may be left out**: the diagrams with it and without
it have the same values. -/
theorem isSurgeryValue_iff_of_integratesTo (hG : IsGroupLike Φ) (hε : ε = 1 ∨ ε = -1)
    (hY : IntegratesTo (Matrix.of fun _ _ : Fin 1 => (ε : ℚ)) Y (unknotFactor Φ ε) y)
    (hYc : IsComulSquare ℚ Y)
    (hY0 : GradedCompletion.component
      (ChordAlgebra.degreePart ℚ ((ArcIndex g f ⊕ Fin k) ⊕ Fin 1)) 0 Y = 1)
    (hyc : IsComulSquare ℚ y)
    (hy0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (ArcIndex g f ⊕ Fin k)) 0 y = 1)
    (e₀ : Fin k ⊕ Fin 1 ≃ Fin (k + 1)) (hc : D₁.closed = Sum.isRight)
    (hc' : D'.closed = Sum.isRight)
    (he : completedChordsToJacobi ℚ Sum.isRight (pull ℚ (fun x =>
        some (((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) e₀)).symm x)) Y) =
      completedChordsToJacobi ℚ Sum.isRight
        (D₁.withNu Φ fun x => D₁.numMinima x + if Sum.isRight x then 1 else 0))
    (he' : completedChordsToJacobi ℚ Sum.isRight y = completedChordsToJacobi ℚ Sum.isRight
        (D'.withNu Φ fun x => D'.numMinima x + if Sum.isRight x then 1 else 0))
    {E : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ} (hEs : E.IsSymm)
    (hE : ∀ i j, TangleSpace.chordCount ℚ (skeletonKinds Sum.isRight) (.inr i) (.inr j)
      ((completedChordsToJacobi ℚ Sum.isRight
          (D₁.withNu Φ fun x => D₁.numMinima x + if Sum.isRight x then 1 else 0)).1 1) =
        (if i = j then 1 / 2 else 1) * (E i j : ℚ)) :
    (∃ Lk, IsSurgeryValue Φ D₁ Lk z) ↔ ∃ Lk, IsSurgeryValue Φ D' Lk z := by
  set L1 : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => (ε : ℚ) with hL1
  set ξ := (Equiv.sumAssoc (ArcIndex g f) (Fin k) (Fin 1)).trans
    (Equiv.sumCongr (Equiv.refl _) e₀) with hξ
  set a := pull ℚ (fun x => some (ξ.symm x)) Y with ha
  set Q := E.map ((↑) : ℤ → ℚ) with hQ
  have hac : IsComulSquare ℚ a := hYc.pull _
  have ha0 : GradedCompletion.component
      (ChordAlgebra.degreePart ℚ (ArcIndex g f ⊕ Fin (k + 1))) 0 a = 1 := by
    rw [ha, CompletedChordAlgebra.component_pull, hY0, map_one]
  have haE : ∀ i j, TangleSpace.chordCount ℚ (skeletonKinds Sum.isRight) (.inr i) (.inr j)
      ((completedChordsToJacobi ℚ Sum.isRight a).1 1) =
        (if i = j then 1 / 2 else 1) * (E i j : ℚ) := fun i j => by rw [he]; exact hE i j
  -- the lift of `Y` in the colours of the arcs, the rest of the link and the circle
  set G := JacobiSeries.recolour ℚ (Equiv.sumAssoc (ArcIndex g f) (Fin k) (Fin 1))
    (ofOpenSeries _ (canonicalLift Y)) with hGdef
  have hlift : ofOpenSeries _ (canonicalLift a) = JacobiSeries.recolour ℚ (Sum.map id e₀) G := by
    rw [ha, ofOpenSeries_canonicalLift_renamed, hGdef, JacobiSeries.recolour_recolour_apply]
    exact congrArg (fun m => JacobiSeries.recolour ℚ m _)
      (funext fun x => by rcases x with (x | x) | x <;> rfl)
  have hgauss := isGaussianAlong_canonicalLift_of_counts hac (M := Q) haE
  rw [hlift] at hgauss
  have hGg : IsGaussianAlong (Q.submatrix e₀ e₀) G := by
    have h := IsGaussianAlong.recolour (L := Q.submatrix e₀ e₀)
      (id : ArcIndex g f → ArcIndex g f) e₀.symm
      (G := JacobiSeries.recolour ℚ (Sum.map id e₀) G)
      (by rwa [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id])
    rwa [JacobiSeries.recolour_recolour_apply,
      show Sum.map (id : ArcIndex g f → _) e₀.symm ∘ Sum.map id e₀ = id from
        funext fun x => by rcases x with x | x <;> simp,
      JacobiSeries.recolour_id_apply] at h
  have hQs : ∀ i j, Q i j = Q j i := fun i j => by simp [hQ, hEs.apply i j]
  set A := (Q.submatrix e₀ e₀).toBlocks₁₁ with hA
  set B := (Q.submatrix e₀ e₀).toBlocks₁₂ with hB
  have hblocks : Q.submatrix e₀ e₀ = fromBlocks A B Bᵀ (Q.submatrix e₀ e₀).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (Q.submatrix e₀ e₀)]
    exact congrArg (fun C => fromBlocks A B C _) (by ext i j; exact hQs _ _)
  rw [hblocks] at hGg
  -- the block of the circle is `ε`
  have hback : JacobiSeries.recolour ℚ (Equiv.sumAssoc (ArcIndex g f) (Fin k) (Fin 1)).symm G =
      ofOpenSeries _ (canonicalLift Y) := by
    rw [hGdef, JacobiSeries.recolour_recolour_apply, Equiv.symm_comp_self,
      JacobiSeries.recolour_id_apply]
  have hD22 : (Q.submatrix e₀ e₀).toBlocks₂₂ = L1 := by
    refine IsGaussianAlong.matrix_eq (component_zero_ofOpenSeries_of_isSymmetrizedLift
      (isSymmetrizedLift_canonicalLift Sum.isRight Y) (by rw [completedChordsToJacobi_apply, hY0]))
      ?_ hY.gaussian
    exact hback ▸ isGaussianAlong_block hGg
  rw [hD22] at hGg hblocks
  have hdet1 : L1.det = (ε : ℚ) := by rw [det_fin_one]; rfl
  have hL1det : L1.det ≠ 0 := by
    rw [hdet1]
    rcases hε with rfl | rfl <;> norm_num
  -- the Schur complement is the matrix that surgery on the circle leaves
  set j₀ := e₀ (Sum.inr 0) with hj₀
  let fe : Fin k ↪ Fin (k + 1) := ⟨fun i => e₀ (Sum.inl i), e₀.injective.comp Sum.inl_injective⟩
  let E' : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j =>
    E (fe i) (fe j) - ε * E (fe i) j₀ * E j₀ (fe j)
  have hfe : Set.range fe = {j₀}ᶜ := by
    ext x
    obtain ⟨w, rfl⟩ := e₀.surjective x
    rcases w with i | i
    · exact iff_of_true ⟨i, rfl⟩ fun h => by simpa using e₀.injective h
    · rw [Subsingleton.elim i 0]
      exact iff_of_false (fun ⟨i, hi⟩ => by simpa using e₀.injective hi) fun h => h rfl
  have hjj : E j₀ j₀ = ε := by
    have := congrFun (congrFun hD22 0) 0
    simpa [hQ, hL1, toBlocks₂₂, hj₀] using this
  have hE's : E'.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [E', Matrix.of_apply, hEs.apply (fe i) (fe j), hEs.apply (fe i) j₀,
      hEs.apply j₀ (fe j)]
    ring
  have hσ : A - B * L1⁻¹ * Bᵀ = E'.map ((↑) : ℤ → ℚ) := by
    have hinv : L1⁻¹ = L1 := inv_eq_right_inv (by
      ext i j
      rw [mul_apply, Fin.sum_univ_one, one_apply, if_pos (Subsingleton.elim i j), hL1]
      rcases hε with rfl | rfl <;> norm_num)
    rw [hinv]
    ext i j
    simp [hA, hB, hQ, hL1, toBlocks₁₁, toBlocks₁₂, mul_apply, E', fe, hj₀,
      hEs.apply (e₀ (Sum.inl j)) (e₀ (Sum.inr 0))]
    exact Or.inl (by ring)
  have hdetE : E.det = ε * E'.det :=
    Lescop.det_of_blowDown hEs hfe hε hjj fun _ _ => rfl
  obtain ⟨hpos, hneg⟩ :=
    Lescop.posInertia_negInertia_of_blowDown hEs hE's hfe hε hjj fun _ _ => rfl
  have hfactor : signatureFactor Φ E =
      Ring.inverse (unknotFactor Φ ε) * signatureFactor Φ E' := by
    rw [signatureFactor, signatureFactor, hpos, hneg]
    rcases hε with rfl | rfl <;> norm_num [pow_succ] <;> ring
  -- the first step
  have hu : IsUnit (unknotFactor Φ ε) := GradedCompletion.isUnit_of_component_zero_eq_one _
    (LMOExamples.component_zero_unknotIntegral Φ hG.component_zero ε)
  have hfirst : gaussianIntegralAlong L1
      (JacobiSeries.recolour ℚ (Equiv.sumAssoc (ArcIndex g f) (Fin k) (Fin 1)).symm G) =
      JacobiSeries.recolour ℚ Sum.inl (JacobiSeries.recolour ℚ Empty.elim (unknotFactor Φ ε)) *
        ofOpenSeries _ (canonicalLift y) := by
    rw [hback, hY.integral, JacobiSeries.recolour_recolour_apply]
    exact congrArg (fun m => JacobiSeries.recolour ℚ m _ * _) (funext fun x => x.elim)
  have hσg := isGaussianAlong_schur hGg
  rw [hfirst, hσ] at hσg
  have hyg : IsGaussianAlong (E'.map ((↑) : ℤ → ℚ)) (ofOpenSeries _ (canonicalLift y)) := by
    have h := hσg.recolour_inl_mul
      (JacobiSeries.recolour ℚ Empty.elim (Ring.inverse (unknotFactor Φ ε)))
    rwa [← mul_assoc, ← map_mul, ← map_mul, Ring.inverse_mul_cancel _ hu, map_one, map_one,
      one_mul] at h
  have hyE : ∀ i j, TangleSpace.chordCount ℚ (skeletonKinds Sum.isRight) (.inr i) (.inr j)
      ((completedChordsToJacobi ℚ Sum.isRight y).1 1) =
        (if i = j then 1 / 2 else 1) * (E' i j : ℚ) := fun i j =>
    chordCount_eq_of_isGaussianAlong (isSymmetrizedLift_canonicalLift Sum.isRight y)
      (by rw [completedChordsToJacobi_apply, hy0]) hyg i j
  simp only [isSurgeryValue_iff_of_symm hc hac ha0 he haE,
    isSurgeryValue_iff_of_symm hc' hyc hy0 he' hyE, exists_eq_left]
  have hcast : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ),
      (M.map ((↑) : ℤ → ℚ)).det = (M.det : ℚ) := fun M => by rw [Int.cast_det]
  have hvalue : (E'.map ((↑) : ℤ → ℚ)).det ≠ 0 →
      JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ E) *
          gaussianIntegralAlong Q (ofOpenSeries _ (canonicalLift a)) =
        JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ E') *
          gaussianIntegralAlong (E'.map ((↑) : ℤ → ℚ)) (ofOpenSeries _ (canonicalLift y)) := by
    intro hd'
    have hdet : (fromBlocks A B Bᵀ L1).det ≠ 0 := by
      rw [← hblocks, det_submatrix_equiv_self, hQ, hcast, hdetE, Int.cast_mul, ← hcast E']
      exact mul_ne_zero (by rcases hε with rfl | rfl <;> simp) hd'
    rw [hlift, gaussianIntegralAlong_recolour _ _ (hblocks.symm ▸ hGg), hblocks,
      JacobiSeries.recolour_id_apply, ← gaussianIntegralAlong_iterate hGg hdet hL1det, hfirst, hσ,
      gaussianIntegralAlong_recolour_inl_mul _ hyg, hfactor, map_mul, mul_mul_mul_comm,
      mul_comm (JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ E')) _, ← mul_assoc,
      ← map_mul, Ring.inverse_mul_cancel _ hu, map_one, one_mul]
  constructor
  · rintro ⟨hd, rfl⟩
    have hd' : (E'.map ((↑) : ℤ → ℚ)).det ≠ 0 := fun h => hd (by
      rw [hcast, hdetE, Int.cast_mul, ← hcast E', h, mul_zero])
    exact ⟨hd', hvalue hd'⟩
  · rintro ⟨hd', rfl⟩
    refine ⟨?_, (hvalue hd').symm⟩
    rw [hcast, hdetE, Int.cast_mul, ← hcast E']
    exact mul_ne_zero (by rcases hε with rfl | rfl <;> simp) hd'

end FiniteTypeFoundations

end
