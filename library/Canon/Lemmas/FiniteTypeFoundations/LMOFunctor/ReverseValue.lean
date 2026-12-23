import Canon.Lemmas.FiniteTypeFoundations.Diagrams.CanonicalLiftTurn
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianChange
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BesideValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TensorValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueClasses
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueUnique
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedPresents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Assembly
import Canon.Lemmas.FiniteTypeFoundations.QTangle.RenumberedPresents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ReversedPresents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ReversedValue
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Inertia.Reindex

/-!
# Surgery values and the directions and numbers of the circles

The surgery formula does not see the directions of the surgered circles, which change the signs
of the rows and columns of the linking matrix, and their numbers, which permute them; so a value
passes to every presentation isotopic with fixed ends, with the matrix carried along.

## Main results

* `FiniteTypeFoundations.IsSurgeryValue.turn`: circles run backwards.
* `FiniteTypeFoundations.IsSurgeryValue.renamed`: circles numbered afresh.
* `FiniteTypeFoundations.IsSurgeryValue.exists_reverse`: **reversal and isotopy**.
* `FiniteTypeFoundations.IsSurgeryValue.exists_reverse_of_arc_eq`: the arcs keeping their numbers.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix StrandChord
open StrandChord.CompletedChordAlgebra (glue pull)

section turn

variable {X : Type} (r : X → Bool)

/-- Turning keeps the degree. -/
theorem turnTangle_mem_degreePart {κ : X → SiteKind} (hκ : ∀ x, κ x ≠ SiteKind.circledAsterisk)
    {d : ℕ} {x : TangleSpace ℚ κ} (hx : x ∈ TangleSpace.degreePart ℚ κ d) :
    turnTangle r κ hκ x ∈ TangleSpace.degreePart ℚ κ d := by
  have key : TangleSpace.degreePart ℚ κ d ≤
      (TangleSpace.degreePart ℚ κ d).comap (turnTangle r κ hκ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, turnTangle_of]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨turnDiagram r D, hD, rfl⟩)
  exact key hx

/-- Closing intervals commutes with turning. -/
theorem closeStrands_turnTangle (closed : X → Bool)
    (x : TangleSpace ℚ (skeletonKinds fun _ : X => false)) :
    TangleSpace.closeStrands ℚ (skeletonKinds fun _ : X => false) (skeletonKinds closed)
        (fun t => by cases h : closed t <;> simp [skeletonKinds, h])
        (turnTangle r _ (skeletonKinds_ne _) x) =
      turnTangle r _ (skeletonKinds_ne closed)
        (TangleSpace.closeStrands ℚ (skeletonKinds fun _ : X => false) (skeletonKinds closed)
          (fun t => by cases h : closed t <;> simp [skeletonKinds, h]) x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D => simp only [turnTangle_of, map_smul, TangleSpace.closeStrands_of]

variable [Fintype X] [DecidableEq X]

/-- **Symmetrisation and closing commute with turning.** -/
theorem symmetrizeClose_turnTangle (closed : X → Bool)
    (x : TangleSpace ℚ (fun _ : X => SiteKind.asterisk)) :
    symmetrizeClose closed (turnTangle r (fun _ : X => SiteKind.asterisk) (fun _ h => nomatch h) x) =
      turnTangle r _ (skeletonKinds_ne closed) (symmetrizeClose closed x) :=
  (congrArg (TangleSpace.closeStrands ℚ (skeletonKinds fun _ : X => false) (skeletonKinds closed)
      fun t => by cases h : closed t <;> simp [skeletonKinds, h])
    (intervalEquiv_turnTangle r x)).trans (closeStrands_turnTangle r closed (intervalEquiv x))

omit [Fintype X] in
/-- Turning the strands of a series turns its image on a skeleton. -/
theorem completedChordsToJacobi_turn (closed : X → Bool) (a : CompletedChordAlgebra ℚ X) (d : ℕ) :
    (completedChordsToJacobi ℚ closed (glue ℚ (fun x : X => (x, 0)) r a)).1 d =
      turnTangle r _ (skeletonKinds_ne closed)
        ((completedChordsToJacobi ℚ closed a).1 d) := by
  rw [completedChordsToJacobi_apply, completedChordsToJacobi_apply,
    CompletedChordAlgebra.component_glue, ← closeStrands_chordsToJacobi closed,
    ← closeStrands_chordsToJacobi closed, chordsToJacobi_turn, closeStrands_turnTangle]

end turn

variable {g f k : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}
  {D D' : QTangleDecomposition (ArcIndex g f ⊕ Fin k)} {Lk : Matrix (Fin k) (Fin k) ℤ}
  {z : JacobiSeries ℚ (ArcIndex g f)}

/-- The matrix with the rows and columns of the circles with `r` negated. -/
theorem diagonal_sign_mul {R : Type*} [CommRing R] (r : Fin k → Bool) (M : Matrix (Fin k) (Fin k) R) :
    (diagonal fun i => if r i then -1 else 1)ᵀ * M * (diagonal fun i => if r i then -1 else 1) =
      Matrix.of fun i j => (if r i then -1 else 1) * M i j * (if r j then -1 else 1) := by
  ext i j
  simp [diagonal_transpose]

/-- The determinant of a diagonal matrix of signs is invertible. -/
theorem isUnit_det_diagonal_sign {R : Type*} [CommRing R] (r : Fin k → Bool) :
    IsUnit (diagonal fun i => if r i then (-1 : R) else 1).det := by
  rw [det_diagonal]
  exact IsUnit.prod_univ_iff.mpr fun i => by cases r i <;> simp

/-- **The value with circles of the link run backwards.** -/
theorem IsSurgeryValue.turn (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) (r : Fin k → Bool)
    (h : D'.IsReversalOf D (Sum.elim (fun _ => false) r)) (hz : IsSurgeryValue Φ D Lk z) :
    IsSurgeryValue Φ D'
      (Matrix.of fun i j => (if r i then -1 else 1) * Lk i j * (if r j then -1 else 1)) z := by
  obtain ⟨hdet, G, hl, hgG, rfl⟩ := hz
  set R : ArcIndex g f ⊕ Fin k → Bool := Sum.elim (fun _ => false) r with hR
  set U : Matrix (Fin k) (Fin k) ℚ := diagonal fun i => if r i then -1 else 1 with hU
  set Lk' : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun i j => (if r i then -1 else 1) * Lk i j * (if r j then -1 else 1) with hLk'
  have hUu : IsUnit U.det := isUnit_det_diagonal_sign r
  have hmap : Lk'.map ((↑) : ℤ → ℚ) = Uᵀ * Lk.map (↑) * U := by
    rw [hU, diagonal_sign_mul]
    ext i j
    simp only [hLk', Matrix.map_apply, Matrix.of_apply, Int.cast_mul]
    cases r i <;> cases r j <;> simp
  let G' : GradedCompletion.space (TangleSpace.degreePart ℚ
      (fun _ : ArcIndex g f ⊕ Fin k => SiteKind.asterisk)) :=
    ⟨fun d => turnTangle R (fun _ => SiteKind.asterisk) (fun _ h => nomatch h) (G.1 d),
      fun d => turnTangle_mem_degreePart R _ (G.2 d)⟩
  have hopen : ofOpenSeries _ G' =
      JacobiSeries.mix (DiagramSpace.blockColours (C := ArcIndex g f) U) (ofOpenSeries _ G) := by
    have hc : turnColours R = DiagramSpace.blockColours (C := ArcIndex g f) U := by
      funext x y
      rcases x with a | s <;> rcases y with b | t
      · simp [turnColours, DiagramSpace.blockColours, hR, Pi.single_apply]
      · simp [turnColours, DiagramSpace.blockColours, hR]
      · simp [turnColours, DiagramSpace.blockColours, hR]
      · simp only [turnColours, DiagramSpace.blockColours, hR, hU, Sum.elim_inr, Pi.single_apply,
          diagonal_apply, Sum.inr.injEq]
        by_cases hst : s = t
        · subst hst
          simp
        · simp [hst, Ne.symm hst]
    refine GradedCompletion.ext fun d => ?_
    rw [component_ofOpenSeries, JacobiSeries.mix, GradedCompletion.component_map,
      component_ofOpenSeries, ← hc]
    exact ofOpenSpace_turnTangle R (G.1 d)
  have hsig : signatureFactor Φ Lk' = signatureFactor Φ Lk := by
    have hsym : Lk.IsSymm := Matrix.IsSymm.ext fun i j => by
      exact_mod_cast (show (Lk j i : ℚ) = Lk i j from hgG.1.apply i j)
    have hH : (Lk.map ((↑) : ℤ → ℝ)).IsHermitian := by
      ext i j
      simp [hsym.apply]
    have he : Lk'.map ((↑) : ℤ → ℝ) =
        (diagonal fun i => if r i then (-1 : ℝ) else 1)ᵀ * Lk.map (↑) *
          diagonal fun i => if r i then (-1 : ℝ) else 1 := by
      rw [diagonal_sign_mul]
      ext i j
      simp only [hLk', Matrix.map_apply, Matrix.of_apply, Int.cast_mul]
      cases r i <;> cases r j <;> simp
    rw [signatureFactor, signatureFactor, he, hH.posInertia_congr _ (isUnit_det_diagonal_sign r),
      hH.negInertia_congr _ (isUnit_det_diagonal_sign r)]
  refine ⟨?_, G', fun d => ?_, ?_, ?_⟩
  · rw [hmap, det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hUu.ne_zero hdet) hUu.ne_zero
  · rw [QTangleDecomposition.integralNu, h.closed, h.completedChordsToJacobi_withNu hΦ hG,
      completedChordsToJacobi_turn]
    exact (symmetrizeClose_turnTangle R D.closed (G.1 d)).trans (congrArg _ (hl d))
  · rw [hmap, hopen]
    exact hgG.mix_blockColours U
  · rw [hsig, hmap, hopen, gaussianIntegralAlong_mix_blockColours hgG hUu.ne_zero]

/-- **The value with the circles of the link numbered afresh.** -/
theorem IsSurgeryValue.renamed (ρ : Equiv.Perm (Fin k)) (hz : IsSurgeryValue Φ D Lk z) :
    IsSurgeryValue Φ (D.renamed (Equiv.sumCongr (Equiv.refl _) ρ))
      (Lk.submatrix ρ.symm ρ.symm) z := by
  obtain ⟨hdet, G, hl, hgG, rfl⟩ := hz
  set E : ArcIndex g f ⊕ Fin k ≃ ArcIndex g f ⊕ Fin k := Equiv.sumCongr (Equiv.refl _) ρ with hE
  have hjoin : IsJoining (skeletonKinds D.closed) (skeletonKinds (D.renamed E).closed)
      (embedPieces E) := by
    refine ⟨(isJoining_embedPieces E).toIsCutting, fun x => ?_⟩
    obtain ⟨w, rfl⟩ := E.surjective x
    rw [embedPieces_apply E.injective]
    have hw' : (D.renamed E).closed (E w) = D.closed w := congrArg D.closed (E.symm_apply_apply w)
    cases hw : D.closed w with
    | true => exact Or.inl ⟨w, rfl, by simp [skeletonKinds, hw], by simp [skeletonKinds, hw', hw]⟩
    | false =>
      exact Or.inr ⟨fun t ht => by simp [skeletonKinds, List.mem_singleton.mp ht, hw],
        Or.inl (by simp [skeletonKinds, hw', hw])⟩
  have hn : (fun x => (D.renamed E).numMinima x + if Sum.isRight x then 1 else 0) =
      fun x => (fun y => D.numMinima y + if Sum.isRight y then 1 else 0) (E.symm x) :=
    funext fun x => by
      rw [QTangleDecomposition.numMinima_renamed]
      rcases x with x | x <;> rfl
  have hmap : (Lk.submatrix ρ.symm ρ.symm).map ((↑) : ℤ → ℚ) =
      (Lk.map (↑)).submatrix ρ.symm ρ.symm := (Matrix.submatrix_map _ _ _ _).symm
  have hback : ((Lk.map ((↑) : ℤ → ℚ)).submatrix ρ.symm ρ.symm).submatrix ρ ρ =
      Lk.map (↑) := by
    ext i j
    simp
  have hopen : ofOpenSeries _ (joinPlainSeries (isJoining_embedPieces E) G) =
      JacobiSeries.recolour ℚ (Sum.map id ρ) (ofOpenSeries _ G) :=
    ofOpenSeries_joinPlainSeries_embedPieces E.injective G
  have hsig : signatureFactor Φ (Lk.submatrix ρ.symm ρ.symm) = signatureFactor Φ Lk := by
    rw [signatureFactor, signatureFactor, ← Matrix.submatrix_map,
      Matrix.posInertia_submatrix_equiv, Matrix.negInertia_submatrix_equiv]
  refine ⟨?_, joinPlainSeries (isJoining_embedPieces E) G, fun d => ?_, ?_, ?_⟩
  · rwa [hmap, det_submatrix_equiv_self]
  · rw [QTangleDecomposition.integralNu, hn, QTangleDecomposition.withNu_renamed Φ D E fun y => D.numMinima y + if Sum.isRight y then 1 else 0]
    change symmetrizeClose _ (joinPlain _ (G.1 d)) = _
    rw [symmetrizeClose_joinPlain _ _ _ hjoin, hl d, QTangleDecomposition.integralNu,
      completedChordsToJacobi_apply, completedChordsToJacobi_apply,
      CompletedChordAlgebra.component_pull, ← closeStrands_chordsToJacobi D.closed,
      ← closeStrands_chordsToJacobi (D.renamed E).closed,
      chordsToJacobi_pull_embed E.injective (fun x y => by rw [Option.some_inj, Equiv.symm_apply_eq, eq_comm]),
      closeStrands_joinSpace _ _ (isJoining_embedPieces E) hjoin]
  · rw [hmap, hopen]
    exact IsGaussianAlong.recolour id ρ (hback.symm ▸ hgG)
  · rw [hsig, hmap, hopen, gaussianIntegralAlong_recolour id ρ (hback.symm ▸ hgG), hback,
      JacobiSeries.recolour_id_apply]

variable {S S' : FramedTangleB (g + f) k}

/-- **Reversal and isotopy**: the value of a diagram of a presentation passes, with the signs of
the circles run backwards, to every diagram with the same words of a presentation isotopic with
fixed ends to the reversed one, numbered as the isotopy carries the components. -/
theorem IsSurgeryValue.exists_reverse (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    (r : Fin k → Bool) (hS : (S.reverse (fun _ => false) r).FixedEndIsotopic S')
    (hD : D.Presents (presentationComponents g f k) S) (hz : IsSurgeryValue Φ D Lk z) :
    ∃ (σ : Equiv.Perm (Fin (g + f))) (τ : Equiv.Perm (Fin k)),
      (∀ i, S'.arc (σ i) 0 = S.arc i 0) ∧
      ∀ D' : QTangleDecomposition (ArcIndex g f ⊕ Fin k),
        D'.Presents ((presentationComponents g f k).trans (Equiv.sumCongr σ τ)) S' →
        D.top = D'.top → D.bottom = D'.bottom →
        IsSurgeryValue Φ D'
          (Matrix.of fun i j => (if r i then -1 else 1) * Lk i j * (if r j then -1 else 1)) z := by
  have hcl := closed_of_presents hD
  obtain ⟨D₁, hrev, hD₁⟩ := hD.exists_isReversalOf (Sum.elim (fun _ => false) r) fun x hx => by
    rw [hcl]
    rcases x with x | x <;> simp_all
  obtain ⟨σ, τ, hσ, hD₁'⟩ := hD₁.exists_renumber (S' := S') hS
  refine ⟨σ, τ, fun i => (hσ i).trans rfl, fun D' hD' ht hb => ?_⟩
  have hcl' : D'.closed = D₁.closed := by
    obtain ⟨T, T₁, -, hT, -⟩ := hD₁'
    obtain ⟨T', T₁', -, hT', -⟩ := hD'
    exact funext fun x => (hT'.1 x).trans (hT.1 x).symm
  exact (hz.turn hΦ hG r hrev).of_eq hcl' (hD₁'.completedChordsToJacobi_withNu_eq hΦ hG hD'
    (hrev.top.trans ht) (hrev.bottom.trans hb) _)

/-- Renaming back gives the diagram back. -/
theorem QTangleDecomposition.renamed_renamed_symm {X Y : Type} (D : QTangleDecomposition X) (e : X ≃ Y) :
    (D.renamed e).renamed e.symm = D := by
  cases D
  simp [QTangleDecomposition.renamed]

/-- **Reversal and isotopy of a presentation whose arcs keep their numbers.** -/
theorem IsSurgeryValue.exists_reverse_of_arc_eq (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    (r : Fin k → Bool) (hS : (S.reverse (fun _ => false) r).FixedEndIsotopic S')
    (harc : ∀ i, S'.arc i 0 = S.arc i 0)
    (hD : D.Presents (presentationComponents g f k) S)
    (hD' : D'.Presents (presentationComponents g f k) S') (ht : D.top = D'.top)
    (hb : D.bottom = D'.bottom) (hz : IsSurgeryValue Φ D Lk z) :
    ∃ τ : Equiv.Perm (Fin k), IsSurgeryValue Φ D' (Matrix.of fun i j =>
      (if r (τ i) then -1 else 1) * Lk (τ i) (τ j) * (if r (τ j) then -1 else 1)) z := by
  obtain ⟨σ, τ, hσ, hall⟩ := hz.exists_reverse hΦ hG r hS hD
  have hσ1 : σ = 1 := Equiv.ext fun i => (Prod.mk.inj (S'.toTangleB.endPoint_injective
    (a₁ := (σ i, false)) (a₂ := (i, false)) ((hσ i).trans (harc i).symm))).1
  set E : ArcIndex g f ⊕ Fin k ≃ ArcIndex g f ⊕ Fin k :=
    Equiv.sumCongr (Equiv.refl _) τ.symm with hE
  have he : E.symm.trans (presentationComponents g f k) =
      (presentationComponents g f k).trans (Equiv.sumCongr σ τ) := by
    refine Equiv.ext fun x => ?_
    rcases x with x | x <;> simp [hE, hσ1, presentationComponents]
  have h := (hall (D'.renamed E) (he ▸ hD'.renamed E) ht hb).renamed τ
  rw [show Equiv.sumCongr (Equiv.refl (ArcIndex g f)) τ = E.symm from rfl,
    QTangleDecomposition.renamed_renamed_symm] at h
  exact ⟨τ.symm, h⟩

end FiniteTypeFoundations

end
