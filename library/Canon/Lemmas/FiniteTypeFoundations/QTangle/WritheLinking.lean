import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedPresentation
import Canon.Lemmas.FiniteTypeFoundations.QTangle.BoundaryPairs
import Canon.Lemmas.FiniteTypeFoundations.QTangle.CrossingPoints
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnLinking

/-!
# The writhe and the linking numbers of a presented tangle

Two closed components of a drawn tangle cross, with signs, twice as often as they link, and the
writhe of one is its blackboard number. Both linking integrals survive the isotopies of a
presentation. So in degree one the integral of a diagram of a surgery presentation carries an
integral symmetric matrix whose block of the circles is their linking matrix.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.Presents.writhe_circle`: linking numbers from the writhe.
* `FiniteTypeFoundations.QTangleDecomposition.Presents.exists_linkingMatrix`: the matrix of a surgery
  presentation.
* `FiniteTypeFoundations.QTangleDecomposition.Presents.exists_chordCount`: the chords of degree one.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set TangleB GaussLinking
open Autonomous.WordCat (Slab)

/-- Levels that cut a tangle into windows give it a word. -/
theorem DrawnTangle.IsCut.exists_isMorseWord {a c : ℕ} {T : TangleB a c}
    {t b : NonAssocWord Bool} {ls : List Kontsevich.Level} {z : ℕ → ℝ}
    (hC : DrawnTangle.IsCut T t b ls z) :
    ∃ w : List (Slab RibbonCat.sig), T.IsMorseWord w := by
  have key : ∀ j ≤ ls.length, ∃ w, T.IsWordIn 0 T.width (z j) T.height [] w := by
    intro j hj
    induction j with
    | zero => exact ⟨_, hC.above⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      exact ⟨_, (hC.window ⟨j, hj⟩).append (hC.lt j hj).le (hC.mem_Ioo (j := j) (by omega)).2.le hw⟩
  obtain ⟨w, hw⟩ := key _ le_rfl
  exact ⟨_, hC.below.append hC.pos.le (hC.mem_Ioo le_rfl).2.le hw⟩

/-- Every parameter of a closed component is inner. -/
theorem mem_interior_circle {a c : ℕ} {j : Fin c} (σ : ℝ) :
    σ ∈ interior (familyDomain (Sum.inr j : Fin a ⊕ Fin c)) := by
  rw [show familyDomain (a := a) (c := c) (Sum.inr j) = univ from rfl, interior_univ]
  exact mem_univ σ

namespace QTangleDecomposition

variable {X : Type} [DecidableEq X] {a c : ℕ} {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}

/-- **The crossings of two drawn circles give their linking integral.** -/
theorem Draws.gaussLinking_eq_writhe {T : TangleB a c} (hT : D.Draws e T) {d d' : Fin c}
    (hd : d ≠ d') :
    gaussLinking 1 (T.circle d) (T.circle d') =
      2 * Real.pi * (D.writhe (e.symm (Sum.inr d)) (e.symm (Sum.inr d')) : ℝ) := by
  obtain ⟨z, hz⟩ := hT.exists_isPictureAt
  obtain ⟨Q, ε, hQ, hQc, hε, hsum⟩ := hz.exists_doublePoints (Sum.inr d) (Sum.inr d')
  rw [gaussLinking_circle_eq_sum_crossings hd Q (fun q => ⟨fun hq => ?_, ?_⟩) ε fun q hq => ?_,
    hsum]
  · obtain ⟨σ, -, σ', -, -, h1, h2⟩ := (hQ q).1 hq
    exact ⟨σ, σ', h1, h2⟩
  · rintro ⟨σ, σ', h1, h2⟩
    exact (hQ q).2 ⟨σ, mem_interior_circle σ, σ', mem_interior_circle σ',
      fun e' => hd (T.circle_eq_imp e').1, h1, h2⟩
  · obtain ⟨p, s, t, h⟩ := hQc q hq
    exact ⟨p, s, t, h, hε q p s t h⟩

/-- **The writhe of a drawn circle is its blackboard number.** -/
theorem Draws.boardNumber_eq_writhe {T : TangleB a c} (hT : D.Draws e T) (d : Fin c) :
    boardNumber T (Sum.inr d) = (D.writhe (e.symm (Sum.inr d)) (e.symm (Sum.inr d)) : ℝ) := by
  obtain ⟨z, hz⟩ := hT.exists_isPictureAt
  obtain ⟨Q, ε, hQ, -, hε, hsum⟩ := hz.exists_doublePoints (Sum.inr d) (Sum.inr d)
  obtain ⟨w, hw⟩ := hz.isCut.exists_isMorseWord
  rw [boardNumber_circle_eq_sum_selfCrossings hw d Q (fun q => (hQ q).trans ⟨?_, ?_⟩) ε
    (fun q _ => hε q), hsum]
  · rintro ⟨σ, -, σ', -, h⟩
    exact ⟨σ, σ', h⟩
  · rintro ⟨σ, σ', h⟩
    exact ⟨σ, mem_interior_circle σ, σ', mem_interior_circle σ', h⟩

variable {S : FramedTangleB a c}

omit [DecidableEq X] in
/-- The tangle of the picture has the linking integrals and self-linking numbers of the presented
one. -/
theorem Presents.exists_draws_linking (hD : D.Presents e S) :
    ∃ T : FramedTangleB a c, T.IsBlackboard ∧ D.Draws e T.toTangleB ∧
      (∀ d, S.selfLinking d = T.selfLinking d) ∧
      ∀ d d', d ≠ d' → gaussLinking 1 (S.circle d) (S.circle d') =
        gaussLinking 1 (T.circle d) (T.circle d') := by
  obtain ⟨T, T₁, hTb, hdr, hT₁, F, hF, hF0, hF1⟩ := hD
  refine ⟨T, hTb, hdr, fun d => ?_, fun d d' hd => ?_⟩
  · rw [selfLinking_of_isNumberedReparam hF1, hF.selfLinking_eq d 1 0,
      selfLinking_of_isNumberedReparam hF0, hT₁.selfLinking_eq]
  · obtain ⟨f, g, ⟨hf, hg, -, -, -, -, -, hcirc⟩, -⟩ := hT₁
    obtain ⟨φ, ψ, hV, -⟩ := hF0
    obtain ⟨φ', ψ', hV', -⟩ := hF1
    exact (hV'.gaussLinking_eq hd).trans
      ((gaussLinking_eq_of_contDiff_family (fun u => (F u).toTangleB) hF.1.2.2.2 hd 1 0).trans
        ((hV.gaussLinking_eq hd).trans (gaussLinking_eq_of_rescale hf hg hcirc hd)))

variable {Lk : Matrix (Fin c) (Fin c) ℤ}

/-- **Linking numbers from the writhe.** The writhe of a circle is its framing number, and the
writhe of two circles is twice their linking number, unless it is odd. -/
theorem Presents.writhe_circle (hD : D.Presents e S) (hLk : IsCircleLinkingMatrix S Lk)
    (d d' : Fin c) (hev : d ≠ d' → Even (D.writhe (e.symm (Sum.inr d)) (e.symm (Sum.inr d')))) :
    D.writhe (e.symm (Sum.inr d)) (e.symm (Sum.inr d')) = (if d = d' then 1 else 2) * Lk d d' := by
  obtain ⟨T, hTb, hdr, hself, hlink⟩ := hD.exists_draws_linking
  rcases eq_or_ne d d' with rfl | hd
  · rw [if_pos rfl, one_mul, hLk.diag_eq_round, hself, ← (boardNumber_of_isBlackboard hTb).2 d,
      hdr.boardNumber_eq_writhe, round_intCast]
  · obtain ⟨m, hm⟩ := hev hd
    obtain ⟨ε₀, hε₀, h⟩ := hLk
    obtain ⟨ε, h1, h2⟩ := ((eventually_gaussLinking_push_eq S hd).and
      (Filter.eventually_iff.2
        (Ioo_mem_nhdsGT hε₀ : Ioo (0 : ℝ) ε₀ ∈ nhdsWithin (0 : ℝ) (Ioi 0)))).exists
    rw [if_neg hd, h ε h2, curveLinkingNumber_eq, h1, hlink d d' hd,
      hdr.gaussLinking_eq_writhe hd, hm]
    have : 2 * Real.pi * ((m + m : ℤ) : ℝ) / (4 * Real.pi) = (m : ℝ) := by
      push_cast
      field_simp
      ring
    rw [this, round_intCast]
    ring

end QTangleDecomposition

/-! ### Diagrams of surgery presentations -/

namespace QTangleDecomposition

variable {g f k : ℕ} {B : BottomTopTangle g f} {S : FramedTangleB (g + f) k}
  {Lk : Matrix (Fin k) (Fin k) ℤ} {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}

/-- **The linking matrix of a diagram of a surgery presentation**: an integral symmetric matrix,
the linking matrix of the circles in their block, whose entries are the writhes of the components
with themselves and half the writhes of two components. -/
theorem Presents.exists_linkingMatrix (hS : IsSurgeryOn S B)
    (hLk : IsCircleLinkingMatrix S Lk)
    (hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S) :
    ∃ (U : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (C : Matrix (ArcIndex g f) (Fin k) ℤ),
      U.IsSymm ∧ ∀ u v, D.writhe u v =
        (if u = v then 1 else 2) * Matrix.fromBlocks U C C.transpose Lk u v := by
  obtain ⟨htop, hbot⟩ := hD.cutComponents_boundary hS
  have hev : ∀ {u v}, u ≠ v → Even (D.writhe u v) := fun {u v} h =>
    D.even_writhe h _ _ htop hbot
  let W : ArcIndex g f ⊕ Fin k → ArcIndex g f ⊕ Fin k → ℤ := fun u v =>
    if u = v then D.writhe u v else D.writhe u v / 2
  have hW : ∀ u v, D.writhe u v = (if u = v then 1 else 2) * W u v := fun u v => by
    by_cases h : u = v
    · simp [W, h]
    · obtain ⟨m, hm⟩ := hev h
      simp only [W, if_neg h, hm]
      omega
  have hsymm : ∀ u v, W u v = W v u := fun u v => by
    by_cases h : u = v
    · subst h; rfl
    · simp only [W, if_neg h, if_neg (Ne.symm h), D.writhe_symm u v]
  refine ⟨Matrix.of fun x y => W (.inl x) (.inl y), Matrix.of fun x d => W (.inl x) (.inr d),
    Matrix.IsSymm.ext fun x y => hsymm _ _, fun u v => ?_⟩
  rcases u with x | d <;> rcases v with y | d'
  · exact hW _ _
  · exact hW _ _
  · exact (hW _ _).trans (by rw [hsymm]; rfl)
  · have h := hD.writhe_circle hLk d d' fun h => hev (fun e => h (Sum.inr_injective e))
    simp only [Matrix.fromBlocks_apply₂₂, Sum.inr.injEq]
    exact h

/-- **The chords of degree one of a surgery presentation**: half the entries of the linking
matrix on the diagonal and the entries off it. -/
theorem Presents.exists_chordCount {Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)}
    (hΦ : StrandChord.IsAssociator ℚ Φ) (hG : StrandChord.IsGroupLike Φ)
    (hS : IsSurgeryOn S B) (hLk : IsCircleLinkingMatrix S Lk)
    (hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S)
    (L : ArcIndex g f ⊕ Fin k → Bool) :
    ∃ (U : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (C : Matrix (ArcIndex g f) (Fin k) ℤ),
      U.IsSymm ∧ ∀ u v,
        Jacobi.TangleSpace.chordCount ℚ (Jacobi.skeletonKinds D.closed) u v
          ((D.integralNu Φ L).1 1) =
          (if u = v then (1 / 2 : ℚ) else 1) *
            ((Matrix.fromBlocks U C C.transpose Lk u v : ℤ) : ℚ) := by
  obtain ⟨U, C, hU, h⟩ := hD.exists_linkingMatrix hS hLk
  refine ⟨U, C, hU, fun u v => ?_⟩
  rw [D.chordCount_integralNu hΦ hG, h]
  split_ifs <;> push_cast <;> ring

end QTangleDecomposition

end FiniteTypeFoundations

end
