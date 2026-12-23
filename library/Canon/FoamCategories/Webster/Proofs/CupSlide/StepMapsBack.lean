/-
The moved cup mapped out, when its gap stands before a red strand.
-/
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepMaps

/-!
# Maps out of a cup moved back

Let a bimodule have one element at each arrangement, killed exactly by what the box kills at the
gap before a red strand, spanning there, and moved by dots and crossings as the class of the cup at
that gap. Then it is the bimodule of the cup, read for equal rows and blocks: where a black strand
on the left of the red one crosses it, the gap goes back by the crossings of the positions of the
box, up to the scalar of the strand.

## Main results

* `FloerLinks.Webster.nonempty_iso_castBimodule_cup_of_moves_back`: the isomorphism.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite CategoryTheory
open KLR.StendhalTriple
open Canon.Stendhal (redCount redCount_append)

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} [Fact (IsParameterPolynomials C Q)]
  {D : ℕ} {w : List I} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν M : Multiset I}
  {ls : Fin l → I → ℕ}

omit [Fintype I] in
/-- **A bimodule with an element at each arrangement that moves as the class of a cup before a red
strand is the bimodule of the cup.** -/
theorem nonempty_iso_castBimodule_cup_of_moves_back (hcap : HasCapModules C Q D w lamPlus j ν)
    (hs : lamPlus ∘ gapSkip j = ls) (hM : ν + capContent C w lamPlus j = M)
    {G : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D lamPlus M) ℤ}
    (r : Fin l) (hr : (r : ℕ) = j) (m : StendhalTriple ls ν → G.carrier)
    (hidem : ∀ t, TensorProductAlgebra.idem Q ls t • m t = m t)
    (hdeg : ∀ t, m t ∈ G.deg (-(D * boxShift C w (lamPlus j.castSucc) : ℤ)))
    (hker : ∀ t (x : CapPlace lamPlus j ν), x.triple.word = t.word →
      x.pos + j = redPos t.kappa r →
      ∀ (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        (z' : TensorProductAlgebra Q lamPlus M), HEq z z' →
        (op z' • m t = 0 ↔ z ∈ boxKilled C Q D w x))
    (hspan : ∀ t (y : G.carrier), ∃ z : TensorProductAlgebra Q lamPlus M,
      TensorProductAlgebra.idem Q ls t • y = op z • m t)
    (hdot : ∀ t (p : ℕ), dotPos (ν := ν) Q ls p • m t =
      op (dotPos (ν := M) Q lamPlus (boxShiftPos (redPos t.kappa r)
        (Multiset.card (capContent C w lamPlus j)) p)) • m t)
    (hfar : ∀ t (p : ℕ), p ≠ redPos t.kappa r → p + 1 ≠ redPos t.kappa r →
      crossPos (ν := ν) Q ls p • m t =
        op (crossPos (ν := M) Q lamPlus (boxShiftPos (redPos t.kappa r)
          (Multiset.card (capContent C w lamPlus j)) p)) • m (t.swapPos p))
    (hright : ∀ t (i : I), t.word[redPos t.kappa r + 1]? = some (some i) →
      crossPos (ν := ν) Q ls (redPos t.kappa r) • m t =
        op ((capScalar C Q w lamPlus j i)⁻¹ • (crossList (ν := M) Q lamPlus
            ((List.range (Multiset.card (capContent C w lamPlus j) + 2)).map
              (redPos t.kappa r + ·)) *
          crossPos Q lamPlus
            (redPos t.kappa r + (Multiset.card (capContent C w lamPlus j) + 2)))) •
          m (t.swapPos (redPos t.kappa r)))
    (hleft : ∀ t (p : ℕ) (i : I), p + 1 = redPos t.kappa r → t.word[p]? = some (some i) →
      crossPos (ν := ν) Q ls p • op (crossList (ν := M) Q lamPlus
          ((List.range (Multiset.card (capContent C w lamPlus j) + 2)).map (p + ·))) • m t =
        op (capScalar C Q w lamPlus j i • crossPos (ν := M) Q lamPlus
            (p + (Multiset.card (capContent C w lamPlus j) + 2))) • m (t.swapPos p)) :
    Nonempty (G ≅ castBimodule hs rfl rfl hM (cupBimodule C Q D w lamPlus j ν)) := by
  subst hs hM
  set N := Multiset.card (capContent C w lamPlus j)
  have hred : ∀ t : StendhalTriple (lamPlus ∘ gapSkip j) ν,
      redPos t.kappa r ≤ t.word.length ∧
        redCount (t.word.take (redPos t.kappa r)) = j := fun t =>
    ⟨(List.getElem?_eq_some_iff.1 (getElem?_redPos t r)).1.le,
      by rw [redCount_take_redPos, hr]⟩
  choose x hx hxpos using fun t => exists_capPlace (lamPlus := lamPlus) (j := j) t
    (P := redPos t.kappa r) (by simpa using (hred t).1) (hred t).2
  refine nonempty_cupBimodule_iso hcap x hx m hidem hdeg
    (fun t z => hker t (x t) (by rw [hx]) (hxpos t) z z HEq.rfl) hspan fun t p a ha => ?_
  have hγ : ∀ t, gapClass C Q D w lamPlus j t ((x t).pos + j) =
      gapClass C Q D w lamPlus j t (redPos t.kappa r) := fun t => by rw [hxpos]
  simp only [hγ]
  obtain ⟨hP, hc⟩ := hred t
  set q := redPos t.kappa r with hq
  rcases ha with rfl | rfl
  · refine ⟨t, 1, 1, dotPos Q lamPlus (boxShiftPos q N p), by simp, ?_, ?_⟩
    · rw [op_one, one_smul, dotPos_smul_gapClass hP hc]
    · rw [op_one, one_smul, hdot]
  have hz : crossPos Q (lamPlus ∘ gapSkip j) p *
      TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) t = 0 →
      ∃ (t' : StendhalTriple (lamPlus ∘ gapSkip j) ν)
        (z y z' : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)),
        op y • op z • gapClass C Q D w lamPlus j t q = gapClass C Q D w lamPlus j t q ∧
        crossPos Q (lamPlus ∘ gapSkip j) p • op z • gapClass C Q D w lamPlus j t q =
          op z' • gapClass C Q D w lamPlus j t' (redPos t'.kappa r) ∧
        crossPos Q (lamPlus ∘ gapSkip j) p • op z • m t = op z' • m t' := fun h => by
    refine ⟨t, 1, 1, 0, by simp, ?_, ?_⟩
    · rw [op_one, one_smul, ← idem_smul_gapClass t, smul_smul, h, zero_smul, op_zero, zero_smul]
    · rw [op_one, one_smul, ← hidem t, smul_smul, h, zero_smul, op_zero, zero_smul]
  by_cases hpq : p = q
  · subst hpq
    rcases hnext : t.word[q + 1]? with _ | ⟨_ | i⟩
    · exact hz (crossPos_mul_idem_eq_zero t (.inl (List.getElem?_eq_none_iff.1 hnext)))
    · exact hz (crossPos_mul_idem_eq_zero t (.inr ⟨getElem?_redPos t r, hnext⟩))
    obtain ⟨hq', hi', hc'⟩ := redPos_swapPos_right t r hnext
    rw [hr] at hc'
    refine ⟨t.swapPos q, 1, 1, (capScalar C Q w lamPlus j i)⁻¹ •
        (crossList Q lamPlus ((List.range (N + 2)).map (q + ·)) *
          crossPos Q lamPlus (q + (N + 2))), by simp, ?_, ?_⟩
    · rw [op_one, one_smul, crossPos_smul_gapClass hP hc (by omega), hq', boxShiftPos,
        if_neg (lt_irrefl _), gapClass_eq_moveBack_smul hi' hc', smul_smul, ← op_mul,
        smul_mul_assoc]
    · rw [op_one, one_smul]
      exact hright t i hnext
  by_cases hpl : p + 1 = q
  · have hred' : t.word[p + 1]? = some none := hpl ▸ getElem?_redPos t r
    have hlt : p < t.word.length := by
      have := (List.getElem?_eq_some_iff.1 hred').1
      omega
    rcases hprev : t.word[p]'hlt with _ | i
    · exact hz (crossPos_mul_idem_eq_zero t
        (.inr ⟨List.getElem?_eq_some_iff.2 ⟨hlt, hprev⟩, hred'⟩))
    have hi : t.word[p]? = some (some i) := List.getElem?_eq_some_iff.2 ⟨hlt, hprev⟩
    obtain ⟨hq', -, -⟩ := redPos_swapPos_left t r hpl hi
    have hc' : redCount (t.word.take p) = j := by
      rw [← hpl, List.take_add_one, hi, redCount_append] at hc
      simpa using hc
    have hc'' : redCount (t.word.take (p + 1)) = j := hpl ▸ hc
    refine ⟨t.swapPos p, crossList Q lamPlus ((List.range (N + 2)).map (p + ·)),
      (capScalar C Q w lamPlus j i)⁻¹ • boxMove Q lamPlus p N,
      capScalar C Q w lamPlus j i • crossPos Q lamPlus (p + (N + 2)), ?_, ?_,
      hleft t p i hpl hi⟩
    · rw [← hpl, ← gapClass_moveBack hi hc', smul_smul, ← op_mul, ← Algebra.smul_def, smul_smul,
        mul_inv_cancel₀ (capScalar_ne_zero i), one_smul, ← gapClass_move (hpl ▸ hP) hc' hc'']
    · rw [← hpl, ← gapClass_moveBack hi hc', smul_comm,
        crossPos_smul_gapClass (by omega) hc' (by omega), boxShiftPos, if_neg (lt_irrefl _), hq',
        smul_smul, ← op_mul, ← Algebra.commutes, ← Algebra.smul_def]
  have hq' : redPos (t.swapPos p).kappa r = q := redPos_eq_of_redCount _
    (by rw [word_swapPos, Canon.KLR.swapAt_getElem? _ (by omega) (by omega)]
        exact getElem?_redPos t r)
    (by rw [word_swapPos, redCount_take_swapAt _ hpl, redCount_take_redPos])
  refine ⟨t.swapPos p, 1, 1, crossPos Q lamPlus (boxShiftPos q N p), by simp, ?_, ?_⟩
  · rw [op_one, one_smul, crossPos_smul_gapClass hP hc hpl, hq']
  · rw [op_one, one_smul]
    exact hfar t p hpq hpl

end FloerLinks.Webster

end
