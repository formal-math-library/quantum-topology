/-
The moved cup mapped out, from the moves of one element at each arrangement.
-/
import Canon.FoamCategories.Webster.Proofs.CupSlide.CupMaps
import Canon.FoamCategories.Webster.Proofs.CupSlide.GapBack
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeBimodules
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidValue

/-!
# Maps out of a moved cup

Let a bimodule have one element at each arrangement, killed exactly by what the box kills at the
gap behind a red strand, spanning there, and moved by dots and crossings as the class of the cup at
that gap. Then it is the bimodule of the cup, read for equal rows and blocks: the gap behind the
red strand goes to the next one and back by the crossings of the positions of the box.

## Main results

* `FloerLinks.Webster.nonempty_iso_castBimodule_cup_of_moves`: the isomorphism.
* `FloerLinks.Webster.val_algebraValue_eq_of_heq`: values of equal diagrams of equal blocks.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite CategoryTheory
open KLR.StendhalTriple
open Canon.Stendhal (redCount redCount_append)

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

/-- Equal diagrams of equal blocks have equal values. -/
theorem val_algebraValue_eq_of_heq {C : CartanDatum I} {l : ℕ} {lam lam' : Fin l → I → ℕ}
    {A B : Multiset I} {N : I →₀ ℕ} (hQ : IsParameterPolynomials C Q)
    (hA : Finsupp.toMultiset N = A) (hB : Finsupp.toMultiset N = B) (π : Equiv.Perm (Fin l))
    (h : lam' = lam ∘ ⇑π⁻¹) {z : TensorProductAlgebra Q lam' A}
    {z' : TensorProductAlgebra Q lam' B} (hz : HEq z z') :
    (RedStrip.algebraValue hQ lam hA π h z).val =
      (RedStrip.algebraValue hQ lam hB π h z').val := by
  subst hA hB
  obtain rfl := eq_of_heq hz
  rfl

/-- A crossing vanishes at an arrangement without two strands that may cross there. -/
theorem crossPos_mul_idem_eq_zero {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
    (t : StendhalTriple lam ν) {p : ℕ}
    (h : t.word.length ≤ p + 1 ∨ t.word[p]? = some none ∧ t.word[p + 1]? = some none) :
    crossPos Q lam p * TensorProductAlgebra.idem Q lam t = 0 := by
  rw [crossPos_mul_idem]
  rcases h with h | ⟨h1, h2⟩
  · rw [StendhalAlgebra.tauAt_eq_zero_of_le Q t (by simpa using h), map_zero]
  · rw [StendhalAlgebra.tauAt_eq_zero_of_red Q t h1 h2, map_zero]

/-- An exchange of the strands in a red position and the next one moves the red strand there. -/
theorem redPos_swapPos_right {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
    (t : StendhalTriple lam ν) (r : Fin l) {i : I}
    (hi : t.word[redPos t.kappa r + 1]? = some (some i)) :
    redPos (t.swapPos (redPos t.kappa r)).kappa r = redPos t.kappa r + 1 ∧
      (t.swapPos (redPos t.kappa r)).word[redPos t.kappa r]? = some (some i) ∧
      redCount ((t.swapPos (redPos t.kappa r)).word.take (redPos t.kappa r)) = r := by
  have hq : t.word[redPos t.kappa r]? = some none := getElem?_redPos t r
  have hc : redCount (t.word.take (redPos t.kappa r)) = r := redCount_take_redPos t r
  obtain ⟨l₁, l₂, hl, hlen, -⟩ := exists_split_pair hq hi
  have hw : (t.swapPos (redPos t.kappa r)).word = l₁ ++ some i :: none :: l₂ := by
    rw [word_swapPos, hl, hlen, Canon.KLR.swapAt_append]
  rw [hl, List.take_left' hlen.symm] at hc
  refine ⟨redPos_eq_of_redCount _ ?_ ?_, ?_, ?_⟩
  · rw [hw, List.getElem?_append_right (by omega)]
    simp [hlen]
  · rw [hw, List.take_append, List.take_of_length_le (by omega)]
    simp [hlen, redCount_append, hc]
  · rw [hw, List.getElem?_append_right (by omega)]
    simp [hlen]
  · rw [hw, List.take_left' hlen.symm, hc]

/-- An exchange of the strands in the position before a red one and there moves it back. -/
theorem redPos_swapPos_left {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
    (t : StendhalTriple lam ν) (r : Fin l) {p : ℕ} {i : I} (hp : p + 1 = redPos t.kappa r)
    (hi : t.word[p]? = some (some i)) :
    redPos (t.swapPos p).kappa r = p ∧ (t.swapPos p).word[p + 1]? = some (some i) ∧
      redCount ((t.swapPos p).word.take (p + 1)) = r + 1 := by
  have hq : t.word[p + 1]? = some none := hp ▸ getElem?_redPos t r
  have hc : redCount (t.word.take (p + 1)) = r := hp ▸ redCount_take_redPos t r
  obtain ⟨l₁, l₂, hl, hlen, -⟩ := exists_split_pair hi hq
  have hw : (t.swapPos p).word = l₁ ++ none :: some i :: l₂ := by
    rw [word_swapPos, hl, hlen, Canon.KLR.swapAt_append]
  rw [hl, List.take_append, List.take_of_length_le (by omega)] at hc
  simp [hlen, redCount_append] at hc
  refine ⟨redPos_eq_of_redCount _ ?_ ?_, ?_, ?_⟩
  · rw [hw, List.getElem?_append_right (by omega)]
    simp [hlen]
  · rw [hw, List.take_left' hlen.symm, hc]
  · rw [hw, List.getElem?_append_right (by omega)]
    simp [hlen]
  · rw [hw, List.take_append, List.take_of_length_le (by omega)]
    simp [hlen, redCount_append, hc]

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} [Fact (IsParameterPolynomials C Q)]
  {D : ℕ} {w : List I} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν M : Multiset I}
  {ls : Fin l → I → ℕ}

omit [Fintype I] in
/-- **A bimodule with an element at each arrangement that moves as the class of a cup behind a red
strand is the bimodule of the cup.** -/
theorem nonempty_iso_castBimodule_cup_of_moves (hcap : HasCapModules C Q D w lamPlus j ν)
    (hs : lamPlus ∘ gapSkip j = ls) (hM : ν + capContent C w lamPlus j = M)
    {G : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D lamPlus M) ℤ}
    (r : Fin l) (hr : (r : ℕ) + 1 = j) (m : StendhalTriple ls ν → G.carrier)
    (hidem : ∀ t, TensorProductAlgebra.idem Q ls t • m t = m t)
    (hdeg : ∀ t, m t ∈ G.deg (-(D * boxShift C w (lamPlus j.castSucc) : ℤ)))
    (hker : ∀ t (x : CapPlace lamPlus j ν), x.triple.word = t.word →
      x.pos + j = redPos t.kappa r + 1 →
      ∀ (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        (z' : TensorProductAlgebra Q lamPlus M), HEq z z' →
        (op z' • m t = 0 ↔ z ∈ boxKilled C Q D w x))
    (hspan : ∀ t (y : G.carrier), ∃ z : TensorProductAlgebra Q lamPlus M,
      TensorProductAlgebra.idem Q ls t • y = op z • m t)
    (hdot : ∀ t (p : ℕ), dotPos (ν := ν) Q ls p • m t =
      op (dotPos (ν := M) Q lamPlus (boxShiftPos (redPos t.kappa r + 1)
        (Multiset.card (capContent C w lamPlus j)) p)) • m t)
    (hfar : ∀ t (p : ℕ), p ≠ redPos t.kappa r → p + 1 ≠ redPos t.kappa r →
      crossPos (ν := ν) Q ls p • m t =
        op (crossPos (ν := M) Q lamPlus (boxShiftPos (redPos t.kappa r + 1)
          (Multiset.card (capContent C w lamPlus j)) p)) • m (t.swapPos p))
    (hright : ∀ t (i : I), t.word[redPos t.kappa r + 1]? = some (some i) →
      crossPos (ν := ν) Q ls (redPos t.kappa r) •
          op (boxMove (ν := M) Q lamPlus (redPos t.kappa r + 1)
            (Multiset.card (capContent C w lamPlus j))) • m t =
        op (crossPos (ν := M) Q lamPlus (redPos t.kappa r)) • m (t.swapPos (redPos t.kappa r)))
    (hleft : ∀ t (p : ℕ) (i : I), p + 1 = redPos t.kappa r → t.word[p]? = some (some i) →
      crossPos (ν := ν) Q ls p • m t =
        op (boxMove (ν := M) Q lamPlus (redPos t.kappa r)
            (Multiset.card (capContent C w lamPlus j)) * crossPos Q lamPlus p) •
          m (t.swapPos p)) :
    Nonempty (G ≅ castBimodule hs rfl rfl hM (cupBimodule C Q D w lamPlus j ν)) := by
  subst hs hM
  set N := Multiset.card (capContent C w lamPlus j)
  have hred : ∀ t : StendhalTriple (lamPlus ∘ gapSkip j) ν,
      redPos t.kappa r + 1 ≤ t.word.length ∧
        redCount (t.word.take (redPos t.kappa r + 1)) = j := fun t => by
    have h := List.getElem?_eq_some_iff.1 (getElem?_redPos t r)
    refine ⟨h.1, ?_⟩
    rw [List.take_add_one, getElem?_redPos, redCount_append, redCount_take_redPos, ← hr]
    simp
  choose x hx hxpos using fun t => exists_capPlace (lamPlus := lamPlus) (j := j) t
    (P := redPos t.kappa r + 1) (by simpa using (hred t).1) (hred t).2
  refine nonempty_cupBimodule_iso hcap x hx m hidem hdeg
    (fun t z => hker t (x t) (by rw [hx]) (hxpos t) z z HEq.rfl) hspan fun t p a ha => ?_
  have hγ : ∀ t, gapClass C Q D w lamPlus j t ((x t).pos + j) =
      gapClass C Q D w lamPlus j t (redPos t.kappa r + 1) := fun t => by rw [hxpos]
  simp only [hγ]
  obtain ⟨hP, hc⟩ := hred t
  set q := redPos t.kappa r with hq
  rcases ha with rfl | rfl
  · refine ⟨t, 1, 1, dotPos Q lamPlus (boxShiftPos (q + 1) N p), by simp, ?_, ?_⟩
    · rw [op_one, one_smul, dotPos_smul_gapClass hP hc]
    · rw [op_one, one_smul, hdot]
  have hz : crossPos Q (lamPlus ∘ gapSkip j) p *
      TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) t = 0 →
      ∃ (t' : StendhalTriple (lamPlus ∘ gapSkip j) ν)
        (z y z' : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)),
        op y • op z • gapClass C Q D w lamPlus j t (q + 1) =
          gapClass C Q D w lamPlus j t (q + 1) ∧
        crossPos Q (lamPlus ∘ gapSkip j) p • op z • gapClass C Q D w lamPlus j t (q + 1) =
          op z' • gapClass C Q D w lamPlus j t' (redPos t'.kappa r + 1) ∧
        crossPos Q (lamPlus ∘ gapSkip j) p • op z • m t = op z' • m t' := fun h => by
    refine ⟨t, 1, 1, 0, by simp, ?_, ?_⟩
    · rw [op_one, one_smul, ← idem_smul_gapClass t, smul_smul, h, zero_smul, op_zero, zero_smul]
    · rw [op_one, one_smul, ← hidem t, smul_smul, h, zero_smul, op_zero, zero_smul]
  by_cases hpq : p = q
  · subst hpq
    rcases hnext : t.word[q + 1]? with _ | ⟨_ | i⟩
    · exact hz (crossPos_mul_idem_eq_zero t (.inl (List.getElem?_eq_none_iff.1 hnext)))
    · exact hz (crossPos_mul_idem_eq_zero t (.inr ⟨getElem?_redPos t r, hnext⟩))
    obtain ⟨hq', hi', -⟩ := redPos_swapPos_right t r hnext
    have hlen := (List.getElem?_eq_some_iff.1 hnext).1
    have hc' : redCount (t.word.take (q + 1 + 1)) = j := by
      rw [List.take_add_one, hnext, redCount_append, hc]
      simp
    refine ⟨t.swapPos q, boxMove Q lamPlus (q + 1) N, (capScalar C Q w lamPlus j i)⁻¹ •
        crossList Q lamPlus ((List.range (N + 2)).map (q + 1 + ·)),
      crossPos Q lamPlus q, ?_, ?_, hright t i hnext⟩
    · rw [← gapClass_move hlen hc hc']
      exact (gapClass_eq_moveBack_smul hnext hc).symm
    · rw [← gapClass_move hlen hc hc', crossPos_smul_gapClass hlen hc' (by omega), hq',
        boxShiftPos, if_pos (by omega)]
  by_cases hpl : p + 1 = q
  · have hred' : t.word[p + 1]? = some none := hpl ▸ getElem?_redPos t r
    have hlt : p < t.word.length := by
      have := (List.getElem?_eq_some_iff.1 hred').1
      omega
    rcases hprev : t.word[p]'hlt with _ | i
    · exact hz (crossPos_mul_idem_eq_zero t
        (.inr ⟨List.getElem?_eq_some_iff.2 ⟨hlt, hprev⟩, hred'⟩))
    have hi : t.word[p]? = some (some i) := List.getElem?_eq_some_iff.2 ⟨hlt, hprev⟩
    obtain ⟨hq', hi', hc'⟩ := redPos_swapPos_left t r hpl hi
    rw [hr, hpl] at hc'
    have hc'' : redCount ((t.swapPos p).word.take (q + 1)) = j := by
      rw [List.take_add_one, ← hpl, hi', redCount_append, hpl, hc']
      simp
    refine ⟨t.swapPos p, 1, 1, boxMove Q lamPlus q N * crossPos Q lamPlus p, by simp, ?_, ?_⟩
    · rw [op_one, one_smul, crossPos_smul_gapClass hP hc (by omega), hq', hpl, boxShiftPos,
        if_pos (by omega), gapClass_move (by rw [length_word] at hP ⊢; exact hP) hc' hc'',
        smul_smul, ← op_mul]
    · rw [op_one, one_smul]
      exact hleft t p i hpl hi
  have hq' : redPos (t.swapPos p).kappa r = q := redPos_eq_of_redCount _
    (by rw [word_swapPos, Canon.KLR.swapAt_getElem? _ (by omega) (by omega)]
        exact getElem?_redPos t r)
    (by rw [word_swapPos, redCount_take_swapAt _ hpl, redCount_take_redPos])
  refine ⟨t.swapPos p, 1, 1, crossPos Q lamPlus (boxShiftPos (q + 1) N p), by simp, ?_, ?_⟩
  · rw [op_one, one_smul, crossPos_smul_gapClass hP hc (by omega), hq']
  · rw [op_one, one_smul]
    exact hfar t p hpq hpl

end FloerLinks.Webster

end
