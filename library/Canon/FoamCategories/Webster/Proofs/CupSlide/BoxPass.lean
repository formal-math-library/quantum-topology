/-
A red strand passed across all arrangements of a box at a gap.
-/
import Canon.FoamCategories.Webster.Proofs.CupSlide.PassElement
import Canon.FoamCategories.Webster.Proofs.CupStack.GapClass

/-!
# A red strand passed across a box at a gap

A red strand next to the gap of a cup passes across all arrangements of the box. The sum of the
passes is an element of the bimodule of the two transpositions of degree `0` between the middle
arrangements at the two gaps, with value the word of its crossings.

## Main statements

* `FloerLinks.Webster.RedStrip.exists_gapPass`: the strand on the right of the gap, so the gap
  moves to the right.
* `FloerLinks.Webster.RedStrip.exists_gapPass_back`: the strand on the left, so the gap moves
  to the left.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (extParams redCount)
open Canon.KLR (crossingWord passLetters)
open KLRAlgebra (lo Seq)
open RedKLR
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

section Word

variable {n : ℕ} {lam : Fin n → I → ℕ} {ν g : Multiset I} {W : List (Option I)} {P : ℕ}

/-- The middle arrangements at a gap fix each of them, on both sides. -/
theorem gapIdem_mul_idemWord (hP : P ≤ W.length) (L : Seq g) :
    gapIdem (ν := ν) Q lam g W P * idemWord Q lam (insertWord W P (boxWord (List.ofFn L.1))) =
        idemWord Q lam (insertWord W P (boxWord (List.ofFn L.1))) ∧
      idemWord Q lam (insertWord W P (boxWord (List.ofFn L.1))) *
          gapIdem (ν := ν) Q lam g W P =
        idemWord Q lam (insertWord W P (boxWord (List.ofFn L.1))) := by
  have hne : ∀ L' : Seq g, L' ≠ L →
      insertWord W P (boxWord (List.ofFn L'.1)) ≠ insertWord W P (boxWord (List.ofFn L.1)) :=
    fun L' h e => h (Subtype.ext (List.ofFn_injective
      (boxWord_injective (eq_of_insertWord_eq hP hP (by simp) e).2)))
  simp only [gapIdem_eq_sum]
  exact ⟨(Finset.sum_mul _ _ _).trans ((Finset.sum_eq_single L
      (fun L' _ h => idemWord_mul_idemWord_of_ne (hne L' h))
      fun h => absurd (Finset.mem_univ L) h).trans idemWord_mul_self),
    (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single L
      (fun L' _ h => idemWord_mul_idemWord_of_ne (hne L' h).symm)
      fun h => absurd (Finset.mem_univ L) h).trans idemWord_mul_self)⟩

/-- A word with a box inserted is one of the arrangements with the strands of the box. -/
theorem exists_word_eq_insertWord {l : ℕ} {ls : Fin l → I → ℕ} (t : StendhalTriple ls ν)
    (P : ℕ) {lam : Fin (l + 2) → I → ℕ} (L : Seq g) :
    ∃ s : StendhalTriple lam (ν + g),
      s.word = insertWord t.word P (boxWord (List.ofFn L.1)) := by
  refine exists_word_eq ?_
  rw [insertWord, ← Multiset.coe_add, ← Multiset.coe_add, add_right_comm, Multiset.coe_add,
    List.take_append_drop, coe_word, boxWord, List.cons_append, ← Multiset.cons_coe,
    ← Multiset.coe_add, ← Multiset.map_coe, Multiset.coe_singleton, Multiset.map_add,
    Multiset.replicate_add, show Multiset.replicate 2 (none : Option I) = {none} + {none} from rfl,
    (Fin.univ_val_map L.1).symm.trans L.2, ← Multiset.singleton_add]
  abel

end Word

variable {C : CartanDatum I} {N : ℕ} {lam : Fin N → I → ℕ} {σ : Equiv.Perm (Fin N)}
  {M g : Multiset I} {W : List (Option I)} {P P' : ℕ} {ls : List ℕ} {D' : CartanDatum I}
  {pair : Fin N → Fin N → ℤ}

/-- The sum over the arrangements of a box of elements between them. -/
theorem exists_gapSum (hP : P ≤ W.length) (hP' : P' ≤ W.length)
    (key : ∀ L : Seq g, ∃ x : BraidingBimodule Q lam σ M,
      idemWord (ν := M) Q lam (insertWord W P (boxWord (List.ofFn L.1))) • x = x ∧
      op (idemWord (ν := M) Q (lam ∘ ⇑σ⁻¹) (insertWord W P' (boxWord (List.ofFn L.1)))) • x = x ∧
      x ∈ BraidingBimodule.degreePiece Q lam σ M
        (fun z => WStendhalDiagram.pairDegree D' pair z.2.2) 0 ∧
      ∀ (hQ : IsParameterPolynomials C Q) (lam₀ : Fin N → I → ℕ) {μ : I →₀ ℕ}
        (hν : Finsupp.toMultiset μ = M) (π : Equiv.Perm (Fin N)) (h : lam = lam₀ ∘ ⇑π⁻¹)
        (h' : lam ∘ ⇑σ⁻¹ = lam₀ ∘ ⇑(σ * π)⁻¹),
        braidingValue hQ lam₀ hν π σ h x =
          colourValue hQ.toOther lam₀ μ (crossingWord (extParams hQ.toOther lam₀) _ ls) *
            (algebraValue hQ lam₀ hν (σ * π) h'
              (idemWord Q _ (insertWord W P' (boxWord (List.ofFn L.1))))).val) :
    ∃ θ : BraidingBimodule Q lam σ M,
      gapIdem (ν := M) Q lam g W P • θ = θ ∧
      op (gapIdem (ν := M) Q (lam ∘ ⇑σ⁻¹) g W P') • θ = θ ∧
      θ ∈ BraidingBimodule.degreePiece Q lam σ M
        (fun z => WStendhalDiagram.pairDegree D' pair z.2.2) 0 ∧
      ∀ (hQ : IsParameterPolynomials C Q) (lam₀ : Fin N → I → ℕ) {μ : I →₀ ℕ}
        (hν : Finsupp.toMultiset μ = M) (π : Equiv.Perm (Fin N)) (h : lam = lam₀ ∘ ⇑π⁻¹)
        (h' : lam ∘ ⇑σ⁻¹ = lam₀ ∘ ⇑(σ * π)⁻¹),
        braidingValue hQ lam₀ hν π σ h θ =
          colourValue hQ.toOther lam₀ μ (crossingWord (extParams hQ.toOther lam₀) _ ls) *
            (algebraValue hQ lam₀ hν (σ * π) h' (gapIdem Q _ g W P')).val := by
  choose x h₁ h₂ h₃ h₄ using key
  refine ⟨∑ L, x L, ?_, ?_, Submodule.sum_mem _ fun L _ => h₃ L, ?_⟩
  · refine Finset.smul_sum.trans (Finset.sum_congr rfl fun L _ => ?_)
    rw [← h₁ L, ← mul_smul, (gapIdem_mul_idemWord hP L).1]
  · refine Finset.smul_sum.trans (Finset.sum_congr rfl fun L _ => ?_)
    rw [← h₂ L, ← mul_smul, ← op_mul, (gapIdem_mul_idemWord hP' L).2]
  · intro hQ lam₀ μ hν π h h'
    refine (map_sum (braidingValue hQ lam₀ hν π σ h) x _).trans ?_
    rw [gapIdem_eq_sum, map_sum, IsIdempotentElem.Corner.val_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun L _ => h₄ L hQ lam₀ hν π h h'

section Step

variable [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I} {l : ℕ} {lam : Fin (l + 2) → I → ℕ} {j j' : Fin (l + 1)}
  {i₁ i₂ : Fin (l + 2 - 1)} {ν : Multiset I} {ls : Fin l → I → ℕ}

/-- **A red strand on the right of a gap passed across the box**: the element of degree `0`. -/
theorem exists_gapPass (hD : (D : ℤ) = C.index) (hw : C.IsLongestWord w)
    (hi₁ : (i₁ : ℕ) = j + 1) (hi₂ : (i₂ : ℕ) = j)
    (hlab : lam j.succ = dualWeight C w (lam j.castSucc))
    (t : StendhalTriple ls ν) {q : ℕ} (hq : t.word[q]? = some none)
    (hc : redCount (t.word.take q) = j) :
    ∃ θ : (braidingGradedBimodule C D Q lam (crossingPerm i₂ * crossingPerm i₁)
        (ν + capContent C w lam j)).carrier,
      gapIdem (ν := ν + capContent C w lam j) Q lam
        (capContent C w lam j) t.word q • θ = θ ∧
      op (gapIdem (ν := ν + capContent C w lam j) Q
        (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) (capContent C w lam j)
        t.word (q + 1)) • θ = θ ∧
      θ ∈ (braidingGradedBimodule C D Q lam (crossingPerm i₂ * crossingPerm i₁)
        (ν + capContent C w lam j)).deg 0 ∧
      ∀ (hQ : IsParameterPolynomials C Q) (lam₀ : Fin (l + 2) → I → ℕ) {μ : I →₀ ℕ}
        (hν : Finsupp.toMultiset μ = ν + capContent C w lam j)
        (π : Equiv.Perm (Fin (l + 2))) (h : lam = lam₀ ∘ ⇑π⁻¹)
        (h' : lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹ =
          lam₀ ∘ ⇑(crossingPerm i₂ * crossingPerm i₁ * π)⁻¹),
        braidingValue hQ lam₀ hν π (crossingPerm i₂ * crossingPerm i₁) h θ =
          colourValue hQ.toOther lam₀ μ (crossingWord (extParams hQ.toOther lam₀) _
            (passLetters q (Multiset.card (capContent C w lam j) + 2))) *
            (algebraValue hQ lam₀ hν (crossingPerm i₂ * crossingPerm i₁ * π) h'
              (gapIdem Q _ (capContent C w lam j) t.word (q + 1))).val := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hq
  have hW : t.word = t.word.take q ++ none :: t.word.drop (q + 1) := by
    conv_lhs => rw [← List.take_append_drop q t.word, List.drop_eq_getElem_cons hlt, he]
  have hA : (t.word.take q).length = q := List.length_take_of_le hlt.le
  refine exists_gapSum hlt.le hlt fun L => ?_
  obtain ⟨s, hs⟩ := exists_word_eq_insertWord t (q + 1)
    (lam := lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) L
  obtain ⟨u, hu, x, hx₁, hx₂, hx₃, hx₄⟩ := exists_redPass_left (k := k) (Q := Q) (scaledDatum C D)
    (redPair C D lam) (lam := lam) (i₁ := i₁) (i₂ := i₂) (by omega) (s := s)
    (A := t.word.take q) (B := t.word.drop (q + 1)) (bs := List.ofFn L.1)
    (by
      rw [hs, insertWord, List.take_add_one, hq]
      simp [boxWord])
    (by rw [hc, hi₂])
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · rw [show insertWord t.word q (boxWord (List.ofFn L.1)) = u.word by
      rw [hu, insertWord, List.drop_eq_getElem_cons hlt, he]; simp [boxWord], idemWord_word]
    exact hx₁
  · rw [← hs, idemWord_word]
    exact hx₂
  · convert hx₄ using 2
    have h1 : (lo i₁ : Fin (l + 2)) = j.succ := Fin.ext (by simp; omega)
    have h2 : (lo i₂ : Fin (l + 2)) = j.castSucc := Fin.ext (by simp; omega)
    rw [sum_scaledDegree_eq_redPair hD hw (a := lo i₂) (b := lo i₁) (by rw [h1, h2, hlab])
      (by rw [h2]; exact (Fin.univ_val_map L.1).symm.trans L.2), add_comm, sub_self]
  · intro hQ lam₀ μ hν π h h'
    rw [← hs, idemWord_word, hx₃ hQ lam₀ hν π h, map_mul, val_algebraValue_idem, hA,
      List.length_ofFn]

/-- **A red strand on the left of a gap passed across the box**: the element of degree `0`. -/
theorem exists_gapPass_back (hD : (D : ℤ) = C.index) (hw : C.IsLongestWord w)
    (hi₁ : (i₁ : ℕ) + 1 = j) (hi₂ : (i₂ : ℕ) = j) (hj : (j' : ℕ) + 1 = j)
    (hlab : lam j.succ = dualWeight C w (lam j.castSucc))
    (t : StendhalTriple ls ν) {q : ℕ} (hq : t.word[q]? = some none)
    (hc : redCount (t.word.take q) = j') :
    ∃ θ : (braidingGradedBimodule C D Q lam (crossingPerm i₂ * crossingPerm i₁)
        (ν + capContent C w lam j)).carrier,
      gapIdem (ν := ν + capContent C w lam j) Q lam
        (capContent C w lam j) t.word (q + 1) • θ = θ ∧
      op (gapIdem (ν := ν + capContent C w lam j) Q
        (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) (capContent C w lam j)
        t.word q) • θ = θ ∧
      θ ∈ (braidingGradedBimodule C D Q lam (crossingPerm i₂ * crossingPerm i₁)
        (ν + capContent C w lam j)).deg 0 ∧
      ∀ (hQ : IsParameterPolynomials C Q) (lam₀ : Fin (l + 2) → I → ℕ) {μ : I →₀ ℕ}
        (hν : Finsupp.toMultiset μ = ν + capContent C w lam j)
        (π : Equiv.Perm (Fin (l + 2))) (h : lam = lam₀ ∘ ⇑π⁻¹)
        (h' : lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹ =
          lam₀ ∘ ⇑(crossingPerm i₂ * crossingPerm i₁ * π)⁻¹),
        braidingValue hQ lam₀ hν π (crossingPerm i₂ * crossingPerm i₁) h θ =
          colourValue hQ.toOther lam₀ μ (crossingWord (extParams hQ.toOther lam₀) _
            (List.range' q (Multiset.card (capContent C w lam j) + 2))) *
            (algebraValue hQ lam₀ hν (crossingPerm i₂ * crossingPerm i₁ * π) h'
              (gapIdem Q _ (capContent C w lam j) t.word q)).val := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hq
  have hA : (t.word.take q).length = q := List.length_take_of_le hlt.le
  refine exists_gapSum hlt hlt.le fun L => ?_
  obtain ⟨s, hs⟩ := exists_word_eq_insertWord t q
    (lam := lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) L
  obtain ⟨u, hu, x, hx₁, hx₂, hx₃, hx₄⟩ := exists_redPass_right (k := k) (Q := Q)
    (scaledDatum C D) (redPair C D lam) (lam := lam) (i₁ := i₁) (i₂ := i₂) (by omega) (s := s)
    (A := t.word.take q) (B := t.word.drop (q + 1)) (bs := List.ofFn L.1)
    (by
      rw [hs, insertWord, List.drop_eq_getElem_cons hlt, he]
      simp [boxWord])
    (by rw [hc]; omega)
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · rw [show insertWord t.word (q + 1) (boxWord (List.ofFn L.1)) = u.word by
      rw [hu, insertWord, List.take_add_one, hq]; simp [boxWord], idemWord_word]
    exact hx₁
  · rw [← hs, idemWord_word]
    exact hx₂
  · convert hx₄ using 2
    have h1 : (KLRAlgebra.hi i₁ : Fin (l + 2)) = j.castSucc := Fin.ext (by simp; omega)
    have h2 : (KLRAlgebra.hi i₂ : Fin (l + 2)) = j.succ := Fin.ext (by simp; omega)
    rw [sum_scaledDegree_eq_redPair hD hw (a := KLRAlgebra.hi i₁) (b := KLRAlgebra.hi i₂)
      (by rw [h1, h2, hlab]) (by rw [h1]; exact (Fin.univ_val_map L.1).symm.trans L.2),
      redPair_comm C D (KLRAlgebra.hi i₁) (lo i₁), redPair_comm C D (KLRAlgebra.hi i₂) (lo i₁),
      sub_self]
  · intro hQ lam₀ μ hν π h h'
    rw [← hs, idemWord_word, hx₃ hQ lam₀ hν π h, map_mul, val_algebraValue_idem, hA,
      List.length_ofFn]

end Step

end FloerLinks.Webster.RedStrip

end
