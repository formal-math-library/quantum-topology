import Canon.FoamCategories.Webster.Proofs.CupSlide.PassWords
import Canon.FoamCategories.Webster.Proofs.CupSlide.ProductValues

/-!
# Dots and crossings below the middle arrangements at a gap, in the block

Below the middle arrangements at a gap of a word a dot, a crossing away from the gap and the
crossings that move the gap have the values of the same words of the coloured algebra. So two
diagrams of crossed red strands agree below a class of a cup when the words of their values agree
modulo the black strands at the left edge of the box.

## Main statements

* `FloerLinks.Webster.RedStrip.val_dotPos_mul_gapIdem`,
  `FloerLinks.Webster.RedStrip.val_crossPos_mul_gapIdem`,
  `FloerLinks.Webster.RedStrip.val_boxMove_mul_gapIdem`: the values.
* `FloerLinks.Webster.CupMiddle.prodTmul_gapClass_congr_words`: agreement below a class.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.RedStrip

open Canon.Stendhal (Triple RedAlgebra extParams redContent)
open Canon.KLR (passLetters crossingWord)
open KLR KLR.StendhalTriple RedKLR
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  (lam : Fin l → I → ℕ) {lam' : Fin l → I → ℕ} {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) (π : Equiv.Perm (Fin l)) (h : lam' = lam ∘ ⇑π⁻¹)
  {g : Multiset I} {W : List (Option I)} {P : ℕ}

/-- A combination of words has, below the middle arrangements at a gap, the value that it has
below each of their colour sequences. -/
theorem val_mul_gapIdem {a : TensorProductAlgebra Q lam' ν} {u : RedAlgebra hQ.toOther lam μ}
    (ha : ∀ (L : KLRAlgebra.Seq g) (z : Triple μ l),
      z.1 = insertWord W P (boxWord (List.ofFn L.1)) →
      (algebraValue hQ lam hν π h a).val *
          colourValue hQ.toOther lam μ (Canon.KLR.e _ (orderSeq μ π z)) =
        colourValue hQ.toOther lam μ (u * Canon.KLR.e _ (orderSeq μ π z))) :
    (algebraValue hQ lam hν π h a).val *
        (algebraValue hQ lam hν π h (gapIdem Q lam' g W P)).val =
      colourValue hQ.toOther lam μ u *
        (algebraValue hQ lam hν π h (gapIdem Q lam' g W P)).val := by
  rw [gapIdem_eq_sum, map_sum, IsIdempotentElem.Corner.val_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases hs : ∃ s : StendhalTriple lam' ν, s.word = insertWord W P (boxWord (List.ofFn L.1))
  · obtain ⟨s, hs⟩ := hs
    rw [← hs, idemWord_word, val_algebraValue_idem, ha L _ (by rw [toTriple_val, hs]), map_mul]
  · rw [idemWord_eq_zero (not_exists.1 hs), map_zero, IsIdempotentElem.Corner.val_zero,
      mul_zero, mul_zero]

/-- The middle arrangements at a gap are a sum of sequences of the order. -/
theorem exists_val_gapIdem_eq_sum :
    ∃ (ι : Type u) (_ : Fintype ι) (z : ι → Option (Canon.KLR.Seq (redContent μ l))),
      (algebraValue hQ lam hν π h (gapIdem Q lam' g W P)).val =
        ∑ i, (z i).elim 0 fun s => colourValue hQ.toOther lam μ (Canon.KLR.e _ s) := by
  refine ⟨KLRAlgebra.Seq g, inferInstance, fun L =>
    if h : ∃ s : StendhalTriple lam' ν, s.word = insertWord W P (boxWord (List.ofFn L.1)) then
      some (orderSeq μ π (h.choose.toTriple hν)) else none, ?_⟩
  rw [gapIdem_eq_sum, map_sum, IsIdempotentElem.Corner.val_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  beta_reduce
  by_cases hs : ∃ s : StendhalTriple lam' ν, s.word = insertWord W P (boxWord (List.ofFn L.1))
  · simp only [dif_pos hs]
    conv_lhs => rw [← hs.choose_spec, idemWord_word, val_algebraValue_idem]
    rfl
  · simp only [dif_neg hs]
    rw [idemWord_eq_zero (not_exists.1 hs), map_zero,
      IsIdempotentElem.Corner.val_zero]
    rfl

/-- **A dot below the middle arrangements.** -/
theorem val_dotPos_mul_gapIdem (p : ℕ) :
    (algebraValue hQ lam hν π h (dotPos Q lam' p)).val *
        (algebraValue hQ lam hν π h (gapIdem Q lam' g W P)).val =
      colourValue hQ.toOther lam μ (Canon.KLR.x _ _ p) *
        (algebraValue hQ lam hν π h (gapIdem Q lam' g W P)).val :=
  val_mul_gapIdem hQ lam hν π h fun _ z _ => by
    rw [val_algebraValue_dotPos, mul_assoc, blockUnit_mul_colourValue_e, map_mul]

/-- The letter of a word at its position after a box is inserted at a gap. -/
theorem getElem?_insertWord {X : List (Option I)} {N p : ℕ} (hP : P ≤ W.length)
    (hX : X.length = N + 2) : (insertWord W P X)[boxShiftPos P N p]? = W[p]? := by
  simp only [insertWord, boxShiftPos, List.append_assoc]
  split_ifs with h
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
  · rw [List.getElem?_append_right (by simp; omega), List.length_take, min_eq_left hP,
      List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 1
    omega

/-- **A crossing away from the gap below the middle arrangements**, where its two strands are
not both red. -/
theorem val_crossPos_mul_gapIdem {p : ℕ} (hP : P ≤ W.length) (hp : p + 1 ≠ P) {x y : Option I}
    (hx : W[p]? = some x) (hy : W[p + 1]? = some y) (hxy : x ≠ none ∨ y ≠ none) :
    (algebraValue hQ lam hν π h (crossPos Q lam' (boxShiftPos P (Multiset.card g) p))).val *
        (algebraValue hQ lam hν π h (gapIdem Q lam' g W P)).val =
      colourValue hQ.toOther lam μ
          (Canon.KLR.tau _ _ (boxShiftPos P (Multiset.card g) p)) *
        (algebraValue hQ lam hν π h (gapIdem Q lam' g W P)).val := by
  refine val_mul_gapIdem hQ lam hν π h fun L z hz => ?_
  set q := boxShiftPos P (Multiset.card g) p with hq
  have hX : (boxWord (List.ofFn L.1)).length = Multiset.card g + 2 := by simp
  have hq1 : boxShiftPos P (Multiset.card g) (p + 1) = q + 1 := by
    simp only [hq, boxShiftPos]
    split_ifs <;> omega
  have h0 : z.1[q]? = some x := by rw [hz, hq, getElem?_insertWord hP hX, hx]
  have h1 : z.1[q + 1]? = some y := by rw [hz, ← hq1, getElem?_insertWord hP hX, hy]
  obtain ⟨l₁, l₂, a, b, hs, hl⟩ := z.exists_split₂ (a := q) (by
    have := (List.getElem?_eq_some_iff.1 h1).1
    rw [← z.length_eq]
    omega)
  rw [hs, hl] at h0 h1
  simp at h0 h1
  exact val_algebraValue_crossPos_mul π hQ lam hν h hs hl (by rwa [h0, h1])

/-- **The crossings that move the gap below the middle arrangements** at the next gap, past a
black strand. -/
theorem val_boxMove_mul_gapIdem {i : I} (hi : W[P]? = some (some i)) :
    (algebraValue hQ lam hν π h (boxMove Q lam' P (Multiset.card g))).val *
        (algebraValue hQ lam hν π h (gapIdem Q lam' g W (P + 1))).val =
      colourValue hQ.toOther lam μ
          (crossingWord (extParams hQ.toOther lam) _ (passLetters P (Multiset.card g + 2))) *
        (algebraValue hQ lam hν π h (gapIdem Q lam' g W (P + 1))).val := by
  refine val_mul_gapIdem hQ lam hν π h fun L z hz => ?_
  have hlt := (List.getElem?_eq_some_iff.1 hi).1
  refine val_algebraValue_boxMove_mul π hQ lam hν h (i := i) ?_ ?_
  · rw [hz, ← hi, ← getElem?_insertWord (P := P + 1) (N := Multiset.card g) (p := P) hlt
      (show (boxWord (List.ofFn L.1)).length = Multiset.card g + 2 by simp)]
    simp [boxShiftPos]
  · rw [hz]
    simp [insertWord]
    omega

end FloerLinks.Webster.RedStrip

namespace FloerLinks.Webster.RedKLR

open Canon.KLR

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {μ μ' : I →₀ ℕ} {R : Set I} {q n : ℕ}

/-- What factors through the edge is that for an equal content. -/
theorem weightCast_mem_edgeSpan (e : μ = μ') {y : KLRAlgebra P μ}
    (hy : y ∈ edgeSpan P μ R q n) : weightCast P e y ∈ edgeSpan P μ' R q n := by
  subst e
  exact hy

end FloerLinks.Webster.RedKLR

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (extParams RedAlgebra redContent)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I} {l : ℕ} {lam lam' : Fin (l + 2) → I → ℕ} {π π' σ : Equiv.Perm (Fin (l + 2))}
  {j : Fin (l + 1)} {ν : Multiset I} {g N : I →₀ ℕ}

/-- Diagrams whose values are words above middle arrangements agree below a class when the
difference of the words is killed in the middle of the box below each sequence. -/
theorem prodTmul_gapClass_congr_words_of_mem (hg : Finsupp.toMultiset g = capContent C w lam' j)
    (hN : Finsupp.toMultiset N = ν + capContent C w lam' j) (hQ : IsParameterPolynomials C Q)
    (h : lam' = lam ∘ ⇑π⁻¹) (hcap : HasCapModules C Q D w lam' j ν) (hπ : π' = σ * π)
    (hord : π' (π⁻¹ j.castSucc) < π' (π⁻¹ j.succ))
    {t : StendhalTriple (lam' ∘ gapSkip j) ν} {P : ℕ} (hP : P ≤ t.word.length)
    (hr : Canon.Stendhal.redCount (t.word.take P) = j)
    {g' : Multiset I} {W : List (Option I)} {P' : ℕ} {lamB : Fin (l + 2) → I → ℕ}
    {M : Multiset I} (hB : lamB = lam ∘ ⇑π'⁻¹) (hM : Finsupp.toMultiset N = M)
    {u u' : RedAlgebra hQ.toOther lam N}
    (hu : ∀ x : CapPlace lam' j ν, x.triple = t → x.pos + j = P →
      ∀ s : Canon.KLR.Seq (redContent N (l + 2)),
      inMiddle (gapLeft π x) (gapRight π x)
          (pairEquiv π g hQ.toOther h (middleUnit C Q w lam' j hg hQ)) *
        (Canon.KLR.weightCast _ (gapContent_eq π x hg hN)).symm ((u - u') * Canon.KLR.e _ s) ∈
      middleKilled _ _ (pairKilled C Q D w lam π hg hQ h))
    {b b' : BraidingBimodule Q lam' σ (ν + capContent C w lam' j)}
    (hb : (algebraValue hQ lam hN π h (gapIdem Q lam' (capContent C w lam' j) t.word P)).val *
        braidingValue hQ lam hN π σ h b =
      (algebraValue hQ lam hN π h (gapIdem Q lam' (capContent C w lam' j) t.word P)).val *
        colourValue hQ.toOther lam N u *
          (algebraValue hQ lam hM π' hB (gapIdem Q lamB g' W P')).val)
    (hb' : (algebraValue hQ lam hN π h (gapIdem Q lam' (capContent C w lam' j) t.word P)).val *
        braidingValue hQ lam hN π σ h b' =
      (algebraValue hQ lam hN π h (gapIdem Q lam' (capContent C w lam' j) t.word P)).val *
        colourValue hQ.toOther lam N u' *
          (algebraValue hQ lam hM π' hB (gapIdem Q lamB g' W P')).val) :
    prodTmul (cupBimodule C Q D w lam' j ν)
        (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
        (gapClass C Q D w lam' j t P) b =
      prodTmul (cupBimodule C Q D w lam' j ν)
        (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
        (gapClass C Q D w lam' j t P) b' := by
  obtain ⟨x, rfl, rfl⟩ := exists_capPlace t (by simpa using hP) hr
  rw [gapIdem_eq_capIdem] at hb hb'
  obtain ⟨ι, _, z, hz⟩ :=
    exists_val_gapIdem_eq_sum hQ lam hM π' hB (g := g') (W := W) (P := P')
  set y : RedAlgebra hQ.toOther lam N :=
    ∑ i, (z i).elim 0 fun s => (u - u') * Canon.KLR.e _ s with hy
  refine prodTmul_gapClass_congr_of_mem hg hN hQ h x hcap hπ hord
    (y := (Canon.KLR.weightCast _ (gapContent_eq π x hg hN)).symm y) ?_ ?_
  · rw [hy, map_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases z i with _ | s
    · simp
    · exact hu x rfl rfl s
  · rw [gapMap_apply, AlgEquiv.apply_symm_apply, mul_sub, hb, hb', ← sub_mul, ← mul_sub,
      ← map_sub, mul_assoc, hz]
    refine congrArg (_ * ·) ?_
    show _ = colourValue hQ.toOther lam N y
    rw [hy, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases z i with _ | s
    · simp
    · exact (map_mul _ _ _).symm


/-- **Diagrams whose values are words above middle arrangements agree below a class when the
words agree modulo the black strands at the left edge of the box.** -/
theorem prodTmul_gapClass_congr_words (hg : Finsupp.toMultiset g = capContent C w lam' j)
    (hN : Finsupp.toMultiset N = ν + capContent C w lam' j) (hQ : IsParameterPolynomials C Q)
    (h : lam' = lam ∘ ⇑π⁻¹) (hcap : HasCapModules C Q D w lam' j ν) (hπ : π' = σ * π)
    (hord : π' (π⁻¹ j.castSucc) < π' (π⁻¹ j.succ))
    {t : StendhalTriple (lam' ∘ gapSkip j) ν} {P : ℕ} (hP : P ≤ t.word.length)
    (hr : Canon.Stendhal.redCount (t.word.take P) = j)
    {g' : Multiset I} {W : List (Option I)} {P' : ℕ} {lamB : Fin (l + 2) → I → ℕ}
    {M : Multiset I} (hB : lamB = lam ∘ ⇑π'⁻¹) (hM : Finsupp.toMultiset N = M)
    {u u' : RedAlgebra hQ.toOther lam N}
    (hu : ∀ s : Canon.KLR.Seq (redContent N (l + 2)),
      (u - u') * Canon.KLR.e _ s ∈ edgeSpan _ _ (Set.range Sum.inr) P
        (Multiset.card (capContent C w lam' j) + 2))
    {b b' : BraidingBimodule Q lam' σ (ν + capContent C w lam' j)}
    (hb : (algebraValue hQ lam hN π h (gapIdem Q lam' (capContent C w lam' j) t.word P)).val *
        braidingValue hQ lam hN π σ h b =
      (algebraValue hQ lam hN π h (gapIdem Q lam' (capContent C w lam' j) t.word P)).val *
        colourValue hQ.toOther lam N u *
          (algebraValue hQ lam hM π' hB (gapIdem Q lamB g' W P')).val)
    (hb' : (algebraValue hQ lam hN π h (gapIdem Q lam' (capContent C w lam' j) t.word P)).val *
        braidingValue hQ lam hN π σ h b' =
      (algebraValue hQ lam hN π h (gapIdem Q lam' (capContent C w lam' j) t.word P)).val *
        colourValue hQ.toOther lam N u' *
          (algebraValue hQ lam hM π' hB (gapIdem Q lamB g' W P')).val) :
    prodTmul (cupBimodule C Q D w lam' j ν)
        (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
        (gapClass C Q D w lam' j t P) b =
      prodTmul (cupBimodule C Q D w lam' j ν)
        (braidingGradedBimodule C D Q lam' σ (ν + capContent C w lam' j))
        (gapClass C Q D w lam' j t P) b' := by
  refine prodTmul_gapClass_congr_words_of_mem hg hN hQ h hcap hπ hord hP hr hB hM
    (fun x hx hp s => inMiddle_mul_mem_of_mem_edgeSpan (R := Set.range Sum.inr)
      (fun t c L ht hc v => ?_) ?_ ?_) hb hb'
  · rcases c with i | m
    · exact mul_e_mem_pairKilled_of_head hg hQ h
        (pairEquiv π g hQ.toOther h (middleUnit C Q w lam' j hg hQ) * v) ht
    · exact absurd ⟨m, rfl⟩ hc
  · rw [size_pairBox]
    omega
  · rw [size_gapLeft, size_pairBox, hp, Canon.KLR.size, hg]
    have := weightCast_mem_edgeSpan (gapContent_eq π x hg hN).symm (hu s)
    convert this using 1
    exact (Canon.KLR.weightCast _ _).injective (by
      rw [AlgEquiv.apply_symm_apply, Canon.KLR.weightCast_weightCast])

end FloerLinks.Webster.CupMiddle

end
