import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxBelow

/-!
# The box of a cup at the first place and the reflection

Turning diagrams upside down commutes with putting the box in front of the other strands.

## Main statements

* `FloerLinks.Webster.CupFirst.flip_placedBox`, `FloerLinks.Webster.CupFirst.flip_boxBelow`:
  the reflection commutes with placing the box.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open FloerLinks.Webster.Stendhal (frame)
open KLRAlgebra (lo hi)
open scoped Classical

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I}

omit [Fintype I] in
/-- A placed generator is the generator inserted in front. -/
theorem placedBox_gen (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (e : StendhalAlgebra.Gen (capPair lamPlus (0 : Fin (l + 1))) (capContent C w lamPlus 0)) :
    placedBox C Q w lamPlus t
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k e))) =
      insertGen (frontPlace t) e :=
  (placedBox_toOther t _).trans (toBelow_hom_gen _ _ _ (frontPlace t) e)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Exchanging two neighbours in the box in front. -/
theorem insertTriple_swap {g : Multiset I}
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    {s : StendhalTriple (capPair lamPlus (0 : Fin (l + 1))) g} {a : Fin (Multiset.card g - 1)}
    (h : s.Adjacent a) {b : Fin (Multiset.card (ν + g) - 1)} (hb : (b : ℕ) = a) :
    (insertTriple (frontPlace t) s).swap b = insertTriple (frontPlace t) (s.swap a) := by
  refine word_injective ?_
  have hb' : (b : ℕ) = (frontPlace t).pos + a := by
    rw [hb]; exact (Nat.zero_add _).symm
  have hadj := adjacent_insertTriple (frontPlace t) h hb'
  have hlo : blackPos (insertTriple (frontPlace t) s).kappa (lo b) =
      blackPos s.kappa (lo a) := by
    rw [blackPos_insertTriple (frontPlace t) s (lo a) (b := lo b) (by simp [hb'])]
    exact Nat.zero_add _
  have hlt := blackPos_lt s.kappa (hi a)
  rw [Adjacent.blackPos_hi h] at hlt
  rw [← hadj.swapPos_eq, hlo, word_swapPos, ← h.swapPos_eq, word_insertTriple, word_insertTriple,
    word_swapPos]
  simp only [frontPlace, CapPlace.pos, CapPlace.triple, Fin.val_zero, List.take_zero,
    List.nil_append, List.drop_zero, Nat.add_zero]
  rw [Canon.KLR.swapAt_append_left]
  rw [StendhalTriple.length_word]
  exact hlt

omit [Fintype I] in
/-- The reflection of an inserted generator is the inserted reflection. -/
theorem flip_insertGen (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (e : StendhalAlgebra.Gen (capPair lamPlus (0 : Fin (l + 1))) (capContent C w lamPlus 0)) :
    TensorProductAlgebra.flip Q lamPlus (insertGen (frontPlace t) e) =
      placedBox C Q w lamPlus t (TensorProductAlgebra.flip Q _
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k e)))) := by
  rcases e with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t'⟩, h⟩ | ⟨⟨m, s, t'⟩, h⟩
  · show TensorProductAlgebra.flip Q lamPlus
      (TensorProductAlgebra.idem Q lamPlus (insertTriple (frontPlace t) s)) =
      placedBox C Q w lamPlus t (TensorProductAlgebra.flip Q _ (TensorProductAlgebra.idem Q _ s))
    rw [TensorProductAlgebra.flip_idem, TensorProductAlgebra.flip_idem, placedBox_idem]
  · show TensorProductAlgebra.flip Q lamPlus (dotAt Q lamPlus ((frontPlace t).pos + a) *
        TensorProductAlgebra.idem Q lamPlus (insertTriple (frontPlace t) s)) =
      placedBox C Q w lamPlus t (TensorProductAlgebra.flip Q _
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ a s)))
    have hlt : (frontPlace t).pos + (a : ℕ) < Multiset.card (ν + capContent C w lamPlus 0) := by
      rw [Multiset.card_add]
      exact Nat.lt_of_lt_of_le (by show 0 + (a : ℕ) < _; rw [Nat.zero_add]; exact a.isLt)
        (Nat.le_add_left _ _)
    rw [TensorProductAlgebra.flip_mk Q (capPair lamPlus 0), StendhalAlgebra.flip_dot,
      dotAt_mul_idem_eq ⟨_, hlt⟩, TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_dot,
      ← dotAt_mul_idem_eq]
    exact (placedBox_gen t (Sum.inr (Sum.inl (a, s)))).symm
  · show TensorProductAlgebra.flip Q lamPlus (crossAt Q lamPlus ((frontPlace t).pos + a) *
        TensorProductAlgebra.idem Q lamPlus (insertTriple (frontPlace t) s)) =
      placedBox C Q w lamPlus t (TensorProductAlgebra.flip Q _
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.cross Q _ a s h)))
    have hlt : (frontPlace t).pos + (a : ℕ) <
        Multiset.card (ν + capContent C w lamPlus 0) - 1 := by
      have := a.isLt
      rw [Multiset.card_add]
      show 0 + (a : ℕ) < _
      omega
    have hadj := adjacent_insertTriple (frontPlace t) h (b := ⟨_, hlt⟩) rfl
    rw [TensorProductAlgebra.flip_mk Q (capPair lamPlus 0), StendhalAlgebra.flip_cross,
      crossAt_mul_idem_eq hadj, TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_cross,
      ← crossAt_mul_idem_eq, insertTriple_swap t h (Nat.zero_add _)]
    exact (placedBox_gen t (Sum.inr (Sum.inr (Sum.inl ⟨(a, s.swap a), h⟩)))).symm
  · show TensorProductAlgebra.flip Q lamPlus
      (TensorProductAlgebra.idem Q lamPlus (insertTriple (frontPlace t) t') *
          redAt Q lamPlus ⟨(0 : Fin (l + 1)) + (m : ℕ), by omega⟩ *
        TensorProductAlgebra.idem Q lamPlus (insertTriple (frontPlace t) s)) =
      placedBox C Q w lamPlus t (TensorProductAlgebra.flip Q _
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h)))
    have h' := step_insertTriple (frontPlace t) h
    rw [TensorProductAlgebra.flip_mk Q (capPair lamPlus 0), StendhalAlgebra.flip_up,
      (idem_mul_redAt_mul_idem_eq h').1, TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_up,
      ← (idem_mul_redAt_mul_idem_eq h').2]
    exact (placedBox_gen t (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m, s, t'), h⟩))))).symm
  · show TensorProductAlgebra.flip Q lamPlus
      (TensorProductAlgebra.idem Q lamPlus (insertTriple (frontPlace t) s) *
          redAt Q lamPlus ⟨(0 : Fin (l + 1)) + (m : ℕ), by omega⟩ *
        TensorProductAlgebra.idem Q lamPlus (insertTriple (frontPlace t) t')) =
      placedBox C Q w lamPlus t (TensorProductAlgebra.flip Q _
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ h)))
    have h' := step_insertTriple (frontPlace t) h
    rw [TensorProductAlgebra.flip_mk Q (capPair lamPlus 0), StendhalAlgebra.flip_down,
      (idem_mul_redAt_mul_idem_eq h').2, TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_down,
      ← (idem_mul_redAt_mul_idem_eq h').1]
    exact (placedBox_gen t (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m, s, t'), h⟩))))).symm

omit [Fintype I] in
/-- **The reflection commutes with placing the box.** -/
theorem flip_placedBox (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (b : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) :
    TensorProductAlgebra.flip Q lamPlus (placedBox C Q w lamPlus t b) =
      placedBox C Q w lamPlus t (TensorProductAlgebra.flip Q _ b) := by
  obtain ⟨b', rfl⟩ := TensorProductAlgebra.mk_surjective Q _ b
  obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q _ b'
  induction v using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      map_smul, map_smul, ← TensorProductAlgebra.sum_idem Q (capPair lamPlus (0 : Fin (l + 1))),
      map_sum, map_sum, map_sum, map_sum]
    refine congrArg (r • ·) (Finset.sum_congr rfl fun s _ => ?_)
    rw [placedBox_idem, TensorProductAlgebra.flip_idem, TensorProductAlgebra.flip_idem,
      placedBox_idem]
  | grade1 e => rw [placedBox_gen]; exact flip_insertGen t e
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_mul,
      map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

omit [Fintype I] in
/-- The reflection commutes with the box in front of all arrangements. -/
theorem flip_boxBelow
    (b : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) :
    TensorProductAlgebra.flip Q lamPlus (boxBelow C Q w lamPlus ν b) =
      boxBelow C Q w lamPlus ν (TensorProductAlgebra.flip Q _ b) :=
  (map_sum (TensorProductAlgebra.flip Q lamPlus) _ _).trans
    (Finset.sum_congr rfl fun t _ => flip_placedBox t b)

end FloerLinks.Webster.CupFirst

end
