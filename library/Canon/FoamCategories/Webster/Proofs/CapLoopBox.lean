import Canon.FoamCategories.Webster.Proofs.CapBox
import Canon.FoamCategories.Webster.Proofs.CapLoopSides
import Canon.Lemmas.KLR.StendhalDividedIdempotent
import Canon.Lemmas.FurtherNotions.WebsterBox.Blocks

/-!
# The generator of the box of a cap

On words, the idempotent of the extremal sequence between the two red ends is `1` modulo what is
killed in the box. It absorbs the vertical strands of the labels of the sequence and kills the
crossings within a block.

## Main statements

* `FloerLinks.Webster.exists_boxWord`: the generator of the box.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FurtherNotions.Webster (blockLabels_append exists_seq_dividedSeqIdem)

/-- The labels of a sequence read from the right. -/
theorem blockLabels_reverse {I : Type*} (s : List (I × ℕ)) :
    blockLabels s.reverse = (blockLabels s).reverse := by
  induction s with
  | nil => rfl
  | cons p s ih => simp [blockLabels, blockLabels_append, ih]

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open KLR.StendhalAlgebra (dividedIdem ofTensorKLR)
open KLR.StendhalAlgebra.ofTensorKLR (segStart splitTriples mem_splitTriples segmentHom
  exists_mem_splitTriples eq_of_mem_splitTriples)
open KLRAlgebra (Seq lo hi divContent)
open FloerLinks.Webster.Stendhal (boxLabels)

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {g : I →₀ ℕ}
  (hg : Finsupp.toMultiset g = capContent C w lamPlus j) (hQ : IsParameterPolynomials C Q)

omit [Fintype I] [DecidableEq I] in
/-- The generator of the box of a cap, on words: the labels of the extremal sequence between the
red ends, and an element that is `1` in the box, absorbs these vertical strands and kills the
crossings within a block. -/
theorem exists_boxWord :
    ∃ (z : Canon.Stendhal.Triple g 2)
      (E : Canon.StendhalAlgebra hQ.toOther (boxLabels lamPlus j) g),
      z.1 = none :: (blockLabels (extremalSequence C w fun i => (lamPlus j.castSucc i : ℤ))).map
        some ++ [none] ∧
      1 - E ∈ boxRelations C Q D w lamPlus j hg hQ ∧
      E * Canon.StendhalAlgebra.e _ _ z = E ∧
      ∀ s₁ p s₂, (extremalSequence C w fun i => (lamPlus j.castSucc i : ℤ)) = s₁ ++ p :: s₂ →
        ∀ r, r + 1 < p.2 →
          E * Canon.StendhalAlgebra.tau _ _ g (1 + ((blockLabels s₁).length + r)) = 0 := by
  classical
  set S := extremalSequence C w fun i => (lamPlus j.castSucc i : ℤ) with hS
  set κ := redPlaces C w (lamPlus j.castSucc)
  set ν₃ : Fin 3 → Multiset I := fun m => divContent (dividedIdem.block S κ m)
  have hk0' : (κ 0 : ℕ) = 0 := rfl
  have hk1' : (κ 1 : ℕ) = S.length := rfl
  have hb1 : dividedIdem.block S κ 1 = S := by simp [dividedIdem.block, hk0', hk1']
  have hb0 : dividedIdem.block S κ 0 = [] := by simp [dividedIdem.block, hk0']
  have hb2 : dividedIdem.block S κ 2 = [] := by simp [dividedIdem.block, hk1']
  have hne : ∀ m : Fin 3, m ≠ 1 → Multiset.card (ν₃ m) = 0 := by
    intro m hm
    fin_cases m <;> first | exact absurd rfl hm | simp [ν₃, hb0, hb2, KLRAlgebra.divContent]
  obtain ⟨q, hq, hqidem, hqkill⟩ :=
    exists_seq_dividedSeqIdem Q (dividedIdem.block S κ 1)
  obtain ⟨s, hs, hseq⟩ := exists_mem_splitTriples (lam := capPair lamPlus j) ν₃
    (Function.update (fun m => Classical.choice (Seq.nonempty (ν₃ m))) 1 q)
  have hseq1 : ∀ a, s.seq (StendhalAlgebra.blockPos (segStart ν₃ 1)
      (StendhalAlgebra.ofTensorKLR.segStart_add_card_le ν₃ 1) a) = q a := fun a => by
    rw [hseq 1 a, Function.update_self]
  have huniq : ∀ t ∈ StendhalAlgebra.blockTriples (splitTriples (capPair lamPlus j) ν₃)
      (segStart ν₃ 1) (StendhalAlgebra.ofTensorKLR.segStart_add_card_le ν₃ 1) q, t = s := by
    intro t ht
    rw [StendhalAlgebra.mem_blockTriples] at ht
    refine eq_of_mem_splitTriples hs ht.1 fun m a => ?_
    rcases eq_or_ne m 1 with rfl | hm
    · rw [ht.2 a, hseq1]
    · exact absurd (lt_of_lt_of_eq a.isLt (hne m hm)) (Nat.not_lt_zero _)
  have hmem : s ∈ StendhalAlgebra.blockTriples (splitTriples (capPair lamPlus j) ν₃)
      (segStart ν₃ 1) (StendhalAlgebra.ofTensorKLR.segStart_add_card_le ν₃ 1) q :=
    StendhalAlgebra.mem_blockTriples.2 ⟨hs, hseq1⟩
  have hst0 : segStart ν₃ 1 = 0 := by
    rw [segStart, show Finset.Iio (1 : Fin 3) = {0} from rfl, Finset.sum_singleton,
      hne 0 (by decide)]
  have hg' : Finsupp.toMultiset g = ∑ m, ν₃ m := hg
  set n := Multiset.card (∑ m, ν₃ m) with hn
  have hn1 : n = (blockLabels S).length := by
    rw [hn, Fin.sum_univ_three, Multiset.card_add, Multiset.card_add, hne 0 (by decide),
      hne 2 (by decide), Nat.zero_add, Nat.add_zero, ← List.length_ofFn (f := q.1), hq, hb1]
  have hk0 : (s.kappa 0 : ℕ) = 0 := by
    rw [(mem_splitTriples.1 hs).1 0, show (0 : Fin 2).succ = (1 : Fin 3) from rfl, hst0]
  have hk1 : (s.kappa 1 : ℕ) = n := by
    rw [(mem_splitTriples.1 hs).1 1, show (1 : Fin 2).succ = (2 : Fin 3) from rfl, segStart,
      show Finset.Iio (2 : Fin 3) = {0, 1} from rfl, Finset.sum_pair (by decide), hn,
      Fin.sum_univ_three, Multiset.card_add, Multiset.card_add, hne 2 (by decide), Nat.add_zero]
  have hblack : ∀ a : Fin n, blackPos s.kappa a = a + 1 := fun a => by
    have h0 := (kappa_le_iff s.kappa a 0).1 (by omega)
    have h1 := mt (kappa_le_iff s.kappa a 1).2 (by omega)
    simp only [blackPos, Fin.val_zero, Fin.val_one] at h0 h1 ⊢
    omega
  have hword : (s.toTriple hg').1 = none :: (blockLabels S).map some ++ [none] := by
    refine List.ext_getElem? fun r => ?_
    rw [toTriple_val]
    rcases r with _ | r
    · rw [show (0 : ℕ) = redPos s.kappa 0 by simp [redPos, hk0], getElem?_redPos]
      simp [redPos, hk0]
    rcases lt_trichotomy r n with hr | rfl | hr
    · obtain ⟨a, ha⟩ : ∃ a : Fin (Multiset.card (ν₃ 1)), (a : ℕ) = r :=
        ⟨⟨r, by rw [← List.length_ofFn (f := q.1), hq, hb1, ← hn1]; exact hr⟩, rfl⟩
      have hv := hseq1 a
      rw [show r + 1 = blackPos s.kappa (StendhalAlgebra.blockPos (segStart ν₃ 1)
          (StendhalAlgebra.ofTensorKLR.segStart_add_card_le ν₃ 1) a) by
        rw [hblack]; simp [StendhalAlgebra.blockPos, hst0, ha], getElem?_blackPos, hv]
      rw [show blackPos s.kappa (StendhalAlgebra.blockPos (segStart ν₃ 1)
          (StendhalAlgebra.ofTensorKLR.segStart_add_card_le ν₃ 1) a) = r + 1 by
        rw [hblack]; simp [StendhalAlgebra.blockPos, hst0, ha],
        List.cons_append, List.getElem?_cons_succ,
        List.getElem?_append_left (by rw [List.length_map, ← hn1]; exact hr), List.getElem?_map,
        show blockLabels S = List.ofFn q.1 from ((congrArg blockLabels hb1).symm.trans hq.symm),
        List.getElem?_ofFn, dif_pos (ha ▸ a.isLt)]
      simp only [Option.map_some, ← ha]
      rfl
    · rw [show n + 1 = redPos s.kappa 1 by simp [redPos, hk1], getElem?_redPos]
      simp [redPos, hk1, ← hn1]
    · rw [List.getElem?_eq_none (by rw [length_word]; omega),
        List.getElem?_eq_none (by simp [← hn1]; omega)]
  set Φ : StendhalAlgebra Q (capPair lamPlus j) (∑ m, ν₃ m) :=
    dividedIdem Q (capPair lamPlus j) S κ
  have hsingle : ∀ x : KLRAlgebra Q (ν₃ 1), Φ * segmentHom Q (capPair lamPlus j) ν₃ 1 x =
      ofTensorKLR Q (capPair lamPlus j) ν₃ (PiTensorProduct.tprod k
        (Function.update (fun m => KLRAlgebra.dividedSeqIdem Q (dividedIdem.block S κ m)) 1
          (KLRAlgebra.dividedSeqIdem Q (dividedIdem.block S κ 1) * x))) := by
    intro x
    rw [← StendhalAlgebra.ofTensorKLR_mulSingle]
    refine (StendhalAlgebra.ofTensorKLR_tprod_mul_tprod _ _ _ _ _).trans ?_
    congr 2
    funext m
    rcases eq_or_ne m 1 with rfl | hm
    · rw [Function.update_self, Pi.mulSingle_eq_same]
    · rw [Function.update_of_ne hm, Pi.mulSingle_eq_of_ne hm, mul_one]
  have hidem : Φ * StendhalAlgebra.idem Q _ s = Φ := by
    rw [← Finset.sum_eq_single_of_mem (f := fun t => StendhalAlgebra.idem Q _ t) s hmem
      fun t ht hts => absurd (huniq t ht) hts,
      ← StendhalAlgebra.blockHom_idem Q (StendhalAlgebra.ofTensorKLR.isBlock_splitTriples _ ν₃ 1) q]
    refine (hsingle _).trans ?_
    rw [hqidem, Function.update_eq_self]
    rfl
  refine ⟨s.toTriple hg', StendhalAlgebra.toOther hQ (capPair lamPlus j) hg' Φ, hword, ?_, ?_, ?_⟩
  · rw [← map_one (StendhalAlgebra.toOther hQ (capPair lamPlus j) hg'), ← map_sub]
    refine (toOther_mem_boxRelations_iff (C := C) (D := D) (w := w) (hg := hg) hQ
      ((1 - Φ : StendhalAlgebra Q (capPair lamPlus j) (∑ m, ν₃ m)))).2
      (Submodule.subset_span (Or.inl ?_))
    have key : TensorProductAlgebra.flip Q (capPair lamPlus j)
        (TensorProductAlgebra.mk Q (capPair lamPlus j) (1 - Φ)) =
          1 - TensorProductAlgebra.flip Q (capPair lamPlus j)
            (TensorProductAlgebra.mk Q (capPair lamPlus j) Φ) := by
      rw [map_sub, map_sub, TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_one, map_one]
    exact Set.mem_singleton_iff.2 key
  · rw [← StendhalAlgebra.toOther_idem hQ hg', ← map_mul]
    exact congrArg _ hidem
  · intro s₁ p s₂ he r hr
    have hlt : (blockLabels s₁).length + r < Multiset.card (ν₃ 1) - 1 := by
      rw [← List.length_ofFn (f := q.1), hq, hb1, he, blockLabels_append, List.length_append]
      simp only [blockLabels, List.length_append, List.length_replicate]
      omega
    set a : Fin (Multiset.card (ν₃ 1) - 1) := ⟨_, hlt⟩
    have h0 : Φ * segmentHom Q (capPair lamPlus j) ν₃ 1 (KLRAlgebra.cross Q a q) = 0 := by
      rw [hsingle, hqkill s₁ p s₂ (hb1.trans he) r hr a rfl]
      rw [(PiTensorProduct.tprod k).map_coord_zero 1 (Function.update_self _ _ _), map_zero]
    rw [segmentHom, StendhalAlgebra.blockHom_cross, Finset.sum_eq_single_of_mem
      (⟨s, hmem⟩ : {t // t ∈ _}) (Finset.mem_attach _ _) fun t _ hts =>
        absurd (Subtype.ext (huniq t.1 t.2)) hts] at h0
    have h1 := congrArg (StendhalAlgebra.toOther hQ (capPair lamPlus j) hg') h0
    rw [map_mul, map_zero, StendhalAlgebra.toOther_cross, hblack,
      StendhalAlgebra.lo_blockPair] at h1
    have hpos : 1 + ((blockLabels s₁).length + r) =
        ((StendhalAlgebra.blockPos (segStart ν₃ 1)
          (StendhalAlgebra.ofTensorKLR.segStart_add_card_le ν₃ 1) (lo a) : Fin n) : ℕ) + 1 := by
      simp [StendhalAlgebra.blockPos, hst0, a]; omega
    have hE : StendhalAlgebra.toOther hQ (capPair lamPlus j) hg' Φ =
        StendhalAlgebra.toOther hQ (capPair lamPlus j) hg' Φ *
          Canon.StendhalAlgebra.e _ _ (s.toTriple hg') := by
      conv_lhs => rw [← hidem, map_mul, StendhalAlgebra.toOther_idem]
    have hfix : (s.toTriple hg').swap (1 + ((blockLabels s₁).length + r)) = s.toTriple hg := by
      have hlab : ∀ c, c ≤ 1 → (s.toTriple hg').1[1 + ((blockLabels s₁).length + r) + c]? =
          some (some p.1) := fun c hc => by
        rw [hword, he, show 1 + ((blockLabels s₁).length + r) + c =
          (blockLabels s₁).length + (r + c) + 1 by omega, List.cons_append,
          List.getElem?_cons_succ, blockLabels_append, List.map_append, List.append_assoc,
          List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simp [blockLabels]; omega), List.getElem?_map,
          blockLabels, List.getElem?_append_left (by simp; omega), List.getElem?_replicate_of_lt
            (by omega)]
        rfl
      obtain ⟨l₂, hspl, hl⟩ := (s.toTriple hg').exists_split_of_getElem?
        (by simpa only [Nat.add_zero] using hlab 0 (by omega)) (hlab 1 le_rfl)
      refine Canon.Stendhal.Triple.ext ?_
      rw [Canon.Stendhal.Triple.swap_val_append hspl hl]
      exact hspl.symm
    rw [hE, mul_assoc, Stendhal.e_mul_tau, hfix, hpos]
    exact h1

end FloerLinks.Webster

end
