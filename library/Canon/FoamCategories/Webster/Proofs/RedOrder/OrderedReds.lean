import Canon.FoamCategories.Webster.Proofs.RedOrder.Origin
import Canon.Other.Proofs.Lemmas.QuantumGroup.ThetaSeries

/-!
# Ordered red colours

With one auxiliary red strand of weight `1` on every red colour of the extended datum, the graded
dimensions modulo red dots between the colour sequences of two triples are those of `T^λ`: both
are the twisted Shapovalov form of the standard vectors, by the same recursions at the last
strand.

## Main statements

* `FloerLinks.Webster.RedOrder.eval₂_seqGdim_toSeq`: the graded dimension is the form.
* `FloerLinks.Webster.RedOrder.seqGdim_toSeq`: it is the graded dimension of `T^λ`.
-/

noncomputable section

namespace FloerLinks.Webster.RedOrder

universe u v

open Canon Canon.Stendhal
open Canon.QuantumGroup Canon.QuantumGroup.HighestWeightTensor
open LaurentPolynomial (T eval₂)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u}

/-- An integral Laurent polynomial is determined by its value at `q`. -/
theorem eval₂_qVar_injective :
    Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qVar) :=
  fun _ _ h => QuantumSeed.eval₂_qUnit_injective h

/-- The colours of black strands are old colours, wherever the numbering of the red ones starts. -/
theorem colours_map_some : ∀ (m : ℕ) (bs : List I), colours m (bs.map some) = bs.map Sum.inl
  | _, [] => rfl
  | m, b :: bs => by simp [colours, colours_map_some m bs]

/-- A black colour stands where its strand does. -/
theorem getElem?_colours_inl : ∀ (m : ℕ) (l : List (Option I)) (a : ℕ) (j : I),
    (colours m l)[a]? = some (Sum.inl j) ↔ l[a]? = some (some j)
  | _, [], _, _ => by simp [colours]
  | m, none :: l, 0, j => by simp [colours]
  | m, some i :: l, 0, j => by simp [colours]
  | m, none :: l, a + 1, j => by simpa [colours] using getElem?_colours_inl (m + 1) l a j
  | m, some i :: l, a + 1, j => by simpa [colours] using getElem?_colours_inl m l a j

/-- Colours of the first strands. -/
theorem take_colours : ∀ (m : ℕ) (l : List (Option I)) (a : ℕ),
    (colours m l).take a = colours m (l.take a)
  | _, [], _ => by simp [colours]
  | _, _ :: _, 0 => by simp [colours]
  | m, none :: l, a + 1 => by simp [colours, take_colours (m + 1) l a]
  | m, some i :: l, a + 1 => by simp [colours, take_colours m l a]

/-- Colours after removing a black strand. -/
theorem eraseIdx_colours : ∀ (m : ℕ) (l : List (Option I)) (a : ℕ) (j : I),
    l[a]? = some (some j) → (colours m l).eraseIdx a = colours m (l.eraseIdx a)
  | _, [], _, _, h => by simp at h
  | m, none :: l, 0, j, h => by simp at h
  | m, some i :: l, 0, j, _ => by simp [colours]
  | m, none :: l, a + 1, j, h => by
    simp [colours, eraseIdx_colours (m + 1) l a j (by simpa using h)]
  | m, some i :: l, a + 1, j, h => by
    simp [colours, eraseIdx_colours m l a j (by simpa using h)]

variable {D : Canon.CartanDatum I} {L : ℕ → I → ℕ}

/-- A black colour pairs with a line of colours as the weight right of its strands. -/
theorem sum_map_a_colours {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} (hL : ∀ m : Fin ℓ, L m = lam m) (j : I) :
    ∀ l : List (Option I), redStrands l ≤ ℓ →
      ((colours 0 l).map ((redDatum D L).a (.inl j))).sum = -strandWeight D lam l j := by
  intro l
  induction l using List.reverseRecOn with
  | nil => simp [colours]
  | append_singleton l p ih =>
    intro h
    rw [colours_append, List.map_append, List.sum_append]
    cases p with
    | some i =>
      rw [ih (by simpa [redStrands] using h), strandWeight_append_some]
      simp [colours, redDatum]
      ring
    | none =>
      have hlt : redStrands l < ℓ := by simpa [redStrands] using h
      rw [ih hlt.le, strandWeight_append_none, factorValue, dif_pos hlt, ← hL ⟨_, hlt⟩,
        redCount_eq_redStrands]
      simp [colours, redDatum]
      ring

/-- The last red colour pairs with black colours by its weight. -/
theorem sum_map_redDatum_inr {ℓ : ℕ} {lam : Fin (ℓ + 1) → I → ℕ}
    (hL : ∀ m : Fin (ℓ + 1), L m = lam m) (bs : List I) :
    (bs.map ((redDatum D L).a (.inr ℓ) ∘ Sum.inl)).sum =
      -(bs.map fun b => (D.d b : ℤ) * lam (Fin.last ℓ) b).sum := by
  rw [← hL (Fin.last ℓ)]
  induction bs with
  | nil => simp
  | cons b bs ihb =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ihb]
    simp [redDatum]
    ring

variable {k : Type v} [Field k] (P : KLRParameters D k)

/-- Graded dimensions see a colour sequence only through its colours. -/
theorem seqGdim_congr {o : Fin 1 → I ⊕ ℕ → ℕ} {S : Set (I ⊕ ℕ)} {μ μ' : I ⊕ ℕ →₀ ℕ}
    (e : μ = μ') {s t : KLR.Seq μ} {s' t' : KLR.Seq μ'} (hs : s.1 = s'.1) (ht : t.1 = t'.1) :
    seqGdim (redParameters P L) o S s t = seqGdim (redParameters P L) o S s' t' := by
  subst e
  rw [KLR.Seq.ext hs, KLR.Seq.ext ht]

/-- Red colours occur at most once. -/
theorem redContent_inr_le_one {ν : I →₀ ℕ} {ℓ : ℕ} {i : I ⊕ ℕ} (hi : i ∈ Set.range Sum.inr) :
    redContent ν ℓ i ≤ 1 := by
  obtain ⟨m, rfl⟩ := hi
  rw [← Finsupp.count_toMultiset, toMultiset_redContent, Multiset.count_add,
    Multiset.count_eq_zero.2 (by simp), zero_add]
  exact Multiset.nodup_iff_count_le_one.1 ((Multiset.nodup_range ℓ).map Sum.inr_injective) _

/-- **The graded dimension of ordered reds is the form of the standard vectors.** -/
theorem eval₂_seqGdim_toSeq {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (hL : ∀ m : Fin ℓ, L m = lam m)
    (o : Fin 1 → I ⊕ ℕ → ℕ) (hblack : ∀ i, o 0 (.inl i) = 0)
    (hred : ∀ m < ℓ, o 0 (.inr m) = 1) {ν : I →₀ ℕ} (w z : Triple ν ℓ) :
    eval₂ (Int.castRingHom (RatFunc ℚ)) qVar
        (seqGdim (redParameters P L) o (Set.range Sum.inr) w.toSeq z.toSeq) =
      quasiRTwistedForm D lam (standardVector D lam w.1) (standardVector D lam z.1) := by
  suffices key : ∀ (l : List (Option I)) (ℓ : ℕ) (lam : Fin ℓ → I → ℕ),
      (∀ m : Fin ℓ, L m = lam m) → (∀ m < ℓ, o 0 (.inr m) = 1) →
      ∀ (ν : I →₀ ℕ) (w z : Triple ν ℓ), w.1 = l →
        eval₂ (Int.castRingHom (RatFunc ℚ)) qVar
            (seqGdim (redParameters P L) o (Set.range Sum.inr) w.toSeq z.toSeq) =
          quasiRTwistedForm D lam (standardVector D lam w.1) (standardVector D lam z.1) from
    key w.1 ℓ lam hL hred ν w z rfl
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro ℓ lam _ _ ν w z hw
    have h0 : KLR.size ν + ℓ = 0 := by rw [← w.length_eq, hw]; rfl
    obtain rfl : ℓ = 0 := by omega
    have hz : z.1 = [] := List.length_eq_zero_iff.1 (by rw [z.length_eq, h0])
    have hμ : redContent ν 0 = 0 :=
      Finsupp.toMultiset_eq_iff.1 (Multiset.card_eq_zero.1 ((size_redContent ν 0).trans h0))
        |>.trans (map_zero _)
    rw [seqGdim_eq_one hμ, hw, hz, standardVector_nil, quasiRTwistedForm_empty]
    simp
  | append_singleton l p ih =>
    intro ℓ lam hL hred ν w z hw
    cases p with
    | some j =>
      have hj : ν j ≠ 0 := by
        have hm : (some j : Option I) ∈ (w.1 : Multiset (Option I)) := by simp [hw]
        rw [w.2] at hm
        simpa [Multiset.mem_replicate] using hm
      obtain ⟨ν, rfl⟩ : ∃ ν', ν = ν' + Finsupp.single j 1 :=
        ⟨ν - Finsupp.single j 1, (tsub_add_cancel_of_le
          (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))).symm⟩
      set h := addsLastStrandLeft lam ν j
      obtain ⟨w', rfl⟩ := h.exists_extend (z := w) (by rw [hw, List.getLast?_append]; rfl)
      have hl : w'.1 = l := by
        rw [AddsLastStrand.extend_val] at hw
        exact List.append_left_injective _ hw
      set μ := redContent ν ℓ with hμdef
      have hμ : redContent (ν + Finsupp.single j 1) ℓ = μ + Finsupp.single (Sum.inl j) 1 := by
        rw [hμdef, redContent, redContent, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        abel
      let t : KLR.Seq (μ + Finsupp.single (Sum.inl j) 1) :=
        ⟨colours 0 z.1, by rw [← hμ]; exact z.toSeq.2⟩
      have hs : (h.extend w').toSeq.1 = (seqSnoc w'.toSeq (Sum.inl j)).1 := by
        show colours 0 (h.extend w').1 = colours 0 w'.1 ++ [Sum.inl j]
        rw [h.extend_val, colours_append]
        rfl
      rw [seqGdim_congr P hμ hs (t' := t) rfl, h.extend_val]
      have hrec := congrArg (eval₂ (Int.castRingHom (RatFunc ℚ)) qVar)
        (one_sub_mul_seqGdim_snoc (P := redParameters P L) (lam := o) (S := Set.range Sum.inr)
          (fun i hi => hμ ▸ redContent_inr_le_one hi) (by simp) w'.toSeq t)
      have hd := D.d_pos j
      have hne : (1 : RatFunc ℚ) - ((qVar ^ D.d j : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 ≠ 0 := by
        intro h0
        rw [sub_eq_zero, ← Units.val_pow_eq_pow_val, ← pow_mul, eq_comm, Units.val_eq_one,
          ← zpow_natCast, ← zpow_zero qVar] at h0
        have := qVar_zpow_injective h0
        omega
      refine mul_left_cancel₀ hne ?_
      rw [one_sub_mul_quasiRTwistedForm_standardVector_black, ← Finset.sum_filter]
      simp only [map_mul, map_sub, map_one, map_sum, TensorProductAlgebra.eval₂_T] at hrec
      rw [show ((qVar ^ D.d j : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 =
        ((qVar ^ (2 * ((redDatum D L).d (Sum.inl j) : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) by
          rw [show (2 * ((redDatum D L).d (Sum.inl j) : ℤ)) = ((D.d j * 2 : ℕ) : ℤ) by
            simp [redDatum, mul_comm], zpow_natCast, ← Units.val_pow_eq_pow_val, ← pow_mul]]
      refine hrec.trans (Finset.sum_congr ?_ fun a ha => ?_)
      · ext a
        simp [t, getElem?_colours_inl]
      have hget : z.1[a]? = some (some j) := (Finset.mem_filter.1 ha).2
      have hta : t.1[a]? = some (Sum.inl j) := (getElem?_colours_inl 0 z.1 a j).2 hget
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hget
      have hred' : redStrands z.1 = ℓ := by rw [← redCount_eq_redStrands]; exact z.redCount_eq
      have hv : (((z.1.eraseIdx a : List _) : Multiset (Option I))) =
          (Finsupp.toMultiset ν).map some + Multiset.replicate ℓ none := by
        obtain ⟨hl', he⟩ := List.getElem?_eq_some_iff.1 hget
        have e : ({some j} : Multiset (Option I)) + ↑(z.1.eraseIdx a) = ↑z.1 := by
          rw [Multiset.singleton_add, Multiset.cons_coe, ← he]
          exact Multiset.coe_eq_coe.2 (List.getElem_cons_eraseIdx_perm hl')
        rw [z.2, map_add, Finsupp.toMultiset_single, one_smul, Multiset.map_add,
          Multiset.map_singleton] at e
        refine add_left_cancel (a := ({some j} : Multiset (Option I))) (e.trans ?_)
        abel
      let v : Triple ν ℓ := ⟨z.1.eraseIdx a, hv⟩
      have hv' : seqErase t a hta = v.toSeq := KLR.Seq.ext (eraseIdx_colours 0 z.1 a j hget)
      rw [dif_pos hta, map_mul, map_sub, TensorProductAlgebra.eval₂_T,
        TensorProductAlgebra.eval₂_T, hv', ih ℓ lam hL hred ν w' v hl,
        mul_sub, mul_one, ← Units.val_mul, ← zpow_add, TensorProductAlgebra.qVar_pow_zpow,
        TensorProductAlgebra.qVar_pow_zpow]
      have hsub₁ : redStrands (z.1.take a) ≤ ℓ :=
        (List.take_sublist a z.1).countP_le.trans hred'.le
      have hsub₂ : redStrands (z.1.eraseIdx a) ≤ ℓ :=
        (List.eraseIdx_sublist z.1 a).countP_le.trans hred'.le
      have e₁ : ((t.1.take a).map ((redDatum D L).a (.inl j))).sum =
          -strandWeight D lam (z.1.take a) j := by
        rw [take_colours]
        exact sum_map_a_colours hL j _ hsub₁
      have e₂ : ((t.1.eraseIdx a).map ((redDatum D L).a (.inl j))).sum =
          -strandWeight D lam (z.1.eraseIdx a) j := by
        rw [eraseIdx_colours 0 z.1 a j hget]
        exact sum_map_a_colours hL j _ hsub₂
      have e₃ := strandWeight_eraseIdx (D := D) lam hget
      congr 4
      · rw [cycleExponent, e₁, e₂, e₃]
        simp [redDatum]
        ring
      · rw [relationExponent, e₁, e₂, e₃, hblack]
        simp [redDatum]
        exact Or.inl (by ring)
    | none =>
      obtain ⟨ℓ, rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := by
        have hm : (none : Option I) ∈ (w.1 : Multiset (Option I)) := by simp [hw]
        rw [w.2] at hm
        simp [Multiset.mem_replicate] at hm
        exact ⟨ℓ - 1, by omega⟩
      set h := addsLastStrandLastRed lam ν
      obtain ⟨w', rfl⟩ := h.exists_extend (z := w) (by rw [hw, List.getLast?_append]; rfl)
      have hl : w'.1 = l := by
        rw [AddsLastStrand.extend_val] at hw
        exact List.append_left_injective _ hw
      have hcount : redStrands z.1 = ℓ + 1 := by rw [← redCount_eq_redStrands]; exact z.redCount_eq
      obtain ⟨z₁, bs, hz⟩ := exists_eq_append_none (z := z.1) (by omega)
      have hz₁ : redCount z₁ = ℓ := by
        have hb : redCount (List.map some bs) = 0 := by
          rw [redCount_eq_redStrands, redStrands, List.countP_map]
          simp
        have := z.redCount_eq
        rw [hz, redCount_append] at this
        simp only [redCount, hb] at this
        omega
      have hv : ((z₁ ++ bs.map some : List _) : Multiset (Option I)) =
          (Finsupp.toMultiset ν).map some + Multiset.replicate ℓ none := by
        have e := z.2
        rw [hz, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons,
          Multiset.replicate_succ, Multiset.add_cons, Multiset.cons_inj_right] at e
        rw [← Multiset.coe_add, e]
      let v : Triple ν ℓ := ⟨z₁ ++ bs.map some, hv⟩
      set μ := redContent ν ℓ with hμdef
      have hμ : redContent ν (ℓ + 1) = μ + Finsupp.single (Sum.inr ℓ) 1 := by
        rw [hμdef, redContent, redContent, Finset.sum_range_succ, add_assoc]
      let t : KLR.Seq (μ + Finsupp.single (Sum.inr ℓ) 1) :=
        ⟨colours 0 z.1, by rw [← hμ]; exact z.toSeq.2⟩
      have hs : (h.extend w').toSeq.1 = (seqSnoc w'.toSeq (Sum.inr ℓ)).1 := by
        show colours 0 (h.extend w').1 = colours 0 w'.1 ++ [Sum.inr ℓ]
        rw [h.extend_val, colours_append, w'.redCount_eq, Nat.zero_add]
        rfl
      have htz : t.1 = colours 0 z₁ ++ Sum.inr ℓ :: bs.map Sum.inl := by
        show colours 0 z.1 = _
        rw [hz, colours_append, hz₁, Nat.zero_add]
        simp [colours, colours_map_some]
      have hta : t.1[z₁.length]? = some (Sum.inr ℓ) := by
        rw [htz, List.getElem?_append_right (by simp)]
        simp
      have hte : t.1.eraseIdx z₁.length = colours 0 z₁ ++ bs.map Sum.inl := by
        rw [htz, List.eraseIdx_append_of_length_le (by simp), length_colours, Nat.sub_self,
          List.eraseIdx_cons_zero]
      have hv' : seqErase t z₁.length hta = v.toSeq := KLR.Seq.ext (by
        show t.1.eraseIdx z₁.length = colours 0 (z₁ ++ bs.map some)
        rw [hte, colours_append, colours_map_some])
      rw [seqGdim_congr P hμ hs (t' := t) rfl,
        seqGdim_snoc_of_mem (fun i hi => hμ ▸ redContent_inr_le_one hi) (Set.mem_range_self ℓ)
          (hred ℓ ℓ.lt_succ_self) w'.toSeq t hta,
        map_mul, TensorProductAlgebra.eval₂_T, hv',
        ih ℓ (Fin.init lam) (fun m => hL m.castSucc) (fun m hm => hred m (hm.trans ℓ.lt_succ_self))
          ν w' v hl,
        h.extend_val, standardVector_append_none, hz, quasiRTwistedForm_standardVector_red]
      congr 4
      rw [cycleExponent, hte, htz, List.take_left' (by simp), List.map_append, List.sum_append,
        List.map_map]
      rw [sum_map_redDatum_inr hL bs]
      simp [redDatum]

/-- **Ordered reds have the graded dimensions of `T^λ`.** -/
theorem seqGdim_toSeq {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (hL : ∀ m : Fin ℓ, L m = lam m)
    (o : Fin 1 → I ⊕ ℕ → ℕ) (hblack : ∀ i, o 0 (.inl i) = 0)
    (hred : ∀ m < ℓ, o 0 (.inr m) = 1) {ν : I →₀ ℕ} (w z : Triple ν ℓ) :
    seqGdim (redParameters P L) o (Set.range Sum.inr) w.toSeq z.toSeq =
      TensorProductAlgebra.gdim P lam w z :=
  eval₂_qVar_injective ((eval₂_seqGdim_toSeq P lam hL o hblack hred w z).trans
    (TensorProductAlgebra.eval₂_gdim P lam w z).symm)

end FloerLinks.Webster.RedOrder

end
