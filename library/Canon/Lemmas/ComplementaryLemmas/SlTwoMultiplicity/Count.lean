import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.MonomialCoefficient
import Canon.RepresentationTheory.Categorification.TwoKacMoody.Representation.Simple
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Sym.Card

/-!
# The number of coset representatives and of partitions in a box

There are `m! / a!` permutations of `m` letters that are increasing on the first `a` letters, and
`(i + b).choose i` partitions with at most `i` parts, none of them larger than `b`.
-/

open TwoKacMoody

namespace ComplementaryLemmas.SlTwoMultiplicity

/-- The permutations of `m` letters that are increasing on the first `a` letters correspond to the
injective maps from the last `m - a` letters to all letters. -/
theorem card_minLeftCosetReps_of_le {m a : ℕ} (h : a ≤ m) :
    Nat.card (minLeftCosetReps m a) = m.descFactorial (m - a) := by
  have hlt (x : Fin (m - a)) : a + x < m := by omega
  let f (w : minLeftCosetReps m a) : Fin (m - a) ↪ Fin m :=
    ⟨fun x => w.1 ⟨a + x, hlt x⟩, fun x y hxy => by
      have := congrArg Fin.val (w.1.injective hxy)
      simp only at this
      omega⟩
  have hmono (w : minLeftCosetReps m a) : StrictMono fun x : Fin a => w.1 (x.castLE h) := by
    obtain _ | a := a
    · exact fun x => x.elim0
    · exact Fin.strictMono_iff_lt_succ.2 fun x => w.2 x (by omega) (by omega)
  have hsub (w w' : minLeftCosetReps m a) (hww : ∀ x : Fin m, a ≤ x → w.1 x = w'.1 x) :
      Set.range (fun x : Fin a => w.1 (x.castLE h)) ⊆
        Set.range fun x : Fin a => w'.1 (x.castLE h) := by
    rintro _ ⟨x, rfl⟩
    have hy : w'.1 (w'.1.symm (w.1 (x.castLE h))) = w.1 (x.castLE h) := Equiv.apply_symm_apply _ _
    have hlt : (w'.1.symm (w.1 (x.castLE h)) : ℕ) < a := by
      by_contra hge
      rw [← hww _ (not_lt.1 hge)] at hy
      have := congrArg Fin.val (w.1.injective hy)
      rw [Fin.val_castLE] at this
      omega
    exact ⟨⟨_, hlt⟩, hy⟩
  have hf : Function.Bijective f := by
    constructor
    · intro w w' hww
      have h1 (x : Fin m) (hx : a ≤ x) : w.1 x = w'.1 x := by
        have h2 : w.1 ⟨a + (x - a), by omega⟩ = w'.1 ⟨a + (x - a), by omega⟩ :=
          DFunLike.congr_fun hww ⟨x - a, by omega⟩
        have e : (⟨a + (x - a), by omega⟩ : Fin m) = x := Fin.ext (by simp only; omega)
        rwa [e] at h2
      have h3 := (StrictMono.range_inj (hmono w) (hmono w')).1
        ((hsub w w' h1).antisymm (hsub w' w fun x hx => (h1 x hx).symm))
      refine Subtype.ext (Equiv.ext fun x => ?_)
      by_cases hx : a ≤ x
      · exact h1 x hx
      · exact congrFun h3 ⟨x, by omega⟩
    · intro g
      let s : Finset (Fin m) := (Finset.univ.map g)ᶜ
      have hs : s.card = a := by
        rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin,
          Fintype.card_fin]
        omega
      let w (x : Fin m) : Fin m :=
        if hx : (x : ℕ) < a then s.orderEmbOfFin hs ⟨x, hx⟩ else g ⟨x - a, by omega⟩
      have hne (x : Fin a) (y : Fin (m - a)) : s.orderEmbOfFin hs x ≠ g y := fun e => by
        have := Finset.orderEmbOfFin_mem s hs x
        rw [e, Finset.mem_compl] at this
        exact this (Finset.mem_map_of_mem g (Finset.mem_univ y))
      have hw : Function.Injective w := by
        intro x y hxy
        simp only [w] at hxy
        split_ifs at hxy with h1 h2 h2
        · simpa [Fin.ext_iff] using hxy
        · exact absurd hxy (hne _ _)
        · exact absurd hxy.symm (hne _ _)
        · have := congrArg Fin.val (g.injective hxy)
          simp only at this
          exact Fin.ext (by omega)
      refine ⟨⟨Equiv.ofBijective w (Finite.injective_iff_bijective.1 hw), fun j hj hja => ?_⟩, ?_⟩
      · simp only [Equiv.ofBijective_apply, w, dif_pos hja, dif_pos (show j < a by omega)]
        exact (s.orderEmbOfFin hs).strictMono (by simp)
      · ext x
        simp [f, w]
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- There are `m! / a!` permutations of `m` letters that are increasing on the first `a` letters. -/
theorem card_minLeftCosetReps (m a : ℕ) :
    Nat.card (minLeftCosetReps m a) = m.descFactorial (m - a) := by
  rcases le_total a m with h | h
  · exact card_minLeftCosetReps_of_le h
  · have e : minLeftCosetReps m a = minLeftCosetReps m m :=
      Set.ext fun w => ⟨fun hw j hj _ => hw j hj (by omega), fun hw j hj _ => hw j hj (by omega)⟩
    rw [e, card_minLeftCosetReps_of_le le_rfl, Nat.sub_self, Nat.sub_eq_zero_of_le h]

/-- There are `m! / a!` permutations of `m` letters whose inverse is increasing on the first `a`
letters. -/
theorem card_minRightCosetReps (m a : ℕ) :
    Nat.card (minRightCosetReps m a) = m.descFactorial (m - a) := by
  rw [← card_minLeftCosetReps]
  exact Nat.card_congr ((Equiv.inv _).subtypeEquiv fun w => Iff.rfl)

/-- The partitions with at most `i` parts, none of them larger than `b`, correspond to the multisets
of `i` numbers between `0` and `b`. -/
theorem bijective_ofSums (i b : ℕ) :
    Function.Bijective fun s : Sym (Fin (b + 1)) i =>
      (⟨⟨_, Nat.Partition.ofSums _ (s.1.map Fin.val) rfl⟩, by positivity, by
        refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
        rw [Multiset.card_map, s.2], fun p hp => by
        obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_filter hp)
        exact_mod_cast Nat.lt_succ_iff.1 x.2⟩ : boxPartitions i b) := by
  constructor
  · intro s t hst
    have h1 : (s.1.map Fin.val).filter (· ≠ 0) = (t.1.map Fin.val).filter (· ≠ 0) :=
      congrArg (fun μ : boxPartitions i b => μ.1.2.parts) hst
    have key (l : Multiset ℕ) :
        l = Multiset.replicate (l.card - (l.filter (· ≠ 0)).card) 0 + l.filter (· ≠ 0) := by
      have h2 := Multiset.filter_add_not (· = 0) l
      rw [Multiset.filter_eq'] at h2
      have h3 := congrArg Multiset.card h2
      rw [Multiset.card_add, Multiset.card_replicate] at h3
      rw [← h3, Nat.add_sub_cancel]
      exact h2.symm
    refine Subtype.ext (Multiset.map_injective Fin.val_injective ?_)
    rw [key (s.1.map Fin.val), key (t.1.map Fin.val), h1, Multiset.card_map, Multiset.card_map,
      s.2, t.2]
  · rintro ⟨⟨d, μ⟩, -, hc, hp⟩
    let l : Multiset ℕ := μ.parts + Multiset.replicate (i - μ.parts.card) 0
    have hl (x : ℕ) (hx : x ∈ l) : x < b + 1 := by
      rcases Multiset.mem_add.1 hx with h | h
      · exact Nat.lt_succ_of_le (by exact_mod_cast hp x h)
      · rw [Multiset.eq_of_mem_replicate h]
        omega
    have hmap : (l.map (Fin.ofNat (b + 1))).map Fin.val = l := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id l]
      exact Multiset.map_congr rfl fun x hx => Nat.mod_eq_of_lt (hl x hx)
    refine ⟨⟨l.map (Fin.ofNat (b + 1)), ?_⟩, Subtype.ext (partition_ext ?_)⟩
    · have : μ.parts.card ≤ i := hc
      rw [Multiset.card_map, Multiset.card_add, Multiset.card_replicate]
      omega
    · show Multiset.filter (· ≠ 0) ((l.map (Fin.ofNat (b + 1))).map Fin.val) = μ.parts
      rw [hmap, Multiset.filter_add, Multiset.filter_eq_self.2 fun x hx => (μ.parts_pos hx).ne',
        Multiset.filter_eq_nil.2 fun x hx => not_not.2 (Multiset.eq_of_mem_replicate hx), add_zero]

/-- There are finitely many partitions in a box. -/
instance finite_boxPartitions (i : ℕ) (b : ℤ) : Finite (boxPartitions i b) := by
  rcases le_or_gt 0 b with h | h
  · obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact Finite.of_surjective _ (bijective_ofSums i b).2
  · have : IsEmpty (boxPartitions i b) := ⟨fun μ => absurd μ.2.1 (not_le.2 h)⟩
    infer_instance

/-- There are `(i + b).choose i` partitions with at most `i` parts, none of them larger than
`b`. -/
theorem card_boxPartitions (i b : ℕ) : Nat.card (boxPartitions i b) = (i + b).choose i := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective_ofSums i b)), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

/-- There is no partition in a box of negative width. -/
theorem card_boxPartitions_of_neg (i : ℕ) {b : ℤ} (h : b < 0) :
    Nat.card (boxPartitions i b) = 0 := by
  have : IsEmpty (boxPartitions i b) := ⟨fun μ => absurd μ.2.1 (not_le.2 h)⟩
  exact Nat.card_of_isEmpty

end ComplementaryLemmas.SlTwoMultiplicity
