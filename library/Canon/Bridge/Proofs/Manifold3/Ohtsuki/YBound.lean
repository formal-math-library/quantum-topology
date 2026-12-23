import Canon.Bridge.Proofs.Manifold3.Ohtsuki.DeepWeight
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.LeafKill

/-!
# Many marked strands give a deep step of the Y-graph filtration

When marked strands framed `±1` count twice and others once and their count exceeds `3 j`, the
alternating class of an element of any weight lies in the step `j + 1` of the Y-graph filtration;
for deep elements it is enough that the count be `3 j`.

The proof is a downward induction on the weight and, inside, an induction on the number of strands
that count twice. A product in which such a strand is used by one bracket only is, up to higher
weight, a multiple of a product in which the strand is doubled beside a clasped unknot, and the
two copies then count once each. When each of these strands is used by two brackets, a product of
weight at most `j` has too few positions.

## Main definitions

* `Canon.BraidGroup.IsMarking`: marks that count twice and once after a base braid.
* `Canon.BraidGroup.leafHom`, `Canon.BraidGroup.leafPosition`: the passage to a doubled strand.

## Main results

* `Canon.BraidGroup.IsMarking.exists_doubled`, `Canon.BraidGroup.markedBound`.
-/

noncomputable section

open MonoidAlgebra Canon.OhtsukiBrunnian

namespace Canon.BraidGroup

variable {n j w : ℕ}

/-- The first `t` strands with those of `H`. -/
def markedStrands (n t : ℕ) (H : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun p : Fin n => (p : ℕ) < t) ∪ H

/-- The marks are the positions before `t` and those of `H`. -/
theorem mem_markedStrands {t : ℕ} {H : Finset (Fin n)} {p : Fin n} :
    p ∈ markedStrands n t H ↔ (p : ℕ) < t ∨ p ∈ H := by
  simp [markedStrands]

/-- Marks after a base braid: `t` strands framed `±1`, which count twice and which the base does
not move, and the later strands of `H`, which count once. -/
structure IsMarking (φ : Fin n → ℤ) (t : ℕ) (H : Finset (Fin n)) (K : BraidGroup n) : Prop where
  /-- The strands that count twice are among the strands. -/
  le : t ≤ n
  /-- Their framings. -/
  framing : ∀ p : Fin n, (p : ℕ) < t → φ p = 1 ∨ φ p = -1
  /-- The other marks come later. -/
  le_of_mem : ∀ p ∈ H, t ≤ (p : ℕ)
  /-- The base is a braid of the later strands. -/
  base : K ∈ tailBraids n t

/-- The bound in weight `w`. -/
def MarkedBound (j w : ℕ) : Prop :=
  ∀ (n : ℕ) (φ : Fin n → ℤ) (t : ℕ) (H : Finset (Fin n)) (K : BraidGroup n),
    IsMarking φ t H K → 3 * j ≤ 2 * t + H.card → ∀ x,
      (x ∈ deepWeight n w ∨ x ∈ pureWeight n w ∧ 3 * j < 2 * t + H.card) →
        markedClass φ K (markedStrands n t H) x ∈ yGraphFiltration ℚ (j + 1)

/-- The number of entries that use a position. -/
def useCount (l : List (BracketEntry n)) (i : Fin n) : ℕ :=
  l.countP fun e => decide (i ∈ e.2.1)

/-- A position is counted by no entry when none uses it. -/
theorem useCount_eq_zero {l : List (BracketEntry n)} {i : Fin n} :
    useCount l i = 0 ↔ ∀ e ∈ l, i ∉ e.2.1 := by
  simp [useCount, List.countP_eq_zero]

/-- The positions of a product are at most three for each unit of weight, and fewer when it is
deep. -/
theorem sum_useCount_add_le (S : Finset (Fin n)) (l : List (BracketEntry n))
    (hl : ∀ e ∈ l, IsBracketEntry e) :
    (∑ i ∈ S, useCount l i) + (if ∃ e ∈ l, 2 ≤ e.1 then 1 else 0) ≤
      3 * (l.map Prod.fst).sum := by
  induction l with
  | nil => simp [useCount]
  | cons e l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨hr, hbr, -⟩ := hl.1
    have hF := IsBracket.card_le (s := bandSupport) (fun q => (card_bandSupport q).le) hbr
    have hS : (∑ i ∈ S, if i ∈ e.2.1 then 1 else 0) ≤ e.2.1.card := by
      rw [Finset.sum_boole, Nat.cast_id]
      exact Finset.card_le_card fun i hi => (Finset.mem_filter.1 hi).2
    have h := ih hl.2
    simp only [useCount, List.countP_cons, decide_eq_true_eq, Finset.sum_add_distrib,
      List.map_cons, List.sum_cons, List.mem_cons, exists_eq_or_imp] at h ⊢
    by_cases hd : 2 ≤ e.1
    · simp only [hd, true_or, if_true]
      split_ifs at h <;> omega
    · simp only [hd, false_or]
      omega

/-- Leaving out a position before `t + 1` puts those before `t + 1` before `t`. -/
theorem succAbove_val_lt_iff {t : ℕ} {a : Fin (n + 1)} (ha : (a : ℕ) < t + 1) (i : Fin n) :
    ((a.succAbove i : Fin (n + 1)) : ℕ) < t + 1 ↔ (i : ℕ) < t := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

/-- The marks seen from a strand that counts twice. -/
theorem markedStrands_succ_eq {t : ℕ} {a : Fin (n + 1)} (ha : (a : ℕ) < t + 1)
    (H : Finset (Fin (n + 1))) :
    markedStrands (n + 1) (t + 1) H = insert a
      ((markedStrands n t (Finset.univ.filter fun i => a.succAbove i ∈ H)).map a.succAboveEmb) := by
  ext p
  rw [mem_markedStrands, Finset.mem_insert]
  rcases Fin.eq_self_or_eq_succAbove a p with rfl | ⟨i, rfl⟩
  · simp [ha]
  · simp [succAbove_val_lt_iff ha, Fin.succAbove_ne, mem_markedStrands]

/-- Removing a position outside a set does not change its size. -/
theorem card_filter_succAbove {a : Fin (n + 1)} {H : Finset (Fin (n + 1))} (ha : a ∉ H) :
    (Finset.univ.filter fun i => a.succAbove i ∈ H).card = H.card := by
  rw [← Finset.card_map a.succAboveEmb]
  congr 1
  ext p
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succAboveEmb_apply]
  refine ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hp => ?_⟩
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (x := p) (y := a) (fun e => ha (e ▸ hp))
  exact ⟨i, hp, rfl⟩

/-- The framings seen from a strand carried to the end. -/
theorem comp_toPerm_toLast_inv (φ : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    φ ∘ toPerm (toLast n a)⁻¹ = Fin.snoc (φ ∘ a.succAbove) (φ a) := by
  funext p
  rw [Function.comp_apply, map_inv, Equiv.Perm.inv_def]
  induction p using Fin.lastCases with
  | last => rw [Fin.snoc_last, (Equiv.symm_apply_eq _).2 (toPerm_toLast n a).symm]
  | cast i =>
    rw [Fin.snoc_castSucc, Function.comp_apply,
      (Equiv.symm_apply_eq _).2 (toPerm_toLast_succAbove a i).symm]

/-- The positions beside a doubled strand: it goes to the position `n`, the copies after it. -/
def leafPosition (a : Fin (n + 1)) : Fin (n + 1) ↪ Fin (n + 3) :=
  (toPerm (toLast n a)).toEmbedding.trans (Fin.castSuccEmb.trans Fin.castSuccEmb)

/-- The braids beside a doubled strand. -/
def leafHom (a : Fin (n + 1)) : pureBraidGroup (n + 1) →* pureBraidGroup (n + 3) :=
  (pureInclusion (n + 2)).comp ((pureInclusion (n + 1)).comp (conjPureHom (toLast n a)))

/-- An entry beside a doubled strand. -/
def leafEntry (a : Fin (n + 1)) (e : BracketEntry (n + 1)) : BracketEntry (n + 3) :=
  (e.1, e.2.1.map (leafPosition a), leafHom a e.2.2)

/-- The part of a doubled element in which both copies of the strand take part. -/
def leafDoubled (a : Fin (n + 1)) (g : pureBraidGroup (n + 1)) :
    MonoidAlgebra ℚ (pureBraidGroup (n + 3)) :=
  doubledPart (outerInclusion n (conjPureHom (toLast n a) g))

/-- An entry beside a doubled strand is an entry. -/
theorem IsBracketEntry.leaf (a : Fin (n + 1)) {e : BracketEntry (n + 1)} (h : IsBracketEntry e) :
    IsBracketEntry (leafEntry a e) := by
  refine ⟨h.1, h.2.1.map _ _ fun _ _ _ hb => ?_, ?_⟩
  · exact (isBand_conjPure _ hb).pureInclusion.pureInclusion
  · simpa [leafEntry] using h.2.2

/-- Entries beside a doubled strand are entries. -/
theorem forall_mem_map_leafEntry (a : Fin (n + 1)) {l : List (BracketEntry (n + 1))}
    (h : ∀ e ∈ l, IsBracketEntry e) : ∀ e ∈ l.map (leafEntry a), IsBracketEntry e := fun _ he => by
  obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
  exact (h e he').leaf a

/-- The weights beside a doubled strand are unchanged. -/
theorem sum_map_leafEntry (a : Fin (n + 1)) (l : List (BracketEntry (n + 1))) :
    ((l.map (leafEntry a)).map Prod.fst).sum = (l.map Prod.fst).sum := by
  simp [List.map_map, Function.comp_def, leafEntry]

/-- The product beside a doubled strand is the image of the product. -/
theorem entryProd_map_leafEntry (a : Fin (n + 1)) (l : List (BracketEntry (n + 1))) :
    entryProd (l.map (leafEntry a)) = mapDomainAlgHom ℚ ℚ (leafHom a) (entryProd l) := by
  induction l with
  | nil => simp [entryProd, augmentationProd]
  | cons e l ih =>
    rw [List.map_cons, entryProd_cons, entryProd_cons, map_mul, map_sub, map_one,
      mapDomainAlgHom_of, ih]
    rfl

/-- A doubled element keeps its weight. -/
theorem leafDoubled_mem_pureWeight (a : Fin (n + 1)) {r : ℕ} (hr : 1 ≤ r)
    {g : pureBraidGroup (n + 1)} (hg : g ∈ Subgroup.lowerCentralSeries ⊤ r) :
    leafDoubled a g ∈ pureWeight (n + 3) r ∧
      (2 ≤ r → leafDoubled a g ∈ deepWeight (n + 3) r) := by
  have hx := map_mem_series ((outerInclusion n).comp (conjPureHom (toLast n a))) hg
  have e : ∀ P A B : MonoidAlgebra ℚ (pureBraidGroup (n + 3)),
      P - A - B + 1 = (P - 1) - (A - 1) - (B - 1) := fun P A B => by abel
  rw [leafDoubled, doubledPart, e]
  exact ⟨sub_mem (sub_mem (of_sub_one_mem_pureWeight hr (map_mem_series _ hx))
      (of_sub_one_mem_pureWeight hr (map_mem_series _ hx)))
      (of_sub_one_mem_pureWeight hr (map_mem_series _ hx)),
    fun h => sub_mem (sub_mem (of_sub_one_mem_deepWeight h (map_mem_series _ hx))
      (of_sub_one_mem_deepWeight h (map_mem_series _ hx)))
      (of_sub_one_mem_deepWeight h (map_mem_series _ hx))⟩

/-- An element that dies deeper when the last strand is forgotten is a loop of that strand up to
the next term. -/
theorem exists_pureLoop_mul_inv_mem {r : ℕ} {x : pureBraidGroup (n + 1)}
    (h : forgetStrand (Fin.last n) x ∈ Subgroup.lowerCentralSeries ⊤ (r + 1)) :
    ∃ u : FreeGroup (Fin n), pureLoop n u * x⁻¹ ∈ Subgroup.lowerCentralSeries ⊤ (r + 1) := by
  obtain ⟨u, hu⟩ := exists_pureLoop_mul_deleteLast x
  rw [forgetStrand_last, MonoidHom.comp_apply] at h
  have hn := (inferInstance : (Subgroup.lowerCentralSeries
    (⊤ : Subgroup (pureBraidGroup (n + 1))) (r + 1)).Normal).conj_mem _ (inv_mem h) (pureLoop n u)
  refine ⟨u, ?_⟩
  rw [show pureLoop n u * x⁻¹ = pureLoop n u *
      (pureInclusion n (deleteLast n x))⁻¹ * (pureLoop n u)⁻¹ by
    conv_lhs => rw [hu]
    rw [mul_inv_rev, mul_assoc]]
  exact hn

/-- With a strand carried to the end, forgetting it keeps the brackets that do not use it. -/
theorem forgetStrand_conj_mul_inv_mem {a : Fin (n + 1)} {e : BracketEntry (n + 1)}
    (he : IsBracketEntry e) (ha : a ∉ e.2.1) :
    forgetStrand (Fin.last n) (conjPureHom (toLast n a) e.2.2) *
        (conjPureHom (toLast n a) e.2.2)⁻¹ ∈ Subgroup.lowerCentralSeries ⊤ (e.1 + 1) :=
  forgetStrand_bracket_mul_inv_mem
    (he.2.1.map _ (toPerm (toLast n a)).toEmbedding fun _ _ _ hb => isBand_conjPure _ hb)
    fun hm => ha ((Finset.mem_map' (toPerm (toLast n a)).toEmbedding).1
      (by rw [Equiv.toEmbedding_apply, toPerm_toLast]; exact hm))

/-- Products beside a doubled strand, with the strand deleted first. -/
theorem entryProd_leafEntry_sub_mem (a : Fin (n + 1)) (l : List (BracketEntry (n + 1)))
    (hl : ∀ e ∈ l, IsBracketEntry e ∧ a ∉ e.2.1) :
    mapDomainAlgHom ℚ ℚ (pureInclusionThree n)
        (mapDomainAlgHom ℚ ℚ ((deleteLast n).comp (conjPureHom (toLast n a))) (entryProd l)) -
      entryProd (l.map (leafEntry a)) ∈ deepWeight (n + 3) ((l.map Prod.fst).sum + 1) := by
  rw [entryProd_map_leafEntry, ← AlgHom.comp_apply, ← mapDomainAlgHom_comp]
  refine entryProd_map_sub_mem l (fun e he => (hl e he).1) _ _ fun e he => ?_
  have := map_mem_series ((pureInclusion (n + 2)).comp (pureInclusion (n + 1)))
    (forgetStrand_conj_mul_inv_mem (hl e he).1 (hl e he).2)
  rwa [map_mul, map_inv, forgetStrand_last] at this

/-- A doubled loop and the doubled element congruent to it. -/
theorem leafDoubled_sub_mem (a : Fin (n + 1)) {r : ℕ} (hr : 1 ≤ r)
    {g : pureBraidGroup (n + 1)} (hg : g ∈ Subgroup.lowerCentralSeries ⊤ r)
    {u : FreeGroup (Fin n)}
    (hu : pureLoop n u * (conjPureHom (toLast n a) g)⁻¹ ∈
      Subgroup.lowerCentralSeries ⊤ (r + 1)) :
    doubledPart (outerInclusion n (pureLoop n u)) - leafDoubled a g ∈
      deepWeight (n + 3) (r + 1) := by
  have h : ∀ f : pureBraidGroup (n + 1) →* pureBraidGroup (n + 3),
      (of ℚ _ (f (pureLoop n u)) - 1) - (of ℚ _ (f (conjPureHom (toLast n a) g)) - 1) ∈
        deepWeight (n + 3) (r + 1) :=
    fun f => of_sub_of_mem_deepWeight hr (Subgroup.lowerCentralSeries_antitone _ hr
        (map_mem_series (f.comp (conjPureHom (toLast n a))) hg))
      (by rw [← map_inv, ← map_mul]; exact map_mem_series f hu)
  have e : ∀ P P' A A' B B' : MonoidAlgebra ℚ (pureBraidGroup (n + 3)),
      P - A - B + 1 - (P' - A' - B' + 1) = ((P - 1) - (P' - 1)) - ((A - 1) - (A' - 1)) -
        ((B - 1) - (B' - 1)) := fun P P' A A' B B' => by abel
  rw [leafDoubled, doubledPart, doubledPart, e]
  exact sub_mem (sub_mem (h ((pureDoubleLast (n + 1)).comp (outerInclusion n)))
    (h ((pureInclusion (n + 2)).comp (outerInclusion n))))
    (h ((outerInclusion (n + 1)).comp (outerInclusion n)))

variable {φ : Fin (n + 1) → ℤ} {t : ℕ} {H : Finset (Fin (n + 1))} {K : BraidGroup (n + 1)}

/-- **A strand that counts twice, doubled.** A product in which one factor alone uses the strand is
up to deep classes the multiple `-1/2` of the product with that factor doubled, the two copies
counting once each. -/
theorem IsMarking.exists_doubled (hm : IsMarking φ (t + 1) H K) {a : Fin (n + 1)}
    (ha : (a : ℕ) < t + 1) :
    ∃ (φ' : Fin (n + 3) → ℤ) (K' : BraidGroup (n + 3)) (H' : Finset (Fin (n + 3))),
      IsMarking φ' t H' K' ∧ H'.card = H.card + 2 ∧ (∀ i ∈ H, leafPosition a i ∈ H') ∧
      (Fin.last (n + 1)).castSucc ∈ H' ∧ Fin.last (n + 2) ∈ H' ∧
      ∀ (j : ℕ) (l₁ l₂ : List (BracketEntry (n + 1))) (g : pureBraidGroup (n + 1)) (r : ℕ),
        3 * j ≤ 2 * (t + 1) + H.card → (∀ e ∈ l₁, IsBracketEntry e ∧ a ∉ e.2.1) →
        (∀ e ∈ l₂, IsBracketEntry e ∧ a ∉ e.2.1) → 1 ≤ r →
        g ∈ Subgroup.lowerCentralSeries ⊤ r →
        forgetStrand (Fin.last n) (conjPureHom (toLast n a) g) ∈
          Subgroup.lowerCentralSeries ⊤ (r + 1) →
        MarkedBound j ((l₁.map Prod.fst).sum + r + (l₂.map Prod.fst).sum + 1) →
        markedClass φ K (markedStrands (n + 1) (t + 1) H)
            (entryProd l₁ * (of ℚ _ g - 1) * entryProd l₂) +
          (1 / 2 : ℚ) • markedClass φ' K' (markedStrands (n + 3) t H')
            (entryProd (l₁.map (leafEntry a)) * leafDoubled a g *
              entryProd (l₂.map (leafEntry a))) ∈ yGraphFiltration ℚ (j + 1) := by
  obtain ⟨K₀, hK₀, hK₁, hK₂⟩ := exists_tailBraids_conj ha hm.base
  rw [Nat.add_sub_cancel] at hK₀
  have htn : t ≤ n := by have := hm.le; omega
  have haH : a ∉ H := fun h => absurd (hm.le_of_mem a h) (by omega)
  set H₀ : Finset (Fin n) := Finset.univ.filter fun i => a.succAbove i ∈ H
  have hH₀ : ∀ p ∈ H₀, t ≤ (p : ℕ) := fun p hp => le_of_not_gt fun hlt =>
    absurd (hm.le_of_mem _ (Finset.mem_filter.1 hp).2)
      (by have := (succAbove_val_lt_iff ha p).2 hlt; omega)
  set H' : Finset (Fin (n + 3)) :=
    insert (Fin.last (n + 1)).castSucc (insert (Fin.last (n + 2)) (H₀.map (threeEmb n))) with hH'
  have hS : insert (Fin.last (n + 1)).castSucc (insert (Fin.last (n + 2))
      ((markedStrands n t H₀).map (threeEmb n))) = markedStrands (n + 3) t H' := by
    ext p
    simp only [hH', mem_markedStrands, Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro (rfl | rfl | ⟨i, hi | hi, rfl⟩)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inl (by simpa [threeEmb] using hi)
      · exact .inr (.inr (.inr ⟨i, hi, rfl⟩))
    · rintro (hp | rfl | rfl | ⟨i, hi, rfl⟩)
      · exact .inr (.inr ⟨⟨p, by omega⟩, .inl hp, Fin.ext rfl⟩)
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨i, .inr hi, rfl⟩)
  have hcard : H'.card = H.card + 2 := by
    rw [hH', Finset.card_insert_of_notMem (by simp [threeEmb, Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [threeEmb, Fin.ext_iff]; omega), Finset.card_map,
      card_filter_succAbove haH]
  have hm' : IsMarking (claspFraming (φ ∘ a.succAbove) (φ a)) t H'
      (inclusion (show n ≤ n + 3 by omega) K₀ * claspPair n) := by
    refine ⟨by omega, fun p hp => ?_, fun p hp => ?_, mul_mem (inclusion_mem_tailBraids _ hK₀) ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i : Fin n, threeEmb n i = p := ⟨⟨p, by omega⟩, Fin.ext rfl⟩
      simpa [claspFraming, threeEmb] using
        hm.framing (a.succAbove i) ((succAbove_val_lt_iff ha i).2 (by simpa [threeEmb] using hp))
    · simp only [hH', Finset.mem_insert, Finset.mem_map] at hp
      rcases hp with rfl | rfl | ⟨i, hi, rfl⟩
      · simp; omega
      · simp; omega
      · exact hH₀ i hi
    · rw [claspPair_eq]
      have hs : natGen (n + 3) n ∈ tailBraids (n + 3) t := natGen_mem_tailBraids (by omega)
      have ht : natGen (n + 3) (n + 1) ∈ tailBraids (n + 3) t := natGen_mem_tailBraids (by omega)
      exact mul_mem (pow_mem hs 2) (mul_mem (mul_mem ht (pow_mem hs 2)) (inv_mem ht))
  refine ⟨_, _, H', hm', hcard, fun i hi => ?_, by simp [hH'], by simp [hH'], ?_⟩
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := i) (y := a) (fun e => haH (e ▸ hi))
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_map.2
      ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, ?_⟩))
    simp [leafPosition, threeEmb, toPerm_toLast_succAbove]
  intro j l₁ l₂ g r hj hl₁ hl₂ hr hg hfg hIH
  set c := conjPureHom (toLast n a)
  have hcc : (conjPureHom (toLast n a)⁻¹).comp c = MonoidHom.id _ :=
    MonoidHom.ext fun x => Subtype.ext (by
      simp only [c, MonoidHom.comp_apply, coe_conjPure, MonoidHom.id_apply]; group)
  -- the factor at the strand is a loop of it
  obtain ⟨u, hloop⟩ := exists_pureLoop_mul_inv_mem hfg
  have hcg : c g ∈ Subgroup.lowerCentralSeries ⊤ r := map_mem_series c hg
  set A := mapDomainAlgHom ℚ ℚ ((deleteLast n).comp c) (entryProd l₁)
  set B := mapDomainAlgHom ℚ ℚ ((deleteLast n).comp c) (entryProd l₂)
  have hsame : ∀ (l : List (BracketEntry (n + 1))), mapDomainAlgHom ℚ ℚ (pureInclusion n)
      (mapDomainAlgHom ℚ ℚ ((deleteLast n).comp c) (entryProd l)) =
        mapDomainAlgHom ℚ ℚ ((forgetStrand (Fin.last n)).comp c) (entryProd l) := fun l => by
    rw [← AlgHom.comp_apply, ← mapDomainAlgHom_comp, ← MonoidHom.comp_assoc, ← forgetStrand_last]
  have hL : (of ℚ _ (pureLoop n u) - 1) - (of ℚ _ (c g) - 1) ∈ deepWeight (n + 1) (r + 1) :=
    of_sub_of_mem_deepWeight hr (Subgroup.lowerCentralSeries_antitone _ hr hcg) hloop
  -- the product and the product with the loop
  have hd₁ := mul_sub_mul_mem_deepWeight
    (mul_mem_pureWeight (mapDomain_mem_pureWeight c
      (entryProd_mem_pureWeight l₁ fun e he => (hl₁ e he).1)) (of_sub_one_mem_pureWeight hr hcg))
    (mapDomain_mem_pureWeight ((forgetStrand (Fin.last n)).comp c)
      (entryProd_mem_pureWeight l₂ fun e he => (hl₂ e he).1))
    (mul_sub_mul_mem_deepWeight (mapDomain_mem_pureWeight c
        (entryProd_mem_pureWeight l₁ fun e he => (hl₁ e he).1))
      (of_sub_one_mem_pureWeight hr (by
        have := mul_mem (Subgroup.lowerCentralSeries_antitone _ r.le_succ hloop) hcg
        rwa [inv_mul_cancel_right] at this))
      (entryProd_map_sub_mem l₁ (fun e he => (hl₁ e he).1)
        ((forgetStrand (Fin.last n)).comp c) c
        fun e he => forgetStrand_conj_mul_inv_mem (hl₁ e he).1 (hl₁ e he).2) hL)
    (entryProd_map_sub_mem l₂ (fun e he => (hl₂ e he).1)
      ((forgetStrand (Fin.last n)).comp c) c
      fun e he => forgetStrand_conj_mul_inv_mem (hl₂ e he).1 (hl₂ e he).2)
  rw [← hsame, ← hsame] at hd₁
  have h₁ := hIH _ φ (t + 1) H K hm hj _
    (.inl (mapDomain_mem_deepWeight (conjPureHom (toLast n a)⁻¹) hd₁))
  have hback : mapDomainAlgHom ℚ ℚ (conjPureHom (toLast n a)⁻¹)
      (mapDomainAlgHom ℚ ℚ c (entryProd l₁) * (of ℚ _ (c g) - 1) *
        mapDomainAlgHom ℚ ℚ c (entryProd l₂)) =
      entryProd l₁ * (of ℚ _ g - 1) * entryProd l₂ := by
    rw [show of ℚ _ (c g) - 1 = mapDomainAlgHom ℚ ℚ c (of ℚ _ g - 1) by
        rw [map_sub, map_one, mapDomainAlgHom_of], ← map_mul, ← map_mul,
      ← AlgHom.comp_apply, ← mapDomainAlgHom_comp, hcc, mapDomainAlgHom_id, AlgHom.id_apply]
  rw [map_sub (mapDomainAlgHom ℚ ℚ (conjPureHom (toLast n a)⁻¹)), hback, map_sub,
    markedStrands_succ_eq ha, markedClass_toLast φ a _ hK₁ hK₂, comp_toPerm_toLast_inv] at h₁
  -- the loop is doubled
  have hd := markedClass_doubledPart (φ ∘ a.succAbove) (hm.framing a ha) K₀ (markedStrands n t H₀)
    u A B
  rw [hS] at hd
  -- the doubled loop and the doubled factor
  have hq := fun (l : List (BracketEntry (n + 1)))
    (hl : ∀ e ∈ l, IsBracketEntry e ∧ a ∉ e.2.1) => entryProd_leafEntry_sub_mem a l hl
  have hD := leafDoubled_sub_mem a hr hg hloop
  have hE := fun (l : List (BracketEntry (n + 1))) (hl : ∀ e ∈ l, IsBracketEntry e ∧ a ∉ e.2.1) =>
    sum_map_leafEntry a l ▸
      entryProd_mem_pureWeight _ (forall_mem_map_leafEntry a fun e he => (hl e he).1)
  have hA := mapDomain_mem_pureWeight (pureInclusionThree n) (mapDomain_mem_pureWeight
    ((deleteLast n).comp c) (entryProd_mem_pureWeight l₂ fun e he => (hl₂ e he).1))
  have hDL : doubledPart (outerInclusion n (pureLoop n u)) ∈ pureWeight (n + 3) r := by
    simpa using add_mem (pureWeight_antitone _ r.le_succ (deepWeight_le_pureWeight _ _ hD))
      (leafDoubled_mem_pureWeight a hr hg).1
  have h₂ := hIH _ _ t H' _ hm' (by omega) _
    (.inl (mul_sub_mul_mem_deepWeight
      (mul_mem_pureWeight (hE l₁ hl₁) (leafDoubled_mem_pureWeight a hr hg).1) hA
      (mul_sub_mul_mem_deepWeight (hE l₁ hl₁) hDL (hq l₁ hl₁) hD) (hq l₂ hl₂)))
  rw [map_sub, hd] at h₂
  rw [markedStrands_succ_eq ha]
  have h := sub_mem (neg_mem h₁) (Submodule.smul_mem _ (1 / 2 : ℚ) h₂)
  have key : ∀ M L X : HomologySphereClass →₀ ℚ,
      -(M - L) - (1 / 2 : ℚ) • ((-2 : ℚ) • M - X) = L + (1 / 2 : ℚ) • X := fun M L X => by module
  rwa [key] at h

/-- The bound in every weight. -/
theorem markedBound (j : ℕ) : ∀ w, MarkedBound j w := by
  suffices key : ∀ d w, j + 1 ≤ w + d → MarkedBound j w from fun w => key (j + 1) w (by omega)
  intro d
  induction d with
  | zero =>
    intro w hw n φ t H K _ _ x hx
    exact antitone_yGraphFiltration hw (markedClass_mem_yGraphFiltration φ K _
      (hx.elim (fun h => deepWeight_le_pureWeight _ _ h) fun h => h.1))
  | succ d ih =>
    intro w hwd
    have hIH := ih (w + 1) (by omega)
    intro n φ t
    induction t using Nat.strong_induction_on generalizing n φ with
    | _ t iht =>
    intro H K hm hj x hx
    by_cases hw : j + 1 ≤ w
    · exact antitone_yGraphFiltration hw (markedClass_mem_yGraphFiltration φ K _
        (hx.elim (fun h => deepWeight_le_pureWeight _ _ h) fun h => h.1))
    -- the products of brackets
    suffices hlist : ∀ l : List (BracketEntry n), (∀ e ∈ l, IsBracketEntry e) →
        (l.map Prod.fst).sum = w → ((∃ e ∈ l, 2 ≤ e.1) ∨ 3 * j < 2 * t + H.card) →
        markedClass φ K (markedStrands n t H) (entryProd l) ∈ yGraphFiltration ℚ (j + 1) by
      rcases hx with hx | ⟨hx, hlt⟩
      · obtain ⟨y, hy, z, hz, rfl⟩ :=
          Submodule.mem_sup.1 (deepWeight_le_span_bracketProducts n w hx)
        rw [map_add]
        refine add_mem ((Submodule.span_le (p := (yGraphFiltration ℚ (j + 1)).comap
          (markedClass φ K (markedStrands n t H)))).2 ?_ hy)
          (hIH n φ t H K hm hj z (.inl hz))
        rintro _ ⟨l, hl, hd, hsum, rfl⟩
        exact hlist l hl hsum (.inl hd)
      · obtain ⟨y, hy, z, hz, rfl⟩ :=
          Submodule.mem_sup.1 (pureWeight_le_span_bracketProducts n w hx)
        rw [map_add]
        refine add_mem ((Submodule.span_le (p := (yGraphFiltration ℚ (j + 1)).comap
          (markedClass φ K (markedStrands n t H)))).2 ?_ hy)
          (hIH n φ t H K hm hj z (.inr ⟨hz, hlt⟩))
        rintro _ ⟨l, hl, hsum, rfl⟩
        exact hlist l hl hsum (.inr hlt)
    intro l hl hsum hflag
    by_cases hout : ∃ i ∈ markedStrands n t H, useCount l i = 0
    · -- a marked strand that no bracket uses
      obtain ⟨i, hi, h0⟩ := hout
      have hmem := hsum ▸ entryProd_map_sub_mem l hl (forgetStrand i) (MonoidHom.id _)
        fun e he => forgetStrand_bracket_mul_inv_mem (hl e he).2.1 (useCount_eq_zero.1 h0 e he)
      have := hIH n φ t H K hm hj _ (.inl hmem)
      rw [map_sub, markedClass_forget _ _ hi, mapDomainAlgHom_id, AlgHom.id_apply, zero_sub,
        neg_mem_iff] at this
      exact this
    push Not at hout
    -- some strand that counts twice is used once
    set T : Finset (Fin n) := Finset.univ.filter fun p : Fin n => (p : ℕ) < t
    have hTcard : T.card = t := by rw [Fin.card_filter_val_lt]; exact min_eq_right hm.le
    obtain ⟨a, hat, ha1⟩ : ∃ a : Fin n, (a : ℕ) < t ∧ useCount l a = 1 := by
      by_contra hc
      push Not at hc
      have h2 : 2 * t ≤ ∑ i ∈ T, useCount l i := by
        rw [← hTcard, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := hc i (by simpa [T] using hi)
        have h0 := hout i (mem_markedStrands.2 (.inl (by simpa [T] using hi)))
        omega
      have h1 : H.card ≤ ∑ i ∈ H, useCount l i := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun i hi =>
          Nat.one_le_iff_ne_zero.2 (hout i (mem_markedStrands.2 (.inr hi)))
      have h3 := sum_useCount_add_le (T ∪ H) l hl
      rw [Finset.sum_union (Finset.disjoint_left.2 fun p hp hpH => by
        have := hm.le_of_mem p hpH
        simp only [T, Finset.mem_filter] at hp
        omega), hsum] at h3
      rcases hflag with hd | hlt
      · rw [if_pos hd] at h3; omega
      · omega
    obtain ⟨e, he, hae⟩ : ∃ e ∈ l, a ∈ e.2.1 := by
      by_contra hno
      push Not at hno
      rw [useCount_eq_zero.2 hno] at ha1
      omega
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
    have hsplit : useCount (l₁ ++ e :: l₂) a = useCount l₁ a + (useCount l₂ a + 1) := by
      simp [useCount, List.countP_append, hae]
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := a.2; omega⟩
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    obtain ⟨φ', K', H', hm', hcard, -, -, -, hdbl⟩ := hm.exists_doubled hat
    simp only [List.forall_mem_append, List.forall_mem_cons] at hl
    rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons, ← add_assoc] at hsum
    have hbr : IsBandBracket e.1 (e.2.1.map (toPerm (toLast n a)).toEmbedding)
        (conjPureHom (toLast n a) e.2.2) :=
      hl.2.1.2.1.map _ _ fun _ _ _ hb => isBand_conjPure _ hb
    have h := hdbl j l₁ l₂ e.2.2 e.1 hj
      (fun e' h => ⟨hl.1 e' h, useCount_eq_zero.1 (by omega) e' h⟩)
      (fun e' h => ⟨hl.2.2 e' h, useCount_eq_zero.1 (by omega) e' h⟩) hl.2.1.1 hl.2.1.mem_series
      (forgetStrand_bracket_mem hbr (by
        rw [← toPerm_toLast n a]; exact Finset.mem_map_of_mem _ hae))
      (hsum ▸ hIH)
    rw [entryProd_append, entryProd_cons, ← mul_assoc]
    refine (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _
      (iht t (Nat.lt_succ_self t) _ φ' H' K' hm' (by omega) _ ?_))).1 h
    have hX := leafDoubled_mem_pureWeight a hl.2.1.1 hl.2.1.mem_series
    have h₁ := sum_map_leafEntry a l₁ ▸
      entryProd_mem_pureWeight _ (forall_mem_map_leafEntry a hl.1)
    have h₂ := sum_map_leafEntry a l₂ ▸
      entryProd_mem_pureWeight _ (forall_mem_map_leafEntry a hl.2.2)
    rcases hflag with ⟨e', he', hd⟩ | hlt
    · refine .inl (hsum ▸ ?_)
      rw [List.mem_append, List.mem_cons] at he'
      rcases he' with he' | rfl | he'
      · exact mul_mem_deepWeight_right (mul_mem_deepWeight_right
          (sum_map_leafEntry a l₁ ▸ entryProd_mem_deepWeight (forall_mem_map_leafEntry a hl.1)
            ⟨leafEntry a e', List.mem_map_of_mem he', hd⟩) hX.1) h₂
      · exact mul_mem_deepWeight_right (mul_mem_deepWeight_left h₁ (hX.2 hd)) h₂
      · exact mul_mem_deepWeight_left (mul_mem_pureWeight h₁ hX.1)
          (sum_map_leafEntry a l₂ ▸ entryProd_mem_deepWeight (forall_mem_map_leafEntry a hl.2.2)
            ⟨leafEntry a e', List.mem_map_of_mem he', hd⟩)
    · exact .inr ⟨hsum ▸ mul_mem_pureWeight (mul_mem_pureWeight h₁ hX.1) h₂, by omega⟩

end Canon.BraidGroup

end
