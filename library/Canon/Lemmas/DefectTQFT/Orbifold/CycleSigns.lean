import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.Orbifold.JoinExchange
import Canon.Lemmas.DefectTQFT.Pachner.Away.Cycles

/-!
# Signs of listings from cycles

A cycle with the values `1` and `-1` on the orderings of the top simplices gives signs to the
increasing listings, and through them to all listings. Two such cycles that agree outside an
exchange give signs for which the exchange keeps the orientations of joins; on the boundary of a
simplex a cycle is a multiple of the standard one.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main definitions

* `DefectTQFT.IsCycleSigns d P σ ω`: the cycle `ω` on `P` with the values that `σ` gives.

## Main results

* `DefectTQFT.IsCycleSigns.exists_exchange`: the signs after an exchange.
* `DefectTQFT.IsCycleSigns.exists_boundary_range`: the signs on the boundary of a simplex.
-/

noncomputable section

open Finset Pachner

namespace DefectTQFT

/-- The sign of a listing changes under a renaming by the sign of the renaming. -/
theorem neg_one_pow_inversions_map {g : ℕ → ℕ} : ∀ {l : List ℕ}, l.Nodup →
    Set.InjOn g (l.toFinset : Set ℕ) →
    ((-1 : ℤˣ)) ^ inversions (l.map g) = (-1) ^ inversions l * relabelSign g l.toFinset
  | [], _, _ => by simp [inversions, relabelSign]
  | a :: l, hl, hg => by
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    have hau : a ∉ l.toFinset := by simpa using ha
    rw [List.toFinset_cons] at hg ⊢
    have ih := neg_one_pow_inversions_map hl' (hg.mono (by simp))
    have h := relabelSign_insert hau hg
    have hcount : ∀ (f : ℕ → ℕ), Set.InjOn f (insert a l.toFinset : Finset ℕ) →
        ((-1 : ℤˣ)) ^ (l.map f).countP (fun b => decide (b < f a)) *
          shuffleSign (l.toFinset.image f) {f a} = (-1) ^ l.toFinset.card := by
      intro f hf
      have hnd : (l.map f).Nodup := hl'.map_on fun x hx y hy e =>
        hf (by simp [hx]) (by simp [hy]) e
      rw [shuffleSign, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
        List.toFinset_filter, ← pow_add,
        show (l.map f).toFinset = l.toFinset.image f by ext; simp,
        ← card_image_of_injOn (hf.mono (coe_subset.2 (subset_insert _ _)))]
      refine congrArg _ ?_
      rw [product_singleton, filter_map, card_map, ← card_union_of_disjoint]
      · refine congrArg Finset.card (ext fun y => ?_)
        simp only [mem_union, mem_filter, Function.comp_apply,
          Function.Embedding.coeFn_mk, decide_eq_true_eq]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hy
          rcases lt_trichotomy y (f a) with h | rfl | h
          · exact Or.inl ⟨hy, h⟩
          · obtain ⟨x, hx, e⟩ := mem_image.1 hy
            exact absurd (hf (mem_insert_of_mem hx) (mem_insert_self _ _) e ▸ hx) hau
          · exact Or.inr ⟨hy, h⟩
      · refine disjoint_filter.2 fun y _ h h' => ?_
        simp only [decide_eq_true_eq, Function.comp_apply, Function.Embedding.coeFn_mk] at h h'
        exact lt_asymm h h'
    have h1 := hcount g hg
    have h2 := hcount id (Set.injOn_id _)
    simp only [id_eq, List.map_id, image_id] at h2
    rw [List.map_cons, inversions, inversions, pow_add, pow_add, ih]
    calc (-1 : ℤˣ) ^ (l.map g).countP (fun b => decide (b < g a)) *
          ((-1) ^ inversions l * relabelSign g l.toFinset)
        = (-1) ^ l.toFinset.card * shuffleSign (l.toFinset.image g) {g a} *
            ((-1) ^ inversions l * relabelSign g l.toFinset) := by
          rw [← h1, mul_assoc _ (shuffleSign _ _) (shuffleSign _ _), Int.units_mul_self, mul_one]
      _ = (-1) ^ l.countP (fun b => decide (b < a)) * (shuffleSign l.toFinset {a} *
            relabelSign g l.toFinset) * shuffleSign (l.toFinset.image g) {g a} *
            (-1) ^ inversions l := by
          rw [← h2]; ac_rfl
      _ = (-1) ^ l.countP (fun b => decide (b < a)) * (-1) ^ inversions l *
            relabelSign g (insert a l.toFinset) := by
          rw [← h]
          rcases Int.units_eq_one_or (shuffleSign (l.toFinset.image g) {g a}) with e | e <;>
            simp [e, mul_comm, mul_left_comm]

/-- An ordering is the increasing one followed by a permutation. -/
theorem exists_orderEmb_comp {k : ℕ} {g : Fin k → ℕ} (hg : Function.Injective g)
    (hcard : (univ.image g).card = k) :
    ∃ τ : Equiv.Perm (Fin k), g = (univ.image g).orderEmbOfFin hcard ∘ τ := by
  have hmem : ∀ i, ∃ j, (univ.image g).orderEmbOfFin hcard j = g i := fun i =>
    Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact mem_image_of_mem g (mem_univ i))
  choose τ hτ using hmem
  have hτi : Function.Injective τ := fun a b hab => hg ((hτ a).symm.trans (hab ▸ hτ b))
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi), funext fun i => (hτ i).symm⟩

/-- The sign of a permuted increasing listing is the sign of the permutation. -/
theorem neg_one_pow_inversions_ofFn {k : ℕ} (e : Fin k ↪o ℕ) (τ : Equiv.Perm (Fin k)) :
    ((-1 : ℤˣ)) ^ inversions (List.ofFn (e ∘ τ)) = Equiv.Perm.sign τ := by
  rw [sign_eq_neg_one_pow_card_inversions, inversions_eq_card, List.length_ofFn]
  refine congrArg _ (card_bij (fun p hp =>
    (⟨p.1, mem_range.1 (mem_product.1 (mem_filter.1 hp).1).1⟩,
    ⟨p.2, mem_range.1 (mem_product.1 (mem_filter.1 hp).1).2⟩)) ?_ ?_ ?_)
  · intro p hp
    obtain ⟨hpr, hlt, hgt⟩ := mem_filter.1 hp
    refine mem_filter.2 ⟨mem_univ _, hlt, ?_⟩
    have h1 := mem_range.1 (mem_product.1 hpr).1
    have h2 := mem_range.1 (mem_product.1 hpr).2
    rw [List.getD_eq_getElem _ _ (by simpa using h2), List.getD_eq_getElem _ _ (by simpa using h1)]
      at hgt
    simpa using hgt
  · intro p _ q _ h
    exact Prod.ext (congrArg (fun r => (r.1 : ℕ)) h) (congrArg (fun r => (r.2 : ℕ)) h)
  · rintro ⟨i, j⟩ h
    obtain ⟨-, hlt, hgt⟩ := mem_filter.1 h
    refine ⟨(i, j), mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 i.2, mem_range.2 j.2⟩, hlt, ?_⟩, rfl⟩
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
    simpa using hgt

/-- The cycle `ω` of the top simplices of `P`, which have `d + 1` vertices, takes on each
ordering the value that the signs `σ` give to it. -/
structure IsCycleSigns (d : ℕ) (P : Set (Finset ℕ)) (σ : Finset ℕ → ℤˣ)
    (ω : (Fin (d + 1) → ℕ) → ℤ) : Prop extends Away.IsTopCycle d P ω where
  /-- The values on the orderings of top simplices are those of the signs. -/
  natSign_eq : ∀ g, Function.Injective g → univ.image g ∈ P →
    ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = ω g

/-- The list of an ordering has the same members. -/
theorem toFinset_ofFn {k : ℕ} (g : Fin k → ℕ) : (List.ofFn g).toFinset = univ.image g := by
  ext x
  simp [List.mem_ofFn']

open Classical in
/-- Alternating values `1` and `-1` on the orderings of simplices come from signs. -/
theorem exists_natSign_eq {d : ℕ} {P : Set (Finset ℕ)} {ω : (Fin (d + 1) → ℕ) → ℤ}
    (halt : ∀ g (τ : Equiv.Perm (Fin (d + 1))), ω (g ∘ τ) = (Equiv.Perm.sign τ : ℤ) * ω g)
    (hunit : ∀ g, Function.Injective g → univ.image g ∈ P → (ω g).natAbs = 1) :
    ∃ σ : Finset ℕ → ℤˣ, ∀ g, Function.Injective g → univ.image g ∈ P →
      ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = ω g := by
  refine ⟨fun F => if ∃ hF : F.card = d + 1, ω (F.orderEmbOfFin hF) < 0 then -1 else 1,
    fun g hg hm => ?_⟩
  have hcard : (univ.image g).card = d + 1 := by simp [card_image_of_injective _ hg]
  obtain ⟨τ, hτ⟩ := exists_orderEmb_comp hg hcard
  set e := (univ.image g).orderEmbOfFin hcard with he
  have hu : (ω e).natAbs = 1 := hunit e e.injective (by
    convert hm using 1
    rw [← coe_inj, coe_image, coe_univ, Set.image_univ, he, range_orderEmbOfFin])
  rw [natSign, toFinset_ofFn, hτ, neg_one_pow_inversions_ofFn, halt, ← hτ]
  by_cases hneg : ω e < 0
  · rw [if_pos ⟨hcard, hneg⟩, show ω e = -1 by omega]
    simp
  · rw [if_neg fun ⟨_, h'⟩ => hneg h', show ω e = 1 by omega]
    simp

/-- A cycle with values `1` and `-1` comes from signs. -/
theorem exists_isCycleSigns {d : ℕ} {P : Set (Finset ℕ)} {ω : (Fin (d + 1) → ℕ) → ℤ}
    (h : Away.IsTopCycle d P ω)
    (hunit : ∀ g, Function.Injective g → univ.image g ∈ P → (ω g).natAbs = 1) :
    ∃ σ, IsCycleSigns d P σ ω :=
  (exists_natSign_eq h.alternating hunit).imp fun _ hσ => ⟨h, hσ⟩

variable {d : ℕ} {P : Set (Finset ℕ)} {σ σ' : Finset ℕ → ℤˣ} {ω ω' : (Fin (d + 1) → ℕ) → ℤ}

/-- The values are `1` or `-1`. -/
theorem IsCycleSigns.natAbs_eq (h : IsCycleSigns d P σ ω) {g : Fin (d + 1) → ℕ}
    (hg : Function.Injective g) (hm : univ.image g ∈ P) : (ω g).natAbs = 1 := by
  rw [← h.natSign_eq g hg hm, Int.units_natAbs]

/-- The image of a listing that starts with a vertex. -/
theorem image_cons_orderEmb {l : Finset ℕ} (hl : l.card = d) (a : ℕ) :
    univ.image (Fin.cons a (l.orderEmbOfFin hl) : Fin (d + 1) → ℕ) = insert a l := by
  ext x
  rw [mem_insert, ← mem_coe (s := l), ← range_orderEmbOfFin l hl, Set.mem_range]
  simp [Fin.exists_fin_succ, eq_comm]

/-- The value at a listing that starts with a vertex and goes on increasingly. -/
theorem natSign_cons_eq
    (hσ : ∀ g, Function.Injective g → univ.image g ∈ P →
      ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = ω g)
    {a : ℕ} {l : Finset ℕ} (hl : l.card = d) (ha : a ∉ l) (hm : insert a l ∈ P) :
    ω (Fin.cons a (l.orderEmbOfFin hl)) = (natSign σ (a :: l.sort (· ≤ ·)) : ℤ) := by
  rw [← hσ]
  · congr 2
    rw [List.ofFn_cons]
    congr 1
    exact List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp [orderEmbOfFin_apply]
  · refine Fin.cons_injective_iff.2 ⟨?_, (l.orderEmbOfFin hl).injective⟩
    rw [range_orderEmbOfFin]
    exact_mod_cast ha
  · convert hm using 1
    exact image_cons_orderEmb hl a

/-- Cycles that agree outside an exchange balance at each ridge inside it. -/
theorem cons_eq_of_agree {A Q : Finset ℕ} (hP : IsFiniteComplex P) (hAQ : IsExchange P A Q)
    (hm : ∀ g, ω g ≠ 0 → univ.image g ∈ P) (hf : (Function.support ω).Finite)
    (hm' : ∀ g, ω' g ≠ 0 → univ.image g ∈ exchange P A Q) (hf' : (Function.support ω').Finite)
    (hag : Away.Agree A Q ω ω') {a q : ℕ} {l : Finset ℕ} (hl : l.card = d)
    (hsum : ∑ᶠ x, ω' (Fin.cons x (l.orderEmbOfFin hl)) = ∑ᶠ x, ω (Fin.cons x (l.orderEmbOfFin hl)))
    (haA : a ∈ A)
    (hqQ : q ∈ Q) (hal : a ∉ l) (hql : q ∉ l) (hAl : A ⊆ insert a l) (hQl : Q ⊆ insert q l) :
    ω' (Fin.cons q (l.orderEmbOfFin hl)) = ω (Fin.cons a (l.orderEmbOfFin hl)) := by
  set φ : ℕ → ℤ := fun x => ω (Fin.cons x (l.orderEmbOfFin hl)) with hφ
  set φ' : ℕ → ℤ := fun x => ω' (Fin.cons x (l.orderEmbOfFin hl)) with hφ'
  have hne : a ≠ q := fun e => disjoint_left.1 hAQ.disjoint haA (e ▸ hqQ)
  have key : ∀ x, φ' x - φ x = (if x = q then φ' q else 0) + if x = a then -φ a else 0 := by
    intro x
    have hA : ∀ {y}, A ⊆ insert y l → y = a := fun {y} hy =>
      (mem_insert.1 (hy haA)).resolve_right hal |>.symm
    have hQ : ∀ {y}, Q ⊆ insert y l → y = q := fun {y} hy =>
      (mem_insert.1 (hy hqQ)).resolve_right hql |>.symm
    rcases eq_or_ne x q with rfl | hxq
    · rw [if_pos rfl, if_neg hne.symm, add_zero, sub_eq_self]
      by_contra h0
      have := hm _ h0
      rw [image_cons_orderEmb] at this
      exact hAQ.not_subset hP this hQl
    rw [if_neg hxq, zero_add]
    rcases eq_or_ne x a with rfl | hxa
    · rw [if_pos rfl, sub_eq_neg_self]
      by_contra h0
      have := hm' _ h0
      rw [image_cons_orderEmb] at this
      exact this.1 hAl
    rw [if_neg hxa, sub_eq_zero]
    refine hag _ ?_ ?_ <;> rw [image_cons_orderEmb]
    · exact fun hs => hxa (hA hs)
    · exact fun hs => hxq (hQ hs)
  have hs : (∑ᶠ x, φ' x) - ∑ᶠ x, φ x = φ' q + -φ a := by
    rw [← finsum_sub_distrib (Away.finite_support_cons hf' _)
      (Away.finite_support_cons hf _), finsum_congr key, finsum_add_distrib,
      finsum_eq_single _ q (fun x hx => if_neg hx), if_pos rfl,
      finsum_eq_single _ a (fun x hx => if_neg hx), if_pos rfl]
    · exact (Set.finite_singleton q).subset fun x hx => by_contra fun h0 => hx (if_neg h0)
    · exact (Set.finite_singleton a).subset fun x hx => by_contra fun h0 => hx (if_neg h0)
  rw [hφ', hsum, hφ, sub_self] at hs
  exact (eq_neg_iff_add_eq_zero.2 hs.symm).trans (neg_neg _)

/-- After an exchange the agreeing cycle comes from signs that fit the exchange. -/
theorem IsCycleSigns.exists_exchange {A Q : Finset ℕ} (hP : IsFiniteComplex P)
    (hAQ : IsExchange P A Q) (hadm : IsAdmissible (some (d + 1)) P A Q)
    (h : IsCycleSigns d P σ ω) :
    ∃ σ' ω', IsCycleSigns d (exchange P A Q) σ' ω' ∧
      StratifiedComplex.ExchangeSigns (d + 1) P A Q σ σ' := by
  obtain ⟨ω', h', hag⟩ := h.toIsTopCycle.exists_agree hP hAQ hadm
  have hunit : ∀ g : Fin (d + 1) → ℕ, Function.Injective g → univ.image g ∈ exchange P A Q →
      (ω' g).natAbs = 1 := by
    intro g hg hm
    have hA : ¬A ⊆ univ.image g := hm.1
    by_cases hQ : Q ⊆ univ.image g
    · obtain ⟨a, haA, hag'⟩ := not_subset.1 hA
      obtain ⟨q, hqQ⟩ := hAQ.nonempty_right
      set F := univ.image g with hF
      have hFc : F.card = d + 1 := by simp [hF, card_image_of_injective _ hg]
      have hl : (F.erase q).card = d := by rw [card_erase_of_mem (hQ hqQ), hFc]; rfl
      have hrest : ¬A ⊆ F \ Q := fun hs => hA (hs.trans sdiff_subset)
      have hmA : A ∪ F \ Q ∈ P := by
        have := (hAQ.union_mem_exchange_iff hP (t := F \ Q) disjoint_sdiff).1
          (by rwa [union_sdiff_of_subset hQ])
        exact this.2
      obtain ⟨hcard, hempty⟩ := hadm _ rfl
      have hsub : F ⊆ A ∪ Q := by
        have := hempty ((F \ Q) \ A) disjoint_sdiff
          (disjoint_left.2 fun x hx hx' => (mem_sdiff.1 (mem_sdiff.1 hx').1).2 hx)
          (by rwa [union_sdiff_self_eq_union])
        intro x hx
        by_contra hx'
        simp only [mem_union, not_or] at hx'
        have hx'' : x ∈ (F \ Q) \ A := mem_sdiff.2 ⟨mem_sdiff.2 ⟨hx, hx'.2⟩, hx'.1⟩
        rw [this] at hx''
        exact notMem_empty x hx''
      have hFe : F = (A ∪ Q).erase a := eq_of_subset_of_card_le
        (fun x hx => mem_erase.2 ⟨fun e => hag' (e ▸ hx), hsub hx⟩)
        (by rw [card_erase_of_mem (mem_union_left _ haA), card_union_of_disjoint hAQ.disjoint,
          hcard, hFc]; rfl)
      have haQ : a ∉ Q := disjoint_left.1 hAQ.disjoint haA
      have hAl : A ⊆ insert a (F.erase q) := fun y hy => by
        rcases eq_or_ne y a with rfl | hya
        · exact mem_insert_self _ _
        · refine mem_insert_of_mem (mem_erase.2 ⟨?_, ?_⟩)
          · exact fun e => disjoint_left.1 hAQ.disjoint hy (e ▸ hqQ)
          · rw [hFe]; exact mem_erase.2 ⟨hya, mem_union_left _ hy⟩
      have hQl : Q ⊆ insert q (F.erase q) := by rwa [insert_erase (hQ hqQ)]
      have hal : a ∉ F.erase q := fun hh => hag' (mem_of_mem_erase hh)
      have haP : insert a (F.erase q) ∈ P := by
        refine hP.mem_of_subset (hAQ.union_mem' (t := Q.erase q)
          (fun hs => notMem_erase q Q (hs hqQ)) ?_) fun x hx => ?_
        · rw [sdiff_eq_empty_iff_subset.2 (erase_subset q Q), union_empty]
          exact hAQ.mem
        · rcases mem_insert.1 hx with rfl | hx
          · exact mem_union_left _ haA
          · obtain ⟨hxq, hxF⟩ := mem_erase.1 hx
            exact (mem_union.1 (hsub hxF)).elim (mem_union_left _) fun h =>
              mem_union_right _ (mem_erase.2 ⟨hxq, h⟩)
      have key := cons_eq_of_agree hP hAQ (fun g hg => (h.mem_of_ne_zero g hg).2) h.finite
        (fun g hg => (h'.mem_of_ne_zero g hg).2) h'.finite hag hl
        ((h'.boundary _).trans (h.boundary _).symm) haA hqQ hal
        (notMem_erase q F) hAl hQl
      obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin (d + 1)),
          (Fin.cons q ((F.erase q).orderEmbOfFin hl) : Fin (d + 1) → ℕ) ∘ τ = g := by
        have hmem : ∀ i, ∃ j, (Fin.cons q ((F.erase q).orderEmbOfFin hl) : Fin (d + 1) → ℕ) j
            = g i := fun i => by
          have : g i ∈ insert q (F.erase q) := by
            rw [insert_erase (hQ hqQ)]; exact mem_image_of_mem g (mem_univ i)
          rw [← image_cons_orderEmb hl q] at this
          obtain ⟨j, -, hj⟩ := mem_image.1 this
          exact ⟨j, hj⟩
        choose τ hτ using hmem
        have hτi : Function.Injective τ := fun x y hxy => hg ((hτ x).symm.trans (hxy ▸ hτ y))
        exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi), funext hτ⟩
      rw [← hτ, h'.alternating, Int.natAbs_mul, Int.units_natAbs, one_mul, key,
        natSign_cons_eq h.natSign_eq hl hal haP, Int.units_natAbs]
    · rw [hag g hA hQ]
      refine h.natAbs_eq hg (hm.2.resolve_right fun hh => ?_)
      obtain ⟨-, hempty⟩ := hadm _ rfl
      obtain ⟨x, hx, hx'⟩ := not_subset.1 hQ
      have hle : (univ.image g) ⊆ (A ∪ Q).erase x := fun y hy => by
        refine mem_erase.2 ⟨fun e => hx' (e ▸ hy), ?_⟩
        by_contra hy'
        simp only [mem_union, not_or] at hy'
        have hw := hempty {y} (disjoint_singleton_right.2 hy'.1) (disjoint_singleton_right.2 hy'.2)
          (hP.mem_of_subset hh (union_subset_union_right
            (singleton_subset_iff.2 (mem_sdiff.2 ⟨hy, hy'.2⟩))))
        simp at hw
      obtain ⟨z, hz, hz'⟩ := not_subset.1 hA
      have h2 : univ.image g ⊆ ((A ∪ Q).erase x).erase z := fun y hy =>
        mem_erase.2 ⟨fun e => hz' (e ▸ hy), hle hy⟩
      have := card_le_card h2
      rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin,
        card_erase_of_mem (mem_erase.2 ⟨fun (e : z = x) => disjoint_left.1 hAQ.disjoint hz (e ▸ hx),
          mem_union_left _ hz⟩), card_erase_of_mem (mem_union_right _ hx),
        card_union_of_disjoint hAQ.disjoint, (hadm _ rfl).1] at this
      omega
  obtain ⟨σ', hσ'⟩ := exists_isCycleSigns h' hunit
  refine ⟨σ', ω', hσ', fun t ht htc hAt => ?_, fun a q l haA hqQ hal hql hm hlc hAl hQl => ?_⟩
  · set e := t.orderEmbOfFin htc with he
    have hte : univ.image e = t := by
      rw [← coe_inj, coe_image, coe_univ, Set.image_univ, he, range_orderEmbOfFin]
    have h1 := h.natSign_eq e e.injective (hte.symm ▸ ht)
    have h2 := hσ'.natSign_eq e e.injective (hte.symm ▸ ⟨hAt, Or.inl ht⟩)
    rw [hag e (hte.symm ▸ hAt) (hte.symm ▸ hAQ.not_subset hP ht), ← h1] at h2
    have h3 := Units.ext h2
    rw [natSign, natSign, toFinset_ofFn, hte] at h3
    exact mul_right_cancel h3
  · have hl : l.card = d := Nat.succ_injective hlc
    have hm' : insert q l ∈ exchange P A Q := by
      refine ⟨fun hs => ?_, Or.inr (hP.mem_of_subset hm ?_)⟩
      · exact hal ((mem_insert.1 (hs haA)).resolve_left fun e =>
          disjoint_left.1 hAQ.disjoint haA (e ▸ hqQ))
      · refine union_subset hAl fun y hy => mem_insert_of_mem ?_
        exact (mem_insert.1 (mem_sdiff.1 hy).1).resolve_left fun e =>
          (mem_sdiff.1 hy).2 (e ▸ hqQ)
    have key := cons_eq_of_agree hP hAQ (fun g hg => (h.mem_of_ne_zero g hg).2) h.finite
        (fun g hg => (h'.mem_of_ne_zero g hg).2) h'.finite hag hl
        ((h'.boundary _).trans (h.boundary _).symm) haA hqQ hal hql hAl hQl
    rw [natSign_cons_eq hσ'.natSign_eq hl hql hm', natSign_cons_eq h.natSign_eq hl hal hm] at key
    exact Units.ext key

/-- On the boundary of the simplex on an initial segment the signs are the standard ones up to a
global sign. -/
theorem IsCycleSigns.exists_boundary_range (h : IsCycleSigns d (boundary (range (d + 2))) σ ω) :
    ∃ o : ℤˣ, ∀ i < d + 2, σ ((range (d + 2)).erase i) = o * (-1) ^ i := by
  set e : Fin (d + 2) → ℕ := fun i => i
  have he : Function.Injective e := Fin.val_injective
  have hei : univ.image e = range (d + 2) := by
    ext x
    simp [e, Fin.exists_iff]
  have hb : Away.IsTopCycle d (boundary (range (d + 2))) (Away.simplexCycle e) := by
    have := Away.isTopCycle_simplexCycle he
    rwa [hei] at this
  set κ := ω (e ∘ Fin.succ) with hκ
  have hω₀ := h.toIsTopCycle.add_mul hb (-κ) (M := boundary (range (d + 2))) fun g hg => by
    by_cases hω : ω g = 0
    · exact (hb.mem_of_ne_zero g fun h0 => hg (by rw [hω, h0, mul_zero, add_zero])).2
    · exact (h.mem_of_ne_zero g hω).2
  have he0 : univ.image (e ∘ Fin.succ) = (range (d + 2)).erase 0 := by
    ext x
    simp only [mem_image, mem_univ, true_and, Function.comp_apply, e, mem_erase, mem_range,
      Fin.val_succ]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ ⟨Nat.succ_ne_zero _, by omega⟩,
      fun ⟨hx0, hx⟩ => ⟨⟨x - 1, by omega⟩, by simp only; omega⟩⟩
  have hzero0 : ∀ g : Fin (d + 1) → ℕ, univ.image g = (range (d + 2)).erase 0 →
      ω g + -κ * Away.simplexCycle e g = 0 := by
    intro g hg
    have hinj : Function.Injective g := by
      rw [← Set.injOn_univ, ← coe_univ, ← card_image_iff, hg,
        card_erase_of_mem (mem_range.2 (Nat.succ_pos _)), card_range]
      simp
    obtain ⟨τ, rfl⟩ : ∃ τ : Equiv.Perm (Fin (d + 1)), (e ∘ Fin.succ) ∘ τ = g := by
      have hmem : ∀ i, ∃ j, (e ∘ Fin.succ) j = g i := fun i => by
        obtain ⟨j, -, hj⟩ := mem_image.1 ((hg.trans he0.symm) ▸ mem_image_of_mem g (mem_univ i))
        exact ⟨j, hj⟩
      choose τ hτ using hmem
      have hτi : Function.Injective τ := fun a b hab => hinj ((hτ a).symm.trans (hab ▸ hτ b))
      exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi), funext hτ⟩
    rw [hω₀.alternating (e ∘ Fin.succ) τ, Away.simplexCycle_comp_succ he]
    simp [κ]
  have hzero : ∀ g : Fin (d + 1) → ℕ, ω g + -κ * Away.simplexCycle e g = 0 := by
    intro g
    by_contra hne
    obtain ⟨hinj, hm⟩ := hω₀.mem_of_ne_zero g hne
    have hc : (univ.image g).card = d + 1 := hω₀.card_image hne
    obtain ⟨p, hp⟩ := card_eq_one.1 (show ((range (d + 2)) \ univ.image g).card = 1 by
      rw [card_sdiff_of_subset hm.subset, card_range, hc]; omega)
    have himg : univ.image g = (range (d + 2)).erase p := by
      rw [← sdiff_singleton_eq_erase, ← hp, sdiff_sdiff_eq_self hm.subset]
    rcases eq_or_ne p 0 with rfl | hp0
    · exact hne (hzero0 g himg)
    obtain ⟨i, -, hi⟩ := mem_image.1 (show (0 : ℕ) ∈ univ.image g by
      rw [himg]; exact mem_erase.2 ⟨hp0.symm, mem_range.2 (Nat.succ_pos _)⟩)
    refine hne (hω₀.eq_zero_of_unique_coface i fun x hx => ?_)
    by_contra hxne
    obtain ⟨hinj', hm'⟩ := hω₀.mem_of_ne_zero _ hxne
    have htail : univ.image (Fin.tail (g ∘ Equiv.swap 0 i)) = (univ.image g).erase 0 := by
      ext y
      simp only [mem_image, mem_univ, true_and, Fin.tail, Function.comp_apply, mem_erase]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨fun h0 => Fin.succ_ne_zero j ((Equiv.swap (0 : Fin (d + 1)) i).injective
          ((hinj (h0.trans hi.symm)).trans (Equiv.swap_apply_left 0 i).symm)), _, rfl⟩
      · rintro ⟨hy, j, rfl⟩
        have hji : j ≠ i := fun e => hy (e ▸ hi)
        obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.2
          (show Equiv.swap 0 i j ≠ 0 from fun e => hji ((Equiv.swap 0 i).injective
            (e.trans (Equiv.swap_apply_right (0 : Fin (d + 1)) i).symm)))
        exact ⟨j', by rw [hj', Equiv.swap_apply_self]⟩
    have himg' : univ.image (Fin.cons x (Fin.tail (g ∘ Equiv.swap 0 i)) : Fin (d + 1) → ℕ) =
        insert x ((univ.image g).erase 0) := by
      rw [← htail, Fin.univ_succ, cons_eq_insert, image_insert, map_eq_image, image_image]
      rfl
    have hxm : x ∈ range (d + 2) :=
      (show _ ⊂ range (d + 2) from hm').subset (himg' ▸ mem_insert_self x _)
    have hxg : x ∉ (univ.image g).erase 0 := fun hxe => by
      rw [← htail] at hxe
      obtain ⟨j, -, hj⟩ := mem_image.1 hxe
      exact Fin.succ_ne_zero j (hinj' (show (Fin.cons x (Fin.tail (g ∘ Equiv.swap 0 i)) :
        Fin (d + 1) → ℕ) j.succ = _ by simp [hj]))
    rcases eq_or_ne x p with rfl | hxp
    · refine hxne (hzero0 _ ?_)
      rw [himg', himg]
      ext y
      simp only [mem_insert, mem_erase]
      constructor
      · rintro (rfl | ⟨h0, -, hy⟩)
        · exact ⟨hp0, hxm⟩
        · exact ⟨h0, hy⟩
      · rintro ⟨h0, hy⟩
        rcases eq_or_ne y x with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨h0, h1, hy⟩
    · exact hxg (mem_erase.2 ⟨fun e => hx (e.trans hi.symm),
        himg ▸ mem_erase.2 ⟨hxp, hxm⟩⟩)
  have hu : κ.natAbs = 1 := h.natAbs_eq (he.comp (Fin.succ_injective _)) (by
    rw [he0]; exact erase_ssubset (mem_range.2 (Nat.succ_pos _)))
  obtain ⟨o, ho⟩ : ∃ o : ℤˣ, (o : ℤ) = κ := by
    rcases (show κ = 1 ∨ κ = -1 by omega) with h1 | h1
    · exact ⟨1, by simp [h1]⟩
    · exact ⟨-1, by simp [h1]⟩
  refine ⟨o, fun i hi => ?_⟩
  set π := Fin.cycleRange (⟨i, hi⟩ : Fin (d + 2)) with hπ
  have hg : (fun j : Fin (d + 1) => e (π.symm j.succ)) =
      fun j => e ((⟨i, hi⟩ : Fin _).succAbove j) :=
    funext fun j => by rw [hπ, Fin.cycleRange_symm_succ]
  have hsc : Away.simplexCycle e (fun j => e (π.symm j.succ)) =
      (Equiv.Perm.sign π.symm : ℤ) := by
    rw [Away.simplexCycle, Finset.sum_eq_single π.symm]
    · simp
    · intro σ _ hσ
      refine if_neg fun hh => hσ (Equiv.ext (Fin.cases ?_ fun j => he (congrFun hh j)))
      obtain ⟨j, hj⟩ := σ.surjective (π.symm 0)
      induction j using Fin.cases with
      | zero => exact hj
      | succ j =>
        exact absurd (π.symm.injective ((he (congrFun hh j)).symm.trans hj)) (Fin.succ_ne_zero j)
    · exact fun hh => absurd (mem_univ _) hh
  have hval := hzero (fun j => e (π.symm j.succ))
  rw [hsc, Equiv.Perm.sign_symm, hπ, Fin.sign_cycleRange, neg_mul, add_neg_eq_zero, ← ho] at hval
  rw [hg] at hval
  have hinj : Function.Injective fun j => e ((⟨i, hi⟩ : Fin (d + 2)).succAbove j) :=
    he.comp (Fin.succAbove_right_injective)
  have himg : univ.image (fun j => e ((⟨i, hi⟩ : Fin (d + 2)).succAbove j)) =
      (range (d + 2)).erase i := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨fun hh => Fin.succAbove_ne _ j (Fin.ext hh), Fin.is_lt _⟩
    · rintro ⟨hx, hx'⟩
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := (⟨x, hx'⟩ : Fin (d + 2))) (y := ⟨i, hi⟩)
        (fun hh => hx (congrArg Fin.val hh))
      exact ⟨j, by rw [hj]⟩
  have hnat := h.natSign_eq _ hinj (himg ▸ erase_ssubset (mem_range.2 hi))
  rw [hval, natSign, toFinset_ofFn, himg, inversions_eq_zero, pow_zero, mul_one] at hnat
  · exact Units.ext (by rw [hnat]; simp)
  · exact List.pairwise_ofFn.2 fun a b hab => ((Fin.strictMono_succAbove _) hab).le

end DefectTQFT
