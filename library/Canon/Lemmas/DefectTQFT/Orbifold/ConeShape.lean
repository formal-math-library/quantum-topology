import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres
import Canon.Lemmas.DefectTQFT.Bord.Suspension
import Canon.Lemmas.DefectTQFT.Orbifold.JoinShape
import Canon.Lemmas.DefectTQFT.Orbifold.CycleSigns
import Canon.Lemmas.DefectTQFT.Orbifold.OrientedMoves

/-!
# Joins with cones

A join whose plain part is a cone is a cone, on the join with the base, and so is the model of a
decorated end. Moves that keep the base lead from any join to one with a cone and fix the base.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main results

* `DefectTQFT.StratifiedComplex.isConeAt_joinPlain`: the cone.
* `DefectTQFT.StratifiedComplex.label_link_joinPlain`, `label_link_endCone`: their bases.
* `DefectTQFT.StratifiedComplex.exists_iso_joinPlain_coneOn`: the isomorphism along moves.
-/

noncomputable section

open Finset Pachner

namespace DefectTQFT.StratifiedComplex

universe u

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- An isomorphism is one between the complexes with all orientations scaled by one sign. -/
theorem exists_iso_of_orient_smul (κ : ℤˣ) {P P' Q Q' : StratifiedComplex L c}
    (hP : P'.label = P.label) (hPo : ∀ s, P.IsTop s → P'.orient s = κ * P.orient s)
    (hQ : Q'.label = Q.label) (hQo : ∀ s, Q.IsTop s → Q'.orient s = κ * Q.orient s)
    (e : Iso P Q) :
    ∃ e' : Iso P' Q', ∀ (y : P'.Space) (z : P.Space), y.1 = z.1 →
      (e'.toHomeomorph y).1 = (e.toHomeomorph z).1 := by
  classical
  have key : ∀ {R R' : StratifiedComplex L c}, R'.label = R.label →
      (∀ s, R.IsTop s → R'.orient s = κ * R.orient s) → R' = if κ = 1 then R else R.reverse := by
    intro R R' hl ho
    have hoff : ∀ s, ¬R.IsTop s → R'.orient s = 1 := fun s hs =>
      R'.orient_eq_one s fun y hy hc => hs ⟨y, hl ▸ hy, hc⟩
    rcases Int.units_eq_one_or κ with h | h
    · rw [if_pos h]
      refine StratifiedComplex.ext hl (funext fun s => ?_)
      by_cases hs : R.IsTop s
      · rw [ho s hs, h, one_mul]
      · rw [hoff s hs, R.orient_eq_one s fun y hy hc => hs ⟨y, hy, hc⟩]
    · rw [if_neg (by rw [h]; decide)]
      refine StratifiedComplex.ext hl (funext fun s => ?_)
      by_cases hs : R.IsTop s
      · rw [orient_reverse hs, ho s hs, h, neg_one_mul]
      · rw [hoff s hs, R.reverse.orient_eq_one s fun y hy hc => hs ⟨y, hy, hc⟩]
  rcases Int.units_eq_one_or κ with h | h
  · obtain rfl : P' = P := (key hP hPo).trans (if_pos h)
    obtain rfl : Q' = Q := (key hQ hQo).trans (if_pos h)
    exact ⟨e, fun y z hyz => by rw [Subtype.ext hyz]⟩
  · obtain rfl : P' = P.reverse := (key hP hPo).trans (if_neg (by rw [h]; decide))
    obtain rfl : Q' = Q.reverse := (key hQ hQo).trans (if_neg (by rw [h]; decide))
    refine ⟨e.reverse, fun y z hyz => ?_⟩
    obtain rfl : (⟨y.1, y.2⟩ : P.Space) = z := Subtype.ext hyz
    rfl

variable {x : Σ i, L i} {S : StratifiedComplex L (x.1 + 1)} {B : Set (Finset ℕ)}
  {a : ℕ} {hC : IsFiniteComplex (coneOn a B)} {σ : Finset ℕ → ℤˣ}

/-- A join with a cone as plain part is a cone. -/
theorem isConeAt_joinPlain (hB : IsFiniteComplex B)
    (hle : ∀ t ∈ B, t.card + 1 + c ≤ x.1 + 1) :
    IsConeAt (joinPlain c x (coneOn a B) hC σ S) (2 * a) := by
  have hmem : ∀ s ∈ (joinPlain c x (coneOn a B) hC σ S).faces,
      insert (2 * a) s ∈ (joinPlain c x (coneOn a B) hC σ S).faces := fun s hs => by
    obtain ⟨-, he, -, ho⟩ := mem_faces_joinPlain.1 hs
    refine mem_faces_joinPlain.2 ⟨insert_ne_empty _ _, ?_, ?_, ?_⟩
    · rw [evenPart_insert_two_mul, mem_coneOn, erase_insert_eq_erase]
      exact he
    · rw [evenPart_insert_two_mul]
      have := hle _ he
      have := card_insert_le a ((evenPart s).erase a)
      rw [show insert a ((evenPart s).erase a) = insert a (evenPart s) by ext; simp; tauto] at this
      omega
    · rwa [oddPart_insert_two_mul]
  refine ⟨mem_faces_joinPlain.2 ⟨singleton_ne_empty _, ?_, ?_, Or.inl ?_⟩, hmem,
    fun s hs _ => ?_⟩
  · rw [show evenPart {2 * a} = {a} by ext v; simp [mem_evenPart], mem_coneOn]
    simpa using hB.empty_mem
  · rw [show evenPart {2 * a} = {a} by ext v; simp [mem_evenPart], card_singleton]
    have := hle _ hB.empty_mem
    rw [card_empty] at this
    omega
  · ext v
    simp only [mem_oddPart, mem_singleton, notMem_empty, iff_false]
    omega
  · rw [label_joinPlain (hmem s hs), label_joinPlain hs, oddPart_insert_two_mul]

/-- The base of a join with a cone has the labels of the join with the base. -/
theorem label_link_joinPlain (hB : IsFiniteComplex B) (ha : ∀ t ∈ B, a ∉ t) (τ : Finset ℕ → ℤˣ) :
    ((joinPlain c x (coneOn a B) hC σ S).link (2 * a)).label =
      (joinPlain (c + 1) x B hB τ S).label := by
  classical
  funext u
  change (if 2 * a ∈ u ∨ u = ∅ then none
    else (joinPlain c x (coneOn a B) hC σ S).label (insert (2 * a) u)) = _
  by_cases h : 2 * a ∈ u ∨ u = ∅
  · rw [if_pos h]
    refine (Option.not_isSome_iff_eq_none.1 fun hs => ?_).symm
    obtain ⟨hne, he, -, -⟩ := mem_faces_joinPlain.1 (mem_faces.2 hs)
    exact h.elim (fun h => ha _ he (mem_evenPart.2 h)) hne
  rw [if_neg h]
  rw [not_or] at h
  have hau : a ∉ evenPart u := fun e => h.1 (mem_evenPart.1 e)
  have hiff : insert (2 * a) u ∈ (joinPlain c x (coneOn a B) hC σ S).faces ↔
      u ∈ (joinPlain (c + 1) x B hB τ S).faces := by
    rw [mem_faces_joinPlain, mem_faces_joinPlain, evenPart_insert_two_mul, oddPart_insert_two_mul,
      mem_coneOn, erase_insert hau, card_insert_of_notMem hau, add_assoc, add_comm 1 c,
      iff_true_intro (insert_ne_empty _ _), iff_true_intro (show u ≠ ∅ from h.2)]
  by_cases hu : u ∈ (joinPlain (c + 1) x B hB τ S).faces
  · rw [label_joinPlain (hiff.2 hu), label_joinPlain hu, oddPart_insert_two_mul]
  · rw [Option.not_isSome_iff_eq_none.1 (mem_faces.not.1 hu),
      Option.not_isSome_iff_eq_none.1 (mem_faces.not.1 (hiff.not.2 hu))]

/-- The orientations in the base of a join with a cone. -/
theorem orient_link_joinPlain (hB : IsFiniteComplex B) (ha : ∀ t ∈ B, a ∉ t)
    {τ : Finset ℕ → ℤˣ} {κ : ℤˣ}
    (hτ : ∀ E ∈ B, E.card + (c + 1) = x.1 + 1 → σ (insert a E) * shuffleSign E {a} = κ * τ E)
    {u : Finset ℕ} (hu : (joinPlain (c + 1) x B hB τ S).IsTop u) :
    ((joinPlain c x (coneOn a B) hC σ S).link (2 * a)).orient u =
      κ * (joinPlain (c + 1) x B hB τ S).orient u := by
  classical
  obtain ⟨hf, hcard⟩ := card_evenPart_of_isTop hu
  have he := (mem_faces_joinPlain.1 hf).2.1
  have hau : a ∉ evenPart u := ha _ he
  have hau' : 2 * a ∉ u := fun h => hau (mem_evenPart.2 h)
  obtain ⟨y, hy, hyc⟩ := id hu
  have hy' : ((joinPlain c x (coneOn a B) hC σ S).link (2 * a)).label u = some y := by
    rw [label_link_joinPlain hB ha τ]; exact hy
  have hne := (mem_faces_joinPlain.1 hf).1
  have htop : (joinPlain c x (coneOn a B) hC σ S).IsTop (insert (2 * a) u) := by
    refine ⟨y, ?_, by rw [card_insert_of_notMem hau']; omega⟩
    change (if 2 * a ∈ u ∨ u = ∅ then none
      else (joinPlain c x (coneOn a B) hC σ S).label (insert (2 * a) u)) = some y at hy'
    rwa [if_neg (not_or.2 ⟨hau', hne⟩)] at hy'
  refine (if_pos ⟨y, hy', hyc⟩).trans ?_
  rw [orient_joinPlain htop, orient_joinPlain hu, evenPart_insert_two_mul, oddPart_insert_two_mul]
  set O := (oddPart u).image (2 * · + 1) with hO
  set E := (evenPart u).image (2 * ·) with hE
  have hd : Disjoint O E := disjoint_left.2 fun v h1 h2 => by
    simp only [hO, hE, mem_image] at h1 h2
    obtain ⟨p, -, rfl⟩ := h1
    obtain ⟨q, -, hq⟩ := h2
    omega
  have hsu : u = O ∪ E := by
    rw [hO, hE, image_oddPart, image_evenPart]
    ext v
    simp only [mem_union, mem_filter]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]
  have hEa : shuffleSign E {2 * a} = shuffleSign (evenPart u) {a} := by
    rw [shuffleSign_singleton_right, shuffleSign_singleton_right, hE, filter_image,
      card_image_of_injective _ fun p q e => by simpa using e]
    simp
  have hu' : shuffleSign u {2 * a} = shuffleSign O {2 * a} * shuffleSign (evenPart u) {a} := by
    rw [← hEa]
    conv_lhs => rw [hsu]
    exact shuffleSign_union_left hd
  have hins : shuffleSign O (insert (2 * a) E) = shuffleSign O E * shuffleSign O {2 * a} :=
    shuffleSign_insert_right fun h => hau' (hsu ▸ mem_union_right _ h)
  rw [image_insert, ← hE, hins, hu']
  calc _ = (σ (insert a (evenPart u)) * shuffleSign (evenPart u) {a}) *
        ((if oddPart u = ∅ then 1 else -S.orient (oddPart u)) * shuffleSign O E) *
        (shuffleSign O {2 * a} * shuffleSign O {2 * a}) := by ac_rfl
    _ = _ := by
      rw [hτ _ he hcard, Int.units_mul_self, mul_one]
      ac_rfl

variable {M : StratifiedComplex L (c + 1)} {v : ℕ} {κ : ℤˣ}

/-- The base of the model of an end is the link in the end, its vertices raised by one. -/
theorem label_link_endCone :
    ((M.endCone v κ).link 0).label = ((M.link v).map (· + 1)).label := by
  rcases Int.units_eq_one_or κ with rfl | rfl
  · rw [link_endCone]
  · rw [endCone_neg_one, link_reverse, link_endCone]
    rfl

/-- The orientations in the base of the model of an end. -/
theorem orient_link_endCone {u : Finset ℕ} (hu : ((M.link v).map (· + 1)).IsTop u) :
    ((M.endCone v κ).link 0).orient u = κ * ((M.link v).map (· + 1)).orient u := by
  rcases Int.units_eq_one_or κ with rfl | rfl
  · rw [link_endCone, one_mul]
  · rw [endCone_neg_one, link_reverse, link_endCone, orient_reverse hu, neg_one_mul]

/-- Along moves that keep the base, a join becomes one with a cone as plain part, with the same
sums of the values around each ridge, and the points over the base stay. -/
theorem exists_iso_joinPlain_coneOn {d : ℕ} (hk : c + (d + 1) = x.1 + 1) {P : Set (Finset ℕ)}
    (hB : IsFiniteComplex B) (hle : ∀ t ∈ B, t.card ≤ d)
    (hch : Relation.ReflTransGen (Away.BoundedMove B (d + 1)) (coneOn a B) P)
    (hP : IsFiniteComplex P) {ω : (Fin (d + 1) → ℕ) → ℤ} (hω : IsOrientation d B P ω)
    {τ : Finset ℕ → ℤˣ} (hτ : ∀ g, Function.Injective g → univ.image g ∈ P →
      ((natSign τ (List.ofFn g) : ℤˣ) : ℤ) = ω g) :
    ∃ (τ₀ : Finset ℕ → ℤˣ) (ω₀ : (Fin (d + 1) → ℕ) → ℤ),
      IsOrientation d B (coneOn a B) ω₀ ∧
      (∀ g, Function.Injective g → univ.image g ∈ coneOn a B →
        ((natSign τ₀ (List.ofFn g) : ℤˣ) : ℤ) = ω₀ g) ∧
      (∀ f : Fin d → ℕ, ∑ᶠ y, ω₀ (Fin.cons y f) = ∑ᶠ y, ω (Fin.cons y f)) ∧
      ∃ e : Iso (joinPlain c x P hP τ S) (joinPlain c x (coneOn a B) (isFiniteComplex_coneOn hB a)
          τ₀ S),
        ∀ y, evenPart ((joinPlain c x P hP τ S).support y.1) ∈ B →
          (e.toHomeomorph y).1 = y.1 := by
  classical
  suffices h : (∀ t ∈ P, t.card ≤ d + 1) ∧ ∀ (hP : IsFiniteComplex P), IsOrientation d B P ω →
      (∀ g, Function.Injective g → univ.image g ∈ P →
        ((natSign τ (List.ofFn g) : ℤˣ) : ℤ) = ω g) →
      ∃ (τ₀ : Finset ℕ → ℤˣ) (ω₀ : (Fin (d + 1) → ℕ) → ℤ),
        IsOrientation d B (coneOn a B) ω₀ ∧
        (∀ g, Function.Injective g → univ.image g ∈ coneOn a B →
          ((natSign τ₀ (List.ofFn g) : ℤˣ) : ℤ) = ω₀ g) ∧
        (∀ f : Fin d → ℕ, ∑ᶠ y, ω₀ (Fin.cons y f) = ∑ᶠ y, ω (Fin.cons y f)) ∧
        ∃ e : Iso (joinPlain c x P hP τ S)
            (joinPlain c x (coneOn a B) (isFiniteComplex_coneOn hB a) τ₀ S),
          ∀ y, evenPart ((joinPlain c x P hP τ S).support y.1) ∈ B →
            (e.toHomeomorph y).1 = y.1 from h.2 hP hω hτ
  clear hP hω hτ
  induction hch generalizing ω τ with
  | refl =>
    refine ⟨fun t ht => ?_, fun hP hω hτ =>
      ⟨τ, ω, hω, hτ, fun _ => rfl, Iso.refl _, fun y _ => rfl⟩⟩
    have := hle _ ht
    have := card_insert_le a (t.erase a)
    rw [show insert a (t.erase a) = insert a t by ext; simp; tauto] at this
    have := card_le_card (subset_insert a t)
    omega
  | @tail K N hch hstep ih =>
    obtain ⟨hK, hBK, hBN, A, Q, hAQ, hadm, hA, hQ, rfl⟩ := hstep
    have hcardK : ∀ t ∈ K, t.card ≤ d + 1 := (ih (ω := ω) (τ := τ)).1
    refine ⟨fun t ht => ?_, fun hN hω hτ => ?_⟩
    · obtain ⟨hAt, ht | ht⟩ := ht
      · exact hcardK t ht
      · obtain ⟨hcard, hempty⟩ := hadm _ rfl
        obtain ⟨z, hz, hzt⟩ := not_subset.1 hAt
        have hsub : t ⊆ (A ∪ Q).erase z := fun y hy => by
          refine mem_erase.2 ⟨fun e => hzt (e ▸ hy), ?_⟩
          by_contra hy'
          rw [mem_union, not_or] at hy'
          have := hempty {y} (disjoint_singleton_right.2 hy'.1) (disjoint_singleton_right.2 hy'.2)
            (hK.mem_of_subset ht (union_subset_union_right
              (singleton_subset_iff.2 (mem_sdiff.2 ⟨hy, hy'.2⟩))))
          simp at this
        have := card_le_card hsub
        rw [card_erase_of_mem (mem_union_left _ hz), card_union_of_disjoint hAQ.disjoint,
          hcard] at this
        omega
    have hadm' : IsAdmissible (some (d + 1)) (Pachner.exchange K A Q) Q A := fun D hD =>
      ⟨(add_comm _ _).trans (hadm D hD).1, fun w hQw hAw hm => (hadm D hD).2 w hAw hQw
        ((hAQ.union_mem_exchange_iff_of_disjoint hK hAw hQw).1 hm)⟩
    obtain ⟨ω₁, hω₁, hag, hsum⟩ :=
      hω.exists_of_isExchange hN hB hBN (hAQ.symm hK) hadm' hQ
    obtain ⟨τ₁, hτ₁⟩ := exists_natSign_eq (P := Pachner.exchange (Pachner.exchange K A Q) Q A)
      hω₁.alternating hω₁.natAbs_eq
    have hex : ExchangeSigns (x.1 + 1 - c) (Pachner.exchange K A Q) Q A τ τ₁ := by
      rw [show x.1 + 1 - c = d + 1 by omega]
      refine ⟨fun t ht htc hQt => ?_, fun p q l hp hq hpl hql hm hlc hQl hAl => ?_⟩
      · set g := t.orderEmbOfFin htc with hg
        have hgt : univ.image g = t := by
          rw [← coe_inj, coe_image, coe_univ, Set.image_univ, hg, range_orderEmbOfFin]
        have h2 := hτ₁ g g.injective (hgt.symm ▸ ⟨hQt, Or.inl ht⟩)
        rw [hag g (hgt.symm ▸ hQt) (hgt.symm ▸ fun h => ht.1 h),
          ← hτ g g.injective (hgt.symm ▸ ht)] at h2
        have h3 := Units.ext h2
        rw [natSign, natSign, toFinset_ofFn, hgt] at h3
        exact mul_right_cancel h3
      · have hl : l.card = d := Nat.succ_injective hlc
        have hm' : insert q l ∈ Pachner.exchange (Pachner.exchange K A Q) Q A := by
          refine ⟨fun hs => ?_, Or.inr (hN.mem_of_subset hm ?_)⟩
          · exact hpl ((mem_insert.1 (hs hp)).resolve_left fun e =>
              disjoint_left.1 hAQ.disjoint hq (e ▸ hp))
          · refine union_subset hQl fun y hy => mem_insert_of_mem ?_
            exact (mem_insert.1 (mem_sdiff.1 hy).1).resolve_left fun e =>
              (mem_sdiff.1 hy).2 (e ▸ hq)
        have key := cons_eq_of_agree hN (hAQ.symm hK) (fun g hg => (hω.mem_of_ne_zero g hg).2)
          hω.finite (fun g hg => (hω₁.mem_of_ne_zero g hg).2) hω₁.finite hag hl
          (hsum _) hp hq hpl hql hQl hAl
        rw [natSign_cons_eq hτ₁ hl hql hm', natSign_cons_eq hτ hl hpl hm] at key
        exact Units.ext key
    have main : ∀ (N' : Set (Finset ℕ)) (hN' : IsFiniteComplex N'),
        Pachner.exchange (Pachner.exchange K A Q) Q A = N' → (∀ t ∈ N', t.card ≤ d + 1) →
        ∃ e : Iso (joinPlain c x (Pachner.exchange K A Q) hN τ S) (joinPlain c x N' hN' τ₁ S),
          ∀ y, evenPart ((joinPlain c x (Pachner.exchange K A Q) hN τ S).support y.1) ∈ B →
            (e.toHomeomorph y).1 = y.1 := by
      rintro N' hN' rfl hcard'
      have hcardN : ∀ t ∈ Pachner.exchange K A Q, t.card + c ≤ x.1 + 1 := by
        intro t ht
        obtain ⟨hcard, hempty⟩ := hadm _ rfl
        rcases ht.2 with h | h
        · have := hcardK t h; omega
        · obtain ⟨z, hz, hzt⟩ := not_subset.1 ht.1
          have hsub : t ⊆ (A ∪ Q).erase z := fun y hy => by
            refine mem_erase.2 ⟨fun e => hzt (e ▸ hy), ?_⟩
            by_contra hy'
            rw [mem_union, not_or] at hy'
            have := hempty {y} (disjoint_singleton_right.2 hy'.1) (disjoint_singleton_right.2 hy'.2)
              (hK.mem_of_subset h (union_subset_union_right
                (singleton_subset_iff.2 (mem_sdiff.2 ⟨hy, hy'.2⟩))))
            simp at this
          have := card_le_card hsub
          rw [card_erase_of_mem (mem_union_left _ hz), card_union_of_disjoint hAQ.disjoint,
            hcard] at this
          omega
      obtain ⟨e, he⟩ := exists_iso_joinPlain_exchange (S := S) hN (hAQ.symm hK) hN' hcardN
        (fun t ht => by have := hcard' t ht; omega) hex
      exact ⟨e, fun y hy => he y fun hs => hQ (hB.mem_of_subset hy hs)⟩
    rw [hAQ.exchange_exchange hK] at hω₁ hτ₁
    obtain ⟨e₁, he₁⟩ := main K hK (hAQ.exchange_exchange hK) hcardK
    obtain ⟨τ₀, ω₀, h0, h0', hs0, e₂, he₂⟩ := (ih (ω := ω₁) (τ := τ₁)).2 hK hω₁ hτ₁
    refine ⟨τ₀, ω₀, h0, h0', fun f => (hs0 f).trans (hsum f), e₁.trans e₂, fun y hy => ?_⟩
    have h1 := he₁ y hy
    have hsupp : evenPart ((joinPlain c x K hK τ₁ S).support (e₁.toHomeomorph y).1) ∈ B := by
      rw [h1]
      refine hB.mem_of_subset hy fun v hv => mem_evenPart.2 ?_
      have hv' := mem_evenPart.1 hv
      simp only [support, mem_filter] at hv' ⊢
      exact ⟨by_contra fun hn => hv'.2 (y.2.2.1 _ hn), hv'.2⟩
    exact (he₂ _ hsupp).trans h1

end DefectTQFT.StratifiedComplex
