import Canon.DefectTQFT.Bord.DefectData.Witnesses.JoinLink
import Canon.Lemmas.DefectTQFT.Bord.Relabel

/-!
# Representatives of the spheres of defect data

Whether a complex is modelled on defect data can be tested on any representative of a sphere, and
determines the data.

* `DefectTQFT.DefectDataSanity.equivalent_joinSphere_neg`: reflecting a plain sphere.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT.DefectDataSanity

open StratifiedComplex

/-- Renaming a disjoint union: the sign in terms of those of the parts. -/
theorem relabelSign_union {f : ℕ → ℕ} {A B : Finset ℕ} (hAB : Disjoint A B)
    (hf : Function.Injective f) : relabelSign f (A ∪ B) =
      shuffleSign A B * shuffleSign (A.image f) (B.image f) * (relabelSign f A * relabelSign f B) := by
  induction B using Finset.induction with
  | empty => simp [shuffleSign, relabelSign]
  | @insert b B hb ih =>
    obtain ⟨h1, h2⟩ := disjoint_insert_right.1 hAB
    have e := relabelSign_insert (f := f) (v := b) (u := A ∪ B) (by simp [h1, hb]) hf.injOn
    have e' := relabelSign_insert (f := f) hb hf.injOn
    have hfb : f b ∉ B.image f := by simpa [hf.eq_iff] using hb
    rw [image_union, shuffleSign_union_left ((disjoint_image hf).2 h2),
      shuffleSign_union_left h2, ih h2] at e
    rw [union_insert, image_insert, shuffleSign_insert_right hb, shuffleSign_insert_right hfb]
    refine mul_right_cancel (e.trans (Eq.trans ?_ (show shuffleSign A B * shuffleSign A {b} *
      shuffleSign (A.image f) (B.image f) * relabelSign f A *
      (relabelSign f (insert b B) * shuffleSign (B.image f) {f b}) *
      (shuffleSign (A.image f) {f b} * shuffleSign (A.image f) {f b}) = _ by ac_rfl)))
    rw [e', Int.units_mul_self, mul_one]
    ac_rfl

theorem swap_odd (k : ℕ) : Equiv.swap 0 2 (2 * k + 1) = 2 * k + 1 :=
  Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

theorem swap_even (k : ℕ) : Equiv.swap 0 2 (2 * k) = 2 * Equiv.swap 0 1 k := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The sign of the exchange of the first two vertices of a plain sphere in a simplex of a join. -/
theorem relabelSign_swap (O E : Finset ℕ) :
    relabelSign (Equiv.swap 0 2) (O.image (2 * · + 1) ∪ E.image (2 * ·)) =
      shuffleSign (O.image (2 * · + 1)) (E.image (2 * ·)) *
        shuffleSign (O.image (2 * · + 1)) ((E.image (Equiv.swap 0 1)).image (2 * ·)) *
        if 0 ∈ E ∧ 1 ∈ E then -1 else 1 := by
  have hO : (O.image (2 * · + 1)).image (Equiv.swap 0 2) = O.image (2 * · + 1) := by
    rw [image_image]
    exact image_congr fun k _ => swap_odd k
  have hE : (E.image (2 * ·)).image (Equiv.swap 0 2) = (E.image (Equiv.swap 0 1)).image (2 * ·) := by
    rw [image_image, image_image]
    exact image_congr fun k _ => swap_even k
  have h1 : relabelSign (Equiv.swap 0 2) (O.image (2 * · + 1)) = 1 := by
    rw [relabelSign, filter_false_of_mem fun p hp h => ?_, card_empty, pow_zero]
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    obtain ⟨a, -, ha⟩ := mem_image.1 h1
    obtain ⟨b, -, hb⟩ := mem_image.1 h2
    rw [← ha, ← hb, swap_odd, swap_odd] at h
    exact lt_asymm h.1 h.2
  have h2 : ((E.image (2 * ·) ×ˢ E.image (2 * ·)).filter fun p =>
      p.1 < p.2 ∧ Equiv.swap 0 2 p.2 < Equiv.swap 0 2 p.1) =
        if 0 ∈ E ∧ 1 ∈ E then {(0, 2)} else ∅ := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_image]
    constructor
    · rintro ⟨⟨⟨a, ha, rfl⟩, b, hb, rfl⟩, h1, h2⟩
      simp only [Equiv.swap_apply_def] at h2
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by split_ifs at h2 <;> omega
      simp [ha, hb]
    · split_ifs with h
      · rintro h'
        simp only [mem_singleton, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact ⟨⟨⟨0, h.1, rfl⟩, 1, h.2, rfl⟩, by simp, by simp⟩
      · simp
  rw [relabelSign_union (disjoint_parts E O) (Equiv.injective _), hO, hE, h1, one_mul]
  congr 1
  rw [relabelSign, h2]
  split_ifs <;> simp

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {x : Σ i, L i} {S : StratifiedComplex L (x.1 + 1)}

/-- A reflection of the plain sphere reverses the orientations of a join. -/
theorem equivalent_joinSphere_neg (hc : c ≤ x.1) (o : ℤˣ) :
    Equivalent (joinSphere c x o S) (joinSphere c x (-o) S) := by
  have hinj : Function.Injective (Equiv.swap (0 : ℕ) 2) := Equiv.injective _
  have hodd : ∀ s : Finset ℕ, oddPart (s.image (Equiv.swap 0 2)) = oddPart s := fun s => by
    ext k
    conv_lhs => rw [mem_oddPart, ← swap_odd, hinj.mem_finset_image]
    rw [mem_oddPart]
  have heven : ∀ s : Finset ℕ, evenPart (s.image (Equiv.swap 0 2)) =
      (evenPart s).image (Equiv.swap 0 1) := fun s => by
    ext k
    obtain ⟨k, rfl⟩ := (Equiv.swap 0 1).surjective k
    rw [mem_evenPart, ← swap_even, hinj.mem_finset_image, (Equiv.injective _).mem_finset_image,
      mem_evenPart]
  have hrange : (range (x.1 + 1 - c + 1)).image (Equiv.swap 0 1) = range (x.1 + 1 - c + 1) := by
    refine eq_of_subset_of_card_le (fun k hk => ?_) (card_image_of_injective _
      (Equiv.injective _)).ge
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
    rw [mem_range] at hj ⊢
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  have hface : ∀ {o' : ℤˣ} {s : Finset ℕ}, s ∈ (joinSphere c x o S).faces →
      s.image (Equiv.swap 0 2) ∈ (joinSphere c x o' S).faces := fun {o' s} hs => by
    obtain ⟨h0, hE, hc', hO⟩ := mem_faces_joinSphere.1 hs
    refine mem_faces_joinSphere.2 ⟨image_eq_empty.not.2 h0, ?_, hc', by rwa [hodd]⟩
    rw [heven, ← hrange]
    exact (image_ssubset_image (Equiv.injective _)).2 hE
  have hmap : joinSphere c x (-o) S = (joinSphere c x o S).map (Equiv.swap 0 2) := by
    refine eq_map hinj.injOn (fun s hs => ?_) (fun t ht => ?_) fun s hs => ?_
    · rw [label_joinSphere hs, label_joinSphere (hface hs), hodd]
    · refine ⟨t.image (Equiv.swap 0 2), hface (o' := o) ht, ?_⟩
      rw [image_image]
      exact (image_congr fun k _ => Equiv.swap_apply_self 0 2 k).trans image_id
    · obtain ⟨h0, hE, hc', -⟩ := mem_faces_joinSphere.1 hs.mem_faces
      have hcard : (evenPart s).card + c = x.1 + 1 := by
        by_cases hO : oddPart s = ∅
        · obtain ⟨y, hy, hyc⟩ := id hs
          have hl := label_joinSphere hs.mem_faces
          rw [hy, if_pos hO, Option.some_inj] at hl
          have := card_parts s
          rw [hO, card_empty] at this
          subst hl
          omega
        · exact (isTop_oddPart hs hO).1
      obtain ⟨j, hj⟩ : ∃ j, range (x.1 + 1 - c + 1) \ evenPart s = {j} := card_eq_one.1 (by
        rw [card_sdiff_of_subset hE.1, card_range]; omega)
      have hmem : ∀ k, k < x.1 + 1 - c + 1 → (k ∈ evenPart s ↔ k ≠ j) := fun k hk => by
        have := Finset.ext_iff.1 hj k
        rw [mem_sdiff, mem_range, mem_singleton] at this
        tauto
      have hs' : (joinSphere c x (-o) S).IsTop (s.image (Equiv.swap 0 2)) := by
        obtain ⟨y, hy, hyc⟩ := id hs
        refine ⟨y, ?_, by rwa [card_image_of_injective _ hinj]⟩
        rw [label_joinSphere (hface hs.mem_faces), hodd, ← label_joinSphere hs.mem_faces, hy]
      have hj' : range (x.1 + 1 - c + 1) \ (evenPart s).image (Equiv.swap 0 1) =
          {Equiv.swap 0 1 j} := by
        conv_lhs => rw [← hrange, ← image_sdiff _ _ (Equiv.injective _), hj, image_singleton]
      have hr := relabelSign_swap (oddPart s) (evenPart s)
      rw [← (eq_union_parts s).trans (Finset.union_comm _ _)] at hr
      have key : (-1 : ℤˣ) ^ Equiv.swap 0 1 j * -1 =
          (-1) ^ j * if 0 ∈ evenPart s ∧ 1 ∈ evenPart s then -1 else 1 := by
        have m0 := hmem 0 (by omega)
        have m1 := hmem 1 (by omega)
        by_cases h0 : j = 0
        · rw [if_neg fun h => m0.1 h.1 h0.symm, h0]
          simp
        by_cases h1 : j = 1
        · rw [if_neg fun h => m1.1 h.2 h1.symm, h1]
          simp
        · rw [Equiv.swap_apply_of_ne_of_ne h0 h1, if_pos ⟨m0.2 (Ne.symm h0), m1.2 (Ne.symm h1)⟩]
      rw [orient_joinSphere hs', orient_joinSphere hs, hodd, heven, hj, hj', hr, sum_singleton,
        sum_singleton, id, id]
      generalize (if 0 ∈ evenPart s ∧ 1 ∈ evenPart s then (-1 : ℤˣ) else 1) = ρ at key ⊢
      generalize (if oddPart s = ∅ then (1 : ℤˣ) else -S.orient (oddPart s)) = θ
      generalize shuffleSign _ ((evenPart s).image (2 * ·)) = σ
      generalize shuffleSign _ _ = σ'
      rw [show o * (-1) ^ j * θ * σ * (σ * σ' * ρ) = o * ((-1) ^ j * ρ) * θ * σ' * (σ * σ) by ac_rfl,
        ← key, Int.units_mul_self, mul_one, ← neg_one_mul o]
      ac_rfl
  obtain ⟨e, -⟩ := exists_iso_map (joinSphere c x o S) hinj.injOn
  exact ⟨hmap ▸ e⟩

variable {adj adj' : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}

/-- Whether a complex is modelled at a vertex can be tested on any representative of the sphere. -/
theorem isModelledAt_iff {P : StratifiedComplex L c} {v : ℕ} {i : Fin n} {y : L i.castSucc}
    (hv : P.label {v} = some ⟨i.castSucc, y⟩) {S : StratifiedComplex L (i + 1)}
    (hS : Class.mk S = adj i y (if (i : ℕ) = 0 then P.orient {v} else 1)) :
    IsModelledAt adj P v ↔ Equivalent (P.link v) (joinSphere (c + 1) ⟨i.castSucc, y⟩
      (if 0 < c ∧ (i : ℕ) = c then P.orient {v} else 1) S) := by
  have hci : c ≤ i := by
    have := P.card_le hv
    simp only [card_singleton, Fin.val_castSucc] at this
    omega
  refine ⟨?_, fun h => ⟨⟨i.castSucc, y⟩, _, hv, hci, .inr ⟨i, y, _, S, rfl, hS, fun h0 => ?_,
    fun h0 => if_neg h0.ne', fun h0 => if_neg (by omega), h⟩⟩⟩
  · rintro ⟨x, o, hx, -, ⟨hl, -⟩ | ⟨i', y', ε, T, rfl, hT, ho, hε, ho1, he⟩⟩
    · obtain rfl := Option.some_inj.1 (hx.symm.trans hv)
      exact absurd hl i.castSucc_lt_last.ne
    have e := Option.some_inj.1 (hx.symm.trans hv)
    obtain rfl : i' = i := Fin.castSucc_injective _ (congrArg Sigma.fst e)
    obtain rfl : y' = y := eq_of_heq (Sigma.ext_iff.1 e).2
    have hε' : ε = if (i' : ℕ) = 0 then P.orient {v} else 1 := by
      split_ifs with h0
      · rw [← ho (by omega), ho1 h0, one_mul]
      · exact hε (Nat.pos_of_ne_zero h0)
    have h := equivalence_equivalent.trans he (equivalent_joinSphere (c := c + 1)
      (x := ⟨i'.castSucc, y'⟩) (class_mk_eq_mk_iff.1 (hT.trans (hε' ▸ hS.symm))) o)
    split_ifs with hc
    · rwa [← ho hc.2, hε (by omega), mul_one]
    · rcases Int.units_eq_one_or o with rfl | rfl
      · exact h
      · refine equivalence_equivalent.trans h (neg_neg (1 : ℤˣ) ▸ equivalent_joinSphere_neg ?_ _)
        have : (i' : ℕ) ≠ 0 := fun h0 => absurd (ho1 h0) (by decide)
        simp only [Fin.val_castSucc]
        omega
  · by_cases hc : c = 0
    · rw [if_neg (by omega), if_pos (by omega), one_mul]
    · rw [if_pos ⟨by omega, h0⟩, if_neg (by omega), mul_one]

/-- The complexes modelled on adjacency maps determine the spheres. -/
theorem adjacency_eq (h : ∀ (P : StratifiedComplex L 0) (v : ℕ),
    IsModelledAt adj P v ↔ IsModelledAt adj' P v) (i : Fin n) (y : L i.castSucc) :
    adj i y 1 = adj' i y 1 := by
  obtain ⟨S, hS⟩ := Quot.exists_rep (adj i y 1)
  obtain ⟨T, hT⟩ := Quot.exists_rep (adj' i y 1)
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (joinSphere 1 ⟨i.castSucc, y⟩ 1 S).vertexFinset
  rw [mem_vertexFinset] at ha
  have hl : (coneOver (joinSphere 1 ⟨i.castSucc, y⟩ 1 S) a ⟨i.castSucc, y⟩ (Nat.zero_le _)).label
      {a} = some ⟨i.castSucc, y⟩ := if_pos rfl
  have ho : (coneOver (joinSphere 1 ⟨i.castSucc, y⟩ 1 S) a ⟨i.castSucc, y⟩ (Nat.zero_le _)).orient
      {a} = 1 := by
    simp only [coneOver, topOrient]
    split_ifs <;> rfl
  have h1 := (isModelledAt_iff (adj := adj) hl (S := S) (by rw [ho, ite_self]; exact hS)).2
  have h2 := (isModelledAt_iff (adj := adj') hl (S := T) (by rw [ho, ite_self]; exact hT)).1
  rw [link_coneOver ha, if_neg (by simp)] at h1 h2
  rw [← hS, ← hT]
  exact class_mk_eq_mk_iff.2 (equivalent_of_joinSphere (by simp) (fun _ => rfl)
    (h2 ((h _ _).1 (h1 (equivalence_equivalent.refl _)))))

end DefectTQFT.DefectDataSanity

end
