import Canon.Lemmas.DefectTQFT.Bord.Retriangulation
import Canon.Lemmas.DefectTQFT.Bord.SphereCone
import Canon.Lemmas.DefectTQFT.Orbifold.FlagSigns
import Canon.Lemmas.DefectTQFT.Orbifold.Join
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Joins along exchanges of the plain part

An exchange of the two sets `A` and `Q` in the plain part of a join is a retriangulation: both
joins lie in the quotient of the coordinates in which the two sets have one barycentre. So it
gives an isomorphism, which is the identity at the points without all of `A`.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main definitions

* `DefectTQFT.exchangeVector`, `DefectTQFT.exchangeProj`: the vector that is killed, and the map.

## Main results

* `DefectTQFT.StratifiedComplex.exists_iso_joinPlain_exchange`: the isomorphism.
-/

noncomputable section

open Finset Pachner

namespace DefectTQFT

universe u

/-- The barycentre of `A` less that of `Q`, at even numbers. -/
def exchangeVector (A Q : Finset ℕ) (k : ℕ) : ℝ :=
  (if k % 2 = 0 ∧ k / 2 ∈ A then (A.card : ℝ)⁻¹ else 0) -
    if k % 2 = 0 ∧ k / 2 ∈ Q then (Q.card : ℝ)⁻¹ else 0

/-- The map that removes the coordinate at `q` of `Q` along the exchange vector. -/
def exchangeProj (A Q : Finset ℕ) (q : ℕ) (y : ℕ → ℝ) : ℕ → ℝ :=
  fun k => y k + (Q.card : ℝ) * y (2 * q) * exchangeVector A Q k

variable {A Q : Finset ℕ}

theorem exchangeVector_even (v : ℕ) : exchangeVector A Q (2 * v) =
    (if v ∈ A then (A.card : ℝ)⁻¹ else 0) - if v ∈ Q then (Q.card : ℝ)⁻¹ else 0 := by
  simp [exchangeVector]

theorem exchangeVector_odd (v : ℕ) : exchangeVector A Q (2 * v + 1) = 0 := by
  simp [exchangeVector]

theorem exchangeVector_swap (k : ℕ) : exchangeVector Q A k = -exchangeVector A Q k := by
  simp [exchangeVector]

theorem exchangeVector_left (h : Disjoint A Q) {v : ℕ} (hv : v ∈ A) :
    exchangeVector A Q (2 * v) = (A.card : ℝ)⁻¹ := by
  rw [exchangeVector_even, if_pos hv, if_neg (disjoint_left.1 h hv), sub_zero]

theorem exchangeVector_right (h : Disjoint A Q) {v : ℕ} (hv : v ∈ Q) :
    exchangeVector A Q (2 * v) = -(Q.card : ℝ)⁻¹ := by
  rw [exchangeVector_even, if_neg (disjoint_right.1 h hv), if_pos hv, zero_sub]

/-- Points with one image differ by a multiple of the vector, and conversely. -/
theorem exchangeProj_eq_iff (h : Disjoint A Q) {q : ℕ} (hq : q ∈ Q) {y y' : ℕ → ℝ} :
    exchangeProj A Q q y = exchangeProj A Q q y' ↔
      ∃ t : ℝ, ∀ k, y' k = y k + t * exchangeVector A Q k := by
  constructor
  · intro e
    refine ⟨(Q.card : ℝ) * (y (2 * q) - y' (2 * q)), fun k => ?_⟩
    have := congrFun e k
    simp only [exchangeProj] at this
    linarith
  · rintro ⟨t, ht⟩
    funext k
    have hQ : (Q.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨q, hq⟩)
    simp only [exchangeProj, ht, exchangeVector_right h hq]
    field_simp
    ring

namespace StratifiedComplex

variable {n : ℕ} {L : Fin (n + 1) → Type u} {c : ℕ} {x : Σ i, L i}
  {S : StratifiedComplex L (x.1 + 1)} {P : Set (Finset ℕ)}

/-- What it is to be a simplex of a join. -/
theorem mem_faces_joinPlain {hP : IsFiniteComplex P} {σ : Finset ℕ → ℤˣ} {u : Finset ℕ} :
    u ∈ (joinPlain c x P hP σ S).faces ↔ u ≠ ∅ ∧ evenPart u ∈ P ∧
      (evenPart u).card + c ≤ x.1 + 1 ∧ (oddPart u = ∅ ∨ oddPart u ∈ S.faces) := by
  change (joinPlainLabel c x P S u).isSome ↔ _
  unfold joinPlainLabel
  split_ifs with h1 h2
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨a, b, d, -⟩
    rcases h1 with h | h | h
    · exact a h
    · exact h b
    · omega
  all_goals simp only [not_or, not_not, not_lt] at h1
  · simp [h1.1, h1.2.1, h1.2.2, h2]
  · simp [h1.1, h1.2.1, h1.2.2, h2, mem_faces]

/-- The label of a simplex of a join is read off its odd part. -/
theorem label_joinPlain {hP : IsFiniteComplex P} {σ : Finset ℕ → ℤˣ} {u : Finset ℕ}
    (hu : u ∈ (joinPlain c x P hP σ S).faces) :
    (joinPlain c x P hP σ S).label u =
      if oddPart u = ∅ then some x else S.label (oddPart u) := by
  obtain ⟨h1, h2, h3, -⟩ := mem_faces_joinPlain.1 hu
  exact if_neg (by rintro (h | h | h); exacts [h1 h, h h2, by omega])

/-- A top simplex of a join has a facet of the plain part. -/
theorem card_evenPart_of_isTop {hP : IsFiniteComplex P} {σ : Finset ℕ → ℤˣ} {u : Finset ℕ}
    (hu : (joinPlain c x P hP σ S).IsTop u) :
    u ∈ (joinPlain c x P hP σ S).faces ∧ (evenPart u).card + c = x.1 + 1 := by
  obtain ⟨y, hy, hyc⟩ := hu
  have hf : u ∈ (joinPlain c x P hP σ S).faces := mem_faces.2 (by rw [hy]; rfl)
  obtain ⟨-, -, hle, -⟩ := mem_faces_joinPlain.1 hf
  refine ⟨hf, le_antisymm hle ?_⟩
  have h2 : u.card ≤ (evenPart u).card + (oddPart u).card :=
    (card_le_card (subset_of_parts subset_rfl subset_rfl)).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [label_joinPlain hf] at hy
  split_ifs at hy with h
  · obtain rfl := Option.some.inj hy
    rw [h, card_empty] at h2
    omega
  · have := S.card_le hy
    omega

/-- A point of the join is carried along the exchange vector to one of the exchanged join with
the same label; it stays when its simplex does not hold all of `A`. -/
theorem exists_shift (hP : IsFiniteComplex P) (hAQ : IsExchange P A Q)
    (hP' : IsFiniteComplex (Pachner.exchange P A Q))
    (hle' : ∀ t ∈ Pachner.exchange P A Q, t.card + c ≤ x.1 + 1) (σ σ' : Finset ℕ → ℤˣ) :
    ∀ y : (joinPlain c x P hP σ S).Space,
    ∃ (z : (joinPlain c x (Pachner.exchange P A Q) hP' σ' S).Space) (t : ℝ),
      (∀ k, z.1 k = y.1 k + t * exchangeVector A Q k) ∧
      (joinPlain c x (Pachner.exchange P A Q) hP' σ' S).labelAt z =
        (joinPlain c x P hP σ S).labelAt y ∧
      (¬A ⊆ evenPart ((joinPlain c x P hP σ S).support y.1) → z.1 = y.1) := by
  classical
  set J := joinPlain c x P hP σ S
  set J' := joinPlain c x (Pachner.exchange P A Q) hP' σ' S
  intro y
  set u := J.support y.1 with hu
  obtain ⟨hne, hev, hec, hodd⟩ := mem_faces_joinPlain.1 (y.2.2.2.1 : u ∈ J.faces)
  have hyz : ∀ k, k ∉ u → y.1 k = 0 := fun k hk => eq_zero_of_support_subset y subset_rfl hk
  have hypos : ∀ k ∈ u, 0 < y.1 k := fun k hk => (y.2.1 k).lt_of_ne' (mem_filter.1 hk).2
  by_cases hA : A ⊆ evenPart u
  swap
  · have hu' : u ∈ J'.faces := mem_faces_joinPlain.2
      ⟨hne, ⟨hA, Or.inl hev⟩, hec, hodd⟩
    have hz : y.1 ∈ J'.points := mem_points_of_mem_faces hu' y.2.1 hyz
      (sum_eq_one J y (filter_subset _ _) subset_rfl)
    refine ⟨⟨_, hz⟩, 0, fun k => by simp, ?_, fun _ => rfl⟩
    have hs : J'.support y.1 = u := by
      ext k
      rw [mem_support]
      exact ⟨fun hk => not_not.1 fun hn => hk.2 (hyz k hn),
        fun hk => ⟨subset_vertexFinset hu' hk, (hypos k hk).ne'⟩⟩
    rw [labelAt, labelAt, hs, label_joinPlain hu',
      label_joinPlain (y.2.2.2.1 : u ∈ J.faces)]
  obtain ⟨a₀, ha₀, hmin⟩ := A.exists_min_image (fun v => y.1 (2 * v)) hAQ.nonempty_left
  set τ := y.1 (2 * a₀) with hτ
  have hτpos : 0 < τ := hypos _ (mem_evenPart.1 (hA ha₀))
  have hAc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 hAQ.nonempty_left)
  set z : ℕ → ℝ := fun k => y.1 k + -(τ * A.card) * exchangeVector A Q k with hz
  have hzA : ∀ v ∈ A, z (2 * v) = y.1 (2 * v) - τ := fun v hv => by
    simp only [hz, exchangeVector_left hAQ.disjoint hv]
    field_simp
    ring
  have hzQ : ∀ v ∈ Q, z (2 * v) = y.1 (2 * v) + τ * A.card / Q.card := fun v hv => by
    simp only [hz, exchangeVector_right hAQ.disjoint hv]
    ring
  have hzeq : ∀ k, (∀ v, k = 2 * v → v ∉ A ∧ v ∉ Q) → z k = y.1 k := fun k hk => by
    rcases Nat.even_or_odd' k with ⟨v, rfl | rfl⟩
    · simp only [hz, exchangeVector_even, if_neg (hk v rfl).1, if_neg (hk v rfl).2, sub_zero,
        mul_zero, add_zero]
    · simp only [hz, exchangeVector_odd, mul_zero, add_zero]
  set w := (u.filter fun k => ∀ v, k = 2 * v → v ∉ A ∧ v ∉ Q) ∪
    ((A.filter fun v => τ < y.1 (2 * v)) ∪ Q).image (2 * ·) with hw
  have hwpos : ∀ k ∈ w, 0 < z k := fun k hk => by
    rcases mem_union.1 hk with hk | hk
    · rw [hzeq k (mem_filter.1 hk).2]
      exact hypos k (mem_filter.1 hk).1
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hk
      rcases mem_union.1 hv with hv | hv
      · rw [hzA v (mem_filter.1 hv).1]
        exact sub_pos.2 (mem_filter.1 hv).2
      · rw [hzQ v hv]
        have : 0 < τ * A.card / Q.card := div_pos (mul_pos hτpos (Nat.cast_pos.2
          hAQ.nonempty_left.card_pos)) (Nat.cast_pos.2 hAQ.nonempty_right.card_pos)
        linarith [y.2.1 (2 * v)]
  have hwz : ∀ k ∉ w, z k = 0 := fun k hk => by
    by_cases h : ∀ v, k = 2 * v → v ∉ A ∧ v ∉ Q
    · rw [hzeq k h]
      exact hyz k fun hku => hk (mem_union_left _ (mem_filter.2 ⟨hku, h⟩))
    · push Not at h
      obtain ⟨v, rfl, hv⟩ := h
      by_cases hvA : v ∈ A
      · rw [hzA v hvA]
        have : ¬ τ < y.1 (2 * v) := fun hlt =>
          hk (mem_union_right _ (mem_image_of_mem _ (mem_union_left _ (mem_filter.2 ⟨hvA, hlt⟩))))
        linarith [hmin v hvA]
      · exact absurd (mem_union_right _ (mem_image_of_mem _ (mem_union_right _ (hv hvA)))) hk
  have hoddw : oddPart w = oddPart u := by
    ext v
    rw [mem_oddPart, mem_oddPart, hw, mem_union, mem_filter, mem_image]
    constructor
    · rintro (h | ⟨b, -, hb⟩)
      · exact h.1
      · omega
    · exact fun h => Or.inl ⟨h, fun b hb => by omega⟩
  have hevw : evenPart w ⊆ (evenPart u).erase a₀ ∪ Q := fun v hv => by
    rw [mem_evenPart, hw, mem_union, mem_filter, mem_image] at hv
    rcases hv with ⟨hv, h⟩ | ⟨b, hb, hbv⟩
    · exact mem_union_left _ (mem_erase.2 ⟨fun e => (h v rfl).1 (e ▸ ha₀), mem_evenPart.2 hv⟩)
    · obtain rfl : b = v := by omega
      rcases mem_union.1 hb with hb | hb
      · exact mem_union_left _ (mem_erase.2
          ⟨fun e => lt_irrefl τ (by have := (mem_filter.1 hb).2; rwa [e] at this),
          hA (mem_filter.1 hb).1⟩)
      · exact mem_union_right _ hb
  have hmem : evenPart w ∈ Pachner.exchange P A Q := by
    refine ⟨fun hs => ?_, Or.inr (hP.mem_of_subset hev ?_)⟩
    · rcases mem_union.1 (hevw (hs ha₀)) with h | h
      · exact (mem_erase.1 h).1 rfl
      · exact disjoint_left.1 hAQ.disjoint ha₀ h
    · refine union_subset hA fun v hv => ?_
      obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
      exact (mem_erase.1 ((mem_union.1 (hevw hv1)).resolve_right hv2)).2
  have hwne : w ≠ ∅ := fun e => by
    obtain ⟨q, hq⟩ := hAQ.nonempty_right
    exact notMem_empty _ (e ▸ mem_union_right _ (mem_image_of_mem _ (mem_union_right _ hq)) :
      2 * q ∈ (∅ : Finset ℕ))
  have hwJ : w ∈ J'.faces :=
    mem_faces_joinPlain.2 ⟨hwne, hmem, hle' _ hmem, hoddw.symm ▸ hodd⟩
  have hsum : ∑ k ∈ w, z k = 1 := by
    set U := u ∪ (A ∪ Q).image (2 * ·) with hU
    have hsub : w ⊆ U := by
      intro k hk
      rcases mem_union.1 hk with hk | hk
      · exact mem_union_left _ (mem_filter.1 hk).1
      · exact mem_union_right _ (image_subset_image
          (union_subset_union_left (filter_subset _ _)) hk)
    rw [sum_subset hsub fun k _ hk => hwz k hk]
    simp only [hz, sum_add_distrib, ← mul_sum]
    have e1 : ∑ k ∈ U, y.1 k = 1 := by
      rw [← sum_subset (subset_union_left : u ⊆ U) fun k _ hk => hyz k hk]
      exact sum_eq_one J y (filter_subset _ _) subset_rfl
    have e2 : ∀ B : Finset ℕ, B ⊆ A ∪ Q → B.Nonempty →
        ∑ k ∈ U, (if k % 2 = 0 ∧ k / 2 ∈ B then (B.card : ℝ)⁻¹ else 0) = 1 := fun B hB hBne => by
      rw [← sum_filter, show U.filter (fun k => k % 2 = 0 ∧ k / 2 ∈ B) = B.image (2 * ·) from ?_,
        sum_const, card_image_of_injective _ fun a b (e : 2 * a = 2 * b) => by omega, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 (card_ne_zero.2 hBne))]
      ext k
      rw [mem_filter, mem_image]
      constructor
      · exact fun ⟨_, h1, h2⟩ => ⟨k / 2, h2, by omega⟩
      · rintro ⟨b, hb, rfl⟩
        refine ⟨mem_union_right _ (mem_image_of_mem _ (hB hb)), by omega, ?_⟩
        rwa [show 2 * b / 2 = b by omega]
    rw [e1, show ∑ k ∈ U, exchangeVector A Q k = 0 from by
      simp only [exchangeVector, sum_sub_distrib, e2 A subset_union_left hAQ.nonempty_left,
        e2 Q subset_union_right hAQ.nonempty_right, sub_self]]
    simp
  have h0 : ∀ k, 0 ≤ z k := fun k =>
    if hk : k ∈ w then (hwpos k hk).le else (hwz k hk).ge
  refine ⟨⟨z, mem_points_of_mem_faces hwJ h0 hwz hsum⟩, -(τ * A.card), fun k => rfl, ?_,
    fun h => absurd hA h⟩
  have hs : J'.support z = w := by
    ext k
    rw [mem_support]
    exact ⟨fun hk => not_not.1 fun hn => hk.2 (hwz k hn),
      fun hk => ⟨subset_vertexFinset hwJ hk, (hwpos k hk).ne'⟩⟩
  rw [labelAt, labelAt, hs, label_joinPlain hwJ, hoddw,
    label_joinPlain (y.2.2.2.1 : u ∈ J.faces)]

/-- Two points of a join do not differ by a multiple of the exchange vector. -/
theorem eq_of_shift {P : Set (Finset ℕ)} {hP : IsFiniteComplex P} {σ : Finset ℕ → ℤˣ}
    (hA : A.Nonempty) (hQ : Q.Nonempty) (hdis : Disjoint A Q)
    (hside : (∀ t ∈ P, ¬A ⊆ t) ∨ ∀ t ∈ P, ¬Q ⊆ t)
    (y y' : (joinPlain c x P hP σ S).Space) {t : ℝ}
    (e : ∀ k, y'.1 k = y.1 k + t * exchangeVector A Q k) : y = y' := by
  suffices ht : t = 0 by exact Subtype.ext (funext fun k => by rw [e k, ht, zero_mul, add_zero])
  have sub : ∀ (z : (joinPlain c x P hP σ S).Space) (B : Finset ℕ),
      (∀ v ∈ B, 0 < z.1 (2 * v)) → B ⊆ evenPart ((joinPlain c x P hP σ S).support z.1) :=
    fun z B hB v hv => mem_evenPart.2 ((ne_zero_iff_mem_support z _).1 (hB v hv).ne')
  have mem : ∀ z : (joinPlain c x P hP σ S).Space,
      evenPart ((joinPlain c x P hP σ S).support z.1) ∈ P := fun z =>
    (mem_faces_joinPlain.1 z.2.2.2.1).2.1
  have hAp : (0 : ℝ) < (A.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hA.card_pos)
  have hQp : (0 : ℝ) < (Q.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hQ.card_pos)
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have h1 := sub y A fun v hv => by
      have := e (2 * v); rw [exchangeVector_left hdis hv] at this
      nlinarith [y'.2.1 (2 * v), mul_neg_of_neg_of_pos ht hAp]
    have h2 := sub y' Q fun v hv => by
      have := e (2 * v); rw [exchangeVector_right hdis hv] at this
      nlinarith [y.2.1 (2 * v), mul_neg_of_neg_of_pos ht hQp]
    rcases hside with hs | hs
    · exact absurd h1 (hs _ (mem y))
    · exact absurd h2 (hs _ (mem y'))
  · exact ht
  · have h1 := sub y' A fun v hv => by
      have := e (2 * v); rw [exchangeVector_left hdis hv] at this
      nlinarith [y.2.1 (2 * v), mul_pos ht hAp]
    have h2 := sub y Q fun v hv => by
      have := e (2 * v); rw [exchangeVector_right hdis hv] at this
      nlinarith [y'.2.1 (2 * v), mul_pos ht hQp]
    rcases hside with hs | hs
    · exact absurd h1 (hs _ (mem y'))
    · exact absurd h2 (hs _ (mem y))

/-- The listing with `a` first turns the sign of a simplex of a join into one that the vertex `a`
enters only through the listing of the plain part. -/
theorem sign_listing (σ : Finset ℕ → ℤˣ) (O F : Finset ℕ) {a : ℕ} (ha : a ∈ F) :
    σ F * shuffleSign (O.image (2 * · + 1)) (F.image (2 * ·)) *
      (-1) ^ inversions ((2 * a) :: ((O.sort (· ≤ ·)).map (2 * · + 1) ++
        ((F.erase a).sort (· ≤ ·)).map (2 * ·))) =
      natSign σ (a :: (F.erase a).sort (· ≤ ·)) * (-1) ^ O.card := by
  set l := (F.erase a).sort (· ≤ ·) with hl
  set lo := (O.sort (· ≤ ·)).map (2 * · + 1) with hlo
  have hlo0 : inversions lo = 0 := inversions_eq_zero (List.pairwise_map.2
    ((Finset.pairwise_sort _ _).imp fun h => by omega))
  have hl0 : inversions (l.map (2 * ·)) = 0 := inversions_eq_zero (List.pairwise_map.2
    ((Finset.pairwise_sort _ _).imp fun h => by omega))
  have hnd1 : lo.Nodup :=
    (Finset.sort_nodup _ _).map fun p q (e : 2 * p + 1 = 2 * q + 1) => by omega
  have hnd2 : (l.map (2 * ·)).Nodup :=
    (Finset.sort_nodup _ _).map fun p q (e : 2 * p = 2 * q) => by omega
  rw [inversions, List.countP_append, inversions_append hnd1 hnd2, hlo0, hl0, natSign, inversions,
    inversions_eq_zero (Finset.pairwise_sort _ _), List.toFinset_cons, Finset.sort_toFinset,
    insert_erase ha, shuffleSign]
  have e1 : lo.toFinset = O.image (2 * · + 1) := by ext k; simp [hlo]
  have e2 : (l.map (2 * ·)).toFinset = (F.erase a).image (2 * ·) := by ext k; simp [hl]
  have e3 : (((O.image (2 * · + 1)) ×ˢ (F.image (2 * ·))).filter fun p => p.2 < p.1).card =
      (O.filter fun b => a ≤ b).card +
        (((O.image (2 * · + 1)) ×ˢ ((F.erase a).image (2 * ·))).filter
          fun p => p.2 < p.1).card := by
    conv_lhs => rw [← insert_erase ha, image_insert, insert_eq]
    rw [product_union, filter_union, card_union_of_disjoint]
    · congr 1
      rw [← card_image_of_injective (O.filter fun b => a ≤ b)
        (f := fun b => (2 * b + 1, 2 * a)) fun p q e => by simp at e; omega]
      congr 1
      ext ⟨p, q⟩
      simp only [mem_filter, mem_product, mem_image, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨b, hb, rfl⟩, rfl⟩, hlt⟩
        exact ⟨b, ⟨hb, by omega⟩, rfl, rfl⟩
      · rintro ⟨b, ⟨hb, hab⟩, rfl, rfl⟩
        exact ⟨⟨⟨b, hb, rfl⟩, rfl⟩, by omega⟩
    · refine disjoint_left.2 fun p hp hp' => ?_
      rw [mem_filter, mem_product, mem_singleton] at hp
      obtain ⟨b, hb, e⟩ := mem_image.1 (mem_product.1 (mem_filter.1 hp').1).2
      exact notMem_erase a F ((show b = a by omega) ▸ hb)
  have e4 : lo.countP (fun b => decide (b < 2 * a)) = (O.filter fun b => ¬ a ≤ b).card := by
    rw [hlo, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).filter _), List.toFinset_filter,
      Finset.sort_toFinset]
    congr 1
    exact filter_congr fun b _ => by simp only [Function.comp_apply, decide_eq_true_eq]; omega
  have e5 : (l.map (2 * ·)).countP (fun b => decide (b < 2 * a)) =
      l.countP fun b => decide (b < a) := by
    rw [List.countP_map]
    exact List.countP_congr fun b _ => by simp only [Function.comp_apply, decide_eq_true_eq]; omega
  rw [e3, e4, e5, e1, e2, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  congr 1
  set X := (((O.image (2 * · + 1)) ×ˢ ((F.erase a).image (2 * ·))).filter
    fun p => p.2 < p.1).card
  have h := card_filter_add_card_filter_not (s := O) fun b => a ≤ b
  rw [show (O.filter fun b => a ≤ b).card + X + ((O.filter fun b => ¬a ≤ b).card +
      l.countP (fun b => decide (b < a)) + (0 + 0 + X)) =
    l.countP (fun b => decide (b < a)) + 0 + O.card + 2 * X by omega]
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- The relation between the signs on both sides of an exchange. -/
def ExchangeSigns (k : ℕ) (P : Set (Finset ℕ)) (A Q : Finset ℕ) (σ σ' : Finset ℕ → ℤˣ) : Prop :=
  (∀ t ∈ P, t.card = k → ¬A ⊆ t → σ' t = σ t) ∧
    ∀ (a q : ℕ) (l : Finset ℕ), a ∈ A → q ∈ Q → a ∉ l → q ∉ l → insert a l ∈ P → l.card + 1 = k →
      A ⊆ insert a l → Q ⊆ insert q l →
        natSign σ' (q :: l.sort (· ≤ ·)) = natSign σ (a :: l.sort (· ≤ ·))

/-- The projection carries the orientations of a join to those of the exchanged one. -/
theorem orientation_exchangeProj (hP : IsFiniteComplex P) (hAQ : IsExchange P A Q)
    (hP' : IsFiniteComplex (Pachner.exchange P A Q)) {σ σ' : Finset ℕ → ℤˣ}
    (hσ : ExchangeSigns (x.1 + 1 - c) P A Q σ σ') {q₀ : ℕ} (hq₀ : q₀ ∈ Q)
    (u w : Finset ℕ) (k : ℕ) (hu : u.card = k) (hw : w.card = k) (M : Matrix (Fin k) (Fin k) ℝ)
    (huT : (joinPlain c x P hP σ S).IsTop u)
    (hwT : (joinPlain c x (Pachner.exchange P A Q) hP' σ' S).IsTop w) (hM : M.det ≠ 0)
    (hrow : ∀ i, exchangeProj A Q q₀ (Pi.single (w.orderEmbOfFin hw i) 1) =
      ∑ j, M i j • exchangeProj A Q q₀ (Pi.single (u.orderEmbOfFin hu j) 1)) :
    0 < (((joinPlain c x P hP σ S).orient u : ℤ) : ℝ) *
      (((joinPlain c x (Pachner.exchange P A Q) hP' σ' S).orient w : ℤ) : ℝ) * M.det := by
  classical
  obtain ⟨huf, huc⟩ := card_evenPart_of_isTop huT
  obtain ⟨hwf, hwc⟩ := card_evenPart_of_isTop hwT
  have hk' : ∀ {t : Finset ℕ}, t.card + c = x.1 + 1 → t.card = x.1 + 1 - c := fun h => by omega
  set ue := fun j => u.orderEmbOfFin hu j
  set we := fun i => w.orderEmbOfFin hw i
  have hdQ := hAQ.disjoint
  obtain ⟨-, huP, -, -⟩ := mem_faces_joinPlain.1 huf
  obtain ⟨-, hwP, -, -⟩ := mem_faces_joinPlain.1 hwf
  have hQu : ¬Q ⊆ evenPart u := hAQ.not_subset hP huP
  -- each row in coordinates
  have hrow' : ∀ i, ∃ τ : ℝ, ∀ z, (Pi.single (we i) (1 : ℝ) : ℕ → ℝ) z =
      (∑ j, M i j * (Pi.single (ue j) (1 : ℝ) : ℕ → ℝ) z) + τ * exchangeVector A Q z := fun i => by
    have e : exchangeProj A Q q₀ (Pi.single (we i) 1) =
        exchangeProj A Q q₀ fun z => ∑ j, M i j * (Pi.single (ue j) (1 : ℝ) : ℕ → ℝ) z := by
      rw [hrow i]
      funext z
      simp only [exchangeProj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum,
        sum_add_distrib, sum_mul]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    obtain ⟨τ, hτ⟩ := (exchangeProj_eq_iff hdQ hq₀).1 e.symm
    exact ⟨τ, hτ⟩
  choose τ hτ using hrow'
  have hout : ∀ i z, z ∉ u → (Pi.single (we i) (1 : ℝ) : ℕ → ℝ) z = τ i * exchangeVector A Q z :=
    fun i z hz => by
      rw [hτ i z, sum_eq_zero fun j _ => ?_, zero_add]
      rw [Pi.single_apply, if_neg, mul_zero]
      exact fun e => hz (e ▸ orderEmbOfFin_mem u hu j)
  have hin : ∀ i j, (Pi.single (we i) (1 : ℝ) : ℕ → ℝ) (ue j) =
      M i j + τ i * exchangeVector A Q (ue j) := fun i j => by
    rw [hτ i, sum_eq_single_of_mem j (mem_univ j) fun j' _ hne => ?_, Pi.single_eq_same, mul_one]
    rw [Pi.single_apply, if_neg, mul_zero]
    exact fun e => hne ((u.orderEmbOfFin hu).injective e).symm
  obtain ⟨q₁, hq₁, hq₁u⟩ := Finset.not_subset.1 hQu
  have hq₁' : 2 * q₁ ∉ u := fun h => hq₁u (mem_evenPart.2 h)
  have hQc : (Q.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 hAQ.nonempty_right)
  have hAc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 hAQ.nonempty_left)
  -- a row moves only at the missing vertex of `Q`
  have hmoves : ∀ i, τ i = 0 ↔ we i ≠ 2 * q₁ := fun i => by
    have h := hout i _ hq₁'
    rw [exchangeVector_right hdQ hq₁, Pi.single_apply] at h
    constructor
    · intro h0 e
      rw [h0, zero_mul, if_pos e.symm] at h
      exact one_ne_zero h
    · intro hne
      rw [if_neg (Ne.symm hne)] at h
      simpa [hQc] using h.symm
  have hwu : ∀ i, τ i = 0 → we i ∈ u := fun i h0 => by
    by_contra hn
    have h := hout i _ hn
    rw [Pi.single_eq_same, h0, zero_mul] at h
    exact one_ne_zero h
  by_cases hall : ∀ i, τ i = 0
  · obtain rfl : w = u := by
      refine eq_of_subset_of_card_le (fun a ha => ?_) (by rw [hu, hw])
      obtain ⟨i, rfl⟩ : ∃ i, we i = a :=
        Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact ha)
      exact hwu i (hall i)
    have hMid : M = 1 := by
      ext i j
      have h := hin i j
      rw [hall i, zero_mul, add_zero, Pi.single_apply] at h
      rw [← h, Matrix.one_apply]
      exact if_congr ⟨fun e => ((w.orderEmbOfFin hu).injective e).symm, fun e => by rw [e]⟩ rfl rfl
    have heq : (joinPlain c x (Pachner.exchange P A Q) hP' σ' S).orient w =
        (joinPlain c x P hP σ S).orient w := by
      rw [show (joinPlain c x (Pachner.exchange P A Q) hP' σ' S).orient w = _ from if_pos hwT,
        show (joinPlain c x P hP σ S).orient w = _ from if_pos huT, hσ.1 _ huP (hk' huc) hwP.1]
    rw [heq, hMid, Matrix.det_one, mul_one]
    exact mul_self_pos.2 (Int.cast_ne_zero.2 (Units.ne_zero _))
  obtain ⟨i₀, hi₀⟩ := not_forall.1 hall
  have hwq : we i₀ = 2 * q₁ := not_not.1 fun h => hi₀ ((hmoves i₀).2 h)
  have hwmem : ∀ v, v ∈ w → v ≠ 2 * q₁ → v ∈ u := fun v hv hne => by
    obtain ⟨i, rfl⟩ : ∃ i, we i = v :=
      Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hv)
    exact hwu i ((hmoves i).2 hne)
  have hτ₀ : τ i₀ = -(Q.card : ℝ) := by
    have h := hout i₀ _ hq₁'
    rw [hwq, Pi.single_eq_same, exchangeVector_right hdQ hq₁] at h
    field_simp at h
    linarith
  have hAu : A ⊆ evenPart u := fun v hv => by
    by_contra hn
    have h := hout i₀ (2 * v) fun h => hn (mem_evenPart.2 h)
    rw [hwq, Pi.single_eq_of_ne (fun e => disjoint_left.1 hdQ hv (by
      obtain rfl : v = q₁ := by omega
      exact hq₁)), exchangeVector_left hdQ hv] at h
    exact mul_ne_zero hi₀ (inv_ne_zero hAc) h.symm
  have hQw : ∀ v ∈ Q, v ≠ q₁ → 2 * v ∈ u := fun v hv hne => by
    by_contra hn
    have h := hout i₀ (2 * v) hn
    rw [hwq, Pi.single_eq_of_ne (by omega), exchangeVector_right hdQ hv] at h
    exact mul_ne_zero hi₀ (neg_ne_zero.2 (inv_ne_zero hQc)) h.symm
  have hq₁w : 2 * q₁ ∈ w := hwq ▸ orderEmbOfFin_mem w hw i₀
  obtain ⟨z, hz⟩ := card_eq_one.1 (show (u \ w.erase (2 * q₁)).card = 1 by
    have hsub : w.erase (2 * q₁) ⊆ u := fun v hv =>
      hwmem v (mem_of_mem_erase hv) (ne_of_mem_erase hv)
    rw [card_sdiff_of_subset hsub, card_erase_of_mem hq₁w, hu, hw]
    have : 0 < k := hw ▸ card_pos.2 ⟨_, hq₁w⟩
    omega)
  obtain ⟨a, haA, haw⟩ := Finset.not_subset.1 (hwP.1 : ¬A ⊆ evenPart w)
  have hau : 2 * a ∈ u := mem_evenPart.1 (hAu haA)
  have haz : z = 2 * a := (mem_singleton.1 (hz ▸ mem_sdiff.2
    ⟨hau, fun h => haw (mem_evenPart.2 (mem_of_mem_erase h))⟩)).symm
  have hu_eq : u = insert (2 * a) (w.erase (2 * q₁)) := by
    ext v
    rw [mem_insert]
    refine ⟨fun hv => ?_, fun hv => hv.elim (fun e => e ▸ hau) fun hv =>
      hwmem v (mem_of_mem_erase hv) (ne_of_mem_erase hv)⟩
    by_cases h : v ∈ w.erase (2 * q₁)
    · exact Or.inr h
    · exact Or.inl (haz ▸ mem_singleton.1 (hz ▸ mem_sdiff.2 ⟨hv, h⟩))
  set O := oddPart w with hO
  set F := evenPart w with hF
  set l := (F.erase q₁).sort (· ≤ ·) with hl
  have hodd : oddPart u = O := by
    ext v
    rw [hu_eq, hO, mem_oddPart, mem_oddPart, mem_insert, mem_erase]
    constructor
    · rintro (h | h)
      · omega
      · exact h.2
    · exact fun h => Or.inr ⟨by omega, h⟩
  have hev : evenPart u = insert a (F.erase q₁) := by
    ext v
    rw [hu_eq, hF, mem_evenPart, mem_insert, mem_insert, mem_erase, mem_erase, mem_evenPart]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨fun e => h1 (by rw [e]), h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨by omega, h2⟩
  have haF : a ∉ F.erase q₁ := fun h => haw (mem_of_mem_erase h)
  have hqF : q₁ ∈ F := mem_evenPart.2 hq₁w
  have hQF : Q ⊆ insert q₁ (F.erase q₁) := fun v hv => by
    rw [insert_erase hqF]
    by_cases h : v = q₁
    · exact h ▸ hqF
    · have := hev ▸ mem_evenPart.2 (hQw v hv h)
      rcases mem_insert.1 this with rfl | hm
      · exact absurd haA (disjoint_right.1 hdQ hv)
      · exact mem_of_mem_erase hm
  have hsigns := hσ.2 a q₁ (F.erase q₁) haA hq₁ haF (notMem_erase _ _) (hev ▸ huP)
    (by rw [card_erase_add_one hqF]; exact hk' hwc) (hev ▸ hAu) hQF
  -- the listings
  set R := (O.sort (· ≤ ·)).map (2 * · + 1) ++ l.map (2 * ·) with hR
  have hRnd : R.Nodup := List.nodup_append.2
    ⟨(Finset.sort_nodup _ _).map fun p q (e : 2 * p + 1 = 2 * q + 1) => by omega,
      (Finset.sort_nodup _ _).map fun p q (e : 2 * p = 2 * q) => by omega, fun p hp q hq e => by
        obtain ⟨p', -, rfl⟩ := List.mem_map.1 hp
        obtain ⟨q', -, rfl⟩ := List.mem_map.1 hq
        omega⟩
  have hRw : R.toFinset = w.erase (2 * q₁) := by
    ext v
    simp only [hR, List.toFinset_append, mem_union, List.mem_toFinset, List.mem_map, mem_sort, hl,
      mem_erase, hF, hO]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨by omega, mem_oddPart.1 hp⟩
      · exact ⟨by have := hp.1; omega, mem_evenPart.1 hp.2⟩
    · rintro ⟨hne, hv⟩
      rcases Nat.even_or_odd' v with ⟨p, rfl | rfl⟩
      · exact Or.inr ⟨p, ⟨by omega, mem_evenPart.2 hv⟩, rfl⟩
      · exact Or.inl ⟨p, mem_oddPart.2 hv, rfl⟩
  have hWnd : ((2 * q₁) :: R).Nodup := List.nodup_cons.2
    ⟨fun h => notMem_erase (2 * q₁) w (hRw ▸ List.mem_toFinset.2 h), hRnd⟩
  have hW : ((2 * q₁) :: R).toFinset = w := by
    rw [List.toFinset_cons, hRw, insert_erase hq₁w]
  have hau' : 2 * a ∉ w.erase (2 * q₁) := fun h => haw (mem_evenPart.2 (mem_of_mem_erase h))
  have hUnd : ((2 * a) :: R).Nodup := List.nodup_cons.2
    ⟨fun h => hau' (hRw ▸ List.mem_toFinset.2 h), hRnd⟩
  have hU : ((2 * a) :: R).toFinset = u := by rw [List.toFinset_cons, hRw, ← hu_eq]
  have hRlen : R.length + 1 = k := by
    rw [← hw, ← hW, List.toFinset_card_of_nodup hWnd, List.length_cons]
  -- the determinant along the listings
  set N : ℕ → ℕ → ℝ := fun v' v => (if v = v' then 1 else 0) -
    (if v' = 2 * q₁ then -(Q.card : ℝ) else 0) * exchangeVector A Q v with hN
  have hMN : ∀ i j, M i j = N (we i) (ue j) := fun i j => by
    have h := hin i j
    rw [Pi.single_apply] at h
    simp only [hN]
    by_cases hi : we i = 2 * q₁
    · obtain rfl : i = i₀ := (w.orderEmbOfFin hw).injective (hi.trans hwq.symm)
      rw [if_pos hi, ← hτ₀]
      linarith
    · rw [if_neg hi, zero_mul, sub_zero, h, (hmoves i).2 hi, zero_mul, add_zero]
  have hget : ∀ (b : ℕ) (i : Fin k), (i : ℕ) ≠ 0 →
      (b :: R).getD i 0 = (((2 * q₁) :: R).getD i 0) ∧ (b :: R).getD i 0 ∈ R := fun b i hi => by
    obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have := i.isLt
    rw [hp, List.getD_cons_succ, List.getD_cons_succ, List.getD_eq_getElem _ _ (by omega)]
    exact ⟨rfl, List.getElem_mem _⟩
  have hdet : (Matrix.of fun i j : Fin k =>
      N (((2 * q₁) :: R).getD i 0) (((2 * a) :: R).getD j 0)).det = (Q.card : ℝ) / A.card := by
    have hne : ∀ v ∈ R, v ≠ 2 * q₁ := fun v hv =>
      (mem_erase.1 (hRw ▸ List.mem_toFinset.2 hv : v ∈ w.erase (2 * q₁))).1
    have hlow : ∀ i : Fin k, (i : ℕ) ≠ 0 → ∀ j : Fin k,
        N (((2 * q₁) :: R).getD i 0) (((2 * a) :: R).getD j 0) = if i = j then 1 else 0 := by
      intro i hi j
      obtain ⟨-, hmi⟩ := hget (2 * q₁) i hi
      simp only [hN, if_neg (hne _ hmi), zero_mul, sub_zero]
      refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
      · by_cases hj : (j : ℕ) = 0
        · rw [hj, List.getD_cons_zero] at e
          exact absurd (e ▸ List.mem_toFinset.2 hmi : 2 * a ∈ R.toFinset) (hRw ▸ hau')
        · rw [(hget (2 * a) j hj).1] at e
          refine Fin.ext ?_
          have hlen : ∀ p : Fin k, (p : ℕ) < ((2 * q₁) :: R).length := fun p => by
            rw [List.length_cons, hRlen]; exact p.isLt
          rw [List.getD_eq_getElem _ _ (hlen i), List.getD_eq_getElem _ _ (hlen j)] at e
          exact ((List.Nodup.getElem_inj_iff hWnd).1 e).symm
      · rw [← e]
        exact (hget (2 * a) i hi).1
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨R.length, hRlen.symm⟩
    rw [Matrix.det_of_isUpperTriangular fun i j hij => ?_, Fin.prod_univ_succ,
      prod_eq_one fun i _ => ?_, mul_one]
    · simp only [Matrix.of_apply, hN, Fin.val_zero, List.getD_cons_zero, if_true,
        exchangeVector_left hdQ haA]
      rw [if_neg (show ¬(2 * a = 2 * q₁) from fun e =>
        haw (mem_evenPart.2 (by rw [e]; exact hq₁w)))]
      ring
    · rw [Matrix.of_apply, hlow i.succ (by simp), if_pos rfl]
    · rw [Matrix.of_apply, hlow i (fun h => by
        have : (j : ℕ) < i := hij
        omega), if_neg (ne_of_gt (show j < i from hij))]
  have h1 := det_listing hu hUnd hU fun i : Fin k => N (we i)
  have h2 := det_listing hw hWnd hW fun (j : Fin k) v' => N v' (((2 * a) :: R).getD j 0)
  have hMdet : M.det = (Matrix.of fun i j : Fin k => N (we i) (ue j)).det :=
    congrArg Matrix.det (Matrix.ext hMN)
  rw [← Matrix.det_transpose, ← Matrix.det_transpose
    (Matrix.of fun i j : Fin k => N (w.orderEmbOfFin hw j) (((2 * a) :: R).getD i 0))] at h2
  have h2' : (Matrix.of fun i j : Fin k =>
      N (((2 * q₁) :: R).getD i 0) (((2 * a) :: R).getD j 0)).det =
      ((((-1 : ℤˣ) ^ inversions ((2 * q₁) :: R) : ℤˣ) : ℤ) : ℝ) *
        (Matrix.of fun i j : Fin k => N (we i) (((2 * a) :: R).getD j 0)).det := h2
  rw [h1, hdet, ← hMdet] at h2'
  -- the signs
  have hou : (joinPlain c x P hP σ S).orient u * (-1) ^ inversions ((2 * a) :: R) =
      (if O = ∅ then 1 else -(S.orient O)) *
        (natSign σ (a :: (F.erase q₁).sort (· ≤ ·)) * (-1) ^ O.card) := by
    have h := sign_listing σ O (insert a (F.erase q₁)) (mem_insert_self a _)
    rw [erase_insert haF] at h
    rw [← h]
    rw [show (joinPlain c x P hP σ S).orient u = _ from if_pos huT, hodd, hev]
    simp only [hR, hl]
    ac_rfl
  have how : (joinPlain c x (Pachner.exchange P A Q) hP' σ' S).orient w *
      (-1) ^ inversions ((2 * q₁) :: R) =
      (if O = ∅ then 1 else -(S.orient O)) *
        (natSign σ' (q₁ :: (F.erase q₁).sort (· ≤ ·)) * (-1) ^ O.card) := by
    rw [← sign_listing σ' O F hqF]
    rw [show (joinPlain c x (Pachner.exchange P A Q) hP' σ' S).orient w = _ from if_pos hwT]
    simp only [hR, hl, hO, hF]
    ac_rfl
  rw [hsigns] at how
  have hprod : (joinPlain c x P hP σ S).orient u *
      (joinPlain c x (Pachner.exchange P A Q) hP' σ' S).orient w =
      (-1 : ℤˣ) ^ inversions ((2 * a) :: R) * (-1) ^ inversions ((2 * q₁) :: R) := by
    have h := congrArg₂ (· * ·) hou how
    simp only [Int.units_mul_self] at h
    have h' := congrArg
      (· * ((-1 : ℤˣ) ^ inversions ((2 * a) :: R) * (-1) ^ inversions ((2 * q₁) :: R))) h
    simp only [one_mul] at h'
    rw [← h']
    rw [show ∀ p q r s : ℤˣ, p * r * (q * s) * (r * s) = p * q * (r * r) * (s * s) from
      fun p q r s => by ac_rfl, Int.units_mul_self, Int.units_mul_self, mul_one, mul_one]
  rw [← Int.cast_mul, ← Units.val_mul, hprod, Units.val_mul, Int.cast_mul,
    mul_comm (((((-1 : ℤˣ) ^ inversions ((2 * a) :: R)) : ℤˣ) : ℤ) : ℝ), mul_assoc, ← h2']
  exact div_pos (Nat.cast_pos.2 hAQ.nonempty_right.card_pos)
    (Nat.cast_pos.2 hAQ.nonempty_left.card_pos)

/-- An exchange in the plain part gives an isomorphism of joins, which fixes the points whose
simplices do not hold all of `A`. -/
theorem exists_iso_joinPlain_exchange (hP : IsFiniteComplex P) (hAQ : IsExchange P A Q)
    (hP' : IsFiniteComplex (Pachner.exchange P A Q)) (hle : ∀ t ∈ P, t.card + c ≤ x.1 + 1)
    (hle' : ∀ t ∈ Pachner.exchange P A Q, t.card + c ≤ x.1 + 1) {σ σ' : Finset ℕ → ℤˣ}
    (hσ : ExchangeSigns (x.1 + 1 - c) P A Q σ σ') :
    ∃ e : Iso (joinPlain c x P hP σ S) (joinPlain c x (Pachner.exchange P A Q) hP' σ' S),
      ∀ y, ¬A ⊆ evenPart ((joinPlain c x P hP σ S).support y.1) →
        (e.toHomeomorph y).1 = y.1 := by
  classical
  obtain ⟨q₀, hq₀⟩ := hAQ.nonempty_right
  have hdQ := hAQ.disjoint
  set J := joinPlain c x P hP σ S
  set J' := joinPlain c x (Pachner.exchange P A Q) hP' σ' S
  let g : ℕ → ℕ → ℝ := fun v => exchangeProj A Q q₀ (Pi.single v 1)
  have hev : ∀ (K : StratifiedComplex L c) (z : K.Space),
      evalAt K g z = exchangeProj A Q q₀ z.1 := fun K z => by
    funext j
    simp only [evalAt, g, exchangeProj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq]
    congr 1
    · exact ite_eq_left_iff.2 fun hj => (z.2.2.1 j hj).symm
    · simp only [ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq]
      split_ifs with hj
      · ring
      · rw [z.2.2.1 (2 * q₀) hj]; simp
  have hinj : Function.Injective (evalAt J g) := fun y y' h => by
    rw [hev, hev] at h
    obtain ⟨t, ht⟩ := (exchangeProj_eq_iff hdQ hq₀).1 h
    exact eq_of_shift hAQ.nonempty_left hAQ.nonempty_right hdQ
      (Or.inr fun t ht => hAQ.not_subset hP ht) y y' ht
  have hinj' : Function.Injective (evalAt J' g) := fun y y' h => by
    rw [hev, hev] at h
    obtain ⟨t, ht⟩ := (exchangeProj_eq_iff hdQ hq₀).1 h
    exact eq_of_shift hAQ.nonempty_left hAQ.nonempty_right hdQ
      (Or.inl fun t ht => ht.1) y y' ht
  have hfwd : ∀ y : J.Space, ∃ z : J'.Space, evalAt J' g z = evalAt J g y ∧
      J'.labelAt z = J.labelAt y ∧ (¬A ⊆ evenPart (J.support y.1) → z.1 = y.1) := fun y => by
    obtain ⟨z, t, hz, hl, he⟩ := exists_shift hP hAQ hP' hle' σ σ' y
    exact ⟨z, by rw [hev, hev]; exact ((exchangeProj_eq_iff hdQ hq₀).2 ⟨t, hz⟩).symm, hl, he⟩
  have hback : ∀ z : J'.Space, ∃ y : J.Space, evalAt J g y = evalAt J' g z := fun z => by
    have hP'' : IsFiniteComplex (Pachner.exchange (Pachner.exchange P A Q) Q A) :=
      hP'.exchange hAQ.nonempty_right A
    have e := hAQ.exchange_exchange hP
    obtain ⟨y, t, hy, -, -⟩ := exists_shift hP' (hAQ.symm hP) hP'' (fun t ht => hle t (e ▸ ht))
      σ' σ z
    have hyJ : y.1 ∈ J.points := by
      have hu := mem_faces_joinPlain.1 y.2.2.2.1
      refine mem_points_of_mem_faces (s := (joinPlain c x _ hP'' σ S).support y.1) ?_ y.2.1
        (fun k hk => eq_zero_of_support_subset y subset_rfl hk)
        (sum_eq_one _ y (filter_subset _ _) subset_rfl)
      exact mem_faces_joinPlain.2 ⟨hu.1, (Set.ext_iff.1 e _).1 hu.2.1, hu.2.2⟩
    refine ⟨⟨y.1, hyJ⟩, ?_⟩
    rw [hev, hev]
    refine ((exchangeProj_eq_iff hdQ hq₀).2 ⟨-t, fun k => ?_⟩).symm
    rw [hy k, exchangeVector_swap]
    ring
  have hrange : Set.range (evalAt J g) = Set.range (evalAt J' g) := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun y => ?_)
      (Set.range_subset_iff.2 fun z => ?_)
    · obtain ⟨z, hz, -⟩ := hfwd y
      exact ⟨z, hz⟩
    · obtain ⟨y, hy⟩ := hback z
      exact ⟨y, hy⟩
  refine ⟨isoOfEmbeddings J J' g g hinj hinj' hrange (fun y z hyz => ?_)
    (fun u w k hu hw M huT hwT hM _ hrow =>
      orientation_exchangeProj hP hAQ hP' hσ hq₀ u w k hu hw M huT hwT hM hrow), fun y hy => ?_⟩
  · obtain ⟨z', hz', hl, -⟩ := hfwd y
    obtain rfl : z = z' := hinj' (hyz.symm.trans hz'.symm)
    exact hl
  · obtain ⟨z', hz', -, hz''⟩ := hfwd y
    rw [← hz'' hy]
    exact congrArg Subtype.val (hinj'
      ((evalAt_isoOfEmbeddings J J' g g hinj hinj' hrange _ _ y).trans hz'.symm))

end StratifiedComplex

end DefectTQFT

end
