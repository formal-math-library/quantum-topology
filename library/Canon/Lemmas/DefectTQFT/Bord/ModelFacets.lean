/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoCofaces
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres

/-!
# Cofaces in the local models

In a join with a transverse sphere whose simplices of codimension one have two cofaces, so have
those of the join; in a cone at an end those off the apex have one coface, the apex.  A complex
modelled at its vertices on defect data therefore has two cofaces with opposite signs at each
simplex of codimension one in its stratum.

## Main results

* `DefectTQFT.StratifiedComplex.IsClosedFacets.joinSphere`;
* `DefectTQFT.StratifiedComplex.hasOneCoface_endCone`,
  `DefectTQFT.StratifiedComplex.hasTwoCofaces_endCone`;
* `DefectTQFT.StratifiedComplex.isClosedFacets_of_isModelledAt`.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

/-- Renaming in increasing order keeps the sign of a shuffle. -/
theorem shuffleSign_image_of_strictMono {h : ℕ → ℕ} (hh : StrictMono h) (s t : Finset ℕ) :
    shuffleSign (s.image h) (t.image h) = shuffleSign s t := by
  rw [shuffleSign, shuffleSign]
  congr 1
  refine (card_bij (fun p _ => (h p.1, h p.2)) (fun p hp => ?_) (fun p _ q _ e => ?_)
    fun q hq => ?_).symm
  · obtain ⟨hp, hlt⟩ := mem_filter.1 hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem h h1, mem_image_of_mem h h2⟩, hh hlt⟩
  · exact Prod.ext (hh.injective (congrArg Prod.fst e)) (hh.injective (congrArg Prod.snd e))
  · obtain ⟨hq, hlt⟩ := mem_filter.1 hq
    obtain ⟨h1, h2⟩ := mem_product.1 hq
    obtain ⟨a, ha, ha'⟩ := mem_image.1 h1
    obtain ⟨b, hb, hb'⟩ := mem_image.1 h2
    refine ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, ?_⟩, Prod.ext ha' hb'⟩
    rw [← ha', ← hb'] at hlt
    exact hh.lt_iff_lt.1 hlt

/-- An element passes a set in one of the two directions. -/
theorem shuffleSign_swap (t : Finset ℕ) {a : ℕ} (ha : a ∉ t) :
    shuffleSign t {a} * shuffleSign {a} t = (-1) ^ t.card := by
  induction t using Finset.induction with
  | empty => simp [shuffleSign]
  | @insert b t hb ih =>
    rw [mem_insert, not_or] at ha
    rw [shuffleSign_insert_left hb, shuffleSign_insert_right hb, card_insert_of_notMem hb,
      pow_succ, ← ih ha.2, shuffleSign_singleton_swap (Ne.symm ha.1)]
    simp only [mul_neg, neg_mul, mul_one]
    refine congrArg Neg.neg ?_
    rw [mul_mul_mul_comm, Int.units_mul_self, mul_one]

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- The complex without simplices has no simplices of codimension one. -/
theorem isClosedFacets_empty : (empty L c).IsClosedFacets := fun _ _ h => nomatch h

section Join

variable {x y : Σ i, L i} {o : ℤˣ} {S : StratifiedComplex L (x.1 + 1)} {f : Finset ℕ}

theorem oddPart_insert_odd (u : Finset ℕ) (k : ℕ) :
    oddPart (insert (2 * k + 1) u) = insert k (oddPart u) := by
  ext m
  simp [mem_oddPart]

theorem evenPart_insert_odd (u : Finset ℕ) (k : ℕ) :
    evenPart (insert (2 * k + 1) u) = evenPart u := by
  ext m
  simp [mem_evenPart, show 2 * m ≠ 2 * k + 1 by omega]

theorem disjoint_parts (A B : Finset ℕ) :
    Disjoint (B.image (2 * · + 1)) (A.image (2 * ·)) := by
  rw [disjoint_left]
  simp only [mem_image, not_exists, not_and]
  rintro _ ⟨b, -, rfl⟩ a -
  omega

theorem card_parts (u : Finset ℕ) : u.card = (oddPart u).card + (evenPart u).card := by
  conv_lhs => rw [eq_union_parts u, Finset.union_comm]
  rw [card_union_of_disjoint (disjoint_parts _ _),
    card_image_of_injective _ fun a b h => by simpa using h,
    card_image_of_injective _ fun a b h => by simpa using h]

/-- The orientation of a top simplex of a join. -/
theorem orient_joinSphere {u : Finset ℕ} (hu : (joinSphere c x o S).IsTop u) :
    (joinSphere c x o S).orient u =
      o * (-1) ^ ((range (x.1 + 1 - c + 1) \ evenPart u).sum id) *
      (if oddPart u = ∅ then 1 else -(S.orient (oddPart u))) *
      shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) :=
  if_pos hu

/-- The label of a join. -/
theorem label_joinSphere_eq {u : Finset ℕ} (hu : (joinSphere c x o S).label u = some y) :
    u ≠ ∅ ∧ evenPart u ⊂ range (x.1 + 1 - c + 1) ∧ c ≤ (x.1 : ℕ) + 1 ∧
      (oddPart u = ∅ ∧ x = y ∨ oddPart u ≠ ∅ ∧ S.label (oddPart u) = some y) := by
  change joinLabel c x S u = some y at hu
  simp only [joinLabel] at hu
  split_ifs at hu with h1 h2
  all_goals simp only [not_or, not_not] at h1
  · exact ⟨h1.1, h1.2.1, by omega, .inl ⟨h2, Option.some_inj.1 hu⟩⟩
  · exact ⟨h1.1, h1.2.1, by omega, .inr ⟨h2, hu⟩⟩

/-- The conditions for a label of a join. -/
theorem label_joinSphere_of {u : Finset ℕ} (hu : u ≠ ∅)
    (hE : evenPart u ⊂ range (x.1 + 1 - c + 1)) (hc : c ≤ (x.1 : ℕ) + 1)
    (h : oddPart u = ∅ ∧ x = y ∨ oddPart u ≠ ∅ ∧ S.label (oddPart u) = some y) :
    (joinSphere c x o S).label u = some y := by
  change joinLabel c x S u = some y
  rw [joinLabel, if_neg (not_or.2 ⟨hu, not_or.2 ⟨not_not.2 hE, by omega⟩⟩)]
  rcases h with ⟨h, rfl⟩ | ⟨h, h'⟩
  · rw [if_pos h]
  · rw [if_neg h, h']

/-- A simplex that misses two vertices of the plain sphere has two cofaces. -/
theorem hasTwoCofaces_joinSphere_even (hf : (joinSphere c x o S).label f = some y)
    (hfc : f.card + c = y.1) (hA : (evenPart f).card + c = x.1) :
    (joinSphere c x o S).HasTwoCofaces f := by
  obtain ⟨hf0, hE, hc, hB⟩ := label_joinSphere_eq hf
  set A := evenPart f with hAdef
  set B := oddPart f with hBdef
  set a := (x.1 : ℕ) + 1 - c with ha
  have hcard : f.card = B.card + A.card := card_parts f
  obtain ⟨k₁, k₂, hk, hk'⟩ : ∃ k₁ k₂, k₁ < k₂ ∧ range (a + 1) \ A = {k₁, k₂} := by
    obtain ⟨p, q, hpq, h⟩ := card_eq_two.1 (show (range (a + 1) \ A).card = 2 by
      rw [card_sdiff_of_subset hE.1, card_range]; omega)
    rcases hpq.lt_or_gt with h' | h'
    · exact ⟨p, q, h', h⟩
    · exact ⟨q, p, h', h.trans (pair_comm p q)⟩
  have hmem : ∀ k, k ∈ range (a + 1) ∧ k ∉ A ↔ k = k₁ ∨ k = k₂ := fun k => by
    rw [← mem_sdiff, hk', mem_insert, mem_singleton]
  have hlab : ∀ k, k = k₁ ∨ k = k₂ → (joinSphere c x o S).label (insert (2 * k) f) = some y :=
    fun k hkk => by
    refine label_joinSphere_of (insert_nonempty _ _).ne_empty ?_ hc
      (by rw [oddPart_insert_two_mul]; exact hB)
    rw [evenPart_insert_two_mul]
    refine (insert_subset ((hmem k).2 hkk).1 hE.1).ssubset_of_ne fun h => ?_
    have := congrArg Finset.card h
    rw [card_insert_of_notMem ((hmem k).2 hkk).2, card_range] at this
    omega
  have hcof : ∀ d, (joinSphere c x o S).IsCoface f d ↔ d = 2 * k₁ ∨ d = 2 * k₂ := fun d => by
    refine ⟨fun ⟨hd, hdl⟩ => ?_, fun h => ?_⟩
    · rw [hf] at hdl
      obtain ⟨-, hE', -, hB'⟩ := label_joinSphere_eq hdl
      rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
      · rw [evenPart_insert_two_mul] at hE'
        refine ((hmem k).1 ⟨hE'.1 (mem_insert_self _ _), fun h => hd (mem_evenPart.1 h)⟩).imp
          ?_ ?_ <;> omega
      · exfalso
        rw [oddPart_insert_odd] at hB'
        rcases hB' with ⟨h, -⟩ | ⟨-, h⟩
        · exact insert_ne_empty _ _ h
        · have h3 := S.card_le h
          rw [card_insert_of_notMem fun h' : k ∈ B => hd (mem_oddPart.1 h')] at h3
          omega
    · obtain ⟨k, hkk, rfl⟩ : ∃ k, (k = k₁ ∨ k = k₂) ∧ d = 2 * k := by
        rcases h with rfl | rfl
        exacts [⟨k₁, .inl rfl, rfl⟩, ⟨k₂, .inr rfl, rfl⟩]
      exact ⟨fun h' => ((hmem k).2 hkk).2 (mem_evenPart.2 h'), (hlab k hkk).trans hf.symm⟩
  refine ⟨2 * k₁, 2 * k₂, by omega, hcof, ?_⟩
  have hsign : ∀ k k', (k = k₁ ∧ k' = k₂ ∨ k = k₂ ∧ k' = k₁) →
      (joinSphere c x o S).cofaceSign f (2 * k) =
        o * (-1) ^ k' * (if B = ∅ then 1 else -(S.orient B)) *
          shuffleSign (B.image (2 * · + 1)) (A.image (2 * ·)) *
          (-1) ^ (A.filter (k < ·)).card := fun k k' hkk => by
    have hkA : k ∉ A := ((hmem k).2 (by tauto)).2
    have hlk := hlab k (by tauto)
    have htop : (joinSphere c x o S).IsTop (insert (2 * k) f) :=
      ⟨y, hlk, by rw [card_insert_of_notMem fun h => hkA (mem_evenPart.2 h)]; omega⟩
    have hother : range (a + 1) \ insert k A = {k'} := by
      rw [sdiff_insert, hk']
      rcases hkk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext <;> simp <;> omega
    have h1 : shuffleSign f {2 * k} = shuffleSign (B.image (2 * · + 1)) {2 * k} *
        shuffleSign (A.image (2 * ·)) {2 * k} := by
      rw [← shuffleSign_union_left (disjoint_parts _ _), Finset.union_comm, ← eq_union_parts]
    have h2 : shuffleSign (A.image (2 * ·)) {2 * k} = (-1) ^ (A.filter (k < ·)).card := by
      rw [← image_singleton (fun i => 2 * i), shuffleSign_image_of_strictMono
        (fun p q h => show 2 * p < 2 * q by omega), shuffleSign_singleton_right]
    rw [cofaceSign_eq, orient_joinSphere htop, oddPart_insert_two_mul, evenPart_insert_two_mul,
      ← hAdef, ← hBdef, ← ha, hother, sum_singleton, image_insert,
      shuffleSign_insert_right (by simpa using hkA), h1, h2, id]
    rw [show ∀ p q r s : ℤˣ, p * (q * r) * (r * s) = p * q * s from fun p q r s => by
      rw [mul_assoc p, mul_assoc q, ← mul_assoc r r s, Int.units_mul_self, one_mul, mul_assoc p]]
  rw [hsign k₂ k₁ (.inr ⟨rfl, rfl⟩), hsign k₁ k₂ (.inl ⟨rfl, rfl⟩)]
  have hsplit : ∀ k, ((range (a + 1)).filter (k < ·)).card =
      (A.filter (k < ·)).card + (({k₁, k₂} : Finset ℕ).filter (k < ·)).card := fun k => by
    rw [← hk', ← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union,
      union_sdiff_of_subset hE.1]
  have hIoc : ∀ k, ((range (a + 1)).filter (k < ·)).card = a - k := fun k => by
    rw [show (range (a + 1)).filter (k < ·) = Ioc k a by ext; simp; omega, Nat.card_Ioc]
  have hb₁ := ((hmem k₁).2 (.inl rfl)).1
  have hb₂ := ((hmem k₂).2 (.inr rfl)).1
  rw [mem_range] at hb₁ hb₂
  have e₁ := (hIoc k₁).symm.trans (hsplit k₁)
  have e₂ := (hIoc k₂).symm.trans (hsplit k₂)
  simp [filter_insert, filter_singleton, hk, hk.not_gt] at e₁ e₂
  have hp : ((-1 : ℤˣ)) ^ k₁ * (-1) ^ (A.filter (k₂ < ·)).card =
      -((-1) ^ k₂ * (-1) ^ (A.filter (k₁ < ·)).card) := by
    rw [← pow_add, ← pow_add,
      show -(-1 : ℤˣ) ^ (k₂ + (A.filter (k₁ < ·)).card) =
        (-1) ^ (k₂ + (A.filter (k₁ < ·)).card + 1) by rw [pow_succ, mul_neg, mul_one],
      Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two _ (k₂ + _ + 1)]
    congr 1
    omega
  calc _ = o * (if B = ∅ then 1 else -(S.orient B)) *
        shuffleSign (B.image (2 * · + 1)) (A.image (2 * ·)) *
        ((-1) ^ k₁ * (-1) ^ (A.filter (k₂ < ·)).card) := by ac_rfl
    _ = _ := by rw [hp, mul_neg]; congr 1; ac_rfl

/-- A simplex with a facet of the plain sphere has the cofaces of its part in the transverse
sphere. -/
theorem sameCofaces_joinSphere_odd (hf : (joinSphere c x o S).label f = some y)
    (hfc : f.card + c = y.1) (hA : (evenPart f).card + c = x.1 + 1) :
    SameCofaces (joinSphere c x o S) f S (oddPart f) := by
  obtain ⟨hf0, hE, hc, hB⟩ := label_joinSphere_eq hf
  have hcard := card_parts f
  obtain ⟨hB0, hBy⟩ : oddPart f ≠ ∅ ∧ S.label (oddPart f) = some y := by
    refine hB.resolve_left fun ⟨h0, hxy⟩ => ?_
    rw [h0, card_empty] at hcard
    subst hxy
    omega
  have hodd : ∀ d, (joinSphere c x o S).IsCoface f d → d = 2 * (d / 2) + 1 ∧
      S.IsCoface (oddPart f) (d / 2) := by
    rintro d ⟨hd, hdl⟩
    rw [hf] at hdl
    obtain ⟨-, hE', -, hB'⟩ := label_joinSphere_eq hdl
    rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
    · exfalso
      rw [evenPart_insert_two_mul] at hE'
      have h := card_lt_card hE'
      rw [card_insert_of_notMem fun h => hd (mem_evenPart.1 h), card_range] at h
      omega
    · rw [oddPart_insert_odd] at hB'
      rw [show (2 * k + 1) / 2 = k by omega]
      exact ⟨rfl, fun h => hd (mem_oddPart.1 h),
        (hB'.resolve_left fun h => insert_ne_empty _ _ h.1).2.trans hBy.symm⟩
  have hto : ∀ v, S.IsCoface (oddPart f) v →
      (joinSphere c x o S).IsCoface f (2 * v + 1) := fun v ⟨hv, hvl⟩ => by
    refine ⟨fun h => hv (mem_oddPart.2 h), (label_joinSphere_of (insert_nonempty _ _).ne_empty
      (by rwa [evenPart_insert_odd]) hc (.inr ?_)).trans hf.symm⟩
    rw [oddPart_insert_odd]
    exact ⟨insert_ne_empty _ _, hvl.trans hBy⟩
  refine ⟨(· / 2), (o * (-1) ^ ((range (x.1 + 1 - c + 1) \ evenPart f).sum id) *
      -(shuffleSign ((oddPart f).image (2 * · + 1)) ((evenPart f).image (2 * ·))) *
      (-1) ^ (evenPart f).card)⁻¹, fun d hd => (hodd d hd).2,
    fun d d' hd hd' e => by
      rw [(hodd d hd).1, (hodd d' hd').1]; exact congrArg (2 * · + 1) e,
    fun v hv => ⟨2 * v + 1, hto v hv, show (2 * v + 1) / 2 = v by omega⟩, fun d hd => ?_⟩
  obtain ⟨hd2, hv⟩ := hodd d hd
  generalize hvdef : d / 2 = v at hd2 hv
  subst hd2
  have htop : (joinSphere c x o S).IsTop (insert (2 * v + 1) f) :=
    ⟨y, hd.2.trans hf, by rw [card_insert_of_notMem hd.1]; omega⟩
  have hw : 2 * v + 1 ∉ (evenPart f).image (2 * ·) := by simp; omega
  have h1 : shuffleSign f {2 * v + 1} =
      shuffleSign ((oddPart f).image (2 * · + 1)) {2 * v + 1} *
        shuffleSign ((evenPart f).image (2 * ·)) {2 * v + 1} := by
    rw [← shuffleSign_union_left (disjoint_parts _ _), Finset.union_comm, ← eq_union_parts]
  have h2 : shuffleSign ((oddPart f).image (2 * · + 1)) {2 * v + 1} =
      shuffleSign (oddPart f) {v} := by
    rw [← image_singleton (fun i => 2 * i + 1), shuffleSign_image_of_strictMono
      (fun p q h => show 2 * p + 1 < 2 * q + 1 by omega)]
  have h3 := shuffleSign_swap _ hw
  rw [card_image_of_injective _ fun p q h => by simpa using h] at h3
  rw [eq_inv_mul_iff_mul_eq, cofaceSign_eq, cofaceSign_eq, orient_joinSphere htop,
    oddPart_insert_odd, evenPart_insert_odd, if_neg (insert_ne_empty _ _), image_insert,
    shuffleSign_insert_left (by simpa using hv.1), h1, h2, ← h3]
  simp only [hvdef, neg_mul, mul_neg]
  ac_rfl

/-- Joins keep the property of having two cofaces. -/
theorem IsClosedFacets.joinSphere (c : ℕ) (x : Σ i, L i) (o : ℤˣ)
    {S : StratifiedComplex L (x.1 + 1)} (hS : S.IsClosedFacets) :
    (StratifiedComplex.joinSphere c x o S).IsClosedFacets := by
  intro f y hf hfc
  obtain ⟨hf0, hE, hc, hB⟩ := label_joinSphere_eq hf
  have hcard := card_parts f
  have hA := card_lt_card hE
  rw [card_range] at hA
  rcases hB with ⟨hB, rfl⟩ | ⟨hB, hBy⟩
  · exact hasTwoCofaces_joinSphere_even hf hfc (by rw [hB, card_empty] at hcard; omega)
  · have := S.card_le hBy
    by_cases h : (evenPart f).card + c = x.1 + 1
    · exact (sameCofaces_joinSphere_odd hf hfc h).hasTwoCofaces (hS _ y hBy (by omega))
    · exact hasTwoCofaces_joinSphere_even hf hfc (by omega)

/-- The stratum of dimension zero of a join is two points with opposite signs. -/
theorem hasTwoPoints_joinSphere (o : ℤˣ) (S : StratifiedComplex L (x.1 + 1))
    (hx : (x.1 : ℕ) = c) : (joinSphere c x o S).HasTwoPoints x := by
  have hr : (x.1 : ℕ) + 1 - c + 1 = 2 := by omega
  have hiff : ∀ d, (joinSphere c x o S).label {d} = some x ↔ d = 0 ∨ d = 2 := fun d => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨-, hE, -, hB⟩ := label_joinSphere_eq h
      rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
      · have hk : k < 2 := by
          have := hE.1 (mem_evenPart.2 (mem_singleton_self (2 * k)))
          rw [hr] at this
          exact mem_range.1 this
        omega
      · exfalso
        rcases hB with ⟨h', -⟩ | ⟨-, h'⟩
        · exact (ne_empty_of_mem (mem_oddPart.2 (mem_singleton_self (2 * k + 1)))) h'
        · have := S.card_le h'
          have : 0 < (oddPart {2 * k + 1}).card :=
            card_pos.2 ⟨k, mem_oddPart.2 (mem_singleton_self _)⟩
          omega
    · refine label_joinSphere_of (singleton_ne_empty _) ?_ (by omega) (.inl ⟨?_, rfl⟩)
      · rw [hr]
        rcases h with rfl | rfl <;> decide
      · rcases h with rfl | rfl <;> decide
  refine ⟨0, 2, by omega, hiff, ?_⟩
  have htop : ∀ d, d = 0 ∨ d = 2 → (joinSphere c x o S).IsTop {d} := fun d hd =>
    ⟨x, (hiff d).2 hd, by rw [card_singleton]; omega⟩
  rw [orient_joinSphere (htop 0 (.inl rfl)), orient_joinSphere (htop 2 (.inr rfl)), hr,
    show oddPart ({0} : Finset ℕ) = ∅ by decide, show oddPart ({2} : Finset ℕ) = ∅ by decide,
    show evenPart ({0} : Finset ℕ) = {0} by decide, show evenPart ({2} : Finset ℕ) = {1} by decide,
    show range 2 \ {0} = ({1} : Finset ℕ) by decide,
    show range 2 \ {1} = ({0} : Finset ℕ) by decide]
  simp [shuffleSign]

end Join

section EndCone

variable {M : StratifiedComplex L (c + 1)} {v : ℕ} {κ : ℤˣ} {f : Finset ℕ} {y : Σ i, L i}

/-- The label of a cone at an end. -/
theorem label_endCone_eq {u : Finset ℕ} (hu : (M.endCone v κ).label u = some y) :
    u ≠ ∅ ∧ v ∉ (u.erase 0).image (· - 1) ∧
      M.label (insert v ((u.erase 0).image (· - 1))) = some y ∧
      (insert v ((u.erase 0).image (· - 1))).card = (u.erase 0).card + 1 := by
  change (if _ then none else _) = some y at hu
  split_ifs at hu with h
  rw [not_or] at h
  refine ⟨h.1, h.2, hu, ?_⟩
  rw [card_insert_of_notMem h.2, card_image_of_injOn fun a ha b hb hab => by
    have := (mem_erase.1 (mem_coe.1 ha)).1
    have := (mem_erase.1 (mem_coe.1 hb)).1
    have hab' : a - 1 = b - 1 := hab
    omega]

/-- A simplex off the apex has the apex as its one coface. -/
theorem hasOneCoface_endCone (hf : (M.endCone v κ).label f = some y)
    (hfc : f.card + (c + 1) = y.1) (h0 : 0 ∉ f) : (M.endCone v κ).HasOneCoface f := by
  obtain ⟨hf0, hv, hl, -⟩ := label_endCone_eq hf
  refine ⟨0, fun d => ⟨fun ⟨hd, hdl⟩ => ?_, ?_⟩⟩
  · by_contra hd0
    rw [hf] at hdl
    obtain ⟨-, -, hl', hc'⟩ := label_endCone_eq hdl
    have := M.card_le hl'
    rw [hc', erase_eq_of_notMem (by simp [h0, Ne.symm hd0]), card_insert_of_notMem hd] at this
    omega
  · rintro rfl
    refine ⟨h0, ?_⟩
    rw [hf]
    change (if _ then none else _) = some y
    rw [erase_insert h0,
      if_neg (not_or.2 ⟨insert_ne_empty _ _, by rwa [erase_eq_of_notMem h0] at hv⟩)]
    rwa [erase_eq_of_notMem h0] at hl

/-- A simplex at the apex has the cofaces of its trace in the end. -/
theorem sameCofaces_endCone (hf : (M.endCone v κ).label f = some y)
    (hfc : f.card + (c + 1) = y.1) (h0 : 0 ∈ f) :
    SameCofaces (M.endCone v κ) f M (insert v ((f.erase 0).image (· - 1))) := by
  obtain ⟨hf0, hv, hl, hcard⟩ := label_endCone_eq hf
  have hins : ∀ {d}, d ≠ 0 → ((insert d f).erase 0).image (· - 1) =
      insert (d - 1) ((f.erase 0).image (· - 1)) := fun {d} hd => by
    rw [erase_insert_of_ne hd, image_insert]
  have hd0 : ∀ {d}, (M.endCone v κ).IsCoface f d → d ≠ 0 := fun hd h => hd.1 (h ▸ h0)
  have hmem : ∀ {d}, d ≠ 0 → d ∉ f → d - 1 ∉ (f.erase 0).image (· - 1) := fun {d} hd hdf h => by
    obtain ⟨w, hw, hw'⟩ := mem_image.1 h
    obtain ⟨hw0, hwf⟩ := mem_erase.1 hw
    exact hdf ((show d = w by omega) ▸ hwf)
  refine ⟨(· - 1), (-(κ * shuffleSign ((f.erase 0).image (· - 1)) {v} *
    (-1) ^ ((f.erase 0).card + 1)))⁻¹, fun d hd => ?_, fun d d' hd hd' e => ?_,
    fun b hb => ⟨b + 1, ?_, rfl⟩, fun d hd => ?_⟩
  · obtain ⟨hdf, hdl⟩ := id hd
    rw [hf] at hdl
    obtain ⟨-, hv', hl', -⟩ := label_endCone_eq hdl
    rw [hins (hd0 hd)] at hv' hl'
    rw [mem_insert, not_or] at hv'
    refine ⟨?_, by rw [Finset.insert_comm, hl', hl]⟩
    rw [mem_insert, not_or]
    exact ⟨Ne.symm hv'.1, hmem (hd0 hd) hdf⟩
  · have h1 := hd0 hd
    have h2 := hd0 hd'
    have e' : d - 1 = d' - 1 := e
    omega
  · obtain ⟨hbn, hbl⟩ := hb
    rw [mem_insert, not_or] at hbn
    have hbf : b + 1 ∉ f := fun h => hbn.2 (mem_image.2 ⟨b + 1, mem_erase.2 ⟨by omega, h⟩, rfl⟩)
    refine ⟨hbf, ?_⟩
    rw [hf]
    change (if _ then none else _) = some y
    rw [hins (by omega), Nat.add_sub_cancel, if_neg (not_or.2 ⟨insert_ne_empty _ _, by
      rw [mem_insert, not_or]; exact ⟨Ne.symm hbn.1, hv⟩⟩), Finset.insert_comm, hbl, hl]
  · have hd' := hd0 hd
    obtain ⟨hdf, hdl⟩ := id hd
    rw [hf] at hdl
    obtain ⟨-, hv', -, -⟩ := label_endCone_eq hdl
    rw [hins hd', mem_insert, not_or] at hv'
    have htop : (M.endCone v κ).IsTop (insert d f) :=
      ⟨y, hdl, by rw [card_insert_of_notMem hdf]; omega⟩
    have horient : (M.endCone v κ).orient (insert d f) = κ *
        M.orient (insert v (((insert d f).erase 0).image (· - 1))) *
        shuffleSign (((insert d f).erase 0).image (· - 1)) {v} *
        (-1) ^ ((insert d f).erase 0).card := if_pos htop
    have hsh : shuffleSign f {d} = shuffleSign ((f.erase 0).image (· - 1)) {d - 1} := by
      conv_lhs => rw [← insert_erase h0]
      rw [shuffleSign_insert_left (notMem_erase 0 f),
        show shuffleSign {0} {d} = 1 by simp [shuffleSign, filter_singleton], mul_one]
      conv_lhs => rw [show f.erase 0 = ((f.erase 0).image (· - 1)).image (· + 1) from by
        rw [image_image]
        conv_lhs => rw [← image_id (s := f.erase 0)]
        exact image_congr fun w hw => by
          have := (mem_erase.1 (mem_coe.1 hw)).1
          simp only [id, Function.comp_apply]
          omega,
        show ({d} : Finset ℕ) = ({d - 1} : Finset ℕ).image (· + 1) by
          rw [image_singleton, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hd')],
        shuffleSign_image_of_strictMono (fun p q h => show p + 1 < q + 1 by omega)]
    rw [eq_inv_mul_iff_mul_eq, cofaceSign_eq, cofaceSign_eq, horient, hins hd',
      erase_insert_of_ne hd', card_insert_of_notMem (fun h => hdf (mem_of_mem_erase h)),
      shuffleSign_insert_left (hmem hd' hdf), shuffleSign_insert_left hv, hsh,
      Finset.insert_comm, shuffleSign_singleton_swap hv'.1]
    simp only [mul_neg, neg_mul, neg_neg]
    ac_rfl

/-- A simplex at the apex of a cone over a closed end has two cofaces. -/
theorem hasTwoCofaces_endCone (hM : M.IsClosedFacets) (hf : (M.endCone v κ).label f = some y)
    (hfc : f.card + (c + 1) = y.1) (h0 : 0 ∈ f) : (M.endCone v κ).HasTwoCofaces f := by
  obtain ⟨-, -, hl, hcard⟩ := label_endCone_eq hf
  refine (sameCofaces_endCone hf hfc h0).hasTwoCofaces (hM _ y hl ?_)
  have := card_erase_add_one h0
  omega

/-- The stratum of dimension zero of a cone at an end is its apex. -/
theorem hasOnePoint_endCone (hv : M.label {v} = some y) (hy : (y.1 : ℕ) = c + 1) :
    (M.endCone v κ).HasOnePoint y := by
  refine ⟨0, fun d => ⟨fun h => ?_, ?_⟩⟩
  · by_contra hd
    obtain ⟨-, -, hl, hcard⟩ := label_endCone_eq h
    have := M.card_le hl
    rw [hcard, erase_eq_of_notMem (by simpa using Ne.symm hd), card_singleton] at this
    omega
  · rintro rfl
    change (if ({0} : Finset ℕ) = ∅ ∨ v ∈ (({0} : Finset ℕ).erase 0).image (· - 1) then none
      else M.label (insert v ((({0} : Finset ℕ).erase 0).image (· - 1)))) = some y
    rw [erase_singleton, image_empty, if_neg (by simp), insert_empty_eq, hv]

end EndCone

variable {K : StratifiedComplex L c} {v : ℕ} {x : Σ i, L i}

/-- The cofaces of a vertex are the points of its stratum in its link. -/
theorem label_link_singleton_iff (hv : K.label {v} = some x) (a : ℕ) :
    (K.link v).label {a} = some x ↔ K.IsCoface {v} a := by
  change (if v ∈ ({a} : Finset ℕ) ∨ ({a} : Finset ℕ) = ∅ then none
    else K.label (insert v {a})) = some x ↔ _
  rcases eq_or_ne a v with rfl | ha
  · simp [IsCoface]
  · rw [if_neg (by simpa using Ne.symm ha)]
    simp [IsCoface, hv, ha, Finset.pair_comm v a]

/-- A vertex with two points of its stratum in its link has two cofaces. -/
theorem HasTwoPoints.hasTwoCofaces (hv : K.label {v} = some x) (hx : (x.1 : ℕ) = c + 1)
    (h : (K.link v).HasTwoPoints x) : K.HasTwoCofaces {v} := by
  obtain ⟨a, b, hab, hall, hneg⟩ := h
  have hsign : ∀ d, K.IsCoface {v} d → K.cofaceSign {v} d = -(K.link v).orient {d} := fun d hd => by
    have hdv : d ≠ v := fun e => hd.1 (mem_singleton.2 e)
    have htop : (K.link v).IsTop {d} :=
      ⟨x, (label_link_singleton_iff hv d).2 hd, by rw [card_singleton]; omega⟩
    rw [cofaceSign_eq, orient_link htop, Finset.pair_comm v d, shuffleSign_singleton_swap hdv,
      mul_neg, neg_neg]
  refine ⟨a, b, hab, fun d => (label_link_singleton_iff hv d).symm.trans (hall d), ?_⟩
  rw [hsign a ((label_link_singleton_iff hv a).1 ((hall a).2 (.inl rfl))),
    hsign b ((label_link_singleton_iff hv b).1 ((hall b).2 (.inr rfl))), hneg]

/-- A vertex with one point of its stratum in its link has one coface. -/
theorem HasOnePoint.hasOneCoface (hv : K.label {v} = some x) (h : (K.link v).HasOnePoint x) :
    K.HasOneCoface {v} := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun d => (label_link_singleton_iff hv d).symm.trans (ha d)⟩

/-- The simplices of codimension one at a vertex have two cofaces if the model of its link has. -/
theorem hasTwoCofaces_of_iso_link {o : ℤˣ} {S : StratifiedComplex L (x.1 + 1)}
    (hS : S.IsClosedFacets) (hv : K.label {v} = some x)
    (e : Iso (K.link v) (StratifiedComplex.joinSphere (c + 1) x o S)) {f : Finset ℕ}
    {y : Σ i, L i} (hf : K.label f = some y) (hfc : f.card + c = y.1) (hvf : v ∈ f) :
    K.HasTwoCofaces f := by
  by_cases hne : (f.erase v).Nonempty
  · refine (sameCofaces_link hf hvf hfc hne).hasTwoCofaces
      ((hS.joinSphere (c + 1) x o).of_iso e _ y ?_ ?_)
    · change (if v ∈ f.erase v ∨ f.erase v = ∅ then none else K.label (insert v (f.erase v))) = _
      rw [if_neg (not_or.2 ⟨notMem_erase v f, hne.ne_empty⟩), insert_erase hvf, hf]
    · have := card_erase_add_one hvf
      omega
  · obtain rfl : f = {v} :=
      ((erase_eq_empty_iff _ _).1 (not_nonempty_iff_eq_empty.1 hne)).resolve_left
      (ne_empty_of_mem hvf)
    obtain rfl : x = y := Option.some_inj.1 (hv.symm.trans hf)
    rw [card_singleton] at hfc
    exact HasTwoPoints.hasTwoCofaces hv (by omega)
      ((hasTwoPoints_joinSphere o S (by omega)).of_iso e (by omega))

/-- A complex with a simplex of codimension one at a vertex modelled on adjacency maps with
closed spheres has two cofaces there. -/
theorem hasTwoCofaces_of_isModelledAt {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    (hS : ∀ (i : Fin n) (y : L i.castSucc) (ε : ℤˣ), c ≤ (i : ℕ) →
      ∀ S : StratifiedComplex L (i + 1), Class.mk S = adj i y ε → S.IsClosedFacets)
    (hv : IsModelledAt adj K v) {f : Finset ℕ} {y : Σ i, L i} (hf : K.label f = some y)
    (hfc : f.card + c = y.1) (hvf : v ∈ f) : K.HasTwoCofaces f := by
  obtain ⟨x, o, hx, hc, ⟨-, -, ⟨e⟩⟩ | ⟨i, w, ε, S, hxw, hSc, -, -, -, ⟨e⟩⟩⟩ := hv
  · exact hasTwoCofaces_of_iso_link isClosedFacets_empty hx e hf hfc hvf
  · subst hxw
    exact hasTwoCofaces_of_iso_link (x := ⟨i.castSucc, w⟩)
      (hS i w ε (by simpa using hc) S hSc) hx e hf hfc hvf

/-- The simplices of codimension one of a complex modelled at every vertex have two cofaces with
opposite signs. -/
theorem isClosedFacets_of_isModelledAt {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    (hadj : ∀ (i : Fin n) (y : L i.castSucc) (ε : ℤˣ),
      ∃ S : StratifiedComplex L (i + 1), Class.mk S = adj i y ε ∧ IsDefectSphere adj (i := i) S) :
    ∀ {c : ℕ} (P : StratifiedComplex L c),
      (∀ v ∈ P.vertices, IsModelledAt adj P v) → P.IsClosedFacets := by
  intro c
  induction hk : n + 1 - c using Nat.strong_induction_on generalizing c with
  | _ k ih =>
    intro P hP f y hf hfc
    have hff : f ∈ P.faces := mem_faces.2 (by rw [hf]; rfl)
    obtain ⟨v, hvf⟩ := nonempty_of_mem_faces hff
    refine hasTwoCofaces_of_isModelledAt (fun i w ε hci S hS => ?_)
      (hP v (mem_vertices_of_mem hff hvf)) hf hfc hvf
    obtain ⟨S', hS', hmod, -⟩ := hadj i w ε
    obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hS.trans hS'.symm)
    exact (ih (n + 1 - ((i : ℕ) + 1)) (by have := i.isLt; omega) rfl S' hmod).of_iso e

end StratifiedComplex

end DefectTQFT

end
