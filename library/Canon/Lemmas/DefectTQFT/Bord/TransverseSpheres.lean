/-
The transverse spheres of surfaces and lines are decorated spheres.
-/
import Canon.DefectTQFT.Bord.Spheres
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres

/-!
# The spheres around surfaces and lines

The pair of points around a surface is a decorated sphere, and so is the circle around a line
whose walls separate the regions that it runs through.  Their reverses are by
`IsDefectSphere.reverse`.

## Main results

* `DefectTQFT.isDefectSphere_twoPointSphere`
* `DefectTQFT.isDefectSphere_circleSphere`
-/

open Finset
open DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace DefectTQFT

variable {L : Fin 4 → Type u}
  (adj : ∀ i : Fin 3, L i.castSucc → ℤˣ → StratifiedComplex.Class L (i + 1))

/-- The vertices of a finite set of numbers, split by parity. -/
theorem eq_union_parts (u : Finset ℕ) :
    u = (evenPart u).image (2 * ·) ∪ (oddPart u).image (2 * · + 1) := by
  refine (subset_of_parts subset_rfl subset_rfl).antisymm fun w hw => ?_
  simp only [evenPart, oddPart, mem_union, mem_image, mem_filter] at hw
  rcases hw with ⟨a, ⟨b, ⟨hb, hb'⟩, rfl⟩, rfl⟩ | ⟨a, ⟨b, ⟨hb, hb'⟩, rfl⟩, rfl⟩
  · rwa [show 2 * (b / 2) = b by omega]
  · rwa [show 2 * (b / 2) + 1 = b by omega]

/-- The two points of a plain `0`-sphere in a region. -/
theorem isSome_joinLabel_region (r : L 3) (u : Finset ℕ) :
    (joinLabel 3 ⟨3, r⟩ (empty L 4) u).isSome ↔ u = {0} ∨ u = {2} := by
  constructor
  · intro h
    simp only [joinLabel] at h
    split_ifs at h with h1 h2
    · simp at h
    · simp only [not_or, not_not] at h1
      have hE : evenPart u ⊂ range 2 := h1.2.1
      have hu := eq_union_parts u
      rw [h2, image_empty, union_empty] at hu
      have hne : evenPart u ≠ ∅ := fun h0 => h1.1 (by rw [hu, h0, image_empty])
      have hcases : ∀ E ∈ (range 2).powerset, E ≠ ∅ → E ≠ range 2 →
          E.image (2 * ·) = {0} ∨ E.image (2 * ·) = {2} := by decide
      rw [hu]
      exact hcases _ (mem_powerset.2 hE.1) hne hE.ne
    · simp [StratifiedComplex.empty] at h
  · rintro (rfl | rfl)
    · simp [joinLabel, show evenPart {0} = {0} by decide, show oddPart {0} = ∅ by decide,
        Finset.ssubset_iff_subset_ne]
      decide
    · simp [joinLabel, show evenPart {2} = {1} by decide, show oddPart {2} = ∅ by decide,
        Finset.ssubset_iff_subset_ne]
      decide

/-- The two points of the join of an empty sphere with the sphere around a surface. -/
theorem isSome_joinLabel_surface (y : L 2) (a b : L 3) (u : Finset ℕ) :
    (joinLabel 3 ⟨2, y⟩ (twoPointSphere a b) u).isSome ↔ u = {1} ∨ u = {3} := by
  constructor
  · intro h
    simp only [joinLabel] at h
    split_ifs at h with h1 h2
    · simp at h
    · simp only [not_or, not_not] at h1
      have hE : evenPart u ⊂ range 1 := h1.2.1
      have hu := eq_union_parts u
      rw [h2, image_empty, union_empty, show evenPart u = ∅ from
        (subset_singleton_iff.1 (by simpa using hE.1)).resolve_right (by simpa using hE.ne),
        image_empty] at hu
      exact absurd hu h1.1
    · simp only [not_or, not_not] at h1
      have hE : evenPart u ⊂ range 1 := h1.2.1
      have hu := eq_union_parts u
      rw [show evenPart u = ∅ from
        (subset_singleton_iff.1 (by simpa using hE.1)).resolve_right (by simpa using hE.ne),
        image_empty, empty_union] at hu
      simp only [twoPointSphere] at h
      split_ifs at h with ha hb
      · rw [hu, ha]; simp
      · rw [hu, hb]; simp
      · simp at h
  · rintro (rfl | rfl) <;> simp [joinLabel, evenPart, oddPart, twoPointSphere,
      Finset.filter_singleton,
      Finset.ssubset_iff_subset_ne]

/-- The sphere around a surface is a decorated sphere. -/
theorem isDefectSphere_twoPointSphere (a b : L 3) :
    IsDefectSphere adj (i := 2) (twoPointSphere a b) := by
  have hsome : ∀ s, ((twoPointSphere a b).label s).isSome ↔ s = {0} ∨ s = {1} := fun s => by
    simp only [twoPointSphere]
    split_ifs with h h' <;> simp_all
  refine ⟨fun v hv => ?_, 1, ?_⟩
  · rcases (hsome {v}).1 hv with h | h <;> obtain rfl := Finset.singleton_injective h
    · refine ⟨⟨3, a⟩, -1, by simp [twoPointSphere], le_rfl, Or.inl ⟨rfl, fun _ => by
        simp [twoPointSphere], equivalent_of_forall_label_eq_none (fun u => ?_) (fun u => ?_)⟩⟩
      · simp only [link]
        split_ifs with h
        · rfl
        · rw [not_or] at h
          by_contra hu
          rcases (hsome _).1 (Option.isSome_iff_ne_none.2 hu) with h' | h' <;>
            simpa [Finset.card_insert_of_notMem h.1, h.2] using congrArg Finset.card h'
      · simp only [joinSphere, joinLabel, StratifiedComplex.empty]
        split_ifs with h h'
        · rfl
        · simp only [not_or, not_not] at h
          refine absurd ?_ h.1
          rw [eq_union_parts u, h', show evenPart u = ∅ from
            (subset_singleton_iff.1 (by simpa using h.2.1.1)).resolve_right
              (by simpa using h.2.1.ne)]
          simp
        · rfl
    · refine ⟨⟨3, b⟩, 1, by simp [twoPointSphere], le_rfl, Or.inl ⟨rfl, fun _ => by
        simp [twoPointSphere], equivalent_of_forall_label_eq_none (fun u => ?_) (fun u => ?_)⟩⟩
      · simp only [link]
        split_ifs with h
        · rfl
        · rw [not_or] at h
          by_contra hu
          rcases (hsome _).1 (Option.isSome_iff_ne_none.2 hu) with h' | h' <;>
            simpa [Finset.card_insert_of_notMem h.1, h.2] using congrArg Finset.card h'
      · simp only [joinSphere, joinLabel, StratifiedComplex.empty]
        split_ifs with h h'
        · rfl
        · simp only [not_or, not_not] at h
          refine absurd ?_ h.1
          rw [eq_union_parts u, h', show evenPart u = ∅ from
            (subset_singleton_iff.1 (by simpa using h.2.1.1)).resolve_right
              (by simpa using h.2.1.ne)]
          simp
        · rfl
  · refine equivalent_of_twoPoints (a := 0) (b := 1) (a' := 0) (b' := 2) (by norm_num)
      (by norm_num) (fun s => by simpa [underlying] using hsome s)
      (isSome_joinLabel_region (L := bulkLabels 3) _) ?_ ?_ ?_ ?_
    all_goals simp [underlying, joinSphere, joinLabel, topOrient, twoPointSphere, evenPart,
      oddPart, shuffleSign, Finset.filter_singleton, Finset.ssubset_iff_subset_ne]
    all_goals decide

section Circle

variable {n : ℕ} (wall : Fin n → L 2 × ℤˣ) (region : ℕ → L 3)

theorem three_le_circleSize (n : ℕ) : 3 ≤ circleSize n := by
  simp only [circleSize]; omega

/-- The vertices of the circle. -/
theorem circleLabel_singleton {v : ℕ} (hv : v < circleSize n) :
    circleLabel wall region {v} = some (circleVertexLabel wall region v) := by
  have h := three_le_circleSize n
  rw [circleLabel, if_neg, if_pos ⟨card_singleton v, by simpa using hv⟩, sup_singleton, id]
  intro h'
  have := congrArg Finset.card h'
  rw [card_singleton, card_pair (by omega)] at this
  omega

/-- The edges of the circle. -/
theorem circleLabel_edge {i : ℕ} (hi : i < circleSize n) :
    circleLabel wall region {i, (i + 1) % circleSize n} = some ⟨3, region (i / 3)⟩ := by
  have h := three_le_circleSize n
  rcases lt_or_ge (i + 1) (circleSize n) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt, circleLabel, if_neg, if_neg, if_pos]
    · congr 2; simp
    · refine ⟨card_pair (by omega), ?_, by simp⟩
      intro a ha; simp at ha ⊢; omega
    · rintro ⟨hc, -⟩
      rw [card_pair (by omega)] at hc
      omega
    · intro h'
      have h1 : i ∈ ({0, circleSize n - 1} : Finset ℕ) := by rw [← h']; simp
      have h2 : i + 1 ∈ ({0, circleSize n - 1} : Finset ℕ) := by rw [← h']; simp
      simp at h1 h2; omega
  · rw [show i + 1 = circleSize n by omega, Nat.mod_self, show i = circleSize n - 1 by omega,
      circleLabel, if_pos (pair_comm _ _)]

/-- The simplices of the circle. -/
theorem isSome_circleLabel (s : Finset ℕ) :
    (circleLabel wall region s).isSome ↔
      ∃ i < circleSize n, s = {i} ∨ s = {i, (i + 1) % circleSize n} := by
  have h := three_le_circleSize n
  constructor
  · intro hs
    simp only [circleLabel] at hs
    split_ifs at hs with h1 h2 h3
    · refine ⟨circleSize n - 1, by omega, Or.inr ?_⟩
      rw [show circleSize n - 1 + 1 = circleSize n by omega, Nat.mod_self, h1, pair_comm]
    · obtain ⟨a, rfl⟩ := card_eq_one.1 h2.1
      exact ⟨a, by simpa using h2.2, Or.inl rfl⟩
    · obtain ⟨hc, hsub, he⟩ := h3
      have hmem : s.sup id ∈ s := by
        rw [show s.sup id = s.sup' (card_pos.1 (by omega)) id from (sup'_eq_sup _ _).symm]
        obtain ⟨a, ha, ha'⟩ := exists_mem_eq_sup' (card_pos.1 (by omega : 0 < s.card)) id
        rw [ha']; exact ha
      generalize s.sup id = M at he hmem
      have hlt : M < circleSize n := by simpa using hsub hmem
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp [he] at hc
      · refine ⟨M - 1, by omega, Or.inr ?_⟩
        rw [show M - 1 + 1 = M by omega, Nat.mod_eq_of_lt hlt]
        exact he
    · simp at hs
  · rintro ⟨i, hi, rfl | rfl⟩
    · simp [circleLabel_singleton wall region hi]
    · simp [circleLabel_edge wall region hi]

/-- The signs of the edges of the circle. -/
theorem orient_circleSphere_edge {i : ℕ} (hi : i < circleSize n) :
    (circleSphere wall region).orient {i, (i + 1) % circleSize n} =
      if i < (i + 1) % circleSize n then 1 else -1 := by
  have h := three_le_circleSize n
  rcases lt_or_ge (i + 1) (circleSize n) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt, if_pos (Nat.lt_succ_self i)]
    simp only [circleSphere, topOrient]
    split_ifs with h1 h2 h3
    · have m1 : i ∈ ({0, circleSize n - 1} : Finset ℕ) := by rw [← h2]; simp
      have m2 : i + 1 ∈ ({0, circleSize n - 1} : Finset ℕ) := by rw [← h2]; simp
      simp at m1 m2; omega
    · rw [card_pair (by omega)] at h3; omega
    · rfl
    · rfl
  · rw [show i + 1 = circleSize n by omega, Nat.mod_self, if_neg (Nat.not_lt_zero i)]
    have he : ({i, 0} : Finset ℕ) = {0, circleSize n - 1} := by
      rw [pair_comm, show i = circleSize n - 1 by omega]
    simp only [circleSphere, topOrient]
    rw [if_pos ⟨_, by rw [he, circleLabel, if_pos rfl], by rw [card_pair (by omega)]; rfl⟩,
      if_pos he]

theorem isTop_circleSphere_wall {v : ℕ} (hv : v < circleSize n) (h : v / 3 < n ∧ v % 3 = 0) :
    (circleSphere wall region).orient {v} = (wall ⟨v / 3, h.1⟩).2 := by
  simp only [circleSphere, topOrient]
  rw [if_pos ⟨⟨2, (wall ⟨v / 3, h.1⟩).1⟩,
    by rw [circleLabel_singleton wall region hv, circleVertexLabel, dif_pos h],
    by simp⟩, if_neg, if_pos (card_singleton v)]
  · simp [circleVertexSign, h]
  · intro h'
    have := congrArg Finset.card h'
    rw [card_singleton, card_pair (by have := three_le_circleSize n; omega)] at this
    omega

variable {wall region}

/-- The link of a vertex of the circle: the next vertex with negative and the previous one with
positive sign. -/
theorem link_circleSphere {v : ℕ} (hv : v < circleSize n) :
    (∀ u, (((circleSphere wall region).link v).label u).isSome ↔
        u = {(v + 1) % circleSize n} ∨ u = {(v + circleSize n - 1) % circleSize n}) ∧
      (v + 1) % circleSize n ≠ (v + circleSize n - 1) % circleSize n ∧
      ((circleSphere wall region).link v).label {(v + 1) % circleSize n} =
        some ⟨3, region (v / 3)⟩ ∧
      ((circleSphere wall region).link v).label {(v + circleSize n - 1) % circleSize n} =
        some ⟨3, region ((v + circleSize n - 1) % circleSize n / 3)⟩ ∧
      ((circleSphere wall region).link v).orient {(v + 1) % circleSize n} = -1 ∧
      ((circleSphere wall region).link v).orient {(v + circleSize n - 1) % circleSize n} = 1 := by
  have h := three_le_circleSize n
  set a := (v + 1) % circleSize n with ha
  set b := (v + circleSize n - 1) % circleSize n with hb
  have ha' : a < circleSize n := Nat.mod_lt _ (by omega)
  have hb' : b < circleSize n := Nat.mod_lt _ (by omega)
  have ha2 : a = if v + 1 < circleSize n then v + 1 else 0 := by
    split_ifs with h'
    · exact Nat.mod_eq_of_lt h'
    · rw [ha, show v + 1 = circleSize n by omega, Nat.mod_self]
  have hb2 : b = if v = 0 then circleSize n - 1 else v - 1 := by
    split_ifs with h'
    · rw [hb, h', Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [hb, show v + circleSize n - 1 = v - 1 + circleSize n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hab : a ≠ b := by rw [ha2, hb2]; split_ifs <;> omega
  have hva : v ≠ a := by rw [ha2]; split_ifs <;> omega
  have hvb : v ≠ b := by rw [hb2]; split_ifs <;> omega
  have hbn : (b + 1) % circleSize n = v := by
    rw [hb2]
    split_ifs with h'
    · rw [show circleSize n - 1 + 1 = circleSize n by omega, Nat.mod_self, h']
    · rw [show v - 1 + 1 = v by omega, Nat.mod_eq_of_lt hv]
  have hla : ((circleSphere wall region).link v).label {a} = some ⟨3, region (v / 3)⟩ := by
    simp only [link, mem_singleton, hva, singleton_ne_empty, or_self, if_false]
    exact circleLabel_edge wall region hv
  have hlb : ((circleSphere wall region).link v).label {b} = some ⟨3, region (b / 3)⟩ := by
    simp only [link, mem_singleton, hvb, singleton_ne_empty, or_self, if_false]
    rw [pair_comm]
    conv_lhs => rw [← hbn]
    exact circleLabel_edge wall region hb'
  refine ⟨fun u => ⟨fun hu => ?_, ?_⟩, hab, hla, hlb, ?_, ?_⟩
  · simp only [link] at hu
    split_ifs at hu with h'
    · simp at hu
    rw [not_or] at h'
    obtain ⟨i, hi, hs | hs⟩ := (isSome_circleLabel wall region _).1 hu
    · exact absurd (congrArg Finset.card hs) (by
        rw [card_insert_of_notMem h'.1, card_singleton]
        simpa using h'.2)
    · have hu' : u = ({i, (i + 1) % circleSize n} : Finset ℕ).erase v := by
        rw [← hs, erase_insert h'.1]
      have hvm : v ∈ ({i, (i + 1) % circleSize n} : Finset ℕ) := hs ▸ mem_insert_self v u
      simp only [mem_insert, mem_singleton] at hvm
      rcases hvm with rfl | hvm
      · left
        rw [hu', erase_insert]
        simp only [mem_singleton]
        exact hva
      · right
        have hib : i = b := by
          rw [hb2]
          rcases lt_or_ge (i + 1) (circleSize n) with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt] at hvm
            split_ifs <;> omega
          · rw [show i + 1 = circleSize n by omega, Nat.mod_self] at hvm
            split_ifs <;> omega
        subst hib
        rw [hu', hbn, pair_comm, erase_insert]
        simpa using hvb
  · rintro (rfl | rfl)
    · simp [hla]
    · simp [hlb]
  · simp only [link, topOrient] at hla ⊢
    rw [if_pos ⟨_, hla, by simp⟩, orient_circleSphere_edge wall region hv]
    simp only [shuffleSign, singleton_product_singleton, filter_singleton, ← ha]
    split_ifs <;> simp
  · simp only [link, topOrient] at hlb ⊢
    rw [if_pos ⟨_, hlb, by simp⟩, pair_comm]
    conv_lhs => arg 1; rw [← hbn]
    rw [orient_circleSphere_edge wall region hb', hbn]
    simp only [shuffleSign, singleton_product_singleton, filter_singleton]
    split_ifs <;> simp <;> omega

/-- The circle around a line is a decorated sphere when every wall has the regions before and
after it on its sides, a positive wall the first on the source side. -/
theorem isDefectSphere_circleSphere (src tgt : L 2 → L 3)
    (hadj : ∀ y : L 2, adj 2 y 1 = Class.mk (twoPointSphere (src y) (tgt y)))
    (hside : ∀ i : Fin n,
      region ((i + n - 1) % n) =
          (if (wall i).2 = 1 then src (wall i).1 else tgt (wall i).1) ∧
        region i = (if (wall i).2 = 1 then tgt (wall i).1 else src (wall i).1)) :
    IsDefectSphere adj (i := 1) (circleSphere wall region) := by
  refine ⟨fun v hv => ?_, 1, ?_⟩
  · obtain ⟨i, hi, hvi | hvi⟩ := (isSome_circleLabel wall region {v}).1 hv
    swap
    · have hc := congrArg Finset.card hvi
      rw [card_singleton, card_pair] at hc
      · omega
      · rcases lt_or_ge (i + 1) (circleSize n) with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · rw [show i + 1 = circleSize n by omega, Nat.mod_self]
          have := three_le_circleSize n; omega
    obtain rfl := singleton_injective hvi
    obtain ⟨hsome, hab, hla, hlb, hoa, hob⟩ :=
      link_circleSphere (wall := wall) (region := region) hi
    have hsize : circleSize n = 3 * max n 1 := rfl
    have hlabel := circleLabel_singleton wall region hi
    by_cases hw : v / 3 < n ∧ v % 3 = 0
    · obtain ⟨hs1, hs2⟩ := hside ⟨v / 3, hw.1⟩
      simp only at hs1 hs2
      have hbefore : (v + circleSize n - 1) % circleSize n / 3 = (v / 3 + n - 1) % n := by
        rw [hsize, max_eq_left (by omega)]
        rcases Nat.eq_zero_or_pos v with rfl | hv0
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [show v + 3 * n - 1 = v - 1 + 3 * n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by rw [hsize] at hi; omega),
            show v / 3 + n - 1 = (v - 1) / 3 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      rw [hbefore] at hlb
      set y := (wall ⟨v / 3, hw.1⟩).1
      set o := (wall ⟨v / 3, hw.1⟩).2 with ho
      refine ⟨⟨2, y⟩, o, ?_, le_rfl, Or.inr ⟨2, y, 1, twoPointSphere (src y) (tgt y), rfl,
        (hadj y).symm, fun _ => ?_, fun _ => rfl, fun h => absurd h (by norm_num), ?_⟩⟩
      · exact hlabel.trans (by rw [circleVertexLabel, dif_pos hw])
      · rw [mul_one, isTop_circleSphere_wall wall region hi hw]
      · rcases Int.units_eq_one_or o with he | he
        · rw [he, if_pos rfl] at hs1 hs2
          refine equivalent_of_twoPoints hab (a' := 3) (b' := 1) (by norm_num) hsome
            (fun s => (isSome_joinLabel_surface y _ _ s).trans or_comm) ?_ ?_ ?_ ?_
          all_goals simp [hla, hlb, hoa, hob, hs1, hs2, he, joinSphere, joinLabel, topOrient,
            twoPointSphere, evenPart, oddPart, shuffleSign, Finset.filter_singleton,
            Finset.ssubset_iff_subset_ne]
        · rw [he, if_neg (by decide)] at hs1 hs2
          refine equivalent_of_twoPoints hab (a' := 1) (b' := 3) (by norm_num) hsome
            (isSome_joinLabel_surface y _ _) ?_ ?_ ?_ ?_
          all_goals simp [hla, hlb, hoa, hob, hs1, hs2, he, joinSphere, joinLabel, topOrient,
            twoPointSphere, evenPart, oddPart, shuffleSign, Finset.filter_singleton,
            Finset.ssubset_iff_subset_ne]
    · have hsame : (v + circleSize n - 1) % circleSize n / 3 = v / 3 := by
        rw [hsize]
        rcases Nat.eq_zero_or_pos v with rfl | hv0
        · have hn : n = 0 := by simpa using hw
          subst hn
          decide
        · have hv3 : v % 3 ≠ 0 := fun h0 => by
            rw [hsize] at hi
            exact hw ⟨by omega, h0⟩
          rw [show v + 3 * max n 1 - 1 = v - 1 + 3 * max n 1 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by rw [hsize] at hi; omega)]
          omega
      rw [hsame] at hlb
      refine ⟨⟨3, region (v / 3)⟩, 1, ?_, by simp, Or.inl ⟨rfl,
        fun h => absurd h (by simp), ?_⟩⟩
      · exact hlabel.trans (by rw [circleVertexLabel, dif_neg hw])
      · refine equivalent_of_twoPoints hab (a' := 0) (b' := 2) (by norm_num) hsome
          (isSome_joinLabel_region _) ?_ ?_ ?_ ?_
        all_goals simp [hla, hlb, hoa, hob, joinSphere, joinLabel, topOrient, evenPart, oddPart,
          shuffleSign, Finset.filter_singleton, Finset.ssubset_iff_subset_ne]
        all_goals decide
  · refine equivalent_of_circles (m := max n 1) (m' := 1) (by omega) one_pos (f := id)
      (f' := (2 * ·)) Function.injective_id (fun a b h => by simpa using h)
      (ℓ := ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩) rfl (fun s => ?_) (fun s => ?_) ?_ ?_ (fun i hi => ?_)
      (fun i hi => ?_)
    · simpa [underlying, circleSphere, circleSize] using isSome_circleLabel wall region s
    · simp only [joinSphere, joinLabel, StratifiedComplex.empty]
      constructor
      · intro h
        split_ifs at h with h1 h2
        · simp at h
        · simp only [not_or, not_not] at h1
          have hu := eq_union_parts s
          rw [h2, image_empty, union_empty] at hu
          have hne : evenPart s ≠ ∅ := fun h0 => h1.1 (by rw [hu, h0, image_empty])
          have hcases : ∀ E ∈ (range 3).powerset, E ≠ ∅ → E ≠ range 3 →
              ∃ i < 3, E.image (2 * ·) = {2 * i} ∨
                E.image (2 * ·) = {2 * i, 2 * ((i + 1) % 3)} := by decide
          rw [hu]
          simpa using hcases _ (mem_powerset.2 h1.2.1.1) hne h1.2.1.ne
        · simp at h
      · rintro ⟨i, hi, rfl | rfl⟩ <;> interval_cases i <;> simp <;> decide
    · intro s x hx
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      rfl
    · intro s x hx
      simp only [joinSphere, joinLabel, StratifiedComplex.empty] at hx
      split_ifs at hx with h1 h2
      exact (Option.some_inj.1 hx).symm
    · simp only [id, show 3 * max n 1 = circleSize n from rfl] at hi ⊢
      rw [← orient_circleSphere_edge wall region hi]
      simp only [underlying, topOrient]
      have hne : i ≠ (i + 1) % circleSize n := by
        have := three_le_circleSize n
        rcases lt_or_ge (i + 1) (circleSize n) with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · rw [show i + 1 = circleSize n by omega, Nat.mod_self]; omega
      rw [if_pos ⟨_, by rw [
        show (circleSphere wall region).label = circleLabel wall region from rfl,
        circleLabel_edge wall region hi]; rfl, by rw [card_pair hne]; rfl⟩]
    · interval_cases i <;> simp [joinSphere, joinLabel, topOrient, evenPart, oddPart, shuffleSign,
        Finset.filter_insert, Finset.filter_singleton, Finset.ssubset_iff_subset_ne] <;> decide

end Circle

end DefectTQFT

end
