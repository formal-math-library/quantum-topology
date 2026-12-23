import Canon.Lemmas.DefectTQFT.Bord.Retriangulation
import Canon.Lemmas.DefectTQFT.Orbifold.Dual
import Canon.Lemmas.DefectTQFT.Orbifold.FlagSigns
import Canon.Lemmas.DefectTQFT.Orbifold.Join
import Canon.Lemmas.DefectTQFT.Orbifold.Layers

/-!
# Links in decorated duals

The link of the barycentre of a face `s` in a decorated dual is, by a retriangulation, the join of
the link of `s`, plain in the stratum dual to `s`, with one transverse sphere that depends only
on the number of vertices of `s`: the dual of the proper faces of a simplex with as many vertices.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main definitions

* `DefectTQFT.OrbifoldLabels.lowerSphere`: the transverse sphere.
* `DefectTQFT.plainSign`: the signs on the facets of the link.

## Main results

* `DefectTQFT.OrbifoldLabels.exists_iso_natDual_link`: the isomorphism, with its formula.
-/

noncomputable section

open Finset Pachner

namespace DefectTQFT

universe u

/-- The place of `v` among the members of `s`. -/
def rankIn (s : Finset ℕ) (v : ℕ) : ℕ := (s.filter (· < v)).card

theorem rankIn_strictMonoOn (s : Finset ℕ) : StrictMonoOn (rankIn s) (s : Set ℕ) :=
  fun a ha b _ hab => card_lt_card <| ssubset_iff_of_subset
    (fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans hab⟩) |>.2
    ⟨a, mem_filter.2 ⟨ha, hab⟩, by simp⟩

theorem image_rankIn (s : Finset ℕ) : s.image (rankIn s) = range s.card := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (card_lt_card (filter_ssubset.2 ⟨v, hv, lt_irrefl v⟩))
  · rw [card_image_of_injOn (rankIn_strictMonoOn s).injOn, card_range]

/-- The faces properly inside the simplex on the first `p` numbers. -/
def properFaces (p : ℕ) : Set (Finset ℕ) := {t | t ⊂ range p}

/-- The place of the barycentre numbered `q` in the join over the face `s`: a face inside `s` at
the odd number of its renumbering, another at the mean of the even numbers of its other vertices. -/
def linkPlace (s : Finset ℕ) (q : ℕ) : ℕ → ℝ :=
  if Finset.equivBitIndices q ⊂ s then
    Pi.single (2 * Finset.equivBitIndices.symm ((Finset.equivBitIndices q).image (rankIn s)) + 1) 1
  else ((Finset.equivBitIndices q \ s).card : ℝ)⁻¹ •
    ∑ v ∈ Finset.equivBitIndices q \ s, Pi.single (2 * v) 1

/-- The sign of a facet `F` of the link of `s`, listed increasingly, in the stratum dual to `s`. -/
def plainSign (n c : ℕ) (σ : Finset ℕ → ℤˣ) (s F : Finset ℕ) : ℤˣ :=
  (-1) ^ (c * (n + s.card)) * (-1) ^ (s.card * (n + 1 + c + s.card)) *
    natSign σ (s.sort (· ≤ ·) ++ F.sort (· ≤ ·))

/-- The chain of faces with their cards, if it is as long as can be, grows one vertex at a time. -/
theorem isChain_grow {l : List (Finset ℕ)} {a : Finset ℕ} {b : ℕ}
    (hsub : (a :: l).Pairwise (· ⊂ ·)) (hb : ∀ t ∈ a :: l, t.card ≤ b)
    (hlen : b ≤ a.card + l.length) :
    List.IsChain (fun x y => x ⊆ y ∧ y.card = x.card + 1) (a :: l) ∧
      ((a :: l).getLast (List.cons_ne_nil _ _)).card = b := by
  induction l generalizing a with
  | nil =>
    have := hb a (List.mem_cons_self ..)
    simp only [List.length_nil, Nat.add_zero] at hlen
    exact ⟨List.isChain_singleton _, le_antisymm this hlen⟩
  | cons s l ih =>
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.1 hsub
    have hlt := card_lt_card (ha s (List.mem_cons_self ..))
    have hbound : s.card + l.length ≤ b := by
      have key : ∀ (l : List (Finset ℕ)) (s : Finset ℕ), (s :: l).Pairwise (· ⊂ ·) →
          (∀ t ∈ s :: l, t.card ≤ b) → s.card + l.length ≤ b := by
        intro l
        induction l with
        | nil => exact fun s _ h => h s (List.mem_cons_self ..)
        | cons r l ih' =>
          intro s hs h
          obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hs
          have := card_lt_card (h1 r (List.mem_cons_self ..))
          have := ih' r h2 fun t ht => h t (List.mem_cons_of_mem _ ht)
          simp only [List.length_cons]
          omega
      exact key l s hrest fun t ht => hb t (List.mem_cons_of_mem _ ht)
    rw [List.length_cons] at hlen
    obtain ⟨h1, h2⟩ := ih hrest (fun t ht => hb t (List.mem_cons_of_mem _ ht)) (by omega)
    exact ⟨List.isChain_cons_cons.2 ⟨⟨(ha s (List.mem_cons_self ..)).subset, by omega⟩, h1⟩,
      by rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact h2⟩

/-- The number of a face inside `s` after renumbering its vertices by their places. -/
def lowNumber (s : Finset ℕ) (q : ℕ) : ℕ :=
  Finset.equivBitIndices.symm ((Finset.equivBitIndices q).image (rankIn s))

/-- The numbers in `u` of sets inside `s`. -/
def lowPart (s u : Finset ℕ) : Finset ℕ := u.filter fun q => Finset.equivBitIndices q ⊂ s

/-- The numbers in `u` of the other sets. -/
def upPart (s u : Finset ℕ) : Finset ℕ := u.filter fun q => ¬Finset.equivBitIndices q ⊂ s

theorem equivBitIndices_lowNumber (s : Finset ℕ) (q : ℕ) :
    Finset.equivBitIndices (lowNumber s q) = (Finset.equivBitIndices q).image (rankIn s) :=
  Equiv.apply_symm_apply _ _

theorem lowNumber_injOn {s : Finset ℕ} {q q' : ℕ} (h : Finset.equivBitIndices q ⊆ s)
    (h' : Finset.equivBitIndices q' ⊆ s) (e : lowNumber s q = lowNumber s q') : q = q' := by
  have e' := congrArg Finset.equivBitIndices e
  rw [equivBitIndices_lowNumber, equivBitIndices_lowNumber] at e'
  have hinj := (rankIn_strictMonoOn s).injOn
  exact Finset.equivBitIndices.injective (subset_antisymm
    ((Pachner.image_subset_image_iff_of_injOn hinj (coe_subset.2 h) (coe_subset.2 h')).1 e'.subset)
    ((Pachner.image_subset_image_iff_of_injOn hinj (coe_subset.2 h') (coe_subset.2 h)).1 e'.ge))

/-- A subset of the places of `s` is the set of places of a subset of `s`. -/
theorem exists_image_rankIn {s t : Finset ℕ} (ht : t ⊆ range s.card) :
    ∃ r ⊆ s, r.image (rankIn s) = t := by
  refine ⟨s.filter (rankIn s · ∈ t), filter_subset _ _,
    subset_antisymm (image_subset_iff.2 fun x hx => (mem_filter.1 hx).2) fun x hx => ?_⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.1 (image_rankIn s ▸ ht hx)
  exact mem_image_of_mem _ (mem_filter.2 ⟨hv, hx⟩)

/-- The place of a face inside `s`, at an even number and at an odd one. -/
theorem linkPlace_low {s : Finset ℕ} {q : ℕ} (h : Finset.equivBitIndices q ⊂ s) :
    linkPlace s q = Pi.single (2 * lowNumber s q + 1) 1 :=
  if_pos h

theorem linkPlace_even (s : Finset ℕ) (q v : ℕ) :
    linkPlace s q (2 * v) = if ¬Finset.equivBitIndices q ⊂ s ∧ v ∈ Finset.equivBitIndices q \ s
      then ((Finset.equivBitIndices q \ s).card : ℝ)⁻¹ else 0 := by
  unfold linkPlace
  by_cases h : Finset.equivBitIndices q ⊂ s
  · rw [if_pos h, Pi.single_apply, if_neg (by omega), if_neg fun hh => hh.1 h]
  · rw [if_neg h, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have e : ∀ w ∈ Finset.equivBitIndices q \ s,
        (Pi.single (2 * w) (1 : ℝ) : ℕ → ℝ) (2 * v) = if v = w then 1 else 0 := fun w _ => by
      rw [Pi.single_apply]
      simp
    rw [sum_congr rfl e, sum_ite_eq]
    by_cases hv : v ∈ Finset.equivBitIndices q \ s
    · rw [if_pos hv, if_pos ⟨h, hv⟩, mul_one]
    · rw [if_neg hv, if_neg fun hh => hv hh.2, mul_zero]

theorem linkPlace_odd (s : Finset ℕ) (q a : ℕ) :
    linkPlace s q (2 * a + 1) =
      if Finset.equivBitIndices q ⊂ s ∧ lowNumber s q = a then 1 else 0 := by
  unfold linkPlace
  by_cases h : Finset.equivBitIndices q ⊂ s
  · rw [if_pos h, Pi.single_apply]
    refine if_congr ⟨fun e => ⟨h, show lowNumber s q = a by rw [lowNumber]; omega⟩, ?_⟩ rfl rfl
    rintro ⟨-, rfl⟩
    rfl
  · rw [if_neg h, Pi.smul_apply, Finset.sum_apply, if_neg fun hh => h hh.1,
      sum_eq_zero fun w _ => ?_, smul_zero]
    rw [Pi.single_apply, if_neg (by omega)]

/-- The weights at the numbers in `U`, read at their places. -/
def placeSum (s U : Finset ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ := ∑ q ∈ U, y q * linkPlace s q k

theorem placeSum_odd {s U : Finset ℕ} (y : ℕ → ℝ) (a : ℕ) :
    placeSum s U y (2 * a + 1) = ∑ q ∈ (lowPart s U).filter (lowNumber s · = a), y q := by
  rw [placeSum, lowPart, filter_filter, sum_filter]
  exact sum_congr rfl fun q _ => by rw [linkPlace_odd, mul_ite, mul_one, mul_zero]

theorem placeSum_even {s U : Finset ℕ} (hsU : ∀ q ∈ upPart s U, s ⊂ Finset.equivBitIndices q)
    (y : ℕ → ℝ) (v : ℕ) :
    placeSum s U y (2 * v) =
      layerSum ((upPart s U).image fun q => Finset.equivBitIndices q \ s)
        (fun r => y (Finset.equivBitIndices.symm (r ∪ s)) * (r.card : ℝ)⁻¹) v := by
  have hback : ∀ q ∈ upPart s U,
      Finset.equivBitIndices.symm (Finset.equivBitIndices q \ s ∪ s) = q := fun q hq => by
    rw [sdiff_union_of_subset (hsU q hq).subset, Equiv.symm_apply_apply]
  rw [placeSum, layerSum, sum_image fun q hq q' hq' e => ?_]
  · rw [← sum_filter_add_sum_filter_not U (fun q => Finset.equivBitIndices q ⊂ s),
      sum_eq_zero fun q hq => ?_, zero_add]
    · refine sum_congr rfl fun q hq => ?_
      rw [linkPlace_even, hback q hq]
      by_cases hv : v ∈ Finset.equivBitIndices q \ s
      · rw [if_pos ⟨(mem_filter.1 hq).2, hv⟩, if_pos hv]
      · rw [if_neg fun hh => hv hh.2, if_neg hv, mul_zero]
    · rw [linkPlace_even, if_neg fun hh => hh.1 (mem_filter.1 hq).2, mul_zero]
  · rw [← hback q hq, show Finset.equivBitIndices q \ s = Finset.equivBitIndices q' \ s from e,
      hback q' hq']

/-- The flag listing of an increasing family lists the new vertices of its last set once each. -/
theorem flagList_mono : ∀ {l : List (Finset ℕ)} {t : Finset ℕ}, (t :: l).Pairwise (· ⊆ ·) →
    (flagList t l).Nodup ∧ (flagList t l).toFinset = l.getLastD t \ t
  | [], t, _ => ⟨List.nodup_nil, by simp [flagList]⟩
  | r :: l, t, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨hnd, hset⟩ := flagList_mono h2
    have hlast : r ⊆ l.getLastD r := by
      rcases List.eq_nil_or_concat l with rfl | ⟨l', b, rfl⟩
      · simp
      · simp only [List.concat_eq_append, List.getLastD_concat]
        exact (List.pairwise_cons.1 h2).1 b (by simp)
    refine ⟨List.nodup_append.2 ⟨Finset.sort_nodup _ _, hnd, fun a ha b hb e => ?_⟩, ?_⟩
    · have hb' : b ∈ l.getLastD r \ r := hset ▸ List.mem_toFinset.2 hb
      exact (mem_sdiff.1 hb').2 (e ▸ (mem_sdiff.1 ((mem_sort _).1 ha)).1)
    · rw [flagList, List.toFinset_append, Finset.sort_toFinset, hset, List.getLastD_cons]
      have hrt : t ⊆ r := h1 r (List.mem_cons_self ..)
      ext x
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro (⟨hx, hx'⟩ | ⟨hx, hx'⟩)
        · exact ⟨hlast hx, hx'⟩
        · exact ⟨hx, fun hh => hx' (hrt hh)⟩
      · rintro ⟨hx, hx'⟩
        by_cases hxr : x ∈ r
        · exact Or.inl ⟨hxr, hx'⟩
        · exact Or.inr ⟨hx, hxr⟩

/-- A renaming increasing on the entries does not change the inversions. -/
theorem inversions_map {V W : Type*} [LinearOrder V] [LinearOrder W] {f : V → W} :
    ∀ {l : List V}, StrictMonoOn f {a | a ∈ l} →
    inversions (l.map f) = inversions l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, inversions, inversions,
      inversions_map (h.mono fun _ hb => List.mem_cons_of_mem a hb), List.countP_map]
    congr 1
    refine List.countP_congr fun b hb => ?_
    simp only [Function.comp_apply, decide_eq_true_eq]
    exact h.lt_iff_lt (List.mem_cons_of_mem a hb) (List.mem_cons_self ..)

namespace OrbifoldLabels

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)

open Classical in
/-- The index and label of a simplex of the transverse sphere. -/
def lowerLabel (p i : ℕ) (u : Finset ℕ) : Option (Σ i, D.Label i) :=
  if IsNatChain (properFaces p) u ∧ i + p ≤ n + 1 then
    some (A.stratum (dualCell (natChainOf u)).card 1)
  else none

/-- The sphere transverse to the dual of a simplex with `p` vertices, in a stratum of index `i`:
the dual of its proper faces, a stratum oriented by the listing that the flag gives. -/
def lowerSphere (p i : ℕ) : StratifiedComplex D.Label (i + 1) where
  label := A.lowerLabel p i
  label_empty := by
    rw [lowerLabel, if_neg]
    rintro ⟨⟨h, -⟩, -⟩
    exact not_nonempty_empty h
  finite_faces := by
    refine (((range p).powerset.image Finset.equivBitIndices.symm).powerset.finite_toSet).subset
      fun u hu => ?_
    simp only [Set.mem_ofPred_eq, lowerLabel] at hu
    split_ifs at hu with h
    · exact mem_powerset.2 fun x hx => mem_image.2 ⟨_, mem_powerset.2
        (h.1.2.1 _ (mem_image_of_mem _ hx)).1.subset, Equiv.symm_apply_apply _ x⟩
    · simp at hu
  isSome_of_subset u t hu htu ht := by
    simp only [lowerLabel] at hu ⊢
    split_ifs at hu with h
    · rw [if_pos ⟨h.1.mono htu ht, h.2⟩]
      simp
    · simp at hu
  card_le u x hx := by
    simp only [lowerLabel] at hx
    split_ifs at hx with h
    obtain rfl := Option.some.inj hx
    obtain ⟨hmem, -⟩ := dualCell_spec h.1.2.2 h.1.nonempty_chain
    have hp := card_lt_card (show dualCell (natChainOf u) ⊂ range p from (h.1.2.1 _ hmem).1)
    have hp0 := Finset.card_pos.2 (h.1.2.1 _ hmem).2
    have key := card_chain_add_card_le h.1.2.2 h.1.nonempty_chain (b := p - 1) fun s hs => by
      have := card_lt_card (show s ⊂ _ from (h.1.2.1 s hs).1)
      rw [card_range] at this
      omega
    rw [card_natChainOf] at key
    rw [card_range] at hp
    have := h.2
    unfold stratum
    split_ifs with h₁
    · simp only [Fin.val_succ]
      omega
    all_goals
      simp only [Fin.val_zero]
      omega
  orient := StratifiedComplex.topOrient (A.lowerLabel p i) (i + 1) fun u =>
    -((-1) ^ ((p + (dualCell (natChainOf u)).card) * (n + 1)) *
      (-1) ^ inversions (flagList ∅ ((u.sort (· ≤ ·)).map Finset.equivBitIndices ++ [range p])))
  orient_eq_one := StratifiedComplex.topOrient_eq_one _ _ _

/-- The index of the stratum dual to a simplex. -/
theorem stratum_fst_val {p : ℕ} (hp : 0 < p) (hpn : p ≤ n + 1) (ε : ℤˣ) :
    ((A.stratum p ε).1 : ℕ) = n + 1 - p := by
  unfold stratum
  split_ifs
  · simp only [Fin.val_succ]
    omega
  all_goals
    simp only [Fin.val_zero]
    omega

/-- Below the top dimension the label does not depend on the sign. -/
theorem stratum_eq {p : ℕ} (hpn : p ≤ n) (ε ε' : ℤˣ) : A.stratum p ε = A.stratum p ε' := by
  unfold stratum
  rw [dif_pos hpn, dif_pos hpn]

/-- A numbered set above `s` stands for a proper superset. -/
theorem ssubset_or_ssubset {K : Set (Finset ℕ)} {u : Finset ℕ} {v q : ℕ}
    (h : IsNatChain K (insert v u)) (hq : q ∈ u) (hv : v ∉ u) :
    Finset.equivBitIndices q ⊂ Finset.equivBitIndices v ∨
      Finset.equivBitIndices v ⊂ Finset.equivBitIndices q := by
  have hne : Finset.equivBitIndices q ≠ Finset.equivBitIndices v :=
    fun e => hv (Finset.equivBitIndices.injective e ▸ hq)
  refine (h.2.2 (mem_image_of_mem _ (mem_insert_of_mem hq))
    (mem_image_of_mem _ (mem_insert_self v u)) hne).imp
      (fun hs => hs.ssubset_of_ne hne) fun hs => hs.ssubset_of_ne hne.symm

section Link

variable {c : ℕ} {K : Set (Finset ℕ)} (hK : IsFiniteComplex K) (σ : Finset ℕ → ℤˣ)
  {s : Finset ℕ}

/-- The conditions on a simplex `u` of the link of the barycentre of `s`. -/
def IsLinkChain (n c : ℕ) (K : Set (Finset ℕ)) (s u : Finset ℕ) : Prop :=
  Finset.equivBitIndices.symm s ∉ u ∧ u.Nonempty ∧
    IsNatChain K (insert (Finset.equivBitIndices.symm s) u) ∧
    ∀ t ∈ natChainOf (insert (Finset.equivBitIndices.symm s) u), t.card + c ≤ n + 1

/-- The least set of a simplex of the link. -/
def linkCell (s u : Finset ℕ) : Finset ℕ :=
  dualCell (natChainOf (insert (Finset.equivBitIndices.symm s) u))

theorem natChainOf_insert (u : Finset ℕ) :
    natChainOf (insert (Finset.equivBitIndices.symm s) u) = insert s (natChainOf u) := by
  rw [natChainOf, image_insert, Equiv.apply_symm_apply]
  rfl

open Classical in
theorem label_natDual_link (u : Finset ℕ) :
    ((A.natDual c K hK (natSign σ)).link (Finset.equivBitIndices.symm s)).label u =
      if IsLinkChain n c K s u then
        some (A.stratum (linkCell s u).card (natSign σ ((linkCell s u).sort (· ≤ ·))))
      else none := by
  change (if _ ∈ u ∨ u = ∅ then none else A.natLabel c K (natSign σ) _) = _
  by_cases h : Finset.equivBitIndices.symm s ∈ u ∨ u = ∅
  · rw [if_pos h, if_neg fun hu => h.elim hu.1 hu.2.1.ne_empty]
  rw [if_neg h]
  rw [not_or] at h
  unfold natLabel
  by_cases hu : IsNatChain K (insert (Finset.equivBitIndices.symm s) u) ∧
      ∀ t ∈ natChainOf (insert (Finset.equivBitIndices.symm s) u), t.card + c ≤ n + 1
  · rw [if_pos hu, if_pos ⟨h.1, nonempty_iff_ne_empty.2 h.2, hu⟩]
    rfl
  · rw [if_neg hu, if_neg fun hh => hu hh.2.2]

namespace IsLinkChain

variable {hK} {u : Finset ℕ} (h : IsLinkChain n c K s u)
include h

theorem ssubset {q : ℕ} (hq : q ∈ upPart s u) : s ⊂ Finset.equivBitIndices q := by
  obtain ⟨hq, hn⟩ := mem_filter.1 hq
  have := (ssubset_or_ssubset h.2.2.1 hq h.1)
  rw [Equiv.apply_symm_apply] at this
  exact this.resolve_left hn

theorem mem_face {q : ℕ} (hq : q ∈ u) :
    Finset.equivBitIndices q ∈ K ∧ (Finset.equivBitIndices q).Nonempty ∧
      (Finset.equivBitIndices q).card + c ≤ n + 1 :=
  have hm := mem_image_of_mem Finset.equivBitIndices (mem_insert_of_mem hq :
    q ∈ insert (Finset.equivBitIndices.symm s) u)
  ⟨(h.2.2.1.2.1 _ hm).1, (h.2.2.1.2.1 _ hm).2, h.2.2.2 _ hm⟩

/-- The chain of the parts outside `s`. -/
theorem isChain_sdiff :
    IsChain (· ⊆ ·)
      (((upPart s u).image fun q => Finset.equivBitIndices q \ s : Finset (Finset ℕ)) :
        Set (Finset ℕ)) := by
  rw [coe_image]
  intro a ha b hb hab
  obtain ⟨q, hq, rfl⟩ := ha
  obtain ⟨q', hq', rfl⟩ := hb
  exact (h.2.2.1.2.2 (mem_coe.2 (mem_image_of_mem _ (mem_insert_of_mem (mem_filter.1 hq).1)))
    (mem_coe.2 (mem_image_of_mem _ (mem_insert_of_mem (mem_filter.1 hq').1)))
    fun e => hab (congrArg (· \ s) e)).imp (fun hs => sdiff_subset_sdiff hs subset_rfl)
      fun hs => sdiff_subset_sdiff hs subset_rfl

/-- The images of the faces inside `s` form a chain of proper faces. -/
theorem isNatChain_low (hne : (lowPart s u).Nonempty) :
    IsNatChain (properFaces s.card) ((lowPart s u).image (lowNumber s)) := by
  have e : natChainOf ((lowPart s u).image (lowNumber s)) =
      (natChainOf (lowPart s u)).image (Finset.image (rankIn s)) := by
    simp only [natChainOf, image_image]
    exact image_congr fun q _ => equivBitIndices_lowNumber s q
  refine ⟨hne.image _, ?_, ?_⟩
  · rw [e]
    intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_image.1 ht
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    obtain ⟨hq, hlow⟩ := mem_filter.1 hq
    refine ⟨?_, (h.mem_face hq).2.1.image _⟩
    refine Finset.ssubset_iff_subset_ne.2 ⟨image_rankIn s ▸ image_subset_image hlow.subset,
      fun he => ?_⟩
    have := congrArg Finset.card he
    rw [card_range, card_image_of_injOn
      ((rankIn_strictMonoOn s).injOn.mono (coe_subset.2 hlow.subset))] at this
    exact (card_lt_card hlow).ne this
  · rw [e, coe_image]
    exact IsChain.image_of_map_rel _ _ _ (fun a b hab => image_subset_image hab)
      (h.2.2.1.2.2.mono (coe_subset.2 (image_subset_image
        ((filter_subset _ _).trans (subset_insert _ _)))))

/-- The sets inside `s` form a chain. -/
theorem isChain_low : IsChain (· ⊆ ·) (natChainOf (lowPart s u) : Set (Finset ℕ)) :=
  h.2.2.1.2.2.mono (coe_subset.2 (image_subset_image
    ((filter_subset _ _).trans (subset_insert _ _))))

/-- The least set: `s` without lower members, the least of these otherwise. -/
theorem linkCell_eq : (lowPart s u = ∅ ∧ linkCell s u = s) ∨
    ((lowPart s u).Nonempty ∧ linkCell s u = dualCell (natChainOf (lowPart s u)) ∧
      linkCell s u ⊂ s) := by
  obtain ⟨hmem, hle⟩ := dualCell_spec h.2.2.1.2.2 h.2.2.1.nonempty_chain
  rcases (lowPart s u).eq_empty_or_nonempty with he | hne
  · refine Or.inl ⟨he, ?_⟩
    have hle' := hle s (by rw [natChainOf_insert]; exact mem_insert_self _ _)
    rw [natChainOf_insert] at hmem
    rcases mem_insert.1 hmem with hm | hm
    · rwa [linkCell, natChainOf_insert]
    · obtain ⟨q, hq, e⟩ := mem_image.1 hm
      rw [linkCell, natChainOf_insert]
      refine le_antisymm (by rwa [natChainOf_insert] at hle') (e ▸ (h.ssubset
        (mem_filter.2 ⟨hq, fun hh => ?_⟩)).subset)
      exact notMem_empty q (he ▸ (mem_filter.2 ⟨hq, hh⟩ : q ∈ lowPart s u))
  · refine Or.inr ⟨hne, ?_⟩
    obtain ⟨hmem', hle''⟩ := dualCell_spec h.isChain_low
      (show (natChainOf (lowPart s u)).Nonempty from hne.image _)
    obtain ⟨q, hq, e⟩ := mem_image.1 hmem'
    have hlow : dualCell (natChainOf (lowPart s u)) ⊂ s := e ▸ (mem_filter.1 hq).2
    have heq : linkCell s u = dualCell (natChainOf (lowPart s u)) := by
      refine le_antisymm (hle _ (image_subset_image
        ((filter_subset _ _).trans (subset_insert _ _)) hmem')) ?_
      rw [natChainOf_insert] at hmem
      rw [linkCell, natChainOf_insert]
      rcases mem_insert.1 hmem with hm | hm
      · exact hlow.subset.trans hm.ge
      · obtain ⟨q', hq', e'⟩ := mem_image.1 hm
        by_cases hl : Finset.equivBitIndices q' ⊂ s
        · exact e' ▸ hle'' _ (mem_image_of_mem _ (mem_filter.2 ⟨hq', hl⟩))
        · exact e' ▸ hlow.subset.trans (h.ssubset (mem_filter.2 ⟨hq', hl⟩)).subset
    exact ⟨heq, heq ▸ hlow⟩

/-- The simplex of the join to which a simplex of the link goes has these parts and label. -/
theorem image_data (hcard : s.card + c ≤ n + 1) (hpos : s.Nonempty) {x : Σ i, D.Label i}
    (hx : x = A.stratum s.card (natSign σ (s.sort (· ≤ ·))))
    {w : Finset ℕ} (hw : w = ((lowPart s u).image (lowNumber s)).image (2 * · + 1) ∪
      ((upPart s u).biUnion fun q => Finset.equivBitIndices q \ s).image (2 * ·)) :
    StratifiedComplex.oddPart w = (lowPart s u).image (lowNumber s) ∧
    StratifiedComplex.evenPart w = ((upPart s u).biUnion fun q => Finset.equivBitIndices q \ s) ∧
    StratifiedComplex.joinPlainLabel (c + 1) x (link K s) (A.lowerSphere s.card x.1) w =
      some (A.stratum (linkCell s u).card (natSign σ ((linkCell s u).sort (· ≤ ·)))) := by
  have hodd : StratifiedComplex.oddPart w = (lowPart s u).image (lowNumber s) := by
    ext a
    simp only [StratifiedComplex.oddPart, hw, mem_image, mem_filter, mem_union]
    constructor
    · rintro ⟨b, ⟨⟨a', ha', rfl⟩ | ⟨v, -, rfl⟩, hb⟩, rfl⟩
      · rwa [show (2 * a' + 1) / 2 = a' by omega]
      · omega
    · exact fun ha => ⟨2 * a + 1, ⟨Or.inl ⟨a, ha, rfl⟩, by omega⟩, by omega⟩
  have heven : StratifiedComplex.evenPart w =
      ((upPart s u).biUnion fun q => Finset.equivBitIndices q \ s) := by
    ext a
    simp only [StratifiedComplex.evenPart, hw, mem_image, mem_filter, mem_union]
    constructor
    · rintro ⟨b, ⟨⟨a', -, rfl⟩ | ⟨v, hv, rfl⟩, hb⟩, rfl⟩
      · omega
      · rwa [show (2 * v) / 2 = v by omega]
    · exact fun ha => ⟨2 * a, ⟨Or.inr ⟨a, ha, rfl⟩, by omega⟩, by omega⟩
  refine ⟨hodd, heven, ?_⟩
  obtain ⟨T, hT, hTc, hTu⟩ : ∃ T, s ∪ T ∈ K ∧ (s ∪ T).card + c ≤ n + 1 ∧
      T = (upPart s u).biUnion fun q => Finset.equivBitIndices q \ s := by
    rcases ((upPart s u).image fun q => Finset.equivBitIndices q \ s).eq_empty_or_nonempty with
      he | hne
    · refine ⟨∅, ?_, by rwa [union_empty], by simp [image_eq_empty.1 he]⟩
      rw [union_empty]
      exact (h.2.2.1.2.1 s (by rw [natChainOf_insert]; exact mem_insert_self _ _)).1
    · have hm := biUnion_mem_of_isChain h.isChain_sdiff hne
      rw [image_biUnion] at hm
      obtain ⟨q, hq, e⟩ := mem_image.1 hm
      refine ⟨Finset.equivBitIndices q \ s, ?_, ?_, e⟩
      all_goals rw [union_sdiff_of_subset (h.ssubset hq).subset]
      exacts [(h.mem_face (mem_filter.1 hq).1).1, (h.mem_face (mem_filter.1 hq).1).2.2]
  have hdisj : Disjoint s T := by
    rw [hTu]
    exact (disjoint_biUnion_right _ _ _).2 fun q _ => disjoint_sdiff
  have hxv : (x.1 : ℕ) = n + 1 - s.card := by
    rw [hx, A.stratum_fst_val hpos.card_pos (by omega)]
  have hwne : w ≠ ∅ := by
    intro he
    obtain ⟨q, hq⟩ := h.2.1
    by_cases hl : Finset.equivBitIndices q ⊂ s
    · have : lowNumber s q ∈ StratifiedComplex.oddPart w :=
        hodd ▸ mem_image_of_mem _ (mem_filter.2 ⟨hq, hl⟩)
      simp [he, StratifiedComplex.oddPart] at this
    · have hq' : q ∈ upPart s u := mem_filter.2 ⟨hq, hl⟩
      obtain ⟨v, hv⟩ := sdiff_nonempty.2 (h.ssubset hq').not_subset
      have : v ∈ StratifiedComplex.evenPart w := heven ▸ mem_biUnion.2 ⟨q, hq', hv⟩
      simp [he, StratifiedComplex.evenPart] at this
  unfold StratifiedComplex.joinPlainLabel
  rw [if_neg, hodd]
  swap
  · rw [heven, ← hTu, hxv]
    rintro (h1 | h1 | h1)
    · exact hwne h1
    · exact h1 ⟨hdisj, hT⟩
    · rw [card_union_of_disjoint hdisj] at hTc
      omega
  rcases h.linkCell_eq with ⟨he, hc⟩ | ⟨hne, hc, hlt⟩
  · rw [if_pos (by rw [he, image_empty]), hc, hx]
  · rw [if_neg (hne.image _).ne_empty]
    change A.lowerLabel _ _ _ = _
    have hq : linkCell s u ⊆ s := hlt.subset
    rw [lowerLabel, if_pos ⟨h.isNatChain_low hne, by rw [hxv]; omega⟩]
    have e : natChainOf ((lowPart s u).image (lowNumber s)) =
        (natChainOf (lowPart s u)).image (Finset.image (rankIn s)) := by
      simp only [natChainOf, image_image]
      exact image_congr fun q _ => equivBitIndices_lowNumber s q
    rw [e, dualCell_image h.isChain_low
      (show (natChainOf (lowPart s u)).Nonempty from hne.image _), ← hc,
      card_image_of_injOn ((rankIn_strictMonoOn s).injOn.mono (coe_subset.2 hq)),
      A.stratum_eq (by have := card_lt_card hlt; omega)]

end IsLinkChain

end Link

section LinkMap

variable {c : ℕ} {K : Set (Finset ℕ)} {hK : IsFiniteComplex K} {σ : Finset ℕ → ℤˣ}
  {s : Finset ℕ} {x : Σ i, D.Label i}

open Classical in
/-- A simplex of the join comes from one of the link. -/
theorem exists_linkChain_of_mem (hs : s ∈ K) (hcard : s.card + c ≤ n + 1)
    (hxv : (x.1 : ℕ) = n + 1 - s.card) {w : Finset ℕ}
    (hw : w ∈ (StratifiedComplex.joinPlain (c + 1) x (link K s) (hK.link hs) (plainSign n c σ s)
      (A.lowerSphere s.card x.1)).faces) :
    w ≠ ∅ ∧ StratifiedComplex.evenPart w ∈ link K s ∧
      (StratifiedComplex.evenPart w).card + (c + 1) ≤ x.1 + 1 ∧
      (StratifiedComplex.oddPart w = ∅ ∨
        IsNatChain (properFaces s.card) (StratifiedComplex.oddPart w)) ∧
      s.card + (StratifiedComplex.evenPart w).card + c ≤ n + 1 := by
  change (StratifiedComplex.joinPlainLabel _ _ _ _ w).isSome at hw
  unfold StratifiedComplex.joinPlainLabel at hw
  split_ifs at hw with h1 h2
  · simp at hw
  all_goals simp only [not_or, not_not, not_lt] at h1
  · exact ⟨h1.1, h1.2.1, h1.2.2, Or.inl h2, by omega⟩
  · change (A.lowerLabel _ _ _).isSome at hw
    unfold lowerLabel at hw
    split_ifs at hw with h3
    · exact ⟨h1.1, h1.2.1, h1.2.2, Or.inr h3.1, by omega⟩
    · simp at hw

open Classical in
/-- The points of the link go to points of the join, with the same label. -/
theorem placeSum_spec (hs : s ∈ K) (hne : s.Nonempty) (hcard : s.card + c ≤ n + 1)
    (hx : x = A.stratum s.card (natSign σ (s.sort (· ≤ ·)))) :
    ∀ y : ((A.natDual c K hK (natSign σ)).link (Finset.equivBitIndices.symm s)).Space,
    ∃ z : (StratifiedComplex.joinPlain (c + 1) x (link K s) (hK.link hs) (plainSign n c σ s)
        (A.lowerSphere s.card x.1)).Space,
      z.1 = StratifiedComplex.evalAt _ (linkPlace s) y ∧
      (StratifiedComplex.joinPlain (c + 1) x (link K s) (hK.link hs) (plainSign n c σ s)
        (A.lowerSphere s.card x.1)).labelAt z =
        ((A.natDual c K hK (natSign σ)).link (Finset.equivBitIndices.symm s)).labelAt y := by
  set P := (A.natDual c K hK (natSign σ)).link (Finset.equivBitIndices.symm s) with hP
  set J := StratifiedComplex.joinPlain (c + 1) x (link K s) (hK.link hs) (plainSign n c σ s)
    (A.lowerSphere s.card x.1) with hJ
  intro y
  set u := P.support y.1 with hu
  have hlab : P.label u = _ := A.label_natDual_link (c := c) hK σ (s := s) u
  have h : IsLinkChain n c K s u := by
    by_contra hh
    rw [if_neg hh] at hlab
    have : (P.label u).isSome := y.2.2.2.1
    rw [hlab] at this
    simp at this
  rw [if_pos h] at hlab
  have hpos : ∀ q ∈ u, 0 < y.1 q := fun q hq =>
    (y.2.1 q).lt_of_ne' (mem_filter.1 hq).2
  set w := ((lowPart s u).image (lowNumber s)).image (2 * · + 1) ∪
    ((upPart s u).biUnion fun q => Finset.equivBitIndices q \ s).image (2 * ·) with hw
  obtain ⟨-, -, hwlab⟩ := IsLinkChain.image_data A σ h hcard hne hx hw
  have hwJ : w ∈ J.faces := by
    rw [StratifiedComplex.mem_faces]
    exact (congrArg Option.isSome hwlab).trans rfl
  have hev : StratifiedComplex.evalAt P (linkPlace s) y = placeSum s u y.1 := funext fun k => by
    rw [StratifiedComplex.evalAt_eq_sum P (linkPlace s) y (Finset.filter_subset _ _) subset_rfl,
      Finset.sum_apply]
    rfl
  have h0 : ∀ k, 0 ≤ placeSum s u y.1 k := fun k => by
    rcases Nat.even_or_odd' k with ⟨a, rfl | rfl⟩
    · rw [placeSum_even (fun q hq => h.ssubset hq)]
      exact sum_nonneg fun r _ => by
        split_ifs <;> first | exact mul_nonneg (y.2.1 _) (by positivity) | exact le_rfl
    · rw [placeSum_odd]
      exact sum_nonneg fun q _ => y.2.1 q
  have hsupp : ∀ k, placeSum s u y.1 k ≠ 0 ↔ k ∈ w := fun k => by
    rw [← (h0 k).lt_iff_ne']
    rcases Nat.even_or_odd' k with ⟨a, rfl | rfl⟩
    · rw [placeSum_even (fun q hq => h.ssubset hq), hw, mem_union]
      constructor
      · intro hlt
        refine Or.inr (mem_image_of_mem _ ?_)
        by_contra ha
        refine hlt.ne' (layerSum_eq_zero fun hm => ha ?_)
        rw [image_biUnion] at hm
        exact hm
      · rintro (hm | hm)
        · obtain ⟨b, -, hb⟩ := mem_image.1 hm
          omega
        · obtain ⟨b, hb, hb'⟩ := mem_image.1 hm
          obtain rfl : b = a := by omega
          refine layerSum_pos (fun r hr => ?_) (by rwa [image_biUnion])
          obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
          rw [sdiff_union_of_subset (h.ssubset hq).subset, Equiv.symm_apply_apply]
          exact mul_pos (hpos q (mem_filter.1 hq).1) (inv_pos.2 (Nat.cast_pos.2
            (card_pos.2 (sdiff_nonempty.2 (h.ssubset hq).not_subset))))
    · rw [placeSum_odd, hw, mem_union]
      constructor
      · intro hlt
        obtain ⟨q, hq, -⟩ := exists_ne_zero_of_sum_ne_zero hlt.ne'
        exact Or.inl (mem_image.2 ⟨a, mem_image.2 ⟨q, (mem_filter.1 hq).1, (mem_filter.1 hq).2⟩,
          rfl⟩)
      · rintro (hm | hm)
        · obtain ⟨b, hb, hb'⟩ := mem_image.1 hm
          obtain rfl : b = a := by omega
          obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
          exact sum_pos (fun r hr => hpos r (mem_filter.1 (mem_filter.1 hr).1).1)
            ⟨q, mem_filter.2 ⟨hq, rfl⟩⟩
        · obtain ⟨b, -, hb⟩ := mem_image.1 hm
          omega
  have hwV : w ⊆ J.vertexFinset := StratifiedComplex.subset_vertexFinset hwJ
  have hsum : ∑ k ∈ w, placeSum s u y.1 k = 1 := by
    refine Eq.trans ?_ (StratifiedComplex.sum_eq_one P y (Finset.filter_subset _ _)
      (subset_rfl : P.support y.1 ⊆ P.support y.1))
    simp only [placeSum]
    rw [sum_comm]
    refine sum_congr rfl fun q hq => ?_
    rw [← mul_sum]
    convert mul_one (y.1 q) using 2
    by_cases hl : Finset.equivBitIndices q ⊂ s
    · rw [linkPlace_low hl, sum_pi_single']
      exact if_pos (mem_union_left _ (mem_image_of_mem _ (mem_image_of_mem _
        (mem_filter.2 ⟨hq, hl⟩))))
    · unfold linkPlace
      rw [if_neg hl]
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_sum]
      rw [sum_comm]
      have hq' : q ∈ upPart s u := mem_filter.2 ⟨hq, hl⟩
      have e : ∀ v ∈ Finset.equivBitIndices q \ s,
          (∑ k ∈ w, (Pi.single (2 * v) (1 : ℝ) : ℕ → ℝ) k) = 1 := fun v hv => by
        rw [sum_pi_single']
        exact if_pos (mem_union_right _ (mem_image_of_mem _ (mem_biUnion.2 ⟨q, hq', hv⟩)))
      rw [sum_congr rfl e, sum_const, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.2
        (card_ne_zero.2 (sdiff_nonempty.2 (h.ssubset hq').not_subset)))
  have hz : placeSum s u y.1 ∈ J.points := StratifiedComplex.mem_points_of_mem_faces hwJ h0
    (fun k hk => not_not.1 fun hh => hk ((hsupp k).1 hh)) hsum
  refine ⟨⟨_, hz⟩, hev.symm, ?_⟩
  have hsJ : J.support (placeSum s u y.1) = w := by
    ext k
    rw [StratifiedComplex.mem_support, hsupp]
    exact ⟨And.right, fun hk => ⟨hwV hk, hk⟩⟩
  rw [StratifiedComplex.labelAt, StratifiedComplex.labelAt, hsJ, ← hu, hlab]
  exact hwlab

open Classical in
/-- Two points of the link do not go to one point of the join. -/
theorem injective_evalAt_linkPlace (hK : IsFiniteComplex K) (σ : Finset ℕ → ℤˣ) :
    Function.Injective (StratifiedComplex.evalAt
      ((A.natDual c K hK (natSign σ)).link (Finset.equivBitIndices.symm s)) (linkPlace s)) := by
  set P := (A.natDual c K hK (natSign σ)).link (Finset.equivBitIndices.symm s) with hP
  intro y y' hyy
  have hchain : ∀ y : P.Space, IsLinkChain n c K s (P.support y.1) := fun y => by
    by_contra hh
    have e : P.label (P.support y.1) = none :=
      (A.label_natDual_link (c := c) hK σ (s := s) _).trans (if_neg hh)
    have : (P.label (P.support y.1)).isSome := y.2.2.2.1
    rw [e] at this
    simp at this
  have hev : ∀ y : P.Space, StratifiedComplex.evalAt P (linkPlace s) y =
      placeSum s (P.support y.1) y.1 := fun y => funext fun k => by
    rw [StratifiedComplex.evalAt_eq_sum P (linkPlace s) y (Finset.filter_subset _ _) subset_rfl,
      Finset.sum_apply]
    rfl
  rw [hev, hev] at hyy
  -- the weights inside `s` are read at odd numbers
  have hlow : ∀ y : P.Space, ∀ q, Finset.equivBitIndices q ⊂ s →
      placeSum s (P.support y.1) y.1 (2 * lowNumber s q + 1) = y.1 q := fun y q hq => by
    rw [placeSum_odd]
    have hL : ∀ r ∈ (lowPart s (P.support y.1)).filter (lowNumber s · = lowNumber s q),
        r ∈ P.support y.1 ∧ r = q := fun r hr => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hr
      obtain ⟨h3, h4⟩ := (mem_filter.1 h1 : r ∈ P.support y.1 ∧ Finset.equivBitIndices r ⊂ s)
      exact ⟨h3, lowNumber_injOn h4.subset hq.subset h2⟩
    by_cases hm : q ∈ P.support y.1
    · exact sum_eq_single_of_mem q (mem_filter.2 ⟨mem_filter.2 ⟨hm, hq⟩, rfl⟩) fun r hr hrq =>
        absurd (hL r hr).2 hrq
    · rw [sum_eq_zero fun r hr => absurd ((hL r hr).2 ▸ (hL r hr).1) hm]
      exact (StratifiedComplex.eq_zero_of_support_subset y subset_rfl hm).symm
  refine Subtype.ext (funext fun q => ?_)
  by_cases hq : Finset.equivBitIndices q ⊂ s
  · rw [← hlow y q hq, hyy, hlow y' q hq]
  · set a : P.Space → Finset ℕ → ℝ := fun y r =>
      y.1 (Finset.equivBitIndices.symm (r ∪ s)) * (r.card : ℝ)⁻¹
    have hpos : ∀ y : P.Space, ∀ r ∈ (upPart s (P.support y.1)).image
        (fun q => Finset.equivBitIndices q \ s), r.Nonempty ∧ 0 < a y r := fun y r hr => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hr
      have hs' := (hchain y).ssubset ht
      refine ⟨sdiff_nonempty.2 hs'.not_subset, mul_pos ?_ (inv_pos.2 (Nat.cast_pos.2
        (card_pos.2 (sdiff_nonempty.2 hs'.not_subset))))⟩
      rw [sdiff_union_of_subset hs'.subset, Equiv.symm_apply_apply]
      exact (y.2.1 t).lt_of_ne' (mem_filter.1 (mem_filter.1 ht).1).2
    obtain ⟨hC, ha⟩ := layerSum_injective (hchain y).isChain_sdiff (hchain y').isChain_sdiff
      (hpos y) (hpos y') (funext fun v => by
        rw [← placeSum_even (fun t ht => (hchain y).ssubset ht), hyy,
          placeSum_even (fun t ht => (hchain y').ssubset ht)])
    have hback : ∀ y : P.Space, ∀ t ∈ upPart s (P.support y.1),
        Finset.equivBitIndices.symm (Finset.equivBitIndices t \ s ∪ s) = t := fun y t ht => by
      rw [sdiff_union_of_subset ((hchain y).ssubset ht).subset, Equiv.symm_apply_apply]
    have hzero : ∀ y : P.Space, q ∉ upPart s (P.support y.1) → y.1 q = 0 := fun y h =>
      StratifiedComplex.eq_zero_of_support_subset y subset_rfl fun hm => h (mem_filter.2 ⟨hm, hq⟩)
    by_cases hm : q ∈ upPart s (P.support y.1)
    · have hr := mem_image_of_mem (fun q => Finset.equivBitIndices q \ s) hm
      have he := ha _ hr
      simp only [a, hback y q hm] at he
      exact mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.2 (card_ne_zero.2 (hpos y _ hr).1))) he
    · rw [hzero y hm, hzero y' fun hm' => hm ?_]
      obtain ⟨t, ht, he⟩ := mem_image.1
        (hC.symm ▸ mem_image_of_mem (fun q => Finset.equivBitIndices q \ s) hm')
      obtain rfl : t = q := by rw [← hback y t ht, ← hback y' q hm', he]
      exact ht

open Classical in
/-- Every point of the join comes from a point of the link. -/
theorem exists_evalAt_linkPlace_eq (hs : s ∈ K) (hne : s.Nonempty) (hcard : s.card + c ≤ n + 1)
    (hxv : (x.1 : ℕ) = n + 1 - s.card) :
    ∀ z : (StratifiedComplex.joinPlain (c + 1) x (link K s) (hK.link hs) (plainSign n c σ s)
      (A.lowerSphere s.card x.1)).Space,
    ∃ y : ((A.natDual c K hK (natSign σ)).link (Finset.equivBitIndices.symm s)).Space,
      StratifiedComplex.evalAt _ (linkPlace s) y = z.1 := by
  set J := StratifiedComplex.joinPlain (c + 1) x (link K s) (hK.link hs) (plainSign n c σ s)
    (A.lowerSphere s.card x.1) with hJ
  set P := (A.natDual c K hK (natSign σ)).link (Finset.equivBitIndices.symm s) with hP
  intro z
  set w := J.support z.1 with hw
  obtain ⟨hwne, hev, hec, hodd, hbound⟩ :=
    A.exists_linkChain_of_mem (hK := hK) (σ := σ) hs hcard hxv (show w ∈ J.faces from z.2.2.2.1)
  have hwpos : ∀ k, k ∈ w → 0 < z.1 k := fun k hk => (z.2.1 k).lt_of_ne' (mem_filter.1 hk).2
  have hwz : ∀ k, k ∉ w → z.1 k = 0 := fun k hk =>
    StratifiedComplex.eq_zero_of_support_subset z subset_rfl hk
  set E := StratifiedComplex.evenPart w with hE
  have hEmem : ∀ v, v ∈ E ↔ 2 * v ∈ w := fun v => by
    simp only [hE, StratifiedComplex.evenPart, mem_image, mem_filter]
    exact ⟨fun ⟨k, ⟨hk, hk2⟩, e⟩ => (show 2 * v = k by omega) ▸ hk,
      fun hk => ⟨2 * v, ⟨hk, by omega⟩, by omega⟩⟩
  obtain ⟨C, a, hC, hCE, hsum⟩ := exists_layerSum E (fun v => z.1 (2 * v))
    (fun v hv => hwpos _ ((hEmem v).1 hv)) fun v hv => hwz _ fun h => hv ((hEmem v).2 h)
  set O := StratifiedComplex.oddPart w with hO
  have hOmem : ∀ b, b ∈ O ↔ 2 * b + 1 ∈ w := fun b => by
    simp only [hO, StratifiedComplex.oddPart, mem_image, mem_filter]
    exact ⟨fun ⟨k, ⟨hk, hk2⟩, e⟩ => (show 2 * b + 1 = k by omega) ▸ hk,
      fun hk => ⟨2 * b + 1, ⟨hk, by omega⟩, by omega⟩⟩
  have hOp : ∀ b ∈ O, Finset.equivBitIndices b ⊂ range s.card ∧
      (Finset.equivBitIndices b).Nonempty := fun b hb =>
    hodd.elim (fun h => absurd (h ▸ hb) (notMem_empty b)) fun h => h.2.1 _ (mem_image_of_mem _ hb)
  have hback : ∀ b ∈ O, ∃ r, r ⊂ s ∧ r.Nonempty ∧ r.image (rankIn s) = Finset.equivBitIndices b :=
    fun b hb => by
      obtain ⟨r, hr, e⟩ := exists_image_rankIn (hOp b hb).1.subset
      refine ⟨r, Finset.ssubset_iff_subset_ne.2 ⟨hr, fun he => (hOp b hb).1.ne ?_⟩,
        image_nonempty.1 (e.symm ▸ (hOp b hb).2), e⟩
      rw [← e, he, image_rankIn]
  choose! lo hlo hlone hloe using hback
  set lq : ℕ → ℕ := fun b => Finset.equivBitIndices.symm (lo b)
  set uq : Finset ℕ → ℕ := fun r => Finset.equivBitIndices.symm (r ∪ s)
  set U := O.image lq ∪ C.image uq with hU
  have hCdisj : ∀ r ∈ C, Disjoint s r := fun r hr => hev.1.mono_right (hCE r hr).1
  have hup : ∀ r ∈ C, s ⊂ Finset.equivBitIndices (uq r) := fun r hr => by
    rw [Equiv.apply_symm_apply]
    refine Finset.ssubset_iff_subset_ne.2 ⟨subset_union_right, fun e => ?_⟩
    obtain ⟨v, hv⟩ := (hCE r hr).2.1
    exact disjoint_left.1 (hCdisj r hr) (e.symm ▸ mem_union_left _ hv) hv
  have hlow : lowPart s U = O.image lq := by
    ext q
    rw [lowPart, mem_filter, hU, mem_union]
    constructor
    · rintro ⟨h | h, hlt⟩
      · exact h
      · obtain ⟨r, hr, rfl⟩ := mem_image.1 h
        exact absurd ((hup r hr).trans hlt) (lt_irrefl s)
    · intro h
      obtain ⟨b, hb, rfl⟩ := mem_image.1 h
      exact ⟨Or.inl (mem_image_of_mem _ hb), by rw [Equiv.apply_symm_apply]; exact hlo b hb⟩
  have hupP : upPart s U = C.image uq := by
    ext q
    rw [upPart, mem_filter, hU, mem_union]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact absurd (mem_filter.1 (hlow.symm ▸ h : q ∈ lowPart s U)).2 hn
      · exact h
    · intro h
      obtain ⟨r, hr, rfl⟩ := mem_image.1 h
      exact ⟨Or.inr (mem_image_of_mem _ hr), fun hlt => lt_irrefl s ((hup r hr).trans hlt)⟩
  have hnum : ∀ b ∈ O, lowNumber s (lq b) = b := fun b hb => Finset.equivBitIndices.injective (by
    rw [equivBitIndices_lowNumber, Equiv.apply_symm_apply, hloe b hb])
  have hchain : IsLinkChain n c K s U := by
    have hmem : ∀ t ∈ natChainOf (insert (Finset.equivBitIndices.symm s) U),
        t = s ∨ (∃ b ∈ O, t = lo b) ∨ ∃ r ∈ C, t = r ∪ s := fun t ht => by
      rw [natChainOf_insert] at ht
      refine (mem_insert.1 ht).imp_right fun ht => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 ht
      exact (mem_union.1 hq).imp
        (fun h => by
          obtain ⟨b, hb, rfl⟩ := mem_image.1 h; exact ⟨b, hb, Equiv.apply_symm_apply _ _⟩)
        fun h => by obtain ⟨r, hr, rfl⟩ := mem_image.1 h; exact ⟨r, hr, Equiv.apply_symm_apply _ _⟩
    have hsE : ∀ r ∈ C, r ∪ s ⊆ s ∪ E := fun r hr =>
      union_subset ((hCE r hr).1.trans subset_union_right) subset_union_left
    refine ⟨fun h => ?_, ?_, ⟨insert_nonempty _ _, fun t ht => ?_, ?_⟩, fun t ht => ?_⟩
    · rcases mem_union.1 h with h | h
      · obtain ⟨b, hb, e⟩ := mem_image.1 h
        exact (hlo b hb).ne (Finset.equivBitIndices.symm.injective e)
      · obtain ⟨r, hr, e⟩ := mem_image.1 h
        have := hup r hr
        rw [e, Equiv.apply_symm_apply] at this
        exact lt_irrefl s this
    · by_contra hU0
      rw [not_nonempty_iff_eq_empty, hU, union_eq_empty, image_eq_empty, image_eq_empty] at hU0
      refine hwne (eq_empty_of_forall_notMem fun k hk => ?_)
      rcases Nat.even_or_odd' k with ⟨b, rfl | rfl⟩
      · have h := congrFun hsum b
        rw [hU0.2, layerSum, sum_empty] at h
        exact (hwpos _ hk).ne h
      · exact notMem_empty b (hU0.1 ▸ (hOmem b).2 hk)
    · rcases hmem t ht with rfl | ⟨b, hb, rfl⟩ | ⟨r, hr, rfl⟩
      · exact ⟨hs, hne⟩
      · exact ⟨hK.mem_of_subset hs (hlo b hb).subset, hlone b hb⟩
      · exact ⟨hK.mem_of_subset hev.2 (hsE r hr), hne.mono subset_union_right⟩
    · intro t ht t' ht' htt
      rcases hmem t (mem_coe.1 ht) with rfl | ⟨b, hb, rfl⟩ | ⟨r, hr, rfl⟩ <;>
        rcases hmem t' (mem_coe.1 ht') with rfl | ⟨b', hb', rfl⟩ | ⟨r', hr', rfl⟩
      · exact absurd rfl htt
      · exact Or.inr (hlo b' hb').subset
      · exact Or.inl subset_union_right
      · exact Or.inl (hlo b hb).subset
      · rcases hodd.resolve_left (ne_empty_of_mem hb) with ⟨-, -, hch⟩
        have hinj := (rankIn_strictMonoOn s).injOn
        refine (hch (mem_coe.2 (mem_image_of_mem _ hb)) (mem_coe.2 (mem_image_of_mem _ hb'))
          fun e => htt ?_).imp ?_ ?_
        · rw [Finset.equivBitIndices.injective e]
        · rw [← hloe b hb, ← hloe b' hb']
          exact (Pachner.image_subset_image_iff_of_injOn hinj (coe_subset.2 (hlo b hb).subset)
            (coe_subset.2 (hlo b' hb').subset)).1
        · rw [← hloe b hb, ← hloe b' hb']
          exact (Pachner.image_subset_image_iff_of_injOn hinj (coe_subset.2 (hlo b' hb').subset)
            (coe_subset.2 (hlo b hb).subset)).1
      · exact Or.inl ((hlo b hb).subset.trans subset_union_right)
      · exact Or.inr subset_union_right
      · exact Or.inr ((hlo b' hb').subset.trans subset_union_right)
      · exact (hC (mem_coe.2 hr) (mem_coe.2 hr') fun e => htt (by rw [e])).imp
          (fun h => union_subset_union_left h) fun h => union_subset_union_left h
    · have hle : t ⊆ s ∪ E := by
        rcases hmem t ht with rfl | ⟨b, hb, rfl⟩ | ⟨r, hr, rfl⟩
        · exact subset_union_left
        · exact (hlo b hb).subset.trans subset_union_left
        · exact hsE r hr
      have := card_le_card hle
      rw [card_union_of_disjoint hev.1] at this
      omega
  have hUP : U ∈ P.faces := by
    rw [StratifiedComplex.mem_faces,
      show P.label U = _ from (A.label_natDual_link (c := c) hK σ (s := s) _).trans (if_pos hchain)]
    rfl
  set y : ℕ → ℝ := fun q =>
    if q ∈ lowPart s U then z.1 (2 * lowNumber s q + 1)
    else if q ∈ upPart s U then
      a (Finset.equivBitIndices q \ s) * ((Finset.equivBitIndices q \ s).card : ℝ) else 0 with hy
  have hrs : ∀ r ∈ C, Finset.equivBitIndices (uq r) \ s = r := fun r hr => by
    rw [Equiv.apply_symm_apply, union_sdiff_right, sdiff_eq_self_of_disjoint (hCdisj r hr).symm]
  have hplace : placeSum s U y = z.1 := funext fun k => by
    rcases Nat.even_or_odd' k with ⟨v, rfl | rfl⟩
    · have himg : (upPart s U).image (fun q => Finset.equivBitIndices q \ s) = C := by
        rw [hupP, image_image]
        exact (image_congr fun r hr => hrs r hr).trans image_id'
      rw [placeSum_even (fun q hq => by
        obtain ⟨r, hr, rfl⟩ := mem_image.1 (hupP ▸ hq)
        exact hup r hr), himg, ← show layerSum C a v = z.1 (2 * v) from congrFun hsum v]
      refine sum_congr rfl fun r hr => ?_
      have hm : uq r ∈ upPart s U := hupP ▸ mem_image_of_mem _ hr
      have hnl : uq r ∉ lowPart s U := fun h => (mem_filter.1 hm).2 (mem_filter.1 h).2
      have hval : y (uq r) = a r * (r.card : ℝ) := by
        rw [hy]
        simp only
        rw [if_neg hnl, if_pos hm, hrs r hr]
      change (if v ∈ r then y (uq r) * _ else 0) = _
      rw [hval, mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2
        (card_ne_zero.2 (hCE r hr).2.1)), mul_one]
    · rw [placeSum_odd]
      by_cases hv : v ∈ O
      · have hm : lq v ∈ lowPart s U := hlow ▸ mem_image_of_mem _ hv
        rw [sum_eq_single_of_mem (lq v) (mem_filter.2 ⟨hm, hnum v hv⟩) fun q hq hne' => ?_, hy]
        · simp only
          rw [if_pos hm, hnum v hv]
        · exact absurd (lowNumber_injOn (mem_filter.1 (mem_filter.1 hq).1).2.subset
            (mem_filter.1 hm).2.subset ((mem_filter.1 hq).2.trans (hnum v hv).symm)) hne'
      · rw [hwz _ fun h => hv ((hOmem v).2 h), sum_eq_zero]
        intro q hq
        obtain ⟨b, hb, rfl⟩ := mem_image.1 (hlow ▸ (mem_filter.1 hq).1)
        exact absurd ((hnum b hb).symm.trans (mem_filter.1 hq).2 ▸ hb) hv
  have h0 : ∀ q, 0 ≤ y q := fun q => by
    rw [hy]
    simp only
    split_ifs with h1 h2
    · exact z.2.1 _
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 (hupP ▸ h2)
      rw [hrs r hr]
      exact mul_nonneg (hCE r hr).2.2.le (Nat.cast_nonneg _)
    · exact le_rfl
  have hzero : ∀ q ∉ U, y q = 0 := fun q hq => by
    rw [hy]
    simp only
    rw [if_neg fun h : q ∈ lowPart s U => hq (mem_filter.1 h).1,
      if_neg fun h : q ∈ upPart s U => hq (mem_filter.1 h).1]
  have hone : ∑ q ∈ U, y q = 1 := by
    have hw1 := StratifiedComplex.sum_eq_one J z (s := w) (Finset.filter_subset _ _) subset_rfl
    rw [← hw1]
    simp only [← hplace, placeSum]
    rw [sum_comm]
    refine sum_congr rfl fun q hq => ?_
    rw [← mul_sum]
    refine ((mul_one (y q)).symm.trans ?_)
    congr 1
    symm
    by_cases hl : Finset.equivBitIndices q ⊂ s
    · obtain ⟨b, hb, rfl⟩ := mem_image.1
        ((Finset.ext_iff.1 hlow q).1 (mem_filter.2 ⟨hq, hl⟩))
      rw [linkPlace_low hl, sum_pi_single', hnum b hb]
      exact if_pos ((hOmem b).1 hb)
    · obtain ⟨r, hr, rfl⟩ := mem_image.1
        ((Finset.ext_iff.1 hupP q).1 (mem_filter.2 ⟨hq, hl⟩))
      unfold linkPlace
      rw [if_neg hl]
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_sum]
      rw [sum_comm, hrs r hr, sum_congr rfl fun v hv => (sum_pi_single' ..).trans
        (if_pos ((hEmem v).1 ((hCE r hr).1 hv))), sum_const, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (card_ne_zero.2 (hCE r hr).2.1))
  refine ⟨⟨y, StratifiedComplex.mem_points_of_mem_faces hUP h0 hzero hone⟩, ?_⟩
  rw [← hplace]
  funext k
  rw [StratifiedComplex.evalAt_eq_sum P (linkPlace s) ⟨y, _⟩
    (StratifiedComplex.subset_vertexFinset hUP) (fun q hq => ?_), Finset.sum_apply]
  · rfl
  · by_contra hqU
    exact (mem_filter.1 hq).2 (hzero q hqU)

end LinkMap

/-- The lists behind a simplex of the link: the numbers inside and above `s`, the listing `w₁` of
`s` that the flag gives and the listing `w₂` of the vertices gained above `s`. -/
structure IsFlagData (n c : ℕ) (s u : Finset ℕ) (L₁ L₂ w₁ w₂ : List ℕ) : Prop where
  sort_eq : u.sort (· ≤ ·) = L₁ ++ L₂
  left_eq : L₁ = (lowPart s u).sort (· ≤ ·)
  right_eq : L₂ = (upPart s u).sort (· ≤ ·)
  insert_eq : (insert (Finset.equivBitIndices.symm s) u).sort (· ≤ ·) =
    L₁ ++ Finset.equivBitIndices.symm s :: L₂
  flag_eq : flagList ∅ ((L₁ ++ Finset.equivBitIndices.symm s :: L₂).map Finset.equivBitIndices) =
    w₁ ++ w₂
  left_flag : flagList ∅ (L₁.map Finset.equivBitIndices ++ [s]) = w₁
  nodup_left : w₁.Nodup
  left_toFinset : w₁.toFinset = s
  nodup_right : w₂.Nodup
  right_toFinset : (upPart s u).biUnion (fun q => Finset.equivBitIndices q \ s) = w₂.toFinset
  length_right : w₂.length = L₂.length
  right_getElem : ∀ i, (h : i < L₂.length) →
    Finset.equivBitIndices L₂[i] \ s = (w₂.take (i + 1)).toFinset
  head_card : flagSign (fun _ => (1 : ℤˣ))
    ((L₁ ++ Finset.equivBitIndices.symm s :: L₂).map Finset.equivBitIndices) =
      (-1) ^ (((linkCell s u).card - 1) * u.card)
  card_right : s.card + L₂.length + c = n + 1
  card_left : (linkCell s u).card + L₁.length = s.card

/-- A top simplex of the link has such lists. -/
theorem IsLinkChain.exists_isFlagData {c : ℕ} {K : Set (Finset ℕ)} {s u : Finset ℕ}
    (h : IsLinkChain n c K s u) (hcard : n + 1 ≤ (linkCell s u).card + u.card + c) :
    ∃ L₁ L₂ w₁ w₂, IsFlagData n c s u L₁ L₂ w₁ w₂ := by
  set v := Finset.equivBitIndices.symm s with hv
  set L1 := (lowPart s u).sort (· ≤ ·) with hL1
  set L2 := (upPart s u).sort (· ≤ ·) with hL2
  set B := fun l : List ℕ => l.map Finset.equivBitIndices with hB
  have hmemins : ∀ {q}, q ∈ u → q ∈ insert v u := fun hq => mem_insert_of_mem hq
  have hlt : ∀ q q', Finset.equivBitIndices q ⊂ Finset.equivBitIndices q' → q < q' :=
    fun q q' hqq =>
      lt_of_le_of_ne (le_of_equivBitIndices_subset hqq.subset) fun e => hqq.ne (e ▸ rfl)
  have hv' : Finset.equivBitIndices v = s := Equiv.apply_symm_apply _ _
  have hlow : ∀ q ∈ L1, q ∈ u ∧ Finset.equivBitIndices q ⊂ s := fun q hq =>
    mem_filter.1 ((mem_sort _).1 hq)
  have hupp : ∀ q ∈ L2, q ∈ u ∧ s ⊂ Finset.equivBitIndices q := fun q hq =>
    ⟨(mem_filter.1 ((mem_sort _).1 hq)).1, h.ssubset ((mem_sort _).1 hq)⟩
  have hsort : (insert v u).sort (· ≤ ·) = L1 ++ v :: L2 := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) ?_ ?_
    · refine List.pairwise_append.2 ⟨Finset.pairwise_sort _ _,
        List.pairwise_cons.2 ⟨fun b hb => ?_, Finset.pairwise_sort _ _⟩, fun a ha b hb => ?_⟩
      · exact (hlt v b (hv'.symm ▸ (hupp b hb).2)).le
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact (hlt a v (hv'.symm ▸ (hlow a ha).2)).le
        · exact (hlt a b ((hlow a ha).2.trans (hupp b hb).2)).le
    · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).2 fun q => ?_
      · refine List.nodup_append.2 ⟨Finset.sort_nodup _ _, List.nodup_cons.2
          ⟨fun hb => h.1 (hupp v hb).1, Finset.sort_nodup _ _⟩, fun a ha b hb e => ?_⟩
        rcases List.mem_cons.1 hb with e' | hb
        · have := (hlow a ha).1
          rw [e, e'] at this
          exact h.1 this
        · exact (hupp b hb).2.not_subset (e ▸ (hlow a ha).2.subset)
      · rw [mem_sort, mem_insert, List.mem_append, List.mem_cons]
        refine ⟨?_, ?_⟩
        · rintro (hq | hq)
          · exact Or.inr (Or.inl hq)
          · by_cases hl : Finset.equivBitIndices q ⊂ s
            · exact Or.inl ((mem_sort _).2 (mem_filter.2 ⟨hq, hl⟩))
            · exact Or.inr (Or.inr ((mem_sort _).2 (mem_filter.2 ⟨hq, hl⟩)))
        · rintro (hq | hq | hq)
          · exact Or.inr (hlow q hq).1
          · exact Or.inl hq
          · exact Or.inr (hupp q hq).1
  have hBsort : B ((insert v u).sort (· ≤ ·)) = B L1 ++ s :: B L2 := by
    simp only [hB, hsort, List.map_append, List.map_cons, hv']
  have hsub : (B ((insert v u).sort (· ≤ ·))).Pairwise (· ⊂ ·) := by
    refine List.pairwise_map.2 (((Finset.pairwise_sort _ (· ≤ ·)).and
      (Finset.sort_nodup _ (· ≤ ·))).imp_of_mem ?_)
    intro a b ha hb hab
    rw [mem_sort] at ha hb
    have hne' : Finset.equivBitIndices a ≠ Finset.equivBitIndices b :=
      fun e => hab.2 (Finset.equivBitIndices.injective e)
    refine ((h.2.2.1.2.2 (mem_coe.2 (mem_image_of_mem _ ha)) (mem_coe.2 (mem_image_of_mem _ hb))
      hne').resolve_right fun hba => ?_).ssubset_of_ne hne'
    exact hab.2 (le_antisymm hab.1 (le_of_equivBitIndices_subset hba))
  have hbound : ∀ r ∈ B ((insert v u).sort (· ≤ ·)), r.card ≤ n + 1 - c := fun r hr => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    have := h.2.2.2 _ (mem_image_of_mem _ ((mem_sort _).1 hq))
    omega
  have hlens : L1.length + L2.length = u.card := by
    rw [hL1, hL2, length_sort, length_sort, lowPart, upPart, card_filter_add_card_filter_not]
  obtain ⟨t, l, htl⟩ : ∃ t l, B ((insert v u).sort (· ≤ ·)) = t :: l :=
    List.exists_cons_of_ne_nil (by simp [hBsort])
  have hll : l.length = u.card := by
    have := congrArg List.length htl
    rw [hB, List.length_map, length_sort, card_insert_of_notMem h.1, List.length_cons] at this
    omega
  have hmemB : ∀ r, r ∈ natChainOf (insert v u) ↔ r ∈ t :: l := fun r => by
    rw [← htl, hB]
    simp only [natChainOf, mem_image, List.mem_map, mem_sort]
  have hcell : linkCell s u = t := by
    obtain ⟨hm, hle⟩ := dualCell_spec h.2.2.1.2.2 h.2.2.1.nonempty_chain
    rcases List.mem_cons.1 ((hmemB _).1 hm) with hm' | hm'
    · exact hm'
    · exact absurd ((List.pairwise_cons.1 (htl ▸ hsub)).1 _ hm')
        fun hlt' => hlt'.not_subset (hle t ((hmemB t).2 (List.mem_cons_self ..)))
  obtain ⟨hgrow, hlast⟩ := isChain_grow (htl ▸ hsub) (htl ▸ hbound) (by
    rw [hll, ← hcell]
    omega)
  have hgrow2 : List.IsChain (fun a b => a ⊆ b ∧ b.card = a.card + 1) (s :: B L2) := by
    refine hgrow.suffix ?_
    rw [← htl, hBsort]
    exact List.suffix_append _ _
  obtain ⟨w2, hw2, hw2nd, hw2len, hw2out, hw2get, hw2last⟩ := flagList_grow hgrow2
  have hw2len' : w2.length = L2.length := by rw [hw2len, hB, List.length_map]
  have hpre : (∅ :: (B L1 ++ [s])).Pairwise (· ⊆ ·) := by
    refine List.pairwise_cons.2 ⟨fun _ _ => empty_subset _, ?_⟩
    refine List.Pairwise.sublist ?_
      (List.Pairwise.imp (fun hab => hab.subset)
        (hBsort ▸ hsub : List.Pairwise (· ⊂ ·) (B L1 ++ s :: B L2)))
    exact (List.Sublist.refl _).append (List.singleton_sublist.2 (List.mem_cons_self ..))
  obtain ⟨hw1nd, hw1set⟩ := flagList_mono hpre
  rw [List.getLastD_concat, sdiff_empty] at hw1set
  have hget : ∀ i, (hi : i < L2.length) →
      Finset.equivBitIndices L2[i] \ s = (w2.take (i + 1)).toFinset := fun i hi => by
    have e : Finset.equivBitIndices L2[i] = s ∪ (w2.take (i + 1)).toFinset := by
      simpa [hB] using hw2get i (by rw [hB, List.length_map]; exact hi)
    rw [e, union_sdiff_left, sdiff_eq_self_of_disjoint (disjoint_left.2 fun a ha =>
      hw2out a (List.mem_of_mem_take (List.mem_toFinset.1 ha)))]
  refine ⟨L1, L2, flagList ∅ (B L1 ++ [s]), w2, ?_, rfl, rfl, hsort, ?_, rfl, hw1nd, hw1set, hw2nd,
    ?_, hw2len', hget, ?_, ?_, ?_⟩
  · refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) ?_ ?_
    · exact ((hsort ▸ Finset.pairwise_sort (insert v u) (· ≤ ·)) : (L1 ++ v :: L2).Pairwise _)
        |>.sublist ((List.Sublist.refl _).append (List.sublist_cons_self _ _))
    · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).2 fun q => ?_
      · exact List.Nodup.sublist ((List.Sublist.refl _).append (List.sublist_cons_self _ _))
          (hsort ▸ Finset.sort_nodup (insert v u) (· ≤ ·))
      · rw [mem_sort, List.mem_append, hL1, hL2, mem_sort, mem_sort, lowPart, upPart, mem_filter,
          mem_filter]
        tauto
  · rw [← hsort]
    change flagList ∅ (B _) = _
    rw [hBsort, show B L1 ++ s :: B L2 = (B L1 ++ [s]) ++ B L2 by simp, flagList_append,
      List.getLastD_concat, hw2]
  · ext a
    simp only [mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨q, hq, ha⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_sort (· ≤ ·)).2 hq : q ∈ L2)
      rw [hget i hi] at ha
      exact List.mem_of_mem_take (List.mem_toFinset.1 ha)
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      refine ⟨L2[i]'(hw2len' ▸ hi), (mem_sort (· ≤ ·)).1 (List.getElem_mem _), ?_⟩
      rw [hget i (hw2len' ▸ hi), List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  · rw [← hsort]
    change flagSign _ (B _) = _
    rw [htl, flagSign, hll, hcell, mul_one]
  · have e : ((t :: l).getLast (List.cons_ne_nil _ _)) = s ∪ w2.toFinset := by
      rw [← hw2last]
      have e' : (B L1 ++ s :: B L2).getLastD t = (B L2).getLastD s := by
        rcases List.eq_nil_or_concat (B L2) with e | ⟨l', b, e⟩
        · rw [e, List.getLastD_concat]
          rfl
        · rw [e, List.concat_eq_append, ← List.cons_append, ← List.append_assoc,
            List.getLastD_concat, List.getLastD_concat]
      rw [← e', ← hBsort, htl]
      rcases List.eq_nil_or_concat l with rfl | ⟨l', b, rfl⟩ <;>
        simp [List.getLastD_eq_getLast?, List.getLast_cons, List.getLast?_cons]
    rw [e, card_union_of_disjoint (disjoint_left.2 fun a ha ha' =>
      hw2out a (List.mem_toFinset.1 ha') ha), List.toFinset_card_of_nodup hw2nd, hw2len'] at hlast
    have := h.2.2.2 _ ((hmemB t).2 (List.mem_cons_self ..))
    rw [← hcell] at this
    have hb := hbound _ (htl.symm ▸ List.mem_cons_self ..)
    rw [← hcell] at hb
    have hs' := h.2.2.2 s ((natChainOf_insert (s := s) u).symm ▸ mem_insert_self _ _)
    omega
  · have hlast' := hlast
    have e : (t :: (B L1 ++ [s]).tail).length = L1.length + 1 := by simp [hB]
    obtain ⟨hg, -⟩ :
        List.IsChain (fun a b => a ⊆ b ∧ b.card = a.card + 1) (B L1 ++ [s]) ∧ True := by
      refine ⟨hgrow.prefix ?_, trivial⟩
      rw [← htl, hBsort]
      exact ⟨B L2, by simp⟩
    have key : ∀ (l : List (Finset ℕ)) (a : Finset ℕ),
        List.IsChain (fun a b => a ⊆ b ∧ b.card = a.card + 1) (a :: l) →
          (l.getLastD a).card = a.card + l.length := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih =>
        intro a ha
        obtain ⟨⟨-, h1⟩, h2⟩ := List.isChain_cons_cons.1 ha
        rw [List.getLastD_cons, ih b h2, h1, List.length_cons]
        omega
    rcases hL1' : B L1 with _ | ⟨a, l'⟩
    · rw [hB, List.map_eq_nil_iff] at hL1'
      rw [hBsort, hL1', hB] at htl
      simp only [List.map_nil, List.nil_append, List.cons.injEq] at htl
      rw [hL1', hcell, ← htl.1]
      rfl
    · rw [hL1', List.cons_append] at hg
      have h1 := key _ _ hg
      rw [List.getLastD_concat, List.length_append, List.length_singleton] at h1
      have hat : a = t := by
        rw [hBsort, hL1', List.cons_append] at htl
        exact (List.cons.inj htl).1
      have hlen : l'.length + 1 = L1.length := by
        have := congrArg List.length hL1'
        simpa [hB] using this.symm
      rw [hcell, ← hat]
      omega

namespace IsFlagData

variable {c : ℕ} {K : Set (Finset ℕ)} {s u : Finset ℕ} {L₁ L₂ w₁ w₂ : List ℕ}
  (hf : IsFlagData n c s u L₁ L₂ w₁ w₂)
include hf

theorem mem_left {q : ℕ} (hq : q ∈ L₁) : q ∈ u ∧ Finset.equivBitIndices q ⊂ s :=
  mem_filter.1 ((mem_sort _).1 (hf.left_eq ▸ hq))

omit hf in
/-- The numbers inside `s` increase with their renumbering. -/
theorem strictMonoOn_lowNumber (h : IsLinkChain n c K s u) :
    StrictMonoOn (lowNumber s) (lowPart s u : Set ℕ) := fun a ha b hb hab => by
  have ha' := mem_filter.1 (mem_coe.1 ha)
  have hb' := mem_filter.1 (mem_coe.1 hb)
  have hne'' : Finset.equivBitIndices a ≠ Finset.equivBitIndices b :=
    fun e => hab.ne (Finset.equivBitIndices.injective e)
  have hsub' := (h.isChain_low (mem_coe.2 (mem_image_of_mem _ (mem_coe.1 ha)))
    (mem_coe.2 (mem_image_of_mem _ (mem_coe.1 hb))) hne'').resolve_right fun hh =>
      hab.not_ge (le_of_equivBitIndices_subset hh)
  refine lt_of_le_of_ne (le_of_equivBitIndices_subset ?_) fun e =>
    hab.ne (lowNumber_injOn ha'.2.subset hb'.2.subset e)
  rw [equivBitIndices_lowNumber, equivBitIndices_lowNumber]
  exact image_subset_image (f := rankIn s) hsub'

/-- The listing of the join: odd numbers for the sets inside, even ones for the gained vertices. -/
theorem listing_nodup :
    (L₁.map (fun q => 2 * lowNumber s q + 1) ++ w₂.map (2 * ·)).Nodup := by
  refine List.nodup_append.2 ⟨?_, hf.nodup_right.map fun a b (e : 2 * a = 2 * b) => by omega,
    fun a ha b hb e => ?_⟩
  · exact (hf.left_eq ▸ Finset.sort_nodup _ _ : L₁.Nodup).map_on fun a ha b hb e =>
      lowNumber_injOn (hf.mem_left ha).2.subset (hf.mem_left hb).2.subset (by simpa using e)
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hb
    omega

theorem listing_toFinset :
    (L₁.map (fun q => 2 * lowNumber s q + 1) ++ w₂.map (2 * ·)).toFinset =
      ((lowPart s u).image (lowNumber s)).image (2 * · + 1) ∪
        ((upPart s u).biUnion fun q => Finset.equivBitIndices q \ s).image (2 * ·) := by
  rw [List.toFinset_append, hf.right_toFinset]
  congr 1
  · ext a
    simp [hf.left_eq]
  · ext a
    simp

theorem listing_inversions (h : IsLinkChain n c K s u) :
    (-1 : ℤˣ) ^ inversions (L₁.map (fun q => 2 * lowNumber s q + 1) ++ w₂.map (2 * ·)) =
      shuffleSign (((lowPart s u).image (lowNumber s)).image (2 * · + 1))
          (w₂.toFinset.image (2 * ·)) * (-1) ^ inversions w₂ := by
  have hnd := hf.listing_nodup
  have h1 : inversions (L₁.map fun q => 2 * lowNumber s q + 1) = 0 := by
    refine inversions_eq_zero (List.pairwise_map.2 (hf.left_eq ▸
      (Finset.pairwise_sort _ (· ≤ ·)).imp_of_mem fun {a b} ha hb hab => ?_))
    have := (IsFlagData.strictMonoOn_lowNumber h).monotoneOn (mem_coe.2 ((mem_sort _).1 ha))
      (mem_coe.2 ((mem_sort _).1 hb)) hab
    omega
  have h2 : inversions (w₂.map (2 * ·)) = inversions w₂ :=
    inversions_map (f := (2 * ·)) fun a _ b _ hab => by simp only; omega
  rw [inversions_append (List.nodup_append.1 hnd).1 (List.nodup_append.1 hnd).2.1, h1, h2,
    zero_add, pow_add, mul_comm, shuffleSign]
  congr 4
  all_goals
    ext a
    simp [hf.left_eq]

theorem length_eq : L₁.length + L₂.length = u.card := by
  rw [← List.length_append, ← hf.sort_eq, length_sort]

/-- The rows of the places along the two listings are lower triangular with positive diagonal. -/
theorem det_pos {k : ℕ} (hu : u.card = k) :
    0 < (Matrix.of fun i j : Fin k => linkPlace s (u.orderEmbOfFin hu i)
      ((L₁.map (fun q => 2 * lowNumber s q + 1) ++ w₂.map (2 * ·)).getD j 0)).det := by
  set W := L₁.map (fun q => 2 * lowNumber s q + 1) ++ w₂.map (2 * ·) with hW
  have hWlen : W.length = k := by
    rw [hW, List.length_append, List.length_map, List.length_map, hf.length_right, hf.length_eq,
      hu]
  have hrowq : ∀ j : Fin k, u.orderEmbOfFin hu j = (L₁ ++ L₂).getD j 0 := fun j => by
    rw [orderEmbOfFin_apply, List.getD_eq_getElem _ _ (by
      rw [List.length_append, hf.length_eq, hu]; exact j.isLt)]
    simp only [hf.sort_eq, Fin.getElem_fin]
  have htri : ∀ i j : Fin k, (i ≤ j) →
      ((Matrix.of fun i j : Fin k => linkPlace s (u.orderEmbOfFin hu i) (W.getD j 0)) i j = 0 ↔
          i < j) ∧
        0 ≤ (Matrix.of fun i j : Fin k => linkPlace s (u.orderEmbOfFin hu i) (W.getD j 0)) i j := by
    intro i j hij
    simp only [Matrix.of_apply, hrowq, hW]
    have hjlt : (j : ℕ) < W.length := hWlen.symm ▸ j.isLt
    have hilt : (i : ℕ) < (L₁ ++ L₂).length := by
      rw [List.length_append, hf.length_eq, hu]; exact i.isLt
    have hjlt' := hjlt
    rw [hW] at hjlt'
    rw [List.getD_eq_getElem _ _ hilt, List.getD_eq_getElem _ _ hjlt']
    have hij' : (i : ℕ) ≤ j := hij
    rw [Fin.lt_def]
    by_cases hi : (i : ℕ) < L₁.length
    · rw [List.getElem_append_left hi]
      have hql := hf.mem_left (List.getElem_mem hi)
      by_cases hj : (j : ℕ) < L₁.length
      · rw [List.getElem_append_left (by simpa using hj), List.getElem_map, linkPlace_odd]
        by_cases hij2 : (i : ℕ) = j
        · rw [if_pos ⟨hql.2, by simp only [hij2]⟩]
          simp [hij2]
        · rw [if_neg fun hh => hij2 ((List.Nodup.getElem_inj_iff
            (hf.left_eq ▸ Finset.sort_nodup _ _ : L₁.Nodup)).1
            (lowNumber_injOn hql.2.subset (hf.mem_left (List.getElem_mem hj)).2.subset hh.2))]
          exact ⟨iff_of_true rfl (by omega), le_rfl⟩
      · rw [List.getElem_append_right (by simpa using hj), List.getElem_map, linkPlace_even,
          if_neg fun hh => hh.1 hql.2]
        exact ⟨iff_of_true rfl (by omega), le_rfl⟩
    · have hi' : (i : ℕ) - L₁.length < L₂.length := by
        rw [List.length_append] at hilt; omega
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega),
        List.getElem_map, linkPlace_even]
      simp only [List.length_map, hf.right_getElem _ hi', List.mem_toFinset]
      have hqu : ¬Finset.equivBitIndices (L₂[(i : ℕ) - L₁.length]'hi') ⊂ s := by
        have hm := List.getElem_mem hi'
        exact (mem_filter.1 ((mem_sort (· ≤ ·)).1
          (hf.right_eq.subst (motive := fun l => _ ∈ l) hm))).2
      have hjl : (j : ℕ) - L₁.length < w₂.length := by
        rw [hf.length_right]
        have := hf.length_eq
        have := j.isLt
        omega
      have hmem : w₂[(j : ℕ) - L₁.length]'hjl ∈ w₂.take ((i : ℕ) - L₁.length + 1) ↔
          (j : ℕ) ≤ i := by
        refine ⟨fun hh => ?_, fun hle => List.mem_iff_getElem.2
          ⟨(j : ℕ) - L₁.length, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩⟩
        obtain ⟨r, hr, e⟩ := List.getElem_of_mem hh
        rw [List.getElem_take] at e
        rw [List.length_take] at hr
        have := (List.Nodup.getElem_inj_iff hf.nodup_right).1 e
        omega
      split_ifs with hh
      · refine ⟨iff_of_false ?_ fun hlt' => absurd (hmem.1 hh.2) (by omega), by positivity⟩
        refine inv_ne_zero (Nat.cast_ne_zero.2 (card_ne_zero.2
          ⟨_, List.mem_toFinset.2 hh.2⟩))
      · refine ⟨iff_of_true rfl ?_, le_rfl⟩
        by_contra hc
        exact hh ⟨hqu, hmem.2 (by omega)⟩
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => ((htri i j (le_of_lt hij)).1).2 hij]
  exact prod_pos fun i _ => ((htri i i le_rfl).2).lt_of_ne' fun e =>
    lt_irrefl i (((htri i i le_rfl).1).1 e)

/-- The inversions of the listing inside `s`, read after renumbering. -/
theorem inversions_lower (h : IsLinkChain n c K s u) :
    inversions (flagList ∅ ((((lowPart s u).image (lowNumber s)).sort (· ≤ ·)).map
      Finset.equivBitIndices ++ [range s.card])) = inversions w₁ := by
  have e : ((lowPart s u).sort (· ≤ ·)).map (Finset.equivBitIndices ∘ lowNumber s) =
      (((lowPart s u).sort (· ≤ ·)).map Finset.equivBitIndices).map (Finset.image (rankIn s)) := by
    rw [List.map_map]
    exact List.map_congr_left fun q _ => equivBitIndices_lowNumber s q
  rw [sort_image_eq_map _ (IsFlagData.strictMonoOn_lowNumber h), List.map_map, e, ← hf.left_eq,
    ← image_rankIn s,
    show [s.image (rankIn s)] = [s].map (Finset.image (rankIn s)) from rfl,
    ← List.map_append, ← image_empty (rankIn s),
    flagList_map (U := s) (rankIn_strictMonoOn s) _ _ (empty_subset s) ?_, hf.left_flag,
    inversions_map ((rankIn_strictMonoOn s).mono fun a ha => ?_)]
  · exact mem_coe.2 (hf.left_toFinset ▸ List.mem_toFinset.2 ha)
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      exact (hf.mem_left hq).2.subset
    · exact (List.mem_singleton.1 hr).subset

end IsFlagData

/-- The signs met at a simplex of the link cancel. -/
theorem even_link_exponent (n c p t a b : ℕ) (ht : 1 ≤ t) (hp : p + b + c = n + 1)
    (hl : t + a = p) :
    Even (c * (n + 1 - t + 1) + (t - 1) * (a + b) + b + c * (n + p) + p * (n + 1 + c + p) +
      (p + t) * (n + 1)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain rfl : p = 1 + t + a := hl.symm
  obtain rfl : n = t + a + b + c := by omega
  rw [show t + a + b + c + 1 - (1 + t) = a + b + c by omega, Nat.add_sub_cancel_left]
  simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one, false_iff, iff_false]
  by_cases Even c <;> by_cases Even t <;> by_cases Even a <;> by_cases Even b <;>
    simp_all [-Nat.not_even_iff_odd]

open Classical in
/-- The orientation of a top simplex of the link. -/
theorem orient_natDual_link {c : ℕ} {K : Set (Finset ℕ)} (hK : IsFiniteComplex K)
    (σ : Finset ℕ → ℤˣ) {s u : Finset ℕ} (h : IsLinkChain n c K s u)
    {L₁ L₂ w₁ w₂ : List ℕ} (hf : IsFlagData n c s u L₁ L₂ w₁ w₂)
    (htop : ((A.natDual c K hK (natSign σ)).link (Finset.equivBitIndices.symm s)).IsTop u) :
    ((A.natDual c K hK (natSign σ)).link (Finset.equivBitIndices.symm s)).orient u =
      (-1) ^ (c * (n + 1 - (linkCell s u).card + 1)) *
        ((-1) ^ (((linkCell s u).card - 1) * u.card) *
          ((-1) ^ inversions w₁ * (-1) ^ inversions w₂ *
            natSign σ (s.sort (· ≤ ·) ++ w₂.toFinset.sort (· ≤ ·)))) * (-1) ^ L₂.length := by
  set v := Finset.equivBitIndices.symm s with hv
  have hins : ∃ X, A.natLabel c K (natSign σ) (insert v u) = some X ∧
      (insert v u).card + c = X.1 + 1 := by
    obtain ⟨X, hX, hXc⟩ := htop
    refine ⟨X, ?_, by rw [card_insert_of_notMem h.1]; omega⟩
    rw [← hX]
    exact (if_neg (not_or.2 ⟨h.1, h.2.1.ne_empty⟩)).symm
  refine (if_pos htop).trans ?_
  rw [show (A.natDual c K hK (natSign σ)).orient (insert v u) = _ from if_pos hins]
  have hdo : ∀ l : List (Finset ℕ), flagSign (natSign σ) l =
      flagSign (fun _ => (1 : ℤˣ)) l * (if l = [] then 1 else natSign σ (flagList ∅ l)) := by
    rintro (_ | ⟨a, l⟩)
    · simp [flagSign]
    · simp [flagSign]
  have hsh : shuffleSign u {v} = (-1) ^ L₂.length := by
    rw [shuffleSign]
    congr 1
    rw [hf.right_eq, length_sort]
    have hv' : Finset.equivBitIndices v = s := Equiv.apply_symm_apply _ _
    have hlt : ∀ q q', Finset.equivBitIndices q ⊂ Finset.equivBitIndices q' → q < q' :=
      fun q q' hqq =>
        lt_of_le_of_ne (le_of_equivBitIndices_subset hqq.subset) fun e => hqq.ne (e ▸ rfl)
    refine card_nbij' (fun p => p.1) (fun q => (q, v)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      rw [mem_product, mem_singleton] at hp1
      refine mem_filter.2 ⟨hp1.1, fun hl => ?_⟩
      have := hlt p.1 v (hv'.symm ▸ hl)
      rw [hp1.2] at hp2
      omega
    · intro q hq
      exact mem_filter.2 ⟨mem_product.2 ⟨(mem_filter.1 hq).1, mem_singleton_self v⟩,
        hlt v q (hv'.symm ▸ h.ssubset hq)⟩
    · intro p hp
      obtain ⟨hp1, -⟩ := mem_filter.1 hp
      rw [mem_product, mem_singleton] at hp1
      exact Prod.ext rfl hp1.2.symm
    · intro q _
      rfl
  rw [hsh, hf.insert_eq, hdo, hf.head_card, if_neg (by simp), hf.flag_eq,
    natSign_append σ hf.nodup_left hf.nodup_right, hf.left_toFinset]
  rfl

open Classical in
/-- The orientation of the simplex of the join to which one of the link goes. -/
theorem orient_joinPlain_link {c : ℕ} {K : Set (Finset ℕ)} (hK : IsFiniteComplex K)
    (σ : Finset ℕ → ℤˣ) {s u : Finset ℕ} (hs : s ∈ K) (hne : s.Nonempty)
    (hcard : s.card + c ≤ n + 1) {x : Σ i, D.Label i}
    (hx : x = A.stratum s.card (natSign σ (s.sort (· ≤ ·))))
    (h : IsLinkChain n c K s u) {L₁ L₂ w₁ w₂ : List ℕ} (hf : IsFlagData n c s u L₁ L₂ w₁ w₂)
    {w : Finset ℕ} (hw : w = ((lowPart s u).image (lowNumber s)).image (2 * · + 1) ∪
      ((upPart s u).biUnion fun q => Finset.equivBitIndices q \ s).image (2 * ·))
    (hwT : (StratifiedComplex.joinPlain (c + 1) x (link K s) (hK.link hs) (plainSign n c σ s)
      (A.lowerSphere s.card x.1)).IsTop w) :
    (StratifiedComplex.joinPlain (c + 1) x (link K s) (hK.link hs) (plainSign n c σ s)
      (A.lowerSphere s.card x.1)).orient w =
      plainSign n c σ s w₂.toFinset *
        ((-1) ^ ((s.card + (linkCell s u).card) * (n + 1)) * (-1) ^ inversions w₁) *
          shuffleSign (((lowPart s u).image (lowNumber s)).image (2 * · + 1))
            (w₂.toFinset.image (2 * ·)) := by
  obtain ⟨hodd, heven, -⟩ := IsLinkChain.image_data A σ h hcard hne hx hw
  refine (if_pos hwT).trans ?_
  rw [hodd, heven, hf.right_toFinset]
  congr 2
  rcases h.linkCell_eq with ⟨he, hce⟩ | ⟨hne', hce, hlt⟩
  · have hw1 := hf.left_flag
    rw [hf.left_eq, he, sort_empty, List.map_nil, List.nil_append] at hw1
    rw [if_pos (by rw [he, image_empty]), hce, ← hw1]
    simp [flagList, inversions_eq_zero (Finset.pairwise_sort s (· ≤ ·)), ← two_mul,
      mul_assoc, pow_mul]
  · rw [if_neg (hne'.image _).ne_empty]
    have hchain := h.isNatChain_low hne'
    have e : natChainOf ((lowPart s u).image (lowNumber s)) =
        (natChainOf (lowPart s u)).image (Finset.image (rankIn s)) := by
      simp only [natChainOf, image_image]
      exact image_congr fun q _ => equivBitIndices_lowNumber s q
    have hd : (dualCell (natChainOf ((lowPart s u).image (lowNumber s)))).card =
        (linkCell s u).card := by
      rw [e, dualCell_image h.isChain_low (show (natChainOf (lowPart s u)).Nonempty from
        hne'.image _), ← hce,
        card_image_of_injOn ((rankIn_strictMonoOn s).injOn.mono (coe_subset.2 hlt.subset))]
    have hxv : (x.1 : ℕ) = n + 1 - s.card := by
      rw [hx, A.stratum_fst_val hne.card_pos (by omega)]
    have hStop : ∃ X, A.lowerLabel s.card x.1 ((lowPart s u).image (lowNumber s)) = some X ∧
        ((lowPart s u).image (lowNumber s)).card + (↑x.1 + 1) = X.1 + 1 := by
      refine ⟨A.stratum (linkCell s u).card 1, ?_, ?_⟩
      · rw [lowerLabel, if_pos ⟨hchain, by rw [hxv]; omega⟩, hd]
      · have hpos : 0 < (linkCell s u).card :=
          ((h.2.2.1.2.1 _ (dualCell_spec h.2.2.1.2.2 h.2.2.1.nonempty_chain).1).2).card_pos
        have := card_lt_card hlt
        rw [card_image_of_injOn (IsFlagData.strictMonoOn_lowNumber h).injOn,
          A.stratum_fst_val hpos (by omega), hxv]
        have hL1 : L₁.length = (lowPart s u).card := hf.left_eq ▸ length_sort _
        have := hf.card_left
        omega
    rw [show (A.lowerSphere s.card x.1).orient _ = _ from if_pos hStop, hd, hf.inversions_lower h,
      neg_neg,
      Nat.add_comm s.card]

open Classical in
/-- The places of the barycentres carry the orientation of the link to that of the join. -/
theorem orientation_linkPlace {c : ℕ} {K : Set (Finset ℕ)} (hK : IsFiniteComplex K)
    (σ : Finset ℕ → ℤˣ) {s : Finset ℕ} (hs : s ∈ K) (hne : s.Nonempty)
    (hcard : s.card + c ≤ n + 1) {x : Σ i, D.Label i}
    (hx : x = A.stratum s.card (natSign σ (s.sort (· ≤ ·))))
    (u w : Finset ℕ) (k : ℕ) (hu : u.card = k) (hw : w.card = k) (M : Matrix (Fin k) (Fin k) ℝ)
    (huT : ((A.natDual c K hK (natSign σ)).link (Finset.equivBitIndices.symm s)).IsTop u)
    (hwT : (StratifiedComplex.joinPlain (c + 1) x (link K s) (hK.link hs) (plainSign n c σ s)
      (A.lowerSphere s.card x.1)).IsTop w)
    (hrow : ∀ i, (Pi.single (w.orderEmbOfFin hw i) 1 : ℕ → ℝ) =
      ∑ j, M i j • linkPlace s (u.orderEmbOfFin hu j)) :
    0 < ((((A.natDual c K hK (natSign σ)).link (Finset.equivBitIndices.symm s)).orient u : ℤ) : ℝ) *
      (((StratifiedComplex.joinPlain (c + 1) x (link K s) (hK.link hs) (plainSign n c σ s)
        (A.lowerSphere s.card x.1)).orient w : ℤ) : ℝ) * M.det := by
  obtain ⟨X, hX, hXc⟩ := huT
  have hlab := A.label_natDual_link (c := c) hK σ (s := s) u
  rw [hX] at hlab
  split_ifs at hlab with h
  have hpos : 0 < (linkCell s u).card :=
    ((h.2.2.1.2.1 _ (dualCell_spec h.2.2.1.2.2 h.2.2.1.nonempty_chain).1).2).card_pos
  have hXt : (X.1 : ℕ) = n + 1 - (linkCell s u).card := by
    rw [Option.some.inj hlab, A.stratum_fst_val hpos (by
      have := h.2.2.2 _ (dualCell_spec h.2.2.1.2.2 h.2.2.1.nonempty_chain).1
      rw [linkCell]; omega)]
  obtain ⟨L₁, L₂, w₁, w₂, hf⟩ := h.exists_isFlagData (by omega)
  set W := L₁.map (fun q => 2 * lowNumber s q + 1) ++ w₂.map (2 * ·) with hW
  have hWset := hf.listing_toFinset
  have hWlen : W.length = k := by
    rw [hW, List.length_append, List.length_map, List.length_map, hf.length_right, hf.length_eq,
      hu]
  have hvanish : ∀ q ∈ u, ∀ a, a ∉ W.toFinset → linkPlace s q a = 0 := fun q hq a ha => by
    rw [hWset] at ha
    rcases Nat.even_or_odd' a with ⟨b, rfl | rfl⟩
    · rw [linkPlace_even, if_neg]
      rintro ⟨hl, hb⟩
      exact ha (mem_union_right _ (mem_image_of_mem _
        (mem_biUnion.2 ⟨q, mem_filter.2 ⟨hq, hl⟩, hb⟩)))
    · rw [linkPlace_odd, if_neg]
      rintro ⟨hl, rfl⟩
      exact ha (mem_union_left _ (mem_image_of_mem _
        (mem_image_of_mem _ (mem_filter.2 ⟨hq, hl⟩))))
  have hwW : w = W.toFinset := by
    refine eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨i, rfl⟩ : ∃ i, w.orderEmbOfFin hw i = a :=
        Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact ha)
      by_contra hn
      have h1 := congrFun (hrow i) (w.orderEmbOfFin hw i)
      rw [Pi.single_eq_same, Finset.sum_apply, sum_eq_zero fun j _ => ?_] at h1
      · exact one_ne_zero h1
      · rw [Pi.smul_apply, hvanish _ (orderEmbOfFin_mem u hu j) _ hn, smul_zero]
    · rw [List.toFinset_card_of_nodup hf.listing_nodup, hWlen, hw]
  set d := (Matrix.of fun i j : Fin k =>
    linkPlace s (u.orderEmbOfFin hu i) (w.orderEmbOfFin hw j)).det with hd
  have hMdet : M.det * d = 1 := by
    rw [hd, ← Matrix.det_mul]
    refine (congrArg Matrix.det (?_ : _ = (1 : Matrix (Fin k) (Fin k) ℝ))).trans Matrix.det_one
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrFun (hrow i) (w.orderEmbOfFin hw j)
    rw [Finset.sum_apply, Pi.single_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    refine h1.symm.trans (if_congr ⟨fun e => ((w.orderEmbOfFin hw).injective e).symm,
      fun e => by rw [e]⟩ rfl rfl)
  have hdp := hf.det_pos hu
  rw [det_listing hw hf.listing_nodup hwW.symm
    (fun i : Fin k => linkPlace s (u.orderEmbOfFin hu i)), hf.listing_inversions h, ← hd] at hdp
  rw [A.orient_natDual_link hK σ h hf ⟨X, hX, hXc⟩,
    A.orient_joinPlain_link hK σ hs hne hcard hx h hf (hwW.trans hWset) hwT, plainSign,
    eq_inv_of_mul_eq_one_left hMdet]
  have hE := even_link_exponent n c s.card (linkCell s u).card L₁.length L₂.length hpos
    hf.card_right hf.card_left
  rw [hf.length_eq] at hE
  set SH := shuffleSign (((lowPart s u).image (lowNumber s)).image (2 * · + 1))
    (w₂.toFinset.image (2 * ·))
  set N := natSign σ (s.sort (· ≤ ·) ++ w₂.toFinset.sort (· ≤ ·))
  set i1 := ((-1 : ℤˣ) ^ inversions w₁)
  set i2 := ((-1 : ℤˣ) ^ inversions w₂)
  rw [← Int.cast_mul, ← Units.val_mul]
  have key : ((-1 : ℤˣ) ^ (c * (n + 1 - (linkCell s u).card + 1)) *
      ((-1) ^ (((linkCell s u).card - 1) * u.card) * (i1 * i2 * N)) * (-1) ^ L₂.length) *
      ((-1) ^ (c * (n + s.card)) * (-1) ^ (s.card * (n + 1 + c + s.card)) * N *
        ((-1) ^ ((s.card + (linkCell s u).card) * (n + 1)) * i1) * SH) = SH * i2 := by
    calc _ = ((-1 : ℤˣ) ^ (c * (n + 1 - (linkCell s u).card + 1) +
          ((linkCell s u).card - 1) * u.card + L₂.length + c * (n + s.card) +
          s.card * (n + 1 + c + s.card) + (s.card + (linkCell s u).card) * (n + 1))) *
          (i1 * i1) * (N * N) * (SH * i2) := by
          simp only [pow_add]; ac_rfl
      _ = _ := by rw [hE.neg_one_pow, Int.units_mul_self i1, Int.units_mul_self N, one_mul,
          one_mul, one_mul]
  rw [key]
  rcases Int.units_eq_one_or (SH * i2) with e | e <;> rw [e] at hdp ⊢ <;> simpa using hdp

open Classical in
/-- The link of the barycentre of `s` in the decorated dual is the join of the plain link of `s`
with the transverse sphere, and the barycentres of the link go to their places `linkPlace`. -/
theorem exists_iso_natDual_link {c : ℕ} {K : Set (Finset ℕ)} (hK : IsFiniteComplex K)
    (σ : Finset ℕ → ℤˣ) {s : Finset ℕ} (hs : s ∈ K) (hne : s.Nonempty)
    (hcard : s.card + c ≤ n + 1) {x : Σ i, D.Label i}
    (hx : x = A.stratum s.card (natSign σ (s.sort (· ≤ ·)))) :
    (A.natDual c K hK (natSign σ)).label {Finset.equivBitIndices.symm s} = some x ∧
    ∃ e : StratifiedComplex.Iso
        ((A.natDual c K hK (natSign σ)).link (Finset.equivBitIndices.symm s))
        (StratifiedComplex.joinPlain (c + 1) x (link K s) (hK.link hs) (plainSign n c σ s)
          (A.lowerSphere s.card x.1)),
      ∀ y, (e.toHomeomorph y).1 = StratifiedComplex.evalAt _ (linkPlace s) y := by
  have hxv : (x.1 : ℕ) = n + 1 - s.card := by
    rw [hx, A.stratum_fst_val hne.card_pos (by omega)]
  refine ⟨?_, ?_⟩
  · change A.natLabel c K _ _ = _
    have e : natChainOf {Finset.equivBitIndices.symm s} = {s} := by
      rw [natChainOf, image_singleton, Equiv.apply_symm_apply]
    rw [natLabel, e, if_pos ⟨⟨singleton_nonempty _, by rw [e]; simpa using ⟨hs, hne⟩,
      by rw [e]; simp [IsChain.singleton]⟩, by simpa using hcard⟩]
    rw [dualCell, dif_pos (singleton_nonempty s), inf'_singleton, id_eq, hx]
  set J := StratifiedComplex.joinPlain (c + 1) x (link K s) (hK.link hs) (plainSign n c σ s)
    (A.lowerSphere s.card x.1)
  let g' : ℕ → ℕ → ℝ := fun k => Pi.single k 1
  have hg' : ∀ z : J.Space, StratifiedComplex.evalAt J g' z = z.1 := fun z => by
    funext k
    simp only [StratifiedComplex.evalAt, g', Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq]
    split_ifs with hk
    · rfl
    · exact (z.2.2.1 k hk).symm
  have hfwd := A.placeSum_spec (hK := hK) (σ := σ) hs hne hcard hx
  have hback := A.exists_evalAt_linkPlace_eq (hK := hK) (σ := σ) hs hne hcard hxv
  have hinj' : Function.Injective (StratifiedComplex.evalAt J g') := fun a b h => by
    rw [hg', hg'] at h
    exact Subtype.ext h
  have hrange : Set.range (StratifiedComplex.evalAt
      ((A.natDual c K hK (natSign σ)).link (Finset.equivBitIndices.symm s)) (linkPlace s)) =
      Set.range (StratifiedComplex.evalAt J g') := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun y => ?_)
      (Set.range_subset_iff.2 fun z => ?_)
    · obtain ⟨z, hz, -⟩ := hfwd y
      exact ⟨z, (hg' z).trans hz⟩
    · obtain ⟨y, hy⟩ := hback z
      exact ⟨y, hy.trans (hg' z).symm⟩
  refine ⟨StratifiedComplex.isoOfEmbeddings _ J (linkPlace s) g'
    (A.injective_evalAt_linkPlace (c := c) hK σ) hinj' hrange (fun y z hyz => ?_)
    (fun u w k hu hw M huT hwT _ _ hrow =>
      A.orientation_linkPlace hK σ hs hne hcard hx u w k hu hw M huT hwT hrow), fun y => ?_⟩
  · obtain ⟨z', hz', hl⟩ := hfwd y
    rw [hg'] at hyz
    obtain rfl : z = z' := Subtype.ext (hyz.symm.trans hz'.symm)
    exact hl
  · rw [← hg']
    exact StratifiedComplex.evalAt_isoOfEmbeddings _ J _ g' _ hinj' hrange _ _ y

end OrbifoldLabels

end DefectTQFT

end
