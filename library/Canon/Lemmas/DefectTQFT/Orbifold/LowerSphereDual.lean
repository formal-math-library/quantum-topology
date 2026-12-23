/-
Transverse spheres as decorated duals.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.DualBordism
import Canon.Lemmas.DefectTQFT.Orbifold.LowerSphereModels
import Canon.Lemmas.DefectTQFT.TrivialRT.DA.SideFilling
import Canon.Lemmas.FurtherTheory.RTDefect.JoinSuspension
import Canon.Lemmas.FurtherNotions.DefectData.UnderlyingIso

/-!
# Transverse spheres as decorated duals

The sphere transverse to the dual of a simplex with `p` vertices is the decorated dual of the
boundary of a simplex with `p` vertices. So it is modelled on any adjacency maps that put the
transverse spheres around the labels, and it is a sphere: the link of a vertex in the dual of the
boundary of a simplex with one more vertex.

## Main results

* `DefectTQFT.OrbifoldLabels.lowerSphere_eq_natDual`: the transverse sphere is a dual.
* `DefectTQFT.OrbifoldLabels.isModelledAt_lowerSphere`: its models.
* `DefectTQFT.OrbifoldLabels.exists_equivalent_underlying_lowerSphere`: it is a sphere.
-/

noncomputable section

open Finset Pachner

namespace DefectTQFT

universe u

open StratifiedComplex

/-- The number of vertices of a proper face. -/
theorem card_lt_of_mem_boundary {p : ℕ} {t : Finset ℕ} (h : t ∈ boundary (range p)) : t.card < p :=
  (card_lt_card (show t ⊂ range p from h)).trans_eq (card_range p)

/-- The least set of a chain comes first. -/
theorem IsNatChain.exists_sort_eq {K : Set (Finset ℕ)} {u : Finset ℕ} (hu : IsNatChain K u) :
    ∃ l, (u.sort (· ≤ ·)).map Finset.equivBitIndices = dualCell (natChainOf u) :: l ∧
      l.length + 1 = u.card := by
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil
    (l := (u.sort (· ≤ ·)).map Finset.equivBitIndices)
    (by simpa [← List.length_eq_zero_iff, length_sort] using hu.1.card_pos.ne')
  obtain ⟨hm, hle⟩ := dualCell_spec hu.2.2 hu.nonempty_chain
  have h (t) : t ∈ natChainOf u ↔ t ∈ a :: l := by
    rw [← hl]
    simp only [natChainOf, mem_image, List.mem_map, mem_sort]
  obtain rfl : dualCell (natChainOf u) = a := by
    refine (List.mem_cons.1 ((h _).1 hm)).resolve_right fun hm' => ?_
    exact ((List.pairwise_cons.1 (hl ▸ hu.pairwise_ssubset)).1 _ hm').not_subset
      (hle a ((h a).2 List.mem_cons_self))
  exact ⟨l, hl, by rw [← List.length_cons (a := dualCell (natChainOf u)), ← hl]; simp⟩

/-- Adding a power of two adds a member to the set that a number stands for. -/
theorem equivBitIndices_add_two_pow {p q : ℕ} (h : p ∉ Finset.equivBitIndices q) :
    Finset.equivBitIndices (q + 2 ^ p) = insert p (Finset.equivBitIndices q) := by
  refine (Equiv.eq_symm_apply _).1 ?_
  rw [Finset.equivBitIndices_symm_apply, sum_insert h, add_comm]
  exact congrArg _ (Finset.equivBitIndices.symm_apply_apply q).symm

/-- The flag listing of a family without `p`, after `p`. -/
theorem flagList_insert {p : ℕ} : ∀ {l : List (Finset ℕ)} {t : Finset ℕ}, (∀ s ∈ l, p ∉ s) →
    flagList (insert p t) (l.map (insert p)) = flagList t l
  | [], _, _ => rfl
  | s :: l, t, h => by
    rw [List.map_cons, flagList, flagList, insert_sdiff_insert,
      sdiff_insert_of_notMem (h s List.mem_cons_self),
      flagList_insert fun r hr => h r (List.mem_cons_of_mem s hr)]

/-- The chains of faces of the boundary of a simplex with the new vertex `p` that start with `p`. -/
theorem isNatChain_boundary_succ {p : ℕ} {t : Finset ℕ} (ht : t.Nonempty) :
    2 ^ p ∉ t ∧ IsNatChain (boundary (range (p + 1))) (insert (2 ^ p) t) ↔
      ∃ s, IsNatChain (boundary (range p)) s ∧ s.image (· + 2 ^ p) = t := by
  have h0 : Finset.equivBitIndices (2 ^ p) = {p} := by simp
  have hbd {F : Finset ℕ} (h : p ∉ F) :
      insert p F ∈ boundary (range (p + 1)) ↔ F ∈ boundary (range p) := by
    rw [mem_boundary, mem_boundary, range_add_one, insert_subset_insert_iff h,
      insert_subset_insert_iff notMem_range_self]
  constructor
  · rintro ⟨hp, -, hmem, hch⟩
    have hq' {q} (hq : q ∈ t) : Finset.equivBitIndices q ∈ natChainOf (insert (2 ^ p) t) :=
      mem_image_of_mem _ (mem_insert_of_mem hq)
    have hsub {q} (hq : q ∈ t) : {p} ⊂ Finset.equivBitIndices q := by
      have hne : Finset.equivBitIndices q ≠ {p} := fun h =>
        hp (Finset.equivBitIndices.injective (h.trans h0.symm) ▸ hq)
      refine ssubset_of_subset_of_ne ?_ hne.symm
      exact (hch (h0 ▸ mem_image_of_mem _ (mem_insert_self _ _)) (hq' hq) hne.symm).resolve_right
        fun h => hne (((hmem _ (hq' hq)).2.subset_singleton_iff).1 h)
    set g : ℕ → ℕ := fun q => Finset.equivBitIndices.symm ((Finset.equivBitIndices q).erase p)
    have hg (q) (hq : q ∈ t) : g q + 2 ^ p = q := Finset.equivBitIndices.injective (by
      rw [equivBitIndices_add_two_pow] <;> rw [Equiv.apply_symm_apply]
      · exact insert_erase (singleton_subset_iff.1 (hsub hq).1)
      · exact notMem_erase _ _)
    have e : natChainOf (t.image g) = (natChainOf t).image fun F => F.erase p := by
      simp only [natChainOf, image_image]
      exact image_congr fun q _ => Equiv.apply_symm_apply _ _
    refine ⟨t.image g, ⟨ht.image g, fun F hF => ?_, ?_⟩, ?_⟩
    · obtain ⟨G, hG, rfl⟩ := mem_image.1 (e ▸ hF)
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hG
      refine ⟨(hbd (notMem_erase _ _)).1 ?_, ?_⟩
      · rw [insert_erase (singleton_subset_iff.1 (hsub hq).1)]
        exact (hmem _ (hq' hq)).1
      · obtain ⟨x, hx, hxp⟩ := exists_of_ssubset (hsub hq)
        exact ⟨x, mem_erase.2 ⟨fun h => hxp (mem_singleton.2 h), hx⟩⟩
    · rw [e, coe_image]
      exact (hch.mono (coe_subset.2 (natChainOf_mono (subset_insert _ _)))).image_of_map_rel _ _ _
        fun _ _ h => erase_subset_erase p h
    · rw [image_image]
      exact (image_congr fun q hq => hg q hq).trans image_id
  · rintro ⟨s, ⟨hne, hmem, hch⟩, rfl⟩
    have hp {F} (hF : F ∈ natChainOf s) : p ∉ F := fun h => by
      simpa using (hmem _ hF).1.1 h
    have e : natChainOf (insert (2 ^ p) (s.image (· + 2 ^ p))) =
        insert {p} ((natChainOf s).image (insert p)) := by
      rw [natChainOf, natChainOf, image_insert, h0, image_image, image_image]
      exact congrArg _ (image_congr fun q hq =>
        equivBitIndices_add_two_pow (hp (mem_image_of_mem _ hq)))
    refine ⟨fun h => ?_, insert_nonempty _ _, ?_, ?_⟩
    · obtain ⟨q, hq, h⟩ := mem_image.1 h
      obtain rfl : q = 0 := by simpa using h
      simpa using (hmem _ (mem_image_of_mem _ hq)).2
    · rw [e, forall_mem_insert, forall_mem_image]
      refine ⟨⟨(hbd (notMem_empty p)).2 ?_, singleton_nonempty p⟩, fun F hF =>
        ⟨(hbd (hp hF)).2 (hmem _ hF).1, insert_nonempty p F⟩⟩
      exact (empty_subset _).trans_ssubset (hmem _ (mem_image_of_mem _ hne.choose_spec)).1
    · rw [e, coe_insert, coe_image]
      refine (hch.image_of_map_rel _ _ _ fun _ _ h => insert_subset_insert p h).insert ?_
      rintro _ ⟨F, -, rfl⟩ -
      exact .inl (singleton_subset_iff.2 (mem_insert_self p F))

/-- The two signs of a flag of faces in a transverse sphere. -/
private theorem neg_flag_sign {n p i a b : ℕ} (ha : 0 < a) (hi : i + p = n + 1)
    (h : a + b + 1 = p) :
    -(-1 : ℤˣ) ^ ((p + a) * (n + 1)) =
      (-1) ^ ((i + 1) * (n + 1 - a + 1)) * (-1) ^ ((a - 1) * b) * (-1) ^ n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain rfl : p = a + 1 + b + 1 := h.symm
  obtain rfl : n = i + a + b + 1 := by omega
  rw [show i + a + b + 1 + 1 - (a + 1) + 1 = i + b + 2 by omega, Nat.add_sub_cancel]
  simp only [← pow_add, ← neg_one_mul ((-1 : ℤˣ) ^ _), ← pow_succ']
  rw [neg_one_pow_congr]
  simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one, iff_false]
  by_cases Even i <;> by_cases Even a <;> by_cases Even b <;> simp_all [-Nat.not_even_iff_odd]

/-- A plain complex is its underlying manifold. -/
theorem StratifiedComplex.underlying_eq_self {n c : ℕ}
    (P : StratifiedComplex (bulkLabels.{u} n) c) : P.underlying = P := by
  have hl (s) : P.underlying.label s = P.label s := by
    refine (congrArg (Option.map · (P.label s)) (funext fun x => ?_)).trans Option.map_id'
    obtain ⟨i, a, rfl⟩ := x
    rfl
  exact ext_of_isTop hl fun s hs => (orient_underlying hs).2

namespace OrbifoldLabels

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)

/-- The transverse sphere is the decorated dual of the boundary of a simplex. -/
theorem lowerSphere_eq_natDual {p i : ℕ} (hp : 2 ≤ p) (hi : i + p = n + 1) :
    A.lowerSphere p i = A.natDual (i + 1) (boundary (range p))
      (isFiniteComplex_boundary (nonempty_range_iff.2 (by omega)))
      (natSign fun F => (-1) ^ i * (-1) ^ ((range p \ F).sum id)) := by
  classical
  have hK := isFiniteComplex_boundary (nonempty_range_iff.2 (by omega : p ≠ 0))
  have hchain (u : Finset ℕ) : (IsNatChain (boundary (range p)) u ∧
      ∀ t ∈ natChainOf u, t.card + (i + 1) ≤ n + 1) ↔
        IsNatChain (properFaces p) u ∧ i + p ≤ n + 1 :=
    ⟨fun h => ⟨h.1, hi.le⟩, fun h => ⟨h.1, fun t ht => by
      have := card_lt_of_mem_boundary (h.1.2.1 t ht).1
      omega⟩⟩
  refine Eq.trans ?_ (A.natDual_congr (c := i + 1)
    (o := fun l => (-1) ^ n * (-1) ^ inversions (l ++ (range p \ l.toFinset).sort (· ≤ ·))) hK
    fun l hl hlK hlc => ?_)
  · have hlab (u : Finset ℕ) : A.lowerLabel p i u = A.natLabel (i + 1) (boundary (range p))
        (fun l => (-1) ^ n * (-1) ^ inversions (l ++ (range p \ l.toFinset).sort (· ≤ ·))) u := by
      by_cases hu : IsNatChain (properFaces p) u ∧ i + p ≤ n + 1
      · have := card_lt_of_mem_boundary
          (hu.1.2.1 _ (dualCell_spec hu.1.2.2 hu.1.nonempty_chain).1).1
        rw [lowerLabel, natLabel, if_pos hu, if_pos ((hchain u).2 hu), A.stratum_eq (by omega)]
      · rw [lowerLabel, natLabel, if_neg hu, if_neg (mt (hchain u).1 hu)]
    refine ext_of_isTop hlab fun u hu => ?_
    obtain ⟨x, hx, hxc⟩ := id hu
    refine (if_pos hu).trans (.trans ?_ (if_pos ⟨x, (hlab u).symm.trans hx, hxc⟩).symm)
    have h : IsNatChain (properFaces p) u ∧ i + p ≤ n + 1 := by
      by_contra h
      exact Option.some_ne_none x (hx.symm.trans (if_neg h))
    obtain ⟨l, hl, hlen⟩ := h.1.exists_sort_eq
    have hpw := h.1.pairwise_ssubset
    obtain ⟨hm, -⟩ := dualCell_spec h.1.2.2 h.1.nonempty_chain
    have ha := (h.1.2.1 _ hm).2.card_pos
    have hx' : (x.1 : ℕ) = n + 1 - (dualCell (natChainOf u)).card := by
      rw [← Option.some_inj.1 ((if_pos h).symm.trans hx), A.stratum_fst_val ha]
      have := card_lt_of_mem_boundary (h.1.2.1 _ hm).1
      omega
    rw [hl] at hpw ⊢
    generalize dualCell (natChainOf u) = s at *
    have hW := (flagList_mono (t := ∅) (l := s :: l)
      (List.pairwise_cons.2 ⟨fun t _ => empty_subset t, hpw.imp fun h => h.subset⟩)).2
    rw [sdiff_empty] at hW
    have hW' : flagList ∅ (s :: l ++ [range p]) = flagList ∅ (s :: l) ++
        (range p \ (flagList ∅ (s :: l)).toFinset).sort (· ≤ ·) := by
      rw [flagList_append, ← hW]
      exact congrArg _ (List.append_nil _)
    rw [hW', flagSign, ← neg_mul, neg_flag_sign (b := l.length) ha hi (by omega)]
    simp only [mul_assoc]
  · obtain ⟨v, hv, e⟩ : ∃ v < p, range p \ l.toFinset = {v} := by
      have h := card_sdiff_of_subset (mem_boundary.1 hlK).1
      rw [List.toFinset_card_of_nodup hl, card_range, show p - l.length = 1 by omega] at h
      obtain ⟨v, hv⟩ := card_eq_one.1 h
      exact ⟨v, mem_range.1 (mem_sdiff.1 (hv ▸ mem_singleton_self v)).1, hv⟩
    simp only [natSign, e, sort_singleton, sum_singleton, id]
    have hcount : (l.toFinset ×ˢ [v].toFinset).filter (fun q => q.2 < q.1) = Ioo v p ×ˢ {v} := by
      ext ⟨a, b⟩
      have h1 : a ∈ l.toFinset ↔ a < p ∧ a ≠ v := by
        rw [← mem_range, ← Finset.sdiff_sdiff_eq_self (mem_boundary.1 hlK).1, e, mem_sdiff,
          mem_singleton]
      simp only [mem_filter, mem_product, h1, mem_Ioo, mem_singleton, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq]
      constructor
      · rintro ⟨⟨⟨h, -⟩, rfl⟩, h'⟩
        exact ⟨⟨h', h⟩, rfl⟩
      · rintro ⟨⟨h, h'⟩, rfl⟩
        exact ⟨⟨⟨h', h.ne'⟩, rfl⟩, h⟩
    rw [inversions_append hl (List.nodup_singleton v), hcount, card_product, Nat.card_Ioo,
      card_singleton, mul_one, inversions_eq_zero (List.pairwise_singleton _ v)]
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hv
    obtain rfl : n = i + v + b := by omega
    simp only [← pow_add, show v + b + 1 - v - 1 = b by omega]
    rw [neg_one_pow_congr]
    simp only [Nat.even_add, add_zero]
    by_cases Even i <;> by_cases Even v <;> by_cases Even b <;> simp_all [-Nat.not_even_iff_odd]

/-- The transverse spheres are modelled on the transverse spheres around the labels. -/
theorem isModelledAt_lowerSphere
    {adj : ∀ i : Fin n, D.Label i.castSucc → ℤˣ → Class D.Label (i + 1)}
    (hadj : ∀ j : Fin n, ∀ h : (j : ℕ) + 1 < n,
      adj ⟨j + 1, h⟩ (A.label j) 1 = Class.mk (A.lowerSphere (n - j) (j + 1)))
    {p i : ℕ} (hp : 2 ≤ p) (hi : i + p = n + 1) {v : ℕ} (hv : v ∈ (A.lowerSphere p i).vertices) :
    IsModelledAt adj (A.lowerSphere p i) v := by
  rw [A.lowerSphere_eq_natDual hp hi] at hv ⊢
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨hm, hne, hc⟩ := A.mem_vertices_natDual.1 hv
  obtain ⟨ω, hω⟩ := exists_isCycleSigns_boundary N ((-1) ^ i)
  have := A.isModelledAt_natDual_of_card_le hadj (c := i + 1) (N := N) (by omega)
    (isFiniteComplex_boundary (nonempty_range_iff.2 (by omega))) hm hne (by omega) (by omega)
    (isSphere_link_boundary hm (by rw [card_range]; omega))
    ⟨hω.mem_of_ne_zero, hω.finite, hω.alternating, fun f _ => hω.boundary f, hω.natSign_eq⟩
  rwa [Equiv.symm_apply_apply] at this

/-- The underlying manifold of a transverse sphere, renumbered, is that of the link of a vertex in
the dual of the boundary of a simplex with one vertex more. -/
theorem underlying_link_natDual {p i : ℕ} (hp : 2 ≤ p) (hi : i + p = n + 1) :
    ((A.natDual i (boundary (range (p + 1))) (isFiniteComplex_boundary nonempty_range_add_one)
      (natSign fun F => (-1) ^ (n + 1 + i) * (-1) ^ ((range (p + 1) \ F).sum id))).link
        (2 ^ p)).underlying = (A.lowerSphere p i).underlying.map (· + 2 ^ p) := by
  classical
  rw [A.lowerSphere_eq_natDual hp hi]
  have hinj : Function.Injective (· + 2 ^ p) := add_left_injective _
  have hS (s) : s ∈ (A.natDual (i + 1) (boundary (range p))
      (isFiniteComplex_boundary (nonempty_range_iff.2 (by omega)))
      (natSign fun F => (-1) ^ i * (-1) ^ ((range p \ F).sum id))).underlying.faces ↔
      IsNatChain (boundary (range p)) s := by
    rw [faces_underlying, A.mem_faces_natDual]
    refine and_iff_left_of_imp fun hu t ht => ?_
    have := card_lt_of_mem_boundary (hu.2.1 t ht).1
    omega
  have hP (t) : t ∈ ((A.natDual i (boundary (range (p + 1)))
      (isFiniteComplex_boundary nonempty_range_add_one)
      (natSign fun F => (-1) ^ (n + 1 + i) * (-1) ^ ((range (p + 1) \ F).sum id))).link
        (2 ^ p)).underlying.faces ↔
      ∃ s, IsNatChain (boundary (range p)) s ∧ s.image (· + 2 ^ p) = t := by
    rw [faces_underlying, mem_faces_link, A.mem_faces_natDual]
    constructor
    · rintro ⟨hv, hne, h, -⟩
      exact (isNatChain_boundary_succ hne).1 ⟨hv, h⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hv, h⟩ := (isNatChain_boundary_succ (hs.1.image _)).2 ⟨s, hs, rfl⟩
      refine ⟨hv, hs.1.image _, h, fun t ht => ?_⟩
      have := card_lt_of_mem_boundary (h.2.1 t ht).1
      omega
  have hl {c} {P : StratifiedComplex D.Label c} {s} (h : s ∈ P.underlying.faces) :
      P.underlying.label s = some ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (faces_underlying P ▸ h)
    exact congrArg (Option.map _) hx
  refine eq_map hinj.injOn (fun s hs => ?_) (fun t ht => ?_) fun s hs => ?_
  · rw [hl hs, hl ((hP _).2 ⟨s, (hS s).1 hs, rfl⟩)]
  · obtain ⟨s, hs, e⟩ := (hP t).1 ht
    exact ⟨s, (hS s).2 hs, e⟩
  · have hsc := (hS s).1 hs.mem_faces
    have ht := (hP _).2 ⟨s, hsc, rfl⟩
    obtain ⟨x, hx, hc⟩ := id hs
    obtain rfl := Option.some_inj.1 ((hl hs.mem_faces).symm.trans hx)
    obtain ⟨hsT, ho⟩ := orient_underlying hs
    obtain ⟨htT, ho'⟩ := orient_underlying
      ⟨_, hl ht, by rwa [card_image_of_injective _ hinj]⟩
    have htT' := (isTop_link htT.mem_faces).1 htT
    have hc' := ((A.mem_faces_natDual).1 htT'.mem_faces).1
    rw [ho', ho, orient_link htT, relabelSign_eq_one fun a _ b _ h => Nat.add_lt_add_right h _,
      mul_one]
    refine (congrArg (· * _) (if_pos htT')).trans (.trans ?_ (if_pos hsT).symm)
    obtain ⟨l, hL, hlen⟩ := hsc.exists_sort_eq
    obtain ⟨l', hL', -⟩ := hc'.exists_sort_eq
    have hpn {q} (hq : q ∈ s) : p ∉ Finset.equivBitIndices q := fun h => by
      simpa using (hsc.2.1 _ (mem_image_of_mem _ hq)).1.1 h
    have hsort : ((insert (2 ^ p) (s.image (· + 2 ^ p))).sort (· ≤ ·)).map Finset.equivBitIndices =
        {p} :: ((s.sort (· ≤ ·)).map Finset.equivBitIndices).map (insert p) := by
      rw [sort_insert (· ≤ ·) (by simp) (mem_faces_link.1 htT.mem_faces).1, List.map_cons,
        sort_image_eq_map s fun a _ b _ h => Nat.add_lt_add_right h _, List.map_map, List.map_map]
      exact congrArg₂ _ (by simp) (List.map_congr_left fun q hq =>
        equivBitIndices_add_two_pow (hpn ((mem_sort _).1 hq)))
    have hd : dualCell (natChainOf (insert (2 ^ p) (s.image (· + 2 ^ p)))) = {p} :=
      (List.cons.inj (hL'.symm.trans hsort)).1
    have hpt {t} (ht : t ∈ (s.sort (· ≤ ·)).map Finset.equivBitIndices) :
        t ⊆ range p ∧ p ∉ t ∧ t.card ≤ p - 1 ∧ t.Nonempty := by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
      obtain ⟨h, hne⟩ := hsc.2.1 _ (mem_image_of_mem _ ((mem_sort _).1 hq))
      exact ⟨h.1, hpn ((mem_sort _).1 hq), Nat.le_sub_one_of_lt (card_lt_of_mem_boundary h), hne⟩
    have hw : List.IsChain (fun a b => a ⊆ b ∧ b.card = a.card + 1)
        (∅ :: (s.sort (· ≤ ·)).map Finset.equivBitIndices) := by
      refine (isChain_grow (b := p - 1) (List.pairwise_cons.2
        ⟨fun t ht => (hpt ht).2.2.2.empty_ssubset, hsc.pairwise_ssubset⟩) ?_ ?_).1
      · rintro t (_ | ⟨_, ht⟩)
        exacts [Nat.zero_le _, (hpt ht).2.2.1]
      · rw [List.length_map, length_sort]
        change s.card + (i + 1) = n + 1 at hc
        omega
    obtain ⟨w, hw', -, hwl, -⟩ := flagList_grow hw
    have hwp : ∀ x ∈ w, x < p := fun x hx =>
      mem_range.1 (mem_flagList (fun t ht => (hpt ht).1) (hw' ▸ hx))
    rw [List.length_map, length_sort] at hwl
    rw [hsort, hd, flagSign, flagList, ← insert_empty_eq p,
      flagList_insert fun t ht => (hpt ht).2.1, hw']
    rw [hL] at hw hw' ⊢
    have ha : (dualCell (natChainOf s)).card = 1 := (List.isChain_cons_cons.1 hw).1.2
    have hsh : shuffleSign (s.image (· + 2 ^ p)) {2 ^ p} = (-1) ^ w.length := by
      rw [shuffleSign_singleton_right, filter_true_of_mem, card_image_of_injective _ hinj, hwl]
      simp only [forall_mem_image]
      refine fun q hq => Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero ?_)
      rintro rfl
      simpa using (hsc.2.1 _ (mem_image_of_mem _ hq)).2
    have hi : inversions (p :: w) = w.length + inversions w := by
      rw [inversions, List.countP_eq_length.2 (by simpa using hwp)]
    have hset : range (p + 1) \ (p :: w).toFinset = range p \ w.toFinset := by
      rw [List.toFinset_cons, range_add_one, insert_sdiff_insert,
        sdiff_insert_of_notMem notMem_range_self]
    rw [flagSign, hw', ha, hsh, sdiff_empty, insert_empty_eq, sort_singleton, card_singleton,
      List.singleton_append, natSign, natSign, hi, hset]
    simp only [Nat.sub_self, zero_mul, zero_add, Nat.add_sub_cancel, ← pow_add]
    rw [show ∀ x y k : ℕ, i * (n + 1) + (n + 1 + i + x + (k + y)) + k =
      (i + 1) * (n + 1) + (i + x + y) + 2 * k by intros; ring, pow_add _ _ (2 * _), pow_mul,
      neg_one_sq, one_pow, mul_one]

/-- The underlying manifold of a transverse sphere is a sphere. -/
theorem exists_equivalent_underlying_lowerSphere {p i : ℕ} (hp : 2 ≤ p) (hi : i + p = n + 1) :
    ∃ o : ℤˣ, Equivalent (A.lowerSphere p i).underlying
      (joinSphere (i + 1) ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} n) (n + 1))) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hp)
  obtain ⟨ω, hω⟩ := exists_isCycleSigns_boundary N ((-1) ^ (n + 1 + i))
  have hm : {N + 1} ∈ boundary (range (N + 1 + 1)) :=
    mem_boundary.2 ⟨by simp, fun h => by simpa using h (mem_range.2 (Nat.succ_pos _))⟩
  obtain ⟨o, -, h⟩ := A.exists_equivalent_natDual_link (c := i) (N := N) (by omega)
    (isFiniteComplex_boundary nonempty_range_add_one) hm (singleton_nonempty _) (by simp)
    (isSphere_link_boundary hm (by simp; omega))
    ⟨hω.mem_of_ne_zero, hω.finite, hω.alternating, fun f _ => hω.boundary f, hω.natSign_eq⟩
  have hv := A.stratum_fst_val one_pos (by omega) 1
  obtain ⟨⟨j, a⟩, hx⟩ : ∃ x, x = A.stratum 1 1 := ⟨_, rfl⟩
  rw [← hx] at hv
  obtain rfl : j = Fin.last n := Fin.ext hv
  obtain ⟨-, e⟩ := h 1 _ (hx.trans (by rw [card_singleton]; exact A.stratum_eq (by omega) _ _))
  have h' := e.map Iso.underlying
  simp only [one_mul, card_singleton] at h'
  have hm : Finset.equivBitIndices.symm {N + 1} = 2 ^ (N + 1) := by simp
  rw [hm, A.underlying_link_natDual hp hi, lowerSphere_one] at h'
  have e' := congrArg underlying (joinSphere_mapLabel (fun j (y : bulkLabels.{u} n j) => y.2 ▸ a)
    (i + 1) ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} n) (n + 1)))
  rw [underlying_mapLabel, underlying_eq_self] at e'
  exact ⟨o, equivalence_equivalent.trans (exists_iso_map _ (add_left_injective _).injOn).nonempty
    (e' ▸ h')⟩

end OrbifoldLabels

end DefectTQFT

end
