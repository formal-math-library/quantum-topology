import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Compact spaces that are stars near each point

A point `p` of a space is the centre of a star with `n` legs when some neighbourhood of `p` consists
of `n` arcs that start at `p` and meet only there. In a compact Hausdorff space in which every point
is such a centre, the sum of the numbers of legs over a large enough finite set of points is even:
between those points the space falls into open arcs, each of which has two ends.
-/

open Set Topology

namespace ComplementaryLemmas.WebEnds

variable {X : Type*} [TopologicalSpace X]

/-- A star with `n` legs around the point `p` of a space: `n` arcs that start at `p`, meet only at
`p` and together fill neighbourhoods of `p`. -/
structure Star (p : X) (n : ℕ) where
  /-- The legs, run through in unit time. -/
  leg : Fin n → ℝ → X
  /-- The legs are continuous. -/
  continuous_leg (i : Fin n) : Continuous (leg i)
  /-- The legs start at the centre. -/
  leg_zero (i : Fin n) : leg i 0 = p
  /-- The legs are injective and meet only at the centre. -/
  eq_of_leg_eq {i j : Fin n} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : leg i s = leg j t) : s = t ∧ (s = 0 ∨ i = j)
  /-- The first parts of the legs form an open set. -/
  isOpen_star {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : IsOpen (insert p (⋃ i, leg i '' Ioo 0 s))

namespace Star

variable {p : X} {n : ℕ} (S : Star p n)

/-- An open part of a leg is open in the space. -/
theorem isOpen_image_Ioo [T2Space X] (i : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    IsOpen (S.leg i '' Ioo a b) := by
  have hcl (j : Fin n) (c d : ℝ) : IsClosed (S.leg j '' Icc c d) :=
    (isCompact_Icc.image (S.continuous_leg j)).isClosed
  have hZ : IsClosed ({p} ∪ (⋃ j : {j // j ≠ i}, S.leg j '' Icc 0 1) ∪
      (S.leg i '' Icc 0 a ∪ S.leg i '' Icc b 1)) :=
    (isClosed_singleton.union (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hcl j 0 1)).union
      ((hcl i 0 a).union (hcl i b 1))
  convert (S.isOpen_star ⟨one_pos, le_rfl⟩).sdiff hZ using 1
  ext x
  simp only [mem_sdiff, mem_insert_iff, mem_union, mem_iUnion, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
    refine ⟨.inr ⟨i, t, ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩, rfl⟩, ⟨fun h => ?_, ?_⟩, ?_, ?_⟩
    · have := (S.eq_of_leg_eq ht' ⟨le_rfl, zero_le_one⟩ (h.trans (S.leg_zero i).symm)).1
      exact (ha.trans_lt ht.1).ne' this
    · rintro ⟨⟨j, hj⟩, s, hs, h⟩
      rcases (S.eq_of_leg_eq ht' hs h.symm).2 with h0 | h0
      · exact (ha.trans_lt ht.1).ne' h0
      · exact hj h0.symm
    · rintro ⟨s, hs, h⟩
      have := (S.eq_of_leg_eq ht' ⟨hs.1, by linarith [hs.2, ht.1, ht.2]⟩ h.symm).1
      linarith [hs.2, ht.1]
    · rintro ⟨s, hs, h⟩
      have := (S.eq_of_leg_eq ht' ⟨by linarith [hs.1, ht.1, ht.2], hs.2⟩ h.symm).1
      linarith [hs.1, ht.2]
  · rintro ⟨h | ⟨j, t, ht, rfl⟩, ⟨h₁, h₂⟩, h₃, h₄⟩
    · exact absurd h h₁
    · obtain rfl : j = i := by
        by_contra hj
        exact h₂ ⟨⟨j, hj⟩, t, Ioo_subset_Icc_self ht, rfl⟩
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · by_contra h
        exact h₃ ⟨t, ⟨ht.1.le, not_lt.1 h⟩, rfl⟩
      · by_contra h
        exact h₄ ⟨t, ⟨not_lt.1 h, ht.2.le⟩, rfl⟩

/-- The closure of an open part of a leg has the two ends in addition. -/
theorem closure_image_Ioo [T2Space X] (i : Fin n) {a b : ℝ} (hab : a < b) :
    closure (S.leg i '' Ioo a b) = S.leg i '' Icc a b := by
  refine (closure_minimal (image_mono Ioo_subset_Icc_self)
    (isCompact_Icc.image (S.continuous_leg i)).isClosed).antisymm ?_
  rw [← closure_Ioo hab.ne]
  exact image_closure_subset_closure_image (S.continuous_leg i)

/-- Let `V` be a finite set that contains the centre and the end of a leg. The component of the
complement of `V` at a point of the leg is an open part of the leg whose two ends lie in `V`. -/
theorem exists_connectedComponentIn_eq [T2Space X] (i : Fin n) {V : Set X} (hV : V.Finite)
    (hp : p ∈ V) (h1 : S.leg i 1 ∈ V) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hx : S.leg i t ∉ V) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ S.leg i a ∈ V ∧ S.leg i b ∈ V ∧
      connectedComponentIn Vᶜ (S.leg i t) = S.leg i '' Ioo a b := by
  have hcl : IsClosed (S.leg i ⁻¹' V) := hV.isClosed.preimage (S.continuous_leg i)
  obtain ⟨a, ⟨ha, haV⟩, ha'⟩ := (isCompact_Icc.inter_right hcl).exists_isGreatest
    (s := Icc 0 t ∩ S.leg i ⁻¹' V) ⟨0, ⟨le_rfl, ht.1.le⟩, by rwa [mem_preimage, S.leg_zero]⟩
  obtain ⟨b, ⟨hb, hbV⟩, hb'⟩ := (isCompact_Icc.inter_right hcl).exists_isLeast
    (s := Icc t 1 ∩ S.leg i ⁻¹' V) ⟨1, ⟨ht.2.le, le_rfl⟩, h1⟩
  have hat : a < t := lt_of_le_of_ne ha.2 fun h => hx (h ▸ haV)
  have htb : t < b := lt_of_le_of_ne hb.1 fun h => hx (h ▸ hbV)
  refine ⟨a, b, ha.1, hat.trans htb, hb.2, haV, hbV, subset_antisymm ?_ ?_⟩
  · refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (S.isOpen_image_Ioo i ha.1 hb.2) ⟨_, mem_connectedComponentIn hx, t, ⟨hat, htb⟩, rfl⟩ ?_
    rw [S.closure_image_Ioo i (hat.trans htb)]
    rintro _ ⟨⟨s, hs, rfl⟩, hsC⟩
    have hsV := connectedComponentIn_subset _ _ hsC
    exact ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => hsV (h ▸ haV),
      lt_of_le_of_ne hs.2 fun h => hsV (h ▸ hbV)⟩, rfl⟩
  · refine (isPreconnected_Ioo.image _
      (S.continuous_leg i).continuousOn).subset_connectedComponentIn ⟨t, ⟨hat, htb⟩, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩ hsV
    rcases le_total s t with h | h
    · exact hs.1.not_ge (ha' ⟨⟨ha.1.trans hs.1.le, h⟩, hsV⟩)
    · exact hs.2.not_ge (hb' ⟨⟨h, hs.2.le.trans hb.2⟩, hsV⟩)

/-- An embedded arc that starts at the centre of a star contains the first part of one leg at
most. -/
theorem eq_of_image_subset [T2Space X] {γ : ℝ → X} (hγ : Continuous γ) {a b : ℝ} (hab : a < b)
    (hinj : InjOn γ (Icc a b)) (hp : γ a = p) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {i j : Fin n}
    (hi : S.leg i '' Ioo 0 s ⊆ γ '' Ioo a b) (hj : S.leg j '' Ioo 0 s ⊆ γ '' Ioo a b) :
    i = j := by
  suffices ∃ k, ∀ i, S.leg i '' Ioo 0 s ⊆ γ '' Ioo a b → i = k by
    obtain ⟨k, hk⟩ := this
    exact (hk i hi).trans (hk j hj).symm
  have hU := (S.isOpen_star hs).preimage hγ
  obtain ⟨u, hau, hu⟩ := exists_Ico_subset_of_mem_nhds (hU.mem_nhds (x := a) (.inl hp)) ⟨b, hab⟩
  obtain ⟨c, hac, hcu, hcb⟩ : ∃ c, a < c ∧ c ≤ u ∧ c ≤ b :=
    ⟨min u b, lt_min hau hab, min_le_left _ _, min_le_right _ _⟩
  have hleg {t : ℝ} (ht : t ∈ Ioo a c) : ∃ k, γ t ∈ S.leg k '' Ioo 0 s := by
    rcases hu ⟨ht.1.le, ht.2.trans_le hcu⟩ with h | h
    · exact absurd (hinj ⟨ht.1.le, ht.2.le.trans hcb⟩ ⟨le_rfl, hab.le⟩ (h.trans hp.symm)) ht.1.ne'
    · exact mem_iUnion.1 h
  obtain ⟨m, hm⟩ := exists_between hac
  obtain ⟨k, hk⟩ := hleg hm
  have hA : γ '' Ioo a c ⊆ S.leg k '' Ioo 0 s := by
    refine (isPreconnected_Ioo.image _ hγ.continuousOn).subset_of_closure_inter_subset
      (S.isOpen_image_Ioo k le_rfl hs.2) ⟨_, ⟨m, hm, rfl⟩, hk⟩ ?_
    rw [S.closure_image_Ioo k hs.1]
    rintro _ ⟨⟨t, ht, rfl⟩, r, hr, h⟩
    obtain ⟨k', r', hr', h'⟩ := hleg hr
    have := (S.eq_of_leg_eq ⟨ht.1, ht.2.trans hs.2⟩ ⟨hr'.1.le, hr'.2.le.trans hs.2⟩
      (h.symm.trans h'.symm)).1
    exact ⟨t, this ▸ hr', rfl⟩
  refine ⟨k, fun i hi => ?_⟩
  have hcl : IsClosed (γ '' Icc c b) := (isCompact_Icc.image hγ).isClosed
  have h0 : S.leg i 0 ∈ (γ '' Icc c b)ᶜ := by
    rw [S.leg_zero, ← hp]
    rintro ⟨t, ht, h⟩
    have := hinj ⟨hac.le.trans ht.1, ht.2⟩ ⟨le_rfl, hab.le⟩ h
    linarith [ht.1]
  obtain ⟨v, hv, hv'⟩ := exists_Ico_subset_of_mem_nhds
    ((hcl.isOpen_compl.preimage (S.continuous_leg i)).mem_nhds h0) ⟨1, one_pos⟩
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hv hs.1)
  have hts : t ∈ Ioo 0 s := ⟨ht, ht'.trans_le (min_le_right _ _)⟩
  obtain ⟨r, hr, h⟩ := hi ⟨t, hts, rfl⟩
  have hrc : r < c := by
    by_contra hrc
    exact hv' ⟨ht.le, ht'.trans_le (min_le_left _ _)⟩ ⟨r, ⟨not_lt.1 hrc, hr.2.le⟩, h⟩
  obtain ⟨t', ht', h'⟩ := hA ⟨r, ⟨hr.1, hrc⟩, rfl⟩
  exact (S.eq_of_leg_eq ⟨ht.le, hts.2.le.trans hs.2⟩ ⟨ht'.1.le, ht'.2.le.trans hs.2⟩
    (h.symm.trans h'.symm)).2.resolve_left ht.ne'

include S in
/-- Let `V` be a finite set that contains the centre `p` of a star, and suppose that the components
of its complement are open arcs with both ends in `V`. Then as many of them end at `p` as the star
has legs. -/
theorem exists_range_eq [T2Space X] {V : Set X} (hV : V.Finite) (hp : p ∈ V)
    (hcomp : ∀ x ∉ V, ∃ (γ : ℝ → X) (a b : ℝ), Continuous γ ∧ a < b ∧ InjOn γ (Icc a b) ∧
      connectedComponentIn Vᶜ x = γ '' Ioo a b) :
    ∃ f : Fin n → Set X, Function.Injective f ∧
      range f = {C | (∃ x ∉ V, C = connectedComponentIn Vᶜ x) ∧ p ∈ closure C} := by
  obtain ⟨s, hs, hsV⟩ : ∃ s ∈ Ioc (0 : ℝ) 1, ∀ i, S.leg i '' Ioo 0 s ⊆ Vᶜ := by
    have hW : IsClosed (V \ {p}) := (hV.subset sdiff_subset).isClosed
    have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, S.leg i t ∉ V \ {p} := by
      refine Filter.eventually_all.2 fun i => (S.continuous_leg i).continuousAt.eventually
        (hW.isOpen_compl.mem_nhds ?_)
      rw [S.leg_zero]
      exact fun h => h.2 rfl
    obtain ⟨s, hs, h⟩ := exists_Ico_subset_of_mem_nhds h0 ⟨1, one_pos⟩
    refine ⟨min s 1, ⟨lt_min hs one_pos, min_le_right _ _⟩, fun i => ?_⟩
    rintro _ ⟨t, ht, rfl⟩ htV
    refine h ⟨ht.1.le, ht.2.trans_le (min_le_left _ _)⟩ i ⟨htV, fun e => ?_⟩
    exact ht.1.ne' (S.eq_of_leg_eq ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩
      ⟨le_rfl, zero_le_one⟩ (e.trans (S.leg_zero i).symm)).1
  have hs2 : s / 2 ∈ Ioo 0 s := ⟨half_pos hs.1, half_lt_self hs.1⟩
  have hsub (i : Fin n) : S.leg i '' Ioo 0 s ⊆ connectedComponentIn Vᶜ (S.leg i (s / 2)) :=
    (isPreconnected_Ioo.image _ (S.continuous_leg i).continuousOn).subset_connectedComponentIn
      ⟨_, hs2, rfl⟩ (hsV i)
  refine ⟨fun i => connectedComponentIn Vᶜ (S.leg i (s / 2)), fun i j hij => ?_, ?_⟩
  · obtain ⟨γ, a, b, hγ, hab, hinj, hC⟩ := hcomp _ (hsV i ⟨_, hs2, rfl⟩)
    have hi := hsub i
    have hj := hsub j
    dsimp only at hij
    rw [← hij] at hj
    rw [hC] at hi hj
    have hpC : p ∈ γ '' Icc a b := by
      refine closure_minimal (hi.trans (image_mono Ioo_subset_Icc_self))
        (isCompact_Icc.image hγ).isClosed ?_
      rw [S.closure_image_Ioo i hs.1]
      exact ⟨0, ⟨le_rfl, hs.1.le⟩, S.leg_zero i⟩
    obtain ⟨t, ht, rfl⟩ := hpC
    have htV : t ∉ Ioo a b := fun h =>
      connectedComponentIn_subset Vᶜ _ (hC.ge ⟨t, h, rfl⟩) hp
    rcases ht.1.eq_or_lt with rfl | hat
    · exact S.eq_of_image_subset hγ hab hinj rfl hs hi hj
    obtain rfl : t = b := ht.2.antisymm (not_lt.1 fun h => htV ⟨hat, h⟩)
    have hneg : γ '' Ioo a t = (fun r => γ (-r)) '' Ioo (-t) (-a) := by
      rw [← image_image γ (fun r => -r), image_neg_Ioo, neg_neg, neg_neg]
    rw [hneg] at hi hj
    exact S.eq_of_image_subset (hγ.comp continuous_neg) (neg_lt_neg hab)
      (fun x hx y hy h => neg_injective (hinj ⟨le_neg.1 hx.2, neg_le.1 hx.1⟩
        ⟨le_neg.1 hy.2, neg_le.1 hy.1⟩ h)) (congrArg γ (neg_neg t)) hs hi hj
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨i, rfl⟩
      refine ⟨⟨_, hsV i ⟨_, hs2, rfl⟩, rfl⟩, closure_mono (hsub i) ?_⟩
      rw [S.closure_image_Ioo i hs.1]
      exact ⟨0, ⟨le_rfl, hs.1.le⟩, S.leg_zero i⟩
    · rintro _ ⟨⟨x, hx, rfl⟩, hpx⟩
      obtain ⟨y, hy, hyx⟩ := mem_closure_iff.1 hpx _ (S.isOpen_star hs) (mem_insert _ _)
      rcases hy with rfl | hy
      · exact absurd hp (connectedComponentIn_subset _ _ hyx)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact ⟨i, (connectedComponentIn_eq (hsub i hi)).trans (connectedComponentIn_eq hyx).symm⟩

end Star

/-- **The number of legs is even.** In a compact Hausdorff space in which every point `p` is the
centre of a star with `n p` legs, every finite set of points lies in a finite set over which the sum
of the numbers of legs is even. -/
theorem exists_even_sum [CompactSpace X] [T2Space X] {n : X → ℕ} (S : ∀ p, Star p (n p))
    (V₀ : Finset X) : ∃ V, V₀ ⊆ V ∧ Even (∑ p ∈ V, n p) := by
  classical
  obtain ⟨P, hP⟩ := CompactSpace.elim_nhds_subcover _ fun p =>
    ((S p).isOpen_star ⟨one_pos, le_rfl⟩).mem_nhds (mem_insert _ _)
  let V : Finset X := V₀ ∪ P ∪ P.biUnion fun p => Finset.univ.image fun i => (S p).leg i 1
  have hcomp : ∀ x ∉ (V : Set X), ∃ (γ : ℝ → X) (a b : ℝ), Continuous γ ∧ a < b ∧
      InjOn γ (Icc a b) ∧ γ a ∈ V ∧ γ b ∈ V ∧
      connectedComponentIn (V : Set X)ᶜ x = γ '' Ioo a b := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hP.ge (mem_univ x))
    have hpV : p ∈ V := Finset.mem_union_left _ (Finset.mem_union_right _ hp)
    rcases hxp with rfl | hxp
    · exact absurd hpV hx
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hxp
    obtain ⟨a, b, ha, hab, hb, haV, hbV, h⟩ := (S p).exists_connectedComponentIn_eq i
      V.finite_toSet hpV (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)) ht hx
    exact ⟨_, a, b, (S p).continuous_leg i, hab, fun s hs t ht h => ((S p).eq_of_leg_eq
      ⟨ha.trans hs.1, hs.2.trans hb⟩ ⟨ha.trans ht.1, ht.2.trans hb⟩ h).1, haV, hbV, h⟩
  have hends : ∀ x ∉ (V : Set X), ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧
      ∀ r ∈ V, r ∈ closure (connectedComponentIn (V : Set X)ᶜ x) ↔ r = p ∨ r = q := by
    intro x hx
    obtain ⟨γ, a, b, hγ, hab, hinj, ha, hb, h⟩ := hcomp x hx
    refine ⟨γ a, ha, γ b, hb, fun e => hab.ne (hinj ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ e),
      fun r hr => ?_⟩
    rw [h]
    constructor
    · intro hrC
      obtain ⟨t, ht, rfl⟩ := closure_minimal (image_mono Ioo_subset_Icc_self)
        (isCompact_Icc.image hγ).isClosed hrC
      have htV : t ∉ Ioo a b := fun h' =>
        connectedComponentIn_subset (V : Set X)ᶜ _ (h.ge ⟨t, h', rfl⟩) hr
      rcases ht.1.eq_or_lt with rfl | hat
      · exact .inl rfl
      · exact .inr (congrArg γ (ht.2.antisymm (not_lt.1 fun h => htV ⟨hat, h⟩)))
    · have := image_closure_subset_closure_image (s := Ioo a b) hγ
      rw [closure_Ioo hab.ne] at this
      rintro (rfl | rfl)
      · exact this ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
      · exact this ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
  choose f hf hf' using fun p (hp : p ∈ V) => (S p).exists_range_eq V.finite_toSet hp
    fun x hx => (hcomp x hx).imp fun γ => Exists.imp fun a => Exists.imp fun b h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩
  have hfin : {C | ∃ x ∉ (V : Set X), C = connectedComponentIn (V : Set X)ᶜ x}.Finite := by
    refine (finite_iUnion fun p : V => finite_range (f p p.2)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, q, -, -, h⟩ := hends x hx
    refine mem_iUnion.2 ⟨⟨p, hp⟩, ?_⟩
    rw [hf']
    exact ⟨⟨x, hx, rfl⟩, (h p hp).2 (.inl rfl)⟩
  refine ⟨V, Finset.subset_union_left.trans Finset.subset_union_left, hfin.toFinset.card, ?_⟩
  calc ∑ p ∈ V, n p = ∑ p ∈ V, (hfin.toFinset.bipartiteAbove (fun p C => p ∈ closure C) p).card :=
        Finset.sum_congr rfl fun p hp => by
          rw [← Fintype.card_fin (n p), ← Finset.card_univ,
            ← Finset.card_image_of_injective _ (hf p hp)]
          congr 1
          ext C
          have := Set.ext_iff.1 (hf' p hp) C
          simpa [Finset.mem_bipartiteAbove] using this
    _ = ∑ C ∈ hfin.toFinset, (V.bipartiteBelow (fun p C => p ∈ closure C) C).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ = ∑ C ∈ hfin.toFinset, 2 := Finset.sum_congr rfl fun C hC => by
        obtain ⟨x, hx, rfl⟩ := hfin.mem_toFinset.1 hC
        obtain ⟨p, hp, q, hq, hpq, h⟩ := hends x hx
        rw [← Finset.card_pair hpq]
        congr 1
        ext r
        rw [Finset.mem_bipartiteBelow, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hr => (h r hr.1).1 hr.2, fun hr => by
          have : r ∈ V := by rcases hr with rfl | rfl <;> assumption
          exact ⟨this, (h r this).2 hr⟩⟩
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_two]

end ComplementaryLemmas.WebEnds
