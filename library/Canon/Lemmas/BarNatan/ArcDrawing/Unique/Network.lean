/-
Networks of disjoint discs and arcs in the inside of a Jordan curve.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Unique.CutTail
import Canon.Lemmas.BarNatan.ArcDrawing.Unique.Reroute
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.MarkedSurface.GeneralPosition.Fan

/-!
# Networks

A network in the inside of a Jordan curve consists of disjoint discs and of disjoint arcs, the
strands, between the points of their rims and of the curve. Two networks whose strands have the same
ends are carried to each other by a homeomorphism of the plane, provided that no family of discs is
cut off from the rest. If there are not enough strands for this, it suffices that there are further
arcs in the complement, the bridges, which may meet each other.

The proof is by induction on the number of the discs: a disc is carried to its place together with a
strand that joins it to the curve, and both are absorbed by the outside.

## Main definitions

* `RefinedNotions.IsNetwork`.

## Main results

* `RefinedNotions.exists_homeomorph_network`.
-/

open Set Metric Jordan
open scoped Classical

noncomputable section

namespace RefinedNotions

variable {ι κ : Type*} {J : Set ℂ} {I : Set ι} {S B : Set κ} {a b : κ → Option ι × ℂ}
  {h h' : ι → ℂ ≃ₜ ℂ} {A A' : κ → Set ℂ} {x : Option ι × ℂ}

/-- The point of the plane with the coordinates `x`: the point `x.2` itself, or the point `x.2` of
a disc. -/
def rimPoint (h : ι → ℂ ≃ₜ ℂ) (x : Option ι × ℂ) : ℂ :=
  x.1.elim x.2 fun i => h i x.2

/-- The coordinates of a point of the curve `J` or of the rim of a disc. -/
def IsRim (J : Set ℂ) (I : Set ι) (x : Option ι × ℂ) : Prop :=
  x.1 = none ∧ x.2 ∈ J ∨ ∃ i ∈ I, x.1 = some i ∧ ‖x.2‖ = 1

/-- A **network**: disjoint discs `h i` inside a Jordan curve `J` and, in the rest of the inside,
arcs `A s` between the rims. The strands `s ∈ S` are disjoint; the bridges `s ∈ B` may meet each
other, but not in their ends. -/
structure IsNetwork (J : Set ℂ) (I : Set ι) (S B : Set κ) (a b : κ → Option ι × ℂ)
    (h : ι → ℂ ≃ₜ ℂ) (A : κ → Set ℂ) : Prop where
  image_subset : ∀ i ∈ I, h i '' closedBall 0 1 ⊆ inside J
  disjoint_image : I.PairwiseDisjoint fun i => h i '' closedBall 0 1
  isArc : ∀ s ∈ S ∪ B, IsArc (A s) (rimPoint h (a s)) (rimPoint h (b s))
  subset : ∀ s ∈ S ∪ B, A s ⊆
    inside J \ (⋃ i ∈ I, h i '' closedBall 0 1) ∪ {rimPoint h (a s), rimPoint h (b s)}
  disjoint : ∀ s ∈ S, ∀ t ∈ S ∪ B, s ≠ t → Disjoint (A s) (A t)
  notMem : ∀ s ∈ B, ∀ t ∈ B, s ≠ t → rimPoint h (a s) ∉ A t ∧ rimPoint h (b s) ∉ A t

/-- Crosscuts with the same ends correspond. -/
theorem exists_homeomorph_of_crosscuts [Finite κ] {p q : κ → ℂ} (hJ : IsJordanCurve J)
    (hp : ∀ s ∈ S, p s ∈ J) (hq : ∀ s ∈ S, q s ∈ J) (hA : ∀ s ∈ S, IsArc (A s) (p s) (q s))
    (hAJ : ∀ s ∈ S, A s ⊆ inside J ∪ {p s, q s}) (hd : S.PairwiseDisjoint A)
    (hA' : ∀ s ∈ S, IsArc (A' s) (p s) (q s)) (hAJ' : ∀ s ∈ S, A' s ⊆ inside J ∪ {p s, q s})
    (hd' : S.PairwiseDisjoint A') :
    ∃ e : ℂ ≃ₜ ℂ, (∀ z ∉ inside J, e z = z) ∧ ∀ s ∈ S, e '' A s = A' s := by
  obtain ⟨H, hc, hi, himg, hfix, hHA⟩ := exists_homeomorph_cell_of_crosscuts (S.toFinite.toFinset)
    (h₀ := id) hJ hJ continuousOn_id (injOn_id _) (image_id _) A A' p q
    (by simpa using hA) (by simpa using hAJ) (by simpa using hp) (by simpa using hq)
    (by simpa using fun s hs t ht h => hd hs ht h) (by simpa using hA') (by simpa using hAJ')
    (by simpa using fun s hs t ht h => hd' hs ht h)
  obtain ⟨e, he, he'⟩ := hJ.exists_homeomorph_of_cell hc hi himg hfix
  refine ⟨e, he', fun s hs => ?_⟩
  rw [← hHA s (by simpa using hs)]
  refine image_congr fun z hz => he ?_
  rcases hAJ s hs hz with h | rfl | h
  · exact Or.inl h
  · exact Or.inr (hp s hs)
  · exact Or.inr (mem_singleton_iff.1 h ▸ hq s hs)

/-- The coordinates of a rim point after the disc `i₀` has become a part of the outside. -/
def absorb (f : ℂ → ℂ) (i₀ : ι) (x : Option ι × ℂ) : Option ι × ℂ :=
  if x.1 = some i₀ then (none, f x.2) else x

/-- The point of the plane stays the same. -/
theorem rimPoint_absorb {f : ℂ → ℂ} {i₀ : ι} (hf : ∀ w, ‖w‖ = 1 → h i₀ w = f w)
    (hx : IsRim J I x) : rimPoint h (absorb f i₀ x) = rimPoint h x := by
  unfold absorb
  split_ifs with h₀
  · obtain ⟨o, w⟩ := x
    obtain rfl : o = some i₀ := h₀
    rcases hx with hx | ⟨i, -, -, hw⟩
    · simp at hx
    · exact (hf w hw).symm
  · rfl

/-- A rim point lies on the curve or in a disc. -/
theorem IsRim.rimPoint_mem (hx : IsRim J I x) :
    rimPoint h x ∈ J ∨ ∃ i ∈ I, x.1 = some i ∧ rimPoint h x ∈ h i '' closedBall 0 1 := by
  obtain ⟨o, w⟩ := x
  rcases hx with ⟨rfl, hw⟩ | ⟨i, hi, rfl, hw⟩
  · exact Or.inl hw
  · exact Or.inr ⟨i, hi, rfl, w, mem_closedBall_zero_iff.2 hw.le, rfl⟩

/-- A homeomorphism which fixes the points off the inside of the curve carries networks to
networks. -/
theorem IsNetwork.image (hN : IsNetwork J I S B a b h A)
    (hab : ∀ s ∈ S ∪ B, IsRim J I (a s) ∧ IsRim J I (b s)) {g : ℂ ≃ₜ ℂ}
    (hg : ∀ z ∉ inside J, g z = z) :
    IsNetwork J I S B a b (fun i => (h i).trans g) fun s => g '' A s := by
  have hr : ∀ {x}, IsRim J I x → rimPoint (fun i => (h i).trans g) x = g (rimPoint h x) := by
    rintro ⟨o, w⟩ (⟨rfl, hw⟩ | ⟨i, hi, rfl, hw⟩)
    · exact (hg w fun h => (disjoint_inside J).le_bot ⟨h, hw⟩).symm
    · rfl
  have hi : ∀ i, (h i).trans g '' closedBall 0 1 = g '' (h i '' closedBall 0 1) := fun i => by
    rw [← image_comp]
    rfl
  have hgJ : ∀ z ∈ inside J, g z ∈ inside J := fun z hz => by_contra fun h => h (by
    rwa [g.injective (hg _ h)])
  refine ⟨fun i hiI => ?_, fun i hiI j hj hij => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs t ht hst => ?_, fun s hs t ht hst => ?_⟩
  · rw [hi]
    rintro _ ⟨z, hz, rfl⟩
    exact hgJ z (hN.image_subset i hiI hz)
  · show Disjoint ((h i).trans g '' closedBall 0 1) ((h j).trans g '' closedBall 0 1)
    rw [hi, hi]
    exact (disjoint_image_iff g.injective).2 (hN.disjoint_image hiI hj hij)
  · rw [hr (hab s hs).1, hr (hab s hs).2]
    exact (hN.isArc s hs).image g.continuous.continuousOn g.injective.injOn
  · rw [hr (hab s hs).1, hr (hab s hs).2]
    rintro _ ⟨z, hz, rfl⟩
    rcases hN.subset s hs hz with ⟨h1, h2⟩ | h1 | h1
    · refine Or.inl ⟨hgJ z h1, fun h3 => h2 ?_⟩
      simp only [hi] at h3
      obtain ⟨i, hiI, y, hy, hyz⟩ := mem_iUnion₂.1 h3
      exact mem_iUnion₂.2 ⟨i, hiI, g.injective hyz ▸ hy⟩
    · exact Or.inr (Or.inl (congrArg g h1))
    · exact Or.inr (Or.inr (congrArg g h1))
  · exact (disjoint_image_iff g.injective).2 (hN.disjoint s hs t ht hst)
  · rw [hr (hab s (Or.inr hs)).1, hr (hab s (Or.inr hs)).2]
    simp only [g.injective.mem_set_image]
    exact hN.notMem s hs t ht hst

/-- **A disc and a strand are absorbed by the outside.** -/
theorem IsNetwork.cut (hN : IsNetwork J I S B a b h A)
    (hab : ∀ s ∈ S ∪ B, IsRim J I (a s) ∧ IsRim J I (b s)) {i₀ : ι} (hi₀ : i₀ ∈ I) {s₀ : κ}
    {f : ℂ → ℂ} (hf : ∀ w, ‖w‖ = 1 → h i₀ w = f w) {J₁ K : Set ℂ}
    (hJ₁ : inside J₁ ⊆ inside J \ (h i₀ '' closedBall 0 1)) (hKJ₁ : K ⊆ cell J₁)
    (hK : K ∩ (inside J \ h i₀ '' closedBall 0 1) ⊆ inside J₁)
    (hhK : ∀ i ∈ I \ {i₀}, h i '' closedBall 0 1 ⊆ K) (hAK : ∀ s ∈ S \ {s₀} ∪ B, A s ⊆ K) :
    (∀ s ∈ S \ {s₀} ∪ B, IsRim J₁ (I \ {i₀}) (absorb f i₀ (a s)) ∧
      IsRim J₁ (I \ {i₀}) (absorb f i₀ (b s))) ∧
    IsNetwork J₁ (I \ {i₀}) (S \ {s₀}) B (absorb f i₀ ∘ a) (absorb f i₀ ∘ b) h A := by
  have hsub : S \ {s₀} ∪ B ⊆ S ∪ B := union_subset_union_left _ sdiff_subset
  -- the end points stay
  have hr : ∀ {x}, IsRim J I x → rimPoint h (absorb f i₀ x) = rimPoint h x := rimPoint_absorb hf
  have hrim : ∀ {x}, IsRim J I x → rimPoint h x ∈ K → IsRim J₁ (I \ {i₀}) (absorb f i₀ x) := by
    intro x hx hxK
    have hx' := hr hx
    unfold absorb at hx' ⊢
    split_ifs at hx' ⊢ with h₀
    · refine Or.inl ⟨rfl, ?_⟩
      obtain ⟨o, w⟩ := x
      obtain rfl : o = some i₀ := h₀
      rcases hx with hx | ⟨i, -, -, hw⟩
      · simp at hx
      have h1 : f w = rimPoint h (some i₀, w) := hx'
      show f w ∈ J₁
      rw [h1]
      exact (hKJ₁ hxK).resolve_left fun h2 =>
        (hJ₁ h2).2 ⟨w, mem_closedBall_zero_iff.2 hw.le, rfl⟩
    · rcases hx with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩
      · obtain ⟨o, w⟩ := x
        obtain rfl : o = none := h1
        exact Or.inl ⟨rfl, (hKJ₁ hxK).resolve_left fun h3 =>
          (disjoint_inside J).le_bot ⟨(hJ₁ h3).1, h2⟩⟩
      · exact Or.inr ⟨i, ⟨hi, fun h3 => h₀ (by rw [h1, mem_singleton_iff.1 h3])⟩, h1, h2⟩
  refine ⟨fun s hs => ⟨hrim (hab s (hsub hs)).1 (hAK s hs (hN.isArc s (hsub hs)).left_mem),
    hrim (hab s (hsub hs)).2 (hAK s hs (hN.isArc s (hsub hs)).right_mem)⟩,
    fun i hi z hz => hK ⟨hhK i hi hz, hN.image_subset i hi.1 hz, fun h1 =>
      (hN.disjoint_image hi.1 hi₀ hi.2).le_bot ⟨hz, h1⟩⟩,
    hN.disjoint_image.subset sdiff_subset, fun s hs => ?_, fun s hs z hz => ?_,
    fun s hs t ht => hN.disjoint s hs.1 t (hsub ht), fun s hs t ht hst => ?_⟩
  · simp only [Function.comp_apply]
    rw [hr (hab s (hsub hs)).1, hr (hab s (hsub hs)).2]
    exact hN.isArc s (hsub hs)
  · simp only [Function.comp_apply]
    rw [hr (hab s (hsub hs)).1, hr (hab s (hsub hs)).2]
    refine (hN.subset s (hsub hs) hz).imp_left fun h1 => ⟨hK ⟨hAK s hs hz, h1.1, fun h2 =>
      h1.2 (mem_biUnion hi₀ h2)⟩, fun h2 => h1.2 (biUnion_subset_biUnion_left sdiff_subset h2)⟩
  · simp only [Function.comp_apply]
    rw [hr (hab s (Or.inr hs)).1, hr (hab s (Or.inr hs)).2]
    exact hN.notMem s hs t ht hst

/-- The discs of a network and the curve are disjoint. -/
theorem IsNetwork.iUnion_subset (hN : IsNetwork J I S B a b h A) :
    ⋃ i ∈ I, h i '' closedBall 0 1 ⊆ inside J :=
  iUnion₂_subset hN.image_subset

/-- **A bridge becomes a strand.** If no strand joins the curve to a disc, the other bridges can be
led past a bridge which does. -/
theorem IsNetwork.exists_bridge [Finite ι] [Finite κ] (hJ : IsJordanCurve J)
    (hN : IsNetwork J I S B a b h A) (hab : ∀ s ∈ S ∪ B, IsRim J I (a s) ∧ IsRim J I (b s))
    (hSB : Disjoint S B) (hS : ∀ s ∈ S, (a s).1 = none ↔ (b s).1 = none) {s₀ : κ} (hs₀ : s₀ ∈ B)
    (h₀ : ¬((a s₀).1 = none ↔ (b s₀).1 = none)) :
    ∃ A₁ : κ → Set ℂ, (∀ s ∈ S, A₁ s = A s) ∧
      IsNetwork J I (insert s₀ S) (B \ {s₀}) a b h A₁ := by
  set D : Set ℂ := ⋃ i ∈ I, h i '' closedBall 0 1 with hD
  have hDJ : D ⊆ inside J := hN.iUnion_subset
  have hJi : ∀ z ∈ J, z ∉ inside J := fun z hz h => (disjoint_inside J).le_bot ⟨h, hz⟩
  have hrJ : ∀ {x}, IsRim J I x → x.1 = none → rimPoint h x ∈ J := fun hx h1 =>
    (hx.rimPoint_mem (h := h)).resolve_right fun ⟨i, _, h2, _⟩ => by simp [h1] at h2
  have hrD : ∀ {x}, IsRim J I x → x.1 ≠ none → rimPoint h x ∈ D := by
    rintro ⟨o, w⟩ (⟨h1, -⟩ | ⟨i, hi, rfl, hw⟩) h2
    · exact (h2 h1).elim
    · exact mem_biUnion hi ⟨w, mem_closedBall_zero_iff.2 hw.le, rfl⟩
  -- what hangs on the curve, and what hangs on the discs
  set X₁ : Set ℂ := J ∪ ⋃ s ∈ {s ∈ S | (a s).1 = none}, A s
  set X₂ : Set ℂ := D ∪ ⋃ s ∈ {s ∈ S | (a s).1 ≠ none}, A s
  have hX : ∀ {x}, IsRim J I x → rimPoint h x ∈ X₁ ∪ X₂ := fun {x} hx => by
    by_cases h1 : x.1 = none
    exacts [Or.inl (Or.inl (hrJ hx h1)), Or.inr (Or.inl (hrD hx h1))]
  have hAX : ∀ s ∈ S, A s ⊆ X₁ ∪ X₂ := fun s hs => by
    by_cases h1 : (a s).1 = none
    exacts [fun z hz => Or.inl (Or.inr (mem_biUnion (x := s) ⟨hs, h1⟩ hz)),
      fun z hz => Or.inr (Or.inr (mem_biUnion (x := s) ⟨hs, h1⟩ hz))]
  have hXs : ∀ z ∈ X₁ ∪ X₂, z ∈ J ∪ D ∨ ∃ s ∈ S, z ∈ A s := by
    rintro z ((hz | hz) | (hz | hz))
    · exact Or.inl (Or.inl hz)
    · obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 hz
      exact Or.inr ⟨s, hs.1, hz⟩
    · exact Or.inl (Or.inr hz)
    · obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 hz
      exact Or.inr ⟨s, hs.1, hz⟩
  have hX₁ : IsCompact X₁ := hJ.isCompact.union
    ((toFinite _).isCompact_biUnion fun s hs => (hN.isArc s (Or.inl hs.1)).isCompact)
  have hX₂ : IsCompact X₂ := ((toFinite _).isCompact_biUnion fun i _ =>
    (isCompact_closedBall 0 1).image (h i).continuous).union
    ((toFinite _).isCompact_biUnion fun s hs => (hN.isArc s (Or.inl hs.1)).isCompact)
  have hX₁₂ : Disjoint X₁ X₂ := by
    have h1 : ∀ s ∈ S, (a s).1 = none → Disjoint (A s) D := fun s hs hs' => by
      refine disjoint_left.2 fun z hz hzD => ?_
      rcases hN.subset s (Or.inl hs) hz with h2 | rfl | h2
      · exact h2.2 hzD
      · exact hJi _ (hrJ (hab s (Or.inl hs)).1 hs') (hDJ hzD)
      · rw [mem_singleton_iff.1 h2] at hzD
        exact hJi _ (hrJ (hab s (Or.inl hs)).2 ((hS s hs).1 hs')) (hDJ hzD)
    have h2 : ∀ s ∈ S, (a s).1 ≠ none → Disjoint J (A s) := fun s hs hs' => by
      refine disjoint_right.2 fun z hz hzJ => hJi z hzJ ?_
      rcases hN.subset s (Or.inl hs) hz with h2 | rfl | h2
      · exact h2.1
      · exact hDJ (hrD (hab s (Or.inl hs)).1 hs')
      · rw [mem_singleton_iff.1 h2]
        exact hDJ (hrD (hab s (Or.inl hs)).2 fun h3 => hs' ((hS s hs).2 h3))
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨disjoint_right.2 fun z hz hz' =>
      hJi z hz' (hDJ hz), ?_⟩, disjoint_union_right.2 ⟨?_, ?_⟩⟩
    · exact disjoint_iUnion₂_right.2 fun s hs => h2 s hs.1 hs.2
    · exact disjoint_iUnion₂_left.2 fun s hs => h1 s hs.1 hs.2
    · exact disjoint_iUnion₂_left.2 fun s hs => disjoint_iUnion₂_right.2 fun t ht =>
        hN.disjoint s hs.1 t (Or.inl ht.1) fun h3 => ht.2 (h3 ▸ hs.2)
  have hfree : ∀ s ∈ B, A s ⊆ (X₁ ∪ X₂)ᶜ ∪ {rimPoint h (a s), rimPoint h (b s)} := by
    intro s hs z hz
    refine (hN.subset s (Or.inr hs) hz).imp_left fun h1 h2 => ?_
    rcases hXs z h2 with (h3 | h3) | ⟨t, ht, h3⟩
    · exact hJi z h3 h1.1
    · exact h1.2 h3
    · exact (hN.disjoint t ht s (Or.inr hs) fun h4 => hSB.le_bot ⟨ht, h4 ▸ hs⟩).le_bot ⟨h3, hz⟩
  -- the bridge
  obtain ⟨p, q, hL, hp, hq, hLX⟩ : ∃ p q, IsArc (A s₀) p q ∧ p ∈ X₁ ∧ q ∈ X₂ ∧
      A s₀ ⊆ (X₁ ∪ X₂)ᶜ ∪ {p, q} := by
    have h1 := hab s₀ (Or.inr hs₀)
    have h2 := hN.isArc s₀ (Or.inr hs₀)
    by_cases h3 : (a s₀).1 = none
    · exact ⟨_, _, h2, Or.inl (hrJ h1.1 h3), Or.inl (hrD h1.2 fun h4 => h₀ (by simp [h3, h4])),
        hfree s₀ hs₀⟩
    · refine ⟨_, _, h2.symm, Or.inl (hrJ h1.2 (by_contra fun h4 => h₀ (by simp [h3, h4]))),
        Or.inl (hrD h1.1 h3), ?_⟩
      rw [pair_comm]
      exact hfree s₀ hs₀
  -- the other bridges
  have key : ∀ t ∈ B \ {s₀}, ∃ M, IsArc M (rimPoint h (a t)) (rimPoint h (b t)) ∧ ∃ W ⊆ inside J,
      Disjoint W (X₁ ∪ X₂ ∪ A s₀) ∧ M ⊆ W ∪ {rimPoint h (a t), rimPoint h (b t)} := by
    intro t ht
    have h1 := hab t (Or.inr ht.1)
    have h2 := hN.notMem t ht.1 s₀ hs₀ ht.2
    obtain ⟨M, hM, x, hx, hMx⟩ := exists_isArc_of_disjoint hX₁ hX₂ hX₁₂ hL hp hq hLX
      (hN.isArc t (Or.inr ht.1)) (hX h1.1) (hfree t ht.1) h2.1 h2.2
    refine ⟨M, hM, _, ?_, disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz, hMx⟩
    refine (connectedComponentIn_mono x (compl_subset_compl.2 ?_)).trans
      (connectedComponentIn_subset_inside ((hN.subset t (Or.inr ht.1) hx.1).resolve_right hx.2).1)
    exact fun z hz => Or.inl (Or.inl (Or.inl hz))
  choose! M hM W hWJ hW hMW using key
  obtain ⟨A₁, hA₁, hA₂⟩ : ∃ A₁ : κ → Set ℂ, (∀ s ∈ insert s₀ S, A₁ s = A s) ∧
      ∀ s ∈ B \ {s₀}, A₁ s = M s := by
    refine ⟨fun t => if t ∈ B \ {s₀} then M t else A t, ?_, fun s hs => if_pos hs⟩
    rintro s (rfl | hs)
    · exact if_neg fun h1 => h1.2 rfl
    · exact if_neg fun h1 => hSB.le_bot ⟨hs, h1.1⟩
  have hold : ∀ s ∈ insert s₀ S, s ∈ S ∪ B := by
    rintro s (rfl | hs)
    exacts [Or.inr hs₀, Or.inl hs]
  refine ⟨A₁, fun s hs => hA₁ s (Or.inr hs), hN.image_subset,
    hN.disjoint_image, ?_, ?_, ?_, fun s hs t ht hst => ?_⟩
  · rintro s (hs | hs)
    · rw [hA₁ s hs]
      exact hN.isArc s (hold s hs)
    · rw [hA₂ s hs]
      exact hM s hs
  · rintro s (hs | hs)
    · rw [hA₁ s hs]
      exact hN.subset s (hold s hs)
    · rw [hA₂ s hs]
      exact fun z hz => (hMW s hs hz).imp_left fun h1 => ⟨hWJ s hs h1, fun h2 =>
        (hW s hs).le_bot ⟨h1, Or.inl (Or.inr (Or.inl h2))⟩⟩
  · rintro s hs t (ht | ht) hst
    · rw [hA₁ s hs, hA₁ t ht]
      rcases hs with rfl | hs
      · exact (hN.disjoint t (ht.resolve_left hst.symm) s (Or.inr hs₀) hst.symm).symm
      · exact hN.disjoint s hs t (hold t ht) hst
    · rw [hA₁ s hs, hA₂ t ht]
      refine disjoint_right.2 fun z hz hzs => ?_
      have hend : z = rimPoint h (a t) ∨ z = rimPoint h (b t) :=
        (hMW t ht hz).resolve_left fun h1 => (hW t ht).le_bot ⟨h1, by
          rcases hs with rfl | hs
          exacts [Or.inr hzs, Or.inl (hAX s hs hzs)]⟩
      have hzt : z ∈ A t := by
        rcases hend with rfl | rfl
        exacts [(hN.isArc t (Or.inr ht.1)).left_mem, (hN.isArc t (Or.inr ht.1)).right_mem]
      rcases hs with rfl | hs
      · have := hN.notMem t ht.1 s hs₀ ht.2
        rcases hend with rfl | rfl
        exacts [this.1 hzs, this.2 hzs]
      · exact (hN.disjoint s hs t (Or.inr ht.1) hst).le_bot ⟨hzs, hzt⟩
  · rw [hA₂ t ht]
    have h1 := hN.notMem s hs.1 t ht.1 hst
    have h2 := hN.isArc t (Or.inr ht.1)
    have h3 : ∀ {x}, IsRim J I x → rimPoint h x ∉ A t → rimPoint h x ∉ M t := fun hx h4 h5 => by
      rcases hMW t ht h5 with h6 | h6 | h6
      · exact (hW t ht).le_bot ⟨h6, Or.inl (hX hx)⟩
      · exact h4 (h6 ▸ h2.left_mem)
      · exact h4 (mem_singleton_iff.1 h6 ▸ h2.right_mem)
    exact ⟨h3 (hab s (Or.inr hs.1)).1 h1.1, h3 (hab s (Or.inr hs.1)).2 h1.2⟩

/-- The other discs and arcs of a network lie in a compact set off a disc and a strand. -/
theorem IsNetwork.exists_rest [Finite ι] [Finite κ] (hN : IsNetwork J I S B a b h A)
    (hab : ∀ s ∈ S ∪ B, IsRim J I (a s) ∧ IsRim J I (b s)) (hSB : Disjoint S B) {i₀ : ι}
    (hi₀ : i₀ ∈ I) {s₀ : κ} (hs₀ : s₀ ∈ S)
    (hd : ∀ i ∈ I \ {i₀}, Disjoint (h i '' closedBall 0 1) (A s₀)) :
    ∃ K, IsCompact K ∧ (∀ i ∈ I \ {i₀}, h i '' closedBall 0 1 ⊆ K) ∧
      (∀ s ∈ S \ {s₀} ∪ B, A s ⊆ K) ∧ K ⊆ cell J \ h i₀ '' ball 0 1 ∧ Disjoint K (A s₀) := by
  have hsub : S \ {s₀} ∪ B ⊆ S ∪ B := union_subset_union_left _ sdiff_subset
  refine ⟨(⋃ i ∈ I \ {i₀}, h i '' closedBall 0 1) ∪ ⋃ s ∈ S \ {s₀} ∪ B, A s,
    ((toFinite _).isCompact_biUnion fun i _ =>
      (isCompact_closedBall 0 1).image (h i).continuous).union
      ((toFinite _).isCompact_biUnion fun s hs => (hN.isArc s (hsub hs)).isCompact),
    fun i hi z hz => Or.inl (mem_biUnion hi hz), fun s hs z hz => Or.inr (mem_biUnion hs hz),
    union_subset (iUnion₂_subset fun i hi z hz => ⟨Or.inl (hN.image_subset i hi.1 hz), fun h1 =>
      (hN.disjoint_image hi.1 hi₀ hi.2).le_bot ⟨hz, image_mono ball_subset_closedBall h1⟩⟩)
      (iUnion₂_subset fun s hs z hz => ?_),
    disjoint_union_left.2 ⟨disjoint_iUnion₂_left.2 hd, disjoint_iUnion₂_left.2 fun s hs => ?_⟩⟩
  · have key : ∀ {x}, IsRim J I x → rimPoint h x ∈ cell J \ h i₀ '' ball 0 1 := by
      rintro ⟨o, w⟩ (⟨rfl, hw⟩ | ⟨i, hi, rfl, hw⟩)
      · exact ⟨Or.inr hw, fun h1 => (disjoint_inside J).le_bot
          ⟨hN.image_subset i₀ hi₀ (image_mono ball_subset_closedBall h1), hw⟩⟩
      · have h1 : h i w ∈ h i '' closedBall 0 1 := ⟨w, mem_closedBall_zero_iff.2 hw.le, rfl⟩
        refine ⟨Or.inl (hN.image_subset i hi h1), fun h2 => ?_⟩
        rcases eq_or_ne i i₀ with rfl | h3
        · exact (mem_ball_zero_iff.1 ((h i).injective.mem_set_image.1 h2)).ne hw
        · exact (hN.disjoint_image hi hi₀ h3).le_bot ⟨h1, image_mono ball_subset_closedBall h2⟩
    rcases hN.subset s (hsub hs) hz with h1 | rfl | h1
    · exact ⟨Or.inl h1.1, fun h2 => h1.2 (mem_biUnion hi₀ (image_mono ball_subset_closedBall h2))⟩
    · exact key (hab s (hsub hs)).1
    · exact mem_singleton_iff.1 h1 ▸ key (hab s (hsub hs)).2
  · refine (hN.disjoint s₀ hs₀ s (hsub hs) fun h1 => ?_).symm
    rcases hs with h2 | h2
    · exact h2.2 h1.symm
    · exact hSB.le_bot ⟨hs₀, h1 ▸ h2⟩

/-- Discs turn the same way if one of them is moved inside a curve. -/
theorem SameTurn.trans_left {h h' g : ℂ ≃ₜ ℂ} (ht : SameTurn h h') (hJ : IsJordanCurve J)
    (hg : ∀ z ∉ inside J, g z = z) : SameTurn (h.trans g) h' := by
  obtain ⟨g₀, R, hR, hg₀⟩ := ht
  obtain ⟨R', hR'⟩ := (isBounded_inside hJ.isCompact).subset_ball 0
  refine ⟨g.symm.trans g₀, max R R', fun z hz => ?_, fun w hw => ?_⟩
  · have h1 : g z = z := hg z fun h2 =>
      (mem_ball_zero_iff.1 (hR' h2)).not_ge ((le_max_right _ _).trans hz)
    show g₀ (g.symm z) = z
    rw [g.symm_apply_eq.2 h1.symm, hR z ((le_max_left _ _).trans hz)]
  · show g₀ (g.symm (g (h w))) = h' w
    rw [g.symm_apply_apply, hg₀ w hw]

/-- **Networks with the same ends correspond**, if no family of discs is cut off from the rest. -/
theorem exists_homeomorph_network [Finite ι] [Finite κ] (hJ : IsJordanCurve J)
    (hab : ∀ s ∈ S ∪ B, IsRim J I (a s) ∧ IsRim J I (b s)) (hSB : Disjoint S B)
    (hN : IsNetwork J I S B a b h A) (hN' : IsNetwork J I S B a b h' A')
    (ht : ∀ i ∈ I, SameTurn (h i) (h' i))
    (hT : ∀ T ⊆ I, T.Nonempty → ∃ s ∈ S ∪ B, ¬((a s).1 ∈ some '' T ↔ (b s).1 ∈ some '' T)) :
    ∃ e : ℂ ≃ₜ ℂ, (∀ z ∉ inside J, e z = z) ∧ (∀ i ∈ I, ∀ w, ‖w‖ ≤ 1 → e (h i w) = h' i w) ∧
      ∀ s ∈ S, e '' A s = A' s := by
  have hrim : ∀ {J : Set ℂ} {I : Set ι} {x : Option ι × ℂ}, IsRim J I x →
      (x.1 ∈ some '' I ↔ x.1 ≠ none) := by
    rintro J I ⟨o, w⟩ (⟨rfl, -⟩ | ⟨i, hi, rfl, -⟩)
    · simp
    · simpa using hi
  induction hn : I.ncard generalizing J I S B a b h A A' with
  | zero =>
    obtain rfl : I = ∅ := (ncard_eq_zero I.toFinite).1 hn
    have hp : ∀ s ∈ S, (rimPoint h (a s) ∈ J ∧ rimPoint h (b s) ∈ J) ∧
        rimPoint h' (a s) = rimPoint h (a s) ∧ rimPoint h' (b s) = rimPoint h (b s) := by
      intro s hs
      have key : ∀ {x}, IsRim J ∅ x → rimPoint h x ∈ J ∧ rimPoint h' x = rimPoint h x := by
        rintro ⟨o, w⟩ (⟨rfl, hw⟩ | ⟨i, hi, -⟩)
        exacts [⟨hw, rfl⟩, (hi : False).elim]
      have h1 := hab s (Or.inl hs)
      exact ⟨⟨(key h1.1).1, (key h1.2).1⟩, (key h1.1).2, (key h1.2).2⟩
    obtain ⟨e, he, heA⟩ := exists_homeomorph_of_crosscuts hJ (fun s hs => (hp s hs).1.1)
      (fun s hs => (hp s hs).1.2) (fun s hs => hN.isArc s (Or.inl hs))
      (fun s hs => (hN.subset s (Or.inl hs)).trans (union_subset_union_left _ sdiff_subset))
      (fun s hs t ht h => hN.disjoint s hs t (Or.inl ht) h)
      (fun s hs => by
        rw [← (hp s hs).2.1, ← (hp s hs).2.2]
        exact hN'.isArc s (Or.inl hs))
      (fun s hs => by
        rw [← (hp s hs).2.1, ← (hp s hs).2.2]
        exact (hN'.subset s (Or.inl hs)).trans (union_subset_union_left _ sdiff_subset))
      (fun s hs t ht h => hN'.disjoint s hs t (Or.inl ht) h)
    exact ⟨e, he, fun i hi => (hi : False).elim, heA⟩
  | succ n ih =>
    -- a strand between the curve and a disc
    obtain ⟨s₁, hs₁, hs₁'⟩ := hT I Subset.rfl (nonempty_of_ncard_ne_zero (by omega))
    rw [hrim (hab s₁ hs₁).1, hrim (hab s₁ hs₁).2, not_iff_not] at hs₁'
    obtain ⟨S₁, B₁, A₁, A₁', hSS, hun, hSB₁, hA₁, hN₁, hN₁', s₀, hs₀, hs₀'⟩ : ∃ (S₁ B₁ : Set κ)
        (A₁ A₁' : κ → Set ℂ), S ⊆ S₁ ∧ S₁ ∪ B₁ = S ∪ B ∧ Disjoint S₁ B₁ ∧
        (∀ s ∈ S, A₁ s = A s ∧ A₁' s = A' s) ∧ IsNetwork J I S₁ B₁ a b h A₁ ∧
        IsNetwork J I S₁ B₁ a b h' A₁' ∧ ∃ s₀ ∈ S₁, ¬((a s₀).1 = none ↔ (b s₀).1 = none) := by
      by_cases hS : ∀ s ∈ S, (a s).1 = none ↔ (b s).1 = none
      · have hs₁B : s₁ ∈ B := hs₁.resolve_left fun h1 => hs₁' (hS s₁ h1)
        obtain ⟨A₁, hA₁, hN₁⟩ := hN.exists_bridge hJ hab hSB hS hs₁B hs₁'
        obtain ⟨A₁', hA₁', hN₁'⟩ := hN'.exists_bridge hJ hab hSB hS hs₁B hs₁'
        refine ⟨_, _, A₁, A₁', subset_insert _ _, ?_, ?_, fun s hs => ⟨hA₁ s hs, hA₁' s hs⟩, hN₁,
          hN₁', s₁, mem_insert _ _, hs₁'⟩
        · rw [insert_union, ← union_insert, insert_sdiff_singleton, insert_eq_of_mem hs₁B]
        · exact disjoint_left.2 fun s h1 h2 => h1.elim (fun h3 => h2.2 h3) fun h3 =>
            hSB.le_bot ⟨h3, h2.1⟩
      · push Not at hS
        obtain ⟨s₀, hs₀, h1⟩ := hS
        exact ⟨S, B, A, A', Subset.rfl, rfl, hSB, fun s hs => ⟨rfl, rfl⟩, hN, hN', s₀, hs₀,
          by tauto⟩
    rw [← hun] at hab hT
    have hs₀S : s₀ ∈ S₁ ∪ B₁ := Or.inl hs₀
    obtain ⟨i₀, hi₀, m, q, hm, hq, hlab, hs, hsJ, hs', hsJ'⟩ : ∃ i₀ ∈ I, ∃ m q, ‖m‖ = 1 ∧ q ∈ J ∧
        (∀ o, o = (a s₀).1 ∨ o = (b s₀).1 → o = none ∨ o = some i₀) ∧
        IsArc (A₁ s₀) (h i₀ m) q ∧
        A₁ s₀ ⊆ inside J \ (⋃ i ∈ I, h i '' closedBall 0 1) ∪ {h i₀ m, q} ∧
        IsArc (A₁' s₀) (h' i₀ m) q ∧
        A₁' s₀ ⊆ inside J \ (⋃ i ∈ I, h' i '' closedBall 0 1) ∪ {h' i₀ m, q} := by
      have h1 := hN₁.isArc s₀ hs₀S
      have h2 := hN₁.subset s₀ hs₀S
      have h3 := hN₁'.isArc s₀ hs₀S
      have h4 := hN₁'.subset s₀ hs₀S
      obtain ⟨h5, h6⟩ := hab s₀ hs₀S
      generalize a s₀ = x at *
      generalize b s₀ = y at *
      obtain ⟨o, w⟩ := x
      obtain ⟨o', w'⟩ := y
      rcases h5 with ⟨rfl, hw⟩ | ⟨i, hi, rfl, hw⟩ <;>
        rcases h6 with ⟨rfl, hw'⟩ | ⟨i', hi', rfl, hw'⟩
      · exact (hs₀' (by simp)).elim
      · rw [pair_comm] at h2 h4
        exact ⟨i', hi', w', w, hw', hw, by rintro o (rfl | rfl) <;> simp, h1.symm, h2, h3.symm, h4⟩
      · exact ⟨i, hi, w, w', hw, hw', by rintro o (rfl | rfl) <;> simp, h1, h2, h3, h4⟩
      · exact (hs₀' (by simp)).elim
    have hD : ∀ {h : ι → ℂ ≃ₜ ℂ} {Z : Set ℂ}, inside J \ (⋃ i ∈ I, h i '' closedBall 0 1) ∪ Z ⊆
        inside J \ h i₀ '' closedBall 0 1 ∪ Z := fun {h Z} => union_subset_union_left _
      (sdiff_subset_sdiff_right (subset_biUnion_of_mem (u := fun i => h i '' closedBall 0 1) hi₀))
    -- the disc with the strand is carried to its place
    obtain ⟨g, hgJ, hgh, hgA⟩ := exists_homeomorph_disc_tail hJ (hN.image_subset i₀ hi₀)
      (hN'.image_subset i₀ hi₀) (ht i₀ hi₀) hm hq hs (hsJ.trans hD) hs' (hsJ'.trans hD)
    have hN₂ := hN₁.image hab hgJ
    have hdisc : (h i₀).trans g '' closedBall 0 1 = h' i₀ '' closedBall 0 1 :=
      image_congr fun w hw => hgh w (mem_closedBall_zero_iff.1 hw)
    -- and absorbed
    have hd : ∀ {h : ι → ℂ ≃ₜ ℂ} {A : κ → Set ℂ}, IsNetwork J I S₁ B₁ a b h A →
        A s₀ ⊆ inside J \ (⋃ i ∈ I, h i '' closedBall 0 1) ∪ {h i₀ m, q} →
        ∀ i ∈ I \ {i₀}, Disjoint (h i '' closedBall 0 1) (A s₀) := by
      refine fun {h A} hN hs i hi => disjoint_right.2 fun z hz hzi => ?_
      rcases hs hz with h1 | rfl | h1
      · exact h1.2 (mem_biUnion hi.1 hzi)
      · exact (hN.disjoint_image hi.1 hi₀ hi.2).le_bot
          ⟨hzi, m, mem_closedBall_zero_iff.2 hm.le, rfl⟩
      · exact (disjoint_inside J).le_bot ⟨hN.image_subset i hi.1 hzi, mem_singleton_iff.1 h1 ▸ hq⟩
    obtain ⟨K, hK, hKh, hKA, hKJ, hKs⟩ := hN₂.exists_rest hab hSB₁ hi₀ hs₀ fun i hi => by
      rw [show (h i).trans g '' closedBall 0 1 = g '' (h i '' closedBall 0 1) from
        image_comp g (h i) _]
      exact (disjoint_image_iff g.injective).2 (hd hN₁ hsJ i hi)
    obtain ⟨K', hK', hKh', hKA', hKJ', hKs'⟩ := hN₁'.exists_rest hab hSB₁ hi₀ hs₀ (hd hN₁' hsJ')
    rw [show (h i₀).trans g '' ball 0 1 = h' i₀ '' ball 0 1 from
      image_congr fun w hw => hgh w (mem_ball_zero_iff.1 hw).le] at hKJ
    obtain ⟨J₁, hJ₁, hJJ, hKK, hKi⟩ := exists_isJordanCurve_of_tail hJ (hN'.image_subset i₀ hi₀) hm
      hq hs' (hsJ'.trans hD) (hK.union hK') (union_subset hKJ hKJ')
      (disjoint_union_left.2 ⟨hgA ▸ hKs, hKs'⟩)
    have hJJ' : inside J₁ ⊆ inside J \ h' i₀ '' closedBall 0 1 :=
      hJJ.trans (sdiff_subset_sdiff_right subset_union_left)
    obtain ⟨hab', hN₃⟩ := hN₂.cut hab hi₀ (s₀ := s₀) (f := h' i₀) (fun w hw => hgh w hw.le)
      (J₁ := J₁) (K := K) (hdisc ▸ hJJ') (subset_union_left.trans hKK)
      (hdisc ▸ (inter_subset_inter_left _ subset_union_left).trans hKi) hKh hKA
    obtain ⟨-, hN₃'⟩ := hN₁'.cut hab hi₀ (s₀ := s₀) (f := h' i₀) (fun w _ => rfl)
      (J₁ := J₁) (K := K') hJJ' (subset_union_right.trans hKK)
      ((inter_subset_inter_left _ subset_union_right).trans hKi) hKh' hKA'
    have hT' : ∀ T ⊆ I \ {i₀}, T.Nonempty → ∃ s ∈ S₁ \ {s₀} ∪ B₁,
        ¬((absorb (h' i₀) i₀ (a s)).1 ∈ some '' T ↔ (absorb (h' i₀) i₀ (b s)).1 ∈ some '' T) := by
      intro T hTI hT0
      obtain ⟨s, hs, hsT⟩ := hT T (hTI.trans sdiff_subset) hT0
      have hi₀T : i₀ ∉ T := fun h1 => (hTI h1).2 rfl
      have key : ∀ x : Option ι × ℂ, (absorb (h' i₀) i₀ x).1 ∈ some '' T ↔ x.1 ∈ some '' T := by
        rintro ⟨o, w⟩
        unfold absorb
        split_ifs with h1
        · obtain rfl : o = some i₀ := h1
          simpa using hi₀T
        · rfl
      refine ⟨s, hs.imp_left fun h1 => ⟨h1, ?_⟩, by rwa [key, key]⟩
      rintro rfl
      have h2 : ∀ o, o = (a s).1 ∨ o = (b s).1 → o ∉ some '' T := fun o ho h3 => by
        rcases hlab o ho with rfl | rfl
        · simp at h3
        · exact hi₀T (by simpa using h3)
      exact hsT ⟨fun h3 => (h2 _ (Or.inl rfl) h3).elim, fun h3 => (h2 _ (Or.inr rfl) h3).elim⟩
    obtain ⟨e, heJ, heh, heA⟩ := ih hJ₁ hab' (hSB₁.mono_left sdiff_subset) hN₃ hN₃'
      (fun i hi => (ht i hi.1).trans_left hJ hgJ) hT'
      (by rw [ncard_sdiff_singleton_of_mem hi₀, hn, Nat.add_sub_cancel])
    refine ⟨g.trans e, fun z hz => ?_, fun i hi w hw => ?_, fun s hs => ?_⟩
    · show e (g z) = z
      rw [hgJ z hz, heJ z fun h1 => hz (hJJ h1).1]
    · rcases eq_or_ne i i₀ with rfl | h1
      · show e (g (h i w)) = h' i w
        rw [hgh w hw, heJ _ fun h1 => (hJJ' h1).2 ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩]
      · exact heh i ⟨hi, h1⟩ w hw
    · rw [← (hA₁ s hs).1, ← (hA₁ s hs).2]
      show (e ∘ g) '' A₁ s = A₁' s
      rw [image_comp]
      rcases eq_or_ne s s₀ with rfl | h1
      · rw [hgA, image_congr fun z hz => heJ z fun h1 => (hJJ h1).2 (Or.inr hz), image_id']
      · exact heA s ⟨hSS hs, h1⟩

end RefinedNotions
