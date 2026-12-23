/-
The components of a compact curve with ends.
-/
import Canon.Lemmas.Jordan.Theta
import Canon.Lemmas.Topology.LineOrCircle
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Compact curves with ends

A space is a curve with a given set of ends if each other point lies in an open arc and each end is
the end of a half-open arc.  The components of a compact curve with ends are arcs between two ends
and circles without ends: with a half-line attached at each end a component becomes a line or a
circle.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.IsCurveWithEnds B`: the space is a curve whose ends are the points of
  `B`.

## Main results

* `IsCurveWithEnds.isArc_or_isJordanCurve`: the components of a compact curve with ends.
-/

open Set Topology Jordan
open scoped NNReal

namespace ComparisonTheorems.WehrliEmbedded

variable {X : Type*} [TopologicalSpace X] {B : Set X}

/-- A space in which each point off `B` lies in an open arc off `B`, and each point of `B` is the
end of a half-open arc which is otherwise off `B`. -/
structure IsCurveWithEnds (B : Set X) : Prop where
  exists_arc : ∀ x ∉ B, ∃ g : ℝ → X, IsOpenEmbedding g ∧ x ∈ range g ∧ Disjoint (range g) B
  exists_half : ∀ x ∈ B, ∃ h : ℝ≥0 → X, IsOpenEmbedding h ∧ h 0 = x ∧ ∀ t, h t ∈ B → t = 0

namespace IsCurveWithEnds

/-- Each point has a connected open neighbourhood, which contains at most one end. -/
theorem exists_isOpen (hB : IsCurveWithEnds B) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPreconnected U ∧ U ∩ B ⊆ {x} := by
  by_cases hx : x ∈ B
  · obtain ⟨h, hh, rfl, hb⟩ := hB.exists_half x hx
    refine ⟨range h, hh.isOpen_range, mem_range_self _, isPreconnected_range hh.continuous, ?_⟩
    rintro _ ⟨⟨t, rfl⟩, ht⟩
    rw [hb t ht]
    rfl
  · obtain ⟨g, hg, hxg, hd⟩ := hB.exists_arc x hx
    exact ⟨range g, hg.isOpen_range, hxg, isPreconnected_range hg.continuous,
      fun y hy => (hd.le_bot hy).elim⟩

/-- The components are open. -/
theorem isOpen_connectedComponent (hB : IsCurveWithEnds B) (x : X) :
    IsOpen (connectedComponent x) :=
  isOpen_iff_forall_mem_open.2 fun y hy => by
    obtain ⟨U, hU, hyU, hUc, -⟩ := hB.exists_isOpen y
    refine ⟨U, ?_, hU, hyU⟩
    rw [connectedComponent_eq hy]
    exact hUc.subset_connectedComponent hyU

/-- The component of `x` with a half-line attached at each end. -/
def Extended (B : Set X) (x : X) : Set (X × ℝ) :=
  {q | q.1 ∈ connectedComponent x ∧ (q.2 = 0 ∨ q.1 ∈ B ∧ 0 ≤ q.2)}

variable {x : X}

/-- The extended component is connected. -/
theorem isConnected_extended (B : Set X) (x : X) : IsConnected (Extended B x) := by
  refine ⟨⟨(x, 0), mem_connectedComponent, Or.inl rfl⟩,
    isPreconnected_of_forall (x, (0 : ℝ)) fun q hq => ?_⟩
  have h0 : IsPreconnected (connectedComponent x ×ˢ {(0 : ℝ)}) :=
    isPreconnected_connectedComponent.prod isPreconnected_singleton
  rcases hq with ⟨hq, h | ⟨hqB, h⟩⟩
  · exact ⟨connectedComponent x ×ˢ {(0 : ℝ)}, fun y hy => ⟨hy.1, Or.inl hy.2⟩,
      ⟨mem_connectedComponent, rfl⟩, ⟨hq, h⟩, h0⟩
  · refine ⟨connectedComponent x ×ˢ {(0 : ℝ)} ∪ {q.1} ×ˢ Icc 0 q.2, ?_,
      Or.inl ⟨mem_connectedComponent, rfl⟩, Or.inr ⟨rfl, h, le_rfl⟩,
      h0.union (q.1, 0) ⟨hq, rfl⟩ ⟨rfl, le_rfl, h⟩ (isPreconnected_singleton.prod
        isPreconnected_Icc)⟩
    rintro y (hy | ⟨hy, hy'⟩)
    · exact ⟨hy.1, Or.inl hy.2⟩
    · rw [mem_singleton_iff] at hy
      exact ⟨hy ▸ hq, Or.inr ⟨hy ▸ hqB, hy'.1⟩⟩

/-- A continuous injective map to a subspace of a product is an open embedding if it carries open
sets to traces of open sets. -/
theorem isOpenEmbedding_codRestrict {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {E : Set Z} {f : Y → Z} (hf : Continuous f) (hi : Function.Injective f) (hE : ∀ y, f y ∈ E)
    (ho : ∀ S : Set Y, IsOpen S → ∃ W : Set Z, IsOpen W ∧ f '' S = W ∩ E) :
    IsOpenEmbedding fun y => (⟨f y, hE y⟩ : E) := by
  refine .of_continuous_injective_isOpenMap (hf.subtype_mk _)
    (fun y z h => hi (congrArg Subtype.val h)) fun S hS => ?_
  obtain ⟨W, hW, hWE⟩ := ho S hS
  refine isOpen_induced_iff.2 ⟨W, hW, ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨y, hy, hye⟩ := hWE.ge ⟨he, e.2⟩
    exact ⟨y, hy, Subtype.ext hye⟩
  · rintro ⟨y, hy, rfl⟩
    exact (hWE.le (mem_image_of_mem f hy)).1

/-- Every point of the extended component lies in an open arc. -/
theorem exists_arc_extended (hB : IsCurveWithEnds B) (x : X) (q : Extended B x) :
    ∃ g : ℝ → Extended B x, IsOpenEmbedding g ∧ q ∈ range g := by
  obtain ⟨⟨y, s⟩, hy, hs⟩ := q
  have hcomp : ∀ {z : X} {S : Set X}, IsPreconnected S → y ∈ S → z ∈ S →
      z ∈ connectedComponent x := fun {z S} hS hyS hzS => by
    rw [connectedComponent_eq hy]
    exact hS.subset_connectedComponent hyS hzS
  by_cases hyB : y ∈ B
  · obtain ⟨h, hh, rfl, hb⟩ := hB.exists_half y hyB
    have hr : ∀ t, h t ∈ connectedComponent x := fun t =>
      hcomp (isPreconnected_range hh.continuous) (mem_range_self _) (mem_range_self t)
    have hbt : ∀ t, (h t ∈ B ↔ t = 0) := fun t => ⟨hb t, fun e => e ▸ hyB⟩
    set f : ℝ → X × ℝ := fun t => (h (-t).toNNReal, max t 0)
    have hf : Continuous f := (hh.continuous.comp (by fun_prop)).prodMk (by fun_prop)
    have hdiff : ∀ t : ℝ, max t 0 - ((-t).toNNReal : ℝ) = t := fun t => by
      rw [Real.coe_toNNReal']
      rcases le_total 0 t with ht | ht
      · rw [max_eq_left ht, max_eq_right (neg_nonpos.2 ht), sub_zero]
      · rw [max_eq_right ht, max_eq_left (neg_nonneg.2 ht)]
        ring
    have hfE : ∀ t, f t ∈ Extended B x := fun t => by
      refine ⟨hr _, ?_⟩
      rcases le_total 0 t with ht | ht
      · exact Or.inr ⟨(hbt _).2 (Real.toNNReal_of_nonpos (neg_nonpos.2 ht)), le_max_right _ _⟩
      · exact Or.inl (max_eq_right ht)
    refine ⟨fun t => ⟨f t, hfE t⟩, isOpenEmbedding_codRestrict hf (fun t u htu => ?_) hfE
      fun S hS => ⟨Prod.map h id '' {w : ℝ≥0 × ℝ | w.2 - w.1 ∈ S}, ?_, ?_⟩, s, ?_⟩
    · have h1 : (-t).toNNReal = (-u).toNNReal := hh.injective (congrArg Prod.fst htu)
      have h2 : max t 0 = max u 0 := congrArg Prod.snd htu
      rw [← hdiff t, ← hdiff u, h1, h2]
    · exact (hh.isOpenMap.prodMap IsOpenMap.id) _ (hS.preimage (by fun_prop))
    · ext w
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨((-t).toNNReal, max t 0), by rwa [mem_ofPred_eq, hdiff], rfl⟩, hfE t⟩
      · rintro ⟨⟨⟨u, v⟩, huv, rfl⟩, -, hw⟩
        refine ⟨v - u, huv, ?_⟩
        rcases hw with (hw : v = 0) | ⟨hw, hv⟩
        · refine Prod.ext (congrArg h ?_) ?_
          · rw [hw, zero_sub, neg_neg, Real.toNNReal_coe]
          · show max (v - u) 0 = v
            rw [hw, zero_sub]
            exact max_eq_right (neg_nonpos.2 u.2)
        · have hu0 : u = 0 := hb u hw
          have hv' : (0 : ℝ) ≤ v := hv
          refine Prod.ext (congrArg h ?_) ?_
          · rw [hu0, NNReal.coe_zero, sub_zero, Real.toNNReal_of_nonpos (neg_nonpos.2 hv')]
          · show max (v - u) 0 = v
            rw [hu0, NNReal.coe_zero, sub_zero, max_eq_left hv']
    · have hs0 : 0 ≤ s := by
        rcases hs with hs | hs
        exacts [hs.ge, hs.2]
      exact Subtype.ext (Prod.ext (congrArg h (Real.toNNReal_of_nonpos (neg_nonpos.2 hs0)))
        (max_eq_left hs0))
  · obtain ⟨g, hg, ⟨u, rfl⟩, hd⟩ := hB.exists_arc y hyB
    have hgB : ∀ t, g t ∉ B := fun t ht => hd.le_bot ⟨mem_range_self t, ht⟩
    have hs0 : s = 0 := hs.resolve_right fun h => hyB h.1
    have hE : ∀ t, (g t, (0 : ℝ)) ∈ Extended B x := fun t =>
      ⟨hcomp (isPreconnected_range hg.continuous) (mem_range_self u) (mem_range_self t), Or.inl rfl⟩
    refine ⟨fun t => ⟨(g t, 0), hE t⟩, isOpenEmbedding_codRestrict
      (hg.continuous.prodMk continuous_const) (fun t t' h => hg.injective (congrArg Prod.fst h)) hE
      fun S hS => ⟨(g '' S) ×ˢ univ, (hg.isOpenMap S hS).prod isOpen_univ, ?_⟩, u, ?_⟩
    · ext w
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨mem_image_of_mem g ht, trivial⟩, hE t⟩
      · rintro ⟨⟨⟨t, ht, htw⟩, -⟩, -, hw⟩
        exact ⟨t, ht, Prod.ext htw (hw.resolve_right fun h => hgB t (htw ▸ h.1)).symm⟩
    · exact Subtype.ext (Prod.ext rfl hs0.symm)

/-- **The components of a compact curve with ends.**  A component is an arc whose two ends are the
only ends of the curve on it, or a circle without ends. -/
theorem isArc_or_isJordanCurve [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (hB : IsCurveWithEnds B) (x : X) :
    (∃ p q, IsArc (connectedComponent x) p q ∧ connectedComponent x ∩ B = {p, q}) ∨
      IsJordanCurve (connectedComponent x) ∧ Disjoint (connectedComponent x) B := by
  have := isConnected_iff_connectedSpace.1 (isConnected_extended B x)
  have hc : IsCompact (connectedComponent x) := isClosed_connectedComponent.isCompact
  have hmem : ∀ y ∈ connectedComponent x, (y, (0 : ℝ)) ∈ Extended B x := fun y hy =>
    ⟨hy, Or.inl rfl⟩
  have hray : ∀ y ∈ connectedComponent x, y ∈ B → ∀ t : ℝ, 0 ≤ t → (y, t) ∈ Extended B x :=
    fun y hy hyB t ht => ⟨hy, Or.inr ⟨hyB, ht⟩⟩
  rcases OpenArc.nonempty_homeomorph_real_or_circle (hB.exists_arc_extended x) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · left
    classical
    set j : X → ℝ := fun y => if hy : y ∈ connectedComponent x then e ⟨(y, 0), hmem y hy⟩ else 0
    have hj : ∀ y (hy : y ∈ connectedComponent x), j y = e ⟨(y, 0), hmem y hy⟩ := fun y hy =>
      dif_pos hy
    have hjc : ContinuousOn j (connectedComponent x) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (e.continuous.comp (Continuous.subtype_mk (f := fun y : connectedComponent x =>
        ((y : X), (0 : ℝ))) (by fun_prop) fun y => hmem y y.2)).congr fun y => ?_
      exact (hj y y.2).symm
    have hji : InjOn j (connectedComponent x) := fun y hy z hz h => by
      rw [hj y hy, hj z hz] at h
      exact congrArg (fun q : Extended B x => q.1.1) (e.injective h)
    obtain ⟨a, b, hS⟩ : ∃ a b, j '' connectedComponent x = Icc a b := ⟨_, _,
      eq_Icc_of_connected_compact (isConnected_connectedComponent.image j hjc)
        (hc.image_of_continuousOn hjc)⟩
    have hjS : ∀ y ∈ connectedComponent x, j y ∈ Icc a b := fun y hy =>
      hS.le (mem_image_of_mem j hy)
    -- the ends go to the ends
    have hend : ∀ y ∈ connectedComponent x, y ∈ B → j y ∉ Ioo a b := fun y hy hyB hjy => by
      set r : ℝ → ℝ := fun t => e ⟨(y, max t 0), hray y hy hyB _ (le_max_right _ _)⟩
      have hr : Continuous r := by fun_prop
      have hr0 : r 0 ∈ Ioo a b := by
        have : r 0 = j y := by
          rw [hj y hy]
          exact congrArg e (Subtype.ext (Prod.ext rfl (max_self _)))
        rwa [this]
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.preimage hr) 0 hr0
      have h1 : r (ε / 2) ∈ Ioo a b := hb (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        exact half_lt_self hε)
      obtain ⟨z, hz, hzr⟩ := hS.ge (Ioo_subset_Icc_self h1)
      rw [hj z hz] at hzr
      have h2 : (0 : ℝ) = max (ε / 2) 0 :=
        congrArg (fun q : Extended B x => q.1.2) (e.injective hzr)
      rw [max_eq_left (half_pos hε).le] at h2
      exact (half_pos hε).ne h2
    have hmid : ∀ y ∈ connectedComponent x, y ∉ B → j y ∈ Ioo a b := fun y hy hyB => by
      obtain ⟨g, hg, hyg, hd⟩ := hB.exists_arc y hyB
      have hgc : range g ⊆ connectedComponent x := by
        rw [connectedComponent_eq hy]
        exact (isPreconnected_range hg.continuous).subset_connectedComponent hyg
      have hW : IsOpen (e '' {q | q.1.1 ∈ range g}) := e.isOpenMap _
        (hg.isOpen_range.preimage (continuous_fst.comp continuous_subtype_val))
      rw [← interior_Icc]
      refine mem_interior.2 ⟨_, ?_, hW, ?_⟩
      · rintro _ ⟨⟨⟨z, t⟩, hz, ht⟩, hzg, rfl⟩
        have ht0 : t = 0 := ht.resolve_right fun h => hd.le_bot ⟨hzg, h.1⟩
        subst ht0
        have := hjS z (hgc hzg)
        rwa [hj z (hgc hzg)] at this
      · rw [hj y hy]
        exact mem_image_of_mem e hyg
    have hx := hjS x mem_connectedComponent
    have hab : a < b := by
      refine (hx.1.trans hx.2).lt_of_ne fun hab => ?_
      by_cases hxB : x ∈ B
      · obtain ⟨h, hh, rfl, -⟩ := hB.exists_half x hxB
        have h1 : h 1 ∈ connectedComponent (h 0) :=
          (isPreconnected_range hh.continuous).subset_connectedComponent (mem_range_self _)
            (mem_range_self _)
        have h2 := hjS _ h1
        rw [← hab, Icc_self, mem_singleton_iff] at hx h2
        exact one_ne_zero (hh.injective (hji h1 mem_connectedComponent (h2.trans hx.symm)))
      · have := hmid x mem_connectedComponent hxB
        exact (this.1.trans this.2).ne hab
    set c : ℝ → X := fun t => (e.symm t).1.1
    have hcj : ∀ y ∈ connectedComponent x, c (j y) = y := fun y hy => by
      simp only [c]
      rw [hj y hy, e.symm_apply_apply]
    have hjc' : ∀ t ∈ Icc a b, c t ∈ connectedComponent x ∧ j (c t) = t := fun t ht => by
      obtain ⟨y, hy, rfl⟩ := hS.ge ht
      rw [hcj y hy]
      exact ⟨hy, rfl⟩
    have himg : c '' Icc a b = connectedComponent x := by
      refine Subset.antisymm ?_ fun y hy => ⟨j y, hjS y hy, hcj y hy⟩
      rintro _ ⟨t, ht, rfl⟩
      exact (hjc' t ht).1
    refine ⟨c a, c b, ?_, ?_⟩
    · rw [← himg]
      refine IsArc.of_Icc hab (by fun_prop) fun s hs t ht hst => ?_
      rw [← (hjc' s hs).2, ← (hjc' t ht).2, hst]
    · have ha := hjc' a (left_mem_Icc.2 hab.le)
      have hb := hjc' b (right_mem_Icc.2 hab.le)
      ext y
      constructor
      · rintro ⟨hy, hyB⟩
        have h1 := hjS y hy
        have h2 := hend y hy hyB
        rcases h1.1.eq_or_lt with h3 | h3
        · exact Or.inl (by rw [h3, hcj y hy])
        · rcases h1.2.eq_or_lt with h4 | h4
          · exact Or.inr (by rw [mem_singleton_iff, ← h4, hcj y hy])
          · exact absurd ⟨h3, h4⟩ h2
      · rintro (rfl | rfl)
        · refine ⟨ha.1, by_contra fun h => ?_⟩
          have := hmid _ ha.1 h
          rw [ha.2] at this
          exact this.1.false
        · refine ⟨hb.1, by_contra fun h => ?_⟩
          have := hmid _ hb.1 h
          rw [hb.2] at this
          exact this.2.false
  · right
    have hE : CompactSpace (Extended B x) := e.symm.compactSpace
    have hd : Disjoint (connectedComponent x) B := disjoint_left.2 fun y hy hyB => by
      obtain ⟨M, hM⟩ := (isCompact_range (continuous_snd.comp continuous_subtype_val :
        Continuous fun q : Extended B x => q.1.2)).bddAbove
      have := hM (mem_range_self (⟨(y, max M 0 + 1), hray y hy hyB _ (by positivity)⟩ :
        Extended B x))
      have h1 := le_max_left M 0
      have h2 : max M 0 + 1 ≤ M := this
      linarith
    have h0 : ∀ q ∈ Extended B x, q.2 = 0 := fun q hq =>
      hq.2.resolve_right fun h => hd.le_bot ⟨hq.1, h.1⟩
    refine ⟨⟨fun ζ => (e.symm ζ).1.1, by fun_prop, fun ζ ξ h => e.symm.injective (Subtype.ext
      (Prod.ext h ((h0 _ (e.symm ζ).2).trans (h0 _ (e.symm ξ).2).symm))), ?_⟩, hd⟩
    ext y
    constructor
    · rintro ⟨ζ, rfl⟩
      exact (e.symm ζ).2.1
    · intro hy
      exact ⟨e ⟨(y, 0), hmem y hy⟩, by simp⟩

end IsCurveWithEnds

end ComparisonTheorems.WehrliEmbedded
