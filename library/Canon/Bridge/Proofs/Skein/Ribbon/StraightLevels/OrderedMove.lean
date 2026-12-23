import Canon.Other.Proofs.Skein.RibbonDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepLevels
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Slices under maps that keep the order at every height

A map of space that changes the heights by an increasing function and keeps, at every height, the
order from left to right of the points of a picture, and at crossings the order in depth, carries
slices and words of slices to slices and words. Walls for the moved slice exist, as at every height
the possible places of walls form a convex set and the moved parts are compact.

## Main definitions

* `RibbonSkein.OtherBridge.IsOrderedMove`: such a map from one picture to another over a slab.

## Main results

* `RibbonSkein.OtherBridge.IsOrderedMove.isSlice`,
  `RibbonSkein.OtherBridge.IsOrderedMove.isWordPicture`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd SlicedTangle)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsFramedLeft IsStrands IsVertical
  IsElementary IsSlice IsWordPicture flatCoupon coord)
open Canon.Skein.RibbonTangle (restrict_ribbonSet)

universe u v


/-- Two compact sets of numbers, one below the other, have a number strictly between them. -/
theorem exists_between_of_isCompact {S T : Set ℝ} (hS : IsCompact S) (hT : IsCompact T)
    (h : ∀ s ∈ S, ∀ t ∈ T, s < t) : ∃ p, (∀ s ∈ S, s < p) ∧ ∀ t ∈ T, p < t := by
  rcases S.eq_empty_or_nonempty with rfl | hS'
  · rcases T.eq_empty_or_nonempty with rfl | hT'
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨m, -, hm⟩ := hT.exists_isLeast hT'
      exact ⟨m - 1, by simp, fun t ht => by linarith [hm ht]⟩
  · obtain ⟨M, hMS, hM⟩ := hS.exists_isGreatest hS'
    rcases T.eq_empty_or_nonempty with rfl | hT'
    · exact ⟨M + 1, fun s hs => by linarith [hM hs], by simp⟩
    · obtain ⟨m, hmT, hm⟩ := hT.exists_isLeast hT'
      obtain ⟨p, hMp, hpm⟩ := exists_between (h M hMS m hmT)
      exact ⟨p, fun s hs => (hM hs).trans_lt hMp, fun t ht => hpm.trans_le (hm ht)⟩

/-- Three compact parts of space, at every height one to the right of the other, are separated by
two continuous walls. -/
theorem exists_walls {A B C : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsCompact A) (hB : IsCompact B)
    (hC : IsCompact C)
    (hAB : ∀ u ∈ A, ∀ v ∈ B, u 1 = v 1 → u 0 < v 0)
    (hAC : ∀ u ∈ A, ∀ v ∈ C, u 1 = v 1 → u 0 < v 0)
    (hBC : ∀ u ∈ B, ∀ v ∈ C, u 1 = v 1 → u 0 < v 0) :
    ∃ p q : ℝ → ℝ, Continuous p ∧ Continuous q ∧ (∀ y, p y < q y) ∧
      (∀ u ∈ A, u 0 < p (u 1)) ∧ (∀ u ∈ B, p (u 1) < u 0 ∧ u 0 < q (u 1)) ∧
      ∀ u ∈ C, q (u 1) < u 0 := by
  classical
  set t : ℝ → Set (ℝ × ℝ) := fun y => {x | x.1 < x.2 ∧
    (∀ u ∈ A, u 1 = y → u 0 < x.1) ∧ (∀ u ∈ B, u 1 = y → x.1 < u 0 ∧ u 0 < x.2) ∧
    ∀ u ∈ C, u 1 = y → x.2 < u 0}
  have hconv : ∀ y, Convex ℝ (t y) := by
    rintro y ⟨a, b⟩ ⟨h1, h2, h3, h4⟩ ⟨a', b'⟩ ⟨h1', h2', h3', h4'⟩ r r' hr hr' hrr'
    obtain rfl : r' = 1 - r := by linarith
    have key : ∀ {s s' z z' : ℝ}, s < z → s' < z' →
        r * s + (1 - r) * s' < r * z + (1 - r) * z' := fun h h' => by
      rcases hr.eq_or_lt with e | e
      · subst e; linarith
      · nlinarith [mul_lt_mul_of_pos_left h e]
    refine ⟨by simpa using key h1 h1', fun u hu hy => ?_, fun u hu hy => ⟨?_, ?_⟩,
      fun u hu hy => ?_⟩
    · simpa using (key (h2 u hu hy) (h2' u hu hy)).trans_eq' (by ring)
    · simpa using (key (h3 u hu hy).1 (h3' u hu hy).1).trans_eq (by ring)
    · simpa using (key (h3 u hu hy).2 (h3' u hu hy).2).trans_eq' (by ring)
    · simpa using (key (h4 u hu hy) (h4' u hu hy)).trans_eq (by ring)
  have hlev : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))}, IsCompact S → ∀ y,
      IsCompact ((fun z : (EuclideanSpace ℝ (Fin 3)) => z 0) '' {u ∈ S | u 1 = y}) :=
    fun hS y => (hS.inter_right (isClosed_eq (by fun_prop) continuous_const)).image (by fun_prop)
  have hopen : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))}, IsCompact S →
      ∀ (P : EuclideanSpace ℝ (Fin 3) → Prop), IsClosed {u | ¬P u} →
      IsOpen {y | ∀ u ∈ S, u 1 = y → P u} := fun {S} hS P hP => by
    rw [show {y | ∀ u ∈ S, u 1 = y → P u} = ((fun z : (EuclideanSpace ℝ (Fin 3)) => z 1) '' (S ∩
        {u | ¬P u}))ᶜ from
      Set.ext fun y => by
        simp only [mem_compl_iff, mem_image, mem_inter_iff, mem_ofPred_eq, not_exists, not_and]
        exact ⟨fun h u hu e => hu.2 (h u hu.1 e), fun h u hu e =>
          by_contra fun hn => h u ⟨hu, hn⟩ e⟩]
    exact ((hS.inter_right hP).image (by fun_prop)).isClosed.isOpen_compl
  obtain ⟨F, hF⟩ := exists_continuous_forall_mem_convex_of_local_const hconv fun y => by
    obtain ⟨a, ha, ha'⟩ := exists_between_of_isCompact (hlev hA y) ((hlev hB y).union (hlev hC y))
      (by
        rintro _ ⟨u, ⟨hu, huy⟩, rfl⟩ _ (⟨v, ⟨hv, hvy⟩, rfl⟩ | ⟨v, ⟨hv, hvy⟩, rfl⟩)
        exacts [hAB u hu v hv (huy.trans hvy.symm), hAC u hu v hv (huy.trans hvy.symm)])
    obtain ⟨b, hb, hb'⟩ := exists_between_of_isCompact
      ((((hlev hA y).union (hlev hB y)).insert a)) (hlev hC y) (by
        rintro _ (rfl | ⟨u, ⟨hu, huy⟩, rfl⟩ | ⟨u, ⟨hu, huy⟩, rfl⟩) _ ⟨v, ⟨hv, hvy⟩, rfl⟩
        exacts [ha' _ (Or.inr ⟨v, ⟨hv, hvy⟩, rfl⟩), hAC u hu v hv (huy.trans hvy.symm),
          hBC u hu v hv (huy.trans hvy.symm)])
    refine ⟨(a, b), Filter.mem_of_superset ((((hopen hA (fun u => u 0 < a) ?_).inter
      (hopen hB (fun u => a < u 0 ∧ u 0 < b) ?_)).inter
      (hopen hC (fun u => b < u 0) ?_)).mem_nhds ⟨⟨?_, ?_⟩, ?_⟩) ?_⟩
    · simpa only [not_lt] using isClosed_le continuous_const (by fun_prop)
    · simp only [not_and_or, not_lt, ofPred_or]
      exact (isClosed_le (by fun_prop) continuous_const).union
        (isClosed_le continuous_const (by fun_prop))
    · simpa only [not_lt] using isClosed_le (by fun_prop) continuous_const
    · exact fun u hu huy => ha _ ⟨u, ⟨hu, huy⟩, rfl⟩
    · exact fun u hu huy => ⟨ha' _ (Or.inl ⟨u, ⟨hu, huy⟩, rfl⟩),
        hb _ (Or.inr (Or.inr ⟨u, ⟨hu, huy⟩, rfl⟩))⟩
    · exact fun u hu huy => hb' _ ⟨u, ⟨hu, huy⟩, rfl⟩
    · exact fun z hz => ⟨hb a (mem_insert _ _), hz.1.1, hz.1.2, hz.2⟩
  exact ⟨fun y => (F y).1, fun y => (F y).2, by fun_prop, by fun_prop, fun y => (hF y).1,
    fun u hu => (hF _).2.1 u hu rfl, fun u hu => (hF _).2.2.1 u hu rfl,
    fun u hu => (hF _).2.2.2 u hu rfl⟩

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The map changes the heights by `h`, keeps at every height the order from left to right of the
points of the first picture over the slab, and in depth where two are in one place, and carries
them to those of the second picture with their colours and the signs of their vertical directions,
flat coupons to flat coupons. -/
structure IsOrderedMove (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (h : ℝ ≃o ℝ)
    (P Q : SpacePicture κ Coupon) (a b : ℝ) :
    Prop where
  continuous : Continuous f
  height : ∀ z ∈ (P.restrict {z | z 1 ∈ Icc a b}).points, f z 1 = h (z 1)
  lt_of_lt : ∀ z ∈ (P.restrict {z | z 1 ∈ Icc a b}).points,
    ∀ z' ∈ (P.restrict {z | z 1 ∈ Icc a b}).points, z 1 = z' 1 → z 0 < z' 0 → f z 0 < f z' 0
  eq_of_eq : ∀ z ∈ (P.restrict {z | z 1 ∈ Icc a b}).points,
    ∀ z' ∈ (P.restrict {z | z 1 ∈ Icc a b}).points, z 1 = z' 1 → z 0 = z' 0 →
      f z 0 = f z' 0 ∧ (z 2 < z' 2 → f z 2 < f z' 2)
  ribbonSet_eq : (Q.restrict {z | z 1 ∈ Icc (h a) (h b)}).ribbonSet =
    f '' (P.restrict {z | z 1 ∈ Icc a b}).ribbonSet
  agree : ∀ d ∈ (Q.restrict {z | z 1 ∈ Icc (h a) (h b)}).ribbons, IsFramedLeft d ∧
    ∃ d₀ ∈ (P.restrict {z | z 1 ∈ Icc a b}).ribbons, f d₀.framed.proj = d.framed.proj ∧
      d.colour = d₀.colour ∧ (0 < coord 1 d.direction ↔ 0 < coord 1 d₀.direction) ∧
      (coord 1 d.direction < 0 ↔ coord 1 d₀.direction < 0)
  coupons_eq : (Q.restrict {z | z 1 ∈ Icc (h a) (h b)}).coupons =
    (fun c => (f ∘ c.1, c.2)) '' (P.restrict {z | z 1 ∈ Icc a b}).coupons
  flat : ∀ (c : EuclideanSpace ℝ (Fin 3)) (r k : ℝ) (l : Canon.CouponLabel κ Coupon), 0 < r →
      0 < k →
    ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r k p), l) ∈
        (P.restrict {z | z 1 ∈ Icc a b}).coupons →
      ∃ c' r' k', 0 < r' ∧ 0 < k' ∧
        ∀ p : Icc (0 : ℝ × ℝ) 1, f (flatCoupon c r k p) = flatCoupon c' r' k' p

namespace IsOrderedMove

variable {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {h : ℝ ≃o ℝ}
    {P Q : SpacePicture κ Coupon} {a b : ℝ}

/-- The images of two points of the picture are the same only for one point. -/
theorem injOn (hm : IsOrderedMove f h P Q a b) :
    InjOn f (P.restrict {z | z 1 ∈ Icc a b}).points := by
  intro z hz z' hz' e
  have h1 : z 1 = z' 1 := h.injective (by rw [← hm.height z hz, ← hm.height z' hz', e])
  have h0 : z 0 = z' 0 := by
    rcases lt_trichotomy (z 0) (z' 0) with h0 | h0 | h0
    · exact absurd (congrArg (fun u : (EuclideanSpace ℝ (Fin 3)) => u 0) e)
        (hm.lt_of_lt z hz z' hz' h1 h0).ne
    · exact h0
    · exact absurd (congrArg (fun u : (EuclideanSpace ℝ (Fin 3)) => u 0) e)
        (hm.lt_of_lt z' hz' z hz h1.symm h0).ne'
  have h2 : z 2 = z' 2 := by
    rcases lt_trichotomy (z 2) (z' 2) with h2 | h2 | h2
    · exact absurd (congrArg (fun u : (EuclideanSpace ℝ (Fin 3)) => u 2) e)
        ((hm.eq_of_eq z hz z' hz' h1 h0).2 h2).ne
    · exact h2
    · exact absurd (congrArg (fun u : (EuclideanSpace ℝ (Fin 3)) => u 2) e)
        ((hm.eq_of_eq z' hz' z hz h1.symm h0.symm).2 h2).ne'
  ext i
  fin_cases i
  exacts [h0, h1, h2]

/-- A move over a slab is one over a thinner slab. -/
theorem mono {a' b' : ℝ} (hm : IsOrderedMove f h P Q a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsOrderedMove f h P Q a' b' := by
  have hI : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  have hI' : Icc (h a') (h b') ⊆ Icc (h a) (h b) :=
    Icc_subset_Icc (h.monotone ha) (h.monotone hb)
  have hmem : ∀ z ∈ (P.restrict {z | z 1 ∈ Icc a b}).points,
      f z 1 ∈ Icc (h a') (h b') ↔ z 1 ∈ Icc a' b' := fun z hz => by
    simp only [hm.height z hz, mem_Icc, h.le_iff_le]
  have hpts : (P.restrict {z | z 1 ∈ Icc a' b'}).points ⊆
      (P.restrict {z | z 1 ∈ Icc a b}).points := by
    rintro z (⟨d, hd, rfl⟩ | hz)
    · exact Or.inl ⟨d, ⟨hd.1, hI hd.2⟩, rfl⟩
    · obtain ⟨c, ⟨hc, p, hp⟩, hzc⟩ := mem_iUnion₂.1 hz
      exact Or.inr (mem_iUnion₂.2 ⟨c, ⟨hc, p, hI hp⟩, hzc⟩)
  refine ⟨hm.continuous, fun z hz => hm.height z (hpts hz),
    fun z hz z' hz' => hm.lt_of_lt z (hpts hz) z' (hpts hz'),
    fun z hz z' hz' => hm.eq_of_eq z (hpts hz) z' (hpts hz'), ?_, fun d hd => ?_, ?_,
    fun c r k l hr hk hc => hm.flat c r k l hr hk ⟨hc.1, hc.2.imp fun _ hp => hI hp⟩⟩
  · have e := hm.ribbonSet_eq
    simp only [restrict_ribbonSet] at e ⊢
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz, hy⟩
      obtain ⟨u, hu, rfl⟩ := e.subset ⟨hz, hI' hy⟩
      exact ⟨u, ⟨hu.1, (hmem u (Or.inl (by rw [restrict_ribbonSet]; exact hu))).1 hy⟩, rfl⟩
    · rintro _ ⟨u, ⟨hu, hy⟩, rfl⟩
      refine ⟨(e.superset ⟨u, ⟨hu, hI hy⟩, rfl⟩).1, ?_⟩
      exact (hmem u (Or.inl (by rw [restrict_ribbonSet]; exact ⟨hu, hI hy⟩))).2 hy
  · obtain ⟨hl, d₀, hd₀, he, hrest⟩ := hm.agree d ⟨hd.1, hI' hd.2⟩
    refine ⟨hl, d₀, ⟨hd₀.1, (hmem _ (Or.inl ⟨d₀, hd₀, rfl⟩)).1 ?_⟩, he, hrest⟩
    rw [he]
    exact hd.2
  · refine Subset.antisymm ?_ ?_
    · rintro c ⟨hc, p, hp⟩
      obtain ⟨c₀, hc₀, rfl⟩ := hm.coupons_eq.subset ⟨hc, p, hI' hp⟩
      exact ⟨c₀, ⟨hc₀.1, p, (hmem _ (Or.inr (mem_iUnion₂.2 ⟨c₀, hc₀, p, rfl⟩))).1 hp⟩, rfl⟩
    · rintro _ ⟨c₀, ⟨hc₀, p, hp⟩, rfl⟩
      have hc₁ : c₀ ∈ (P.restrict {z | z 1 ∈ Icc a b}).coupons := ⟨hc₀, p, hI hp⟩
      exact ⟨(hm.coupons_eq.superset ⟨c₀, hc₁, rfl⟩).1, p,
        (hmem _ (Or.inr (mem_iUnion₂.2 ⟨c₀, hc₁, p, rfl⟩))).2 hp⟩

/-- Strands in a region go to strands in the moved region. -/
theorem isStrands (hm : IsOrderedMove f h P Q a b) {U U' : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : U ⊆ {z | z 1 ∈ Icc a b}) (hU' : U' ⊆ {z | z 1 ∈ Icc (h a) (h b)})
    (hiff : ∀ z ∈ (P.restrict {z | z 1 ∈ Icc a b}).ribbonSet, f z ∈ U' ↔ z ∈ U)
    {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : IsStrands (P.restrict U) e lo hi γ) :
    IsStrands (Q.restrict U') e (fun i => h (lo i)) (fun i => h (hi i))
      (fun i y => f (γ i (h.symm y))) := by
  obtain ⟨hc, hy, hset, hrib⟩ := hγ
  have hback : ∀ {i y}, y ∈ Icc (h (lo i)) (h (hi i)) → h.symm y ∈ Icc (lo i) (hi i) :=
    fun {i y} hy => ⟨(h.le_symm_apply).2 hy.1, (h.symm_apply_le).2 hy.2⟩
  have hmem : ∀ i, ∀ u ∈ Icc (lo i) (hi i),
      γ i u ∈ (P.restrict {z | z 1 ∈ Icc a b}).ribbonSet ∧ γ i u ∈ U := fun i u hu => by
    have hm' : γ i u ∈ (P.restrict U).ribbonSet := hset ▸ mem_iUnion.2 ⟨i, u, hu, rfl⟩
    rw [restrict_ribbonSet] at hm' ⊢
    exact ⟨⟨hm'.1, hU hm'.2⟩, hm'.2⟩
  have hheight : ∀ i, ∀ u ∈ Icc (lo i) (hi i), f (γ i u) 1 = h u := fun i u hu => by
    rw [hm.height _ (Or.inl (hmem i u hu).1), hy i u hu]
  refine ⟨fun i => hm.continuous.comp_continuousOn
      ((hc i).comp h.symm.continuous.continuousOn fun y hy => hback hy),
    fun i y hy' => by rw [hheight i _ (hback hy'), h.apply_symm_apply], ?_, ?_⟩
  · rw [restrict_ribbonSet]
    refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
    · rintro z ⟨hz, hzU⟩
      obtain ⟨u, hu, rfl⟩ := hm.ribbonSet_eq.subset
        (by rw [restrict_ribbonSet]; exact ⟨hz, hU' hzU⟩)
      have hu' := (hiff u hu).1 hzU
      rw [restrict_ribbonSet] at hu
      have hu'' : u ∈ (P.restrict U).ribbonSet := by
        rw [restrict_ribbonSet]; exact ⟨hu.1, hu'⟩
      rw [hset] at hu''
      obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hu''
      exact mem_iUnion.2 ⟨i, h w, ⟨h.monotone hw.1, h.monotone hw.2⟩, by simp⟩
    · rintro _ ⟨y, hy', rfl⟩
      obtain ⟨h1, h2⟩ := hmem i _ (hback hy')
      have h3 := hm.ribbonSet_eq.superset ⟨_, h1, rfl⟩
      rw [restrict_ribbonSet] at h3
      exact ⟨h3.1, (hiff _ h1).2 h2⟩
  · intro d hd
    obtain ⟨hl, d₀, hd₀, he, hcol, hpos, hneg⟩ := hm.agree d ⟨hd.1, hU' hd.2⟩
    refine ⟨hl, fun i y hy' hyd => ?_⟩
    have hu : h.symm y ∈ Ioo (lo i) (hi i) := ⟨h.lt_symm_apply.2 hy'.1, h.symm_apply_lt.2 hy'.2⟩
    have he' : d₀.framed.proj = γ i (h.symm y) := hm.injOn (Or.inl ⟨d₀, hd₀, rfl⟩)
      (Or.inl (hmem i _ (Ioo_subset_Icc_self hu)).1) (he.trans hyd)
    have hd₀U : d₀ ∈ (P.restrict U).ribbons :=
      ⟨hd₀.1, show d₀.framed.proj ∈ U from he' ▸ (hmem i _ (Ioo_subset_Icc_self hu)).2⟩
    obtain ⟨h1, h2⟩ := (hrib d₀ hd₀U).2 i _ hu he'
    refine ⟨hcol.trans h1, ?_⟩
    cases hb : (e i).2 <;> rw [hb] at h2
    · exact hneg.2 h2
    · exact hpos.2 h2

/-- Vertical strands in a region go to vertical strands in the moved region. -/
theorem isVertical (hm : IsOrderedMove f h P Q a b) {U U' : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : U ⊆ {z | z 1 ∈ Icc a b}) (hU' : U' ⊆ {z | z 1 ∈ Icc (h a) (h b)})
    (hiff : ∀ z ∈ (P.restrict {z | z 1 ∈ Icc a b}).points, f z ∈ U' ↔ z ∈ U)
    {s : List (TangleEnd κ)} {c d : ℝ} (hv : IsVertical (P.restrict U) s c d) :
    IsVertical (Q.restrict U') s (h c) (h d) := by
  obtain ⟨hQ, γ, hγ, hord⟩ := hv
  refine ⟨eq_empty_of_forall_notMem ?_, _,
    hm.isStrands hU hU' (fun z hz => hiff z (Or.inl hz)) hγ, fun i j hij y hy => ?_⟩
  · rintro q ⟨hq, p, hp⟩
    obtain ⟨c₀, hc₀, rfl⟩ := hm.coupons_eq.subset ⟨hq, p, hU' hp⟩
    exact hQ.subset ⟨hc₀.1, p, (hiff _ (Or.inr (mem_iUnion₂.2 ⟨c₀, hc₀, p, rfl⟩))).1 hp⟩
  · have hu : h.symm y ∈ Icc c d := ⟨h.le_symm_apply.2 hy.1, h.symm_apply_le.2 hy.2⟩
    have hmem : ∀ i, γ i (h.symm y) ∈ (P.restrict {z | z 1 ∈ Icc a b}).points := fun i => by
      have : γ i (h.symm y) ∈ (P.restrict U).ribbonSet :=
        hγ.2.2.1.superset (mem_iUnion.2 ⟨i, _, hu, rfl⟩)
      obtain ⟨d₀, hd₀, e⟩ := this
      exact Or.inl ⟨d₀, ⟨hd₀.1, hU hd₀.2⟩, e⟩
    exact hm.lt_of_lt _ (hmem i) _ (hmem j) ((hγ.2.1 i _ hu).trans (hγ.2.1 j _ hu).symm)
      (hord i j hij _ hu)

/-- An elementary tangle goes to one. -/
theorem isElementary (hm : IsOrderedMove f h P Q a b) {U U' : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : U ⊆ {z | z 1 ∈ Icc a b}) (hU' : U' ⊆ {z | z 1 ∈ Icc (h a) (h b)})
    (hiff : ∀ z ∈ (P.restrict {z | z 1 ∈ Icc a b}).points, f z ∈ U' ↔ z ∈ U)
    {g : SlicedTangle.Generator κ Coupon} (hg : IsElementary (P.restrict U) a b g) :
    IsElementary (Q.restrict U') (h a) (h b) g := by
  have hnone : (P.restrict U).coupons = ∅ → (Q.restrict U').coupons = ∅ := fun hP => by
    refine eq_empty_of_forall_notMem ?_
    rintro q ⟨hq, p, hp⟩
    obtain ⟨c₀, hc₀, rfl⟩ := hm.coupons_eq.subset ⟨hq, p, hU' hp⟩
    exact hP.subset ⟨hc₀.1, p, (hiff _ (Or.inr (mem_iUnion₂.2 ⟨c₀, hc₀, p, rfl⟩))).1 hp⟩
  have hpt : ∀ {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ} {γ : Fin n → ℝ →
      EuclideanSpace ℝ (Fin 3)},
      IsStrands (P.restrict U) e lo hi γ → ∀ i, ∀ u ∈ Icc (lo i) (hi i),
        γ i u ∈ (P.restrict {z | z 1 ∈ Icc a b}).points ∧ γ i u 1 = u :=
    fun {n e lo hi γ} hγ i u hu => by
    have : γ i u ∈ (P.restrict U).ribbonSet := hγ.2.2.1.superset (mem_iUnion.2 ⟨i, u, hu, rfl⟩)
    obtain ⟨d₀, hd₀, e⟩ := this
    exact ⟨Or.inl ⟨d₀, ⟨hd₀.1, hU hd₀.2⟩, e⟩, hγ.2.1 i u hu⟩
  have hlt : ∀ {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ} {γ : Fin n → ℝ →
      EuclideanSpace ℝ (Fin 3)},
      IsStrands (P.restrict U) e lo hi γ → ∀ i j u, u ∈ Icc (lo i) (hi i) →
        u ∈ Icc (lo j) (hi j) → γ i u 0 < γ j u 0 → f (γ i u) 0 < f (γ j u) 0 :=
    fun hγ i j u hi hj h0 => hm.lt_of_lt _ (hpt hγ i u hi).1 _ (hpt hγ j u hj).1
      ((hpt hγ i u hi).2.trans (hpt hγ j u hj).2.symm) h0
  cases g with
  | crossing x y o =>
    obtain ⟨hQ, γ, m, hmab, hγ, hlo, hhi, heq, hdepth⟩ := hg
    have hs := hm.isStrands hU hU' (fun z hz => hiff z (Or.inl hz)) hγ
    have hmI : m ∈ Icc a b := Ioo_subset_Icc_self hmab
    obtain ⟨e0, e2⟩ := hm.eq_of_eq _ (hpt hγ 0 m hmI).1 _ (hpt hγ 1 m hmI).1
      ((hpt hγ 0 m hmI).2.trans (hpt hγ 1 m hmI).2.symm) heq
    obtain ⟨-, e2'⟩ := hm.eq_of_eq _ (hpt hγ 1 m hmI).1 _ (hpt hγ 0 m hmI).1
      ((hpt hγ 1 m hmI).2.trans (hpt hγ 0 m hmI).2.symm) heq.symm
    refine ⟨hnone hQ, _, h m, ⟨h.strictMono hmab.1, h.strictMono hmab.2⟩, hs,
      fun t ht => ?_, fun t ht => ?_, by simpa using e0, ?_⟩
    · have hu : h.symm t ∈ Ico a m := ⟨h.le_symm_apply.2 ht.1, h.symm_apply_lt.2 ht.2⟩
      exact hlt hγ 0 1 _ ⟨hu.1, hu.2.le.trans hmI.2⟩ ⟨hu.1, hu.2.le.trans hmI.2⟩ (hlo _ hu)
    · have hu : h.symm t ∈ Ioc m b := ⟨h.lt_symm_apply.2 ht.1, h.symm_apply_le.2 ht.2⟩
      exact hlt hγ 1 0 _ ⟨hmI.1.trans hu.1.le, hu.2⟩ ⟨hmI.1.trans hu.1.le, hu.2⟩ (hhi _ hu)
    · cases o <;> simp only [cond_true, cond_false, OrderIso.symm_apply_apply] at hdepth ⊢
      exacts [e2 hdepth, e2' hdepth]
  | cup x =>
    obtain ⟨hQ, γ, m, hmab, hγ, heq, hl⟩ := hg
    refine ⟨hnone hQ, _, h m, ⟨h.strictMono hmab.1, h.strictMono hmab.2⟩,
      hm.isStrands hU hU' (fun z hz => hiff z (Or.inl hz)) hγ, by simp [heq], fun t ht => ?_⟩
    have hu : h.symm t ∈ Ioc m b := ⟨h.lt_symm_apply.2 ht.1, h.symm_apply_le.2 ht.2⟩
    exact hlt hγ 0 1 _ ⟨hu.1.le, hu.2⟩ ⟨hu.1.le, hu.2⟩ (hl _ hu)
  | cap x =>
    obtain ⟨hQ, γ, m, hmab, hγ, heq, hl⟩ := hg
    refine ⟨hnone hQ, _, h m, ⟨h.strictMono hmab.1, h.strictMono hmab.2⟩,
      hm.isStrands hU hU' (fun z hz => hiff z (Or.inl hz)) hγ, by simp [heq], fun t ht => ?_⟩
    have hu : h.symm t ∈ Ico a m := ⟨h.le_symm_apply.2 ht.1, h.symm_apply_lt.2 ht.2⟩
    exact hlt hγ 0 1 _ ⟨hu.1, hu.2.le⟩ ⟨hu.1, hu.2.le⟩ (hl _ hu)
  | @coupon s t box =>
    obtain ⟨c, r, k, γ, hr, hk, hac, hcb, hQ, hγ, hsp, htp, hsord, htord⟩ := hg
    set l : Canon.CouponLabel κ Coupon := ⟨s, t, box⟩
    have hcU : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r k p), l) ∈
        (P.restrict U).coupons := hQ.symm ▸ rfl
    have hcP : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r k p), l) ∈
        (P.restrict {z | z 1 ∈ Icc a b}).coupons := ⟨hcU.1, hcU.2.imp fun _ hp => hU hp⟩
    obtain ⟨c', r', k', hr', hk', hflat⟩ := hm.flat c r k l hr hk hcP
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ × ℝ) 1 := by simp [Prod.le_def]
    have h01 : ((0 : ℝ), (1 : ℝ)) ∈ Icc (0 : ℝ × ℝ) 1 := by simp [Prod.le_def]
    have hin : ∀ p : Icc (0 : ℝ × ℝ) 1,
        flatCoupon c r k p ∈ (P.restrict {z | z 1 ∈ Icc a b}).points :=
      fun p => Or.inr (mem_iUnion₂.2 ⟨_, hcP, p, rfl⟩)
    have hc1 : c' 1 = h (c 1) := by
      have e := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 1) (hflat ⟨_, h00⟩)
      rw [hm.height _ (hin _)] at e
      simpa [flatCoupon] using e.symm
    have hk1 : c' 1 + k' = h (c 1 + k) := by
      have e := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 1) (hflat ⟨_, h01⟩)
      rw [hm.height _ (hin _)] at e
      simpa [flatCoupon] using e.symm
    have hs := hm.isStrands hU hU' (fun z hz => hiff z (Or.inl hz)) hγ
    have elo : (fun i =>
        h (Fin.append (fun _ : Fin s.length => a) (fun _ : Fin t.length => c 1 + k) i))
        = Fin.append (fun _ => h a) fun _ => c' 1 + k' := by
      funext i; induction i using Fin.addCases <;> simp [hk1]
    have ehi : (fun i => h (Fin.append (fun _ : Fin s.length => c 1) (fun _ : Fin t.length => b) i))
        = Fin.append (fun _ => c' 1) fun _ => h b := by
      funext i; induction i using Fin.addCases <;> simp [hc1]
    rw [elo, ehi] at hs
    refine ⟨c', r', k', _, hr', hk', hc1 ▸ h.strictMono hac, hk1 ▸ h.strictMono hcb, ?_, hs,
      fun i => ?_, fun j => ?_, fun i i' hii y hy => ?_, fun j j' hjj y hy => ?_⟩
    · refine Subset.antisymm ?_ (singleton_subset_iff.2 ?_)
      · rintro q ⟨hq, p, hp⟩
        obtain ⟨c₀, hc₀, rfl⟩ := hm.coupons_eq.subset ⟨hq, p, hU' hp⟩
        have : c₀ ∈ (P.restrict U).coupons :=
          ⟨hc₀.1, p, (hiff _ (Or.inr (mem_iUnion₂.2 ⟨c₀, hc₀, p, rfl⟩))).1 hp⟩
        rw [hQ] at this
        obtain rfl := this
        exact Prod.ext (funext hflat) rfl
      · obtain ⟨-, p, hp⟩ := hcU
        have hq := hm.coupons_eq.superset ⟨_, hcP, rfl⟩
        refine ⟨?_, p, ?_⟩
        · convert hq.1 using 1
          exact Prod.ext (funext fun p => (hflat p).symm) rfl
        · show flatCoupon c' r' k' p ∈ U'
          rw [← hflat]
          exact (hiff _ (hin p)).2 hp
    · show f (γ (Fin.castAdd _ i) (h.symm (c' 1))) = _
      rw [hc1, h.symm_apply_apply, hsp]
      exact hflat ⟨_, Canon.CouponLabel.portPoint_mem l (.inl i)⟩
    · show f (γ (Fin.natAdd _ j) (h.symm (c' 1 + k'))) = _
      rw [hk1, h.symm_apply_apply, htp]
      exact hflat ⟨_, Canon.CouponLabel.portPoint_mem l (.inr j)⟩
    · have hu : h.symm y ∈ Icc a (c 1) :=
        ⟨h.le_symm_apply.2 hy.1, h.symm_apply_le.2 (hc1 ▸ hy.2)⟩
      exact hlt hγ _ _ _ (by simpa using hu) (by simpa using hu) (hsord i i' hii _ hu)
    · have hu : h.symm y ∈ Icc (c 1 + k) b :=
        ⟨h.le_symm_apply.2 (hk1 ▸ hy.1), h.symm_apply_le.2 hy.2⟩
      exact hlt hγ _ _ _ (by simpa using hu) (by simpa using hu) (htord j j' hjj _ hu)

/-- **A slice goes to a slice.** -/
theorem isSlice (hm : IsOrderedMove f h P Q a b) {x : SlicedTangle.Slice κ Coupon}
    (hx : IsSlice P x a b) : IsSlice Q x (h a) (h b) := by
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hmid, hr⟩ := hx
  set UL : Set (EuclideanSpace ℝ (Fin 3)) := {z | z 1 ∈ Icc a b ∧ z 0 < p (z 1)}
  set UM : Set (EuclideanSpace ℝ (Fin 3)) := {z | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)}
  set UR : Set (EuclideanSpace ℝ (Fin 3)) := {z | z 1 ∈ Icc a b ∧ q (z 1) < z 0}
  set S := (P.restrict {z | z 1 ∈ Icc a b}).points
  -- the parts are compact
  have hcompact : ∀ {s : List (TangleEnd κ)} {U : Set (EuclideanSpace ℝ (Fin 3))}, IsVertical
      (P.restrict U) s a b →
      IsCompact (P.restrict U).points := fun {s U} hv => by
    obtain ⟨hQ, γ, ⟨hc, -, hset, -⟩, -⟩ := hv
    simp only [RibbonPicture.points, hset, hQ, mem_empty_iff_false, iUnion_of_empty, iUnion_empty,
      union_empty]
    exact isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hc i)
  have hMc : IsCompact (P.restrict UM).points := by
    refine IsCompact.union ?_ ?_
    · cases hg : x.gen with
      | crossing x y o =>
        rw [hg] at hmid
        obtain ⟨_, γ, _, _, ⟨hc, _, hset, _⟩, _⟩ := hmid
        rw [hset]
        exact isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hc i)
      | cup x =>
        rw [hg] at hmid
        obtain ⟨_, γ, _, _, ⟨hc, _, hset, _⟩, _⟩ := hmid
        rw [hset]
        exact isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hc i)
      | cap x =>
        rw [hg] at hmid
        obtain ⟨_, γ, _, _, ⟨hc, _, hset, _⟩, _⟩ := hmid
        rw [hset]
        exact isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hc i)
      | coupon box =>
        rw [hg] at hmid
        obtain ⟨_, _, _, γ, _, _, _, _, _, ⟨hc, _, hset, _⟩, _⟩ := hmid
        rw [hset]
        exact isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hc i)
    · cases hg : x.gen with
      | crossing x y o => rw [hg] at hmid; simp [hmid.1]
      | cup x => rw [hg] at hmid; simp [hmid.1]
      | cap x => rw [hg] at hmid; simp [hmid.1]
      | coupon box =>
        rw [hg] at hmid
        obtain ⟨c, r, k, -, -, -, -, -, hQ, -⟩ := hmid
        simp only [hQ, mem_singleton_iff, iUnion_iUnion_eq_left]
        exact isCompact_range (by simp only [flatCoupon]; fun_prop)
  have hsub : ∀ {U : Set (EuclideanSpace ℝ (Fin 3))}, U ⊆ {z | z 1 ∈ Icc a b} →
      (P.restrict U).points ⊆ S := fun hU => by
    rintro z (⟨d, hd, rfl⟩ | hz')
    · exact Or.inl ⟨d, ⟨hd.1, hU hd.2⟩, rfl⟩
    · obtain ⟨c, ⟨hc, p', hp'⟩, hzc⟩ := mem_iUnion₂.1 hz'
      exact Or.inr (mem_iUnion₂.2 ⟨c, ⟨hc, p', hU hp'⟩, hzc⟩)
  -- coupons that meet a part lie in it
  have hL : (P.restrict UL).points ⊆ UL := by
    rintro z (⟨d, hd, rfl⟩ | hz')
    · exact hd.2
    · simp [hl.1] at hz'
  have hR : (P.restrict UR).points ⊆ UR := by
    rintro z (⟨d, hd, rfl⟩ | hz')
    · exact hd.2
    · simp [hr.1] at hz'
  have hM : (P.restrict UM).points ⊆ UM := by
    rintro z (⟨d, hd, rfl⟩ | hz')
    · exact hd.2
    obtain ⟨c₀, hc₀, p₀, rfl⟩ := mem_iUnion₂.1 hz'
    obtain ⟨hc₀P, p₁, hp₁⟩ := id hc₀
    cases hg : x.gen with
    | crossing x y o => rw [hg] at hmid; exact absurd (hmid.1.subset hc₀) (notMem_empty _)
    | cup x => rw [hg] at hmid; exact absurd (hmid.1.subset hc₀) (notMem_empty _)
    | cap x => rw [hg] at hmid; exact absurd (hmid.1.subset hc₀) (notMem_empty _)
    | coupon box =>
      rw [hg] at hmid
      obtain ⟨c, r, k, -, hr', hk, hac, hcb, hQ, -⟩ := hmid
      rw [hQ] at hc₀
      obtain rfl := hc₀
      set W : Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3) := fun p => flatCoupon c r k p
      have hW : Continuous W := by simp only [W, flatCoupon]; fun_prop
      have hin : ∀ p, W p 1 ∈ Icc a b := fun p => by
        obtain ⟨⟨-, h1⟩, -, h2⟩ := p.2
        simp only [Prod.snd_zero, Prod.snd_one] at h1 h2
        simp [W, flatCoupon]
        constructor <;> nlinarith [mul_nonneg hk.le h1, mul_le_mul_of_nonneg_left h2 hk.le]
      have : PreconnectedSpace (Icc (0 : ℝ × ℝ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (by
          rw [show Icc (0 : ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from
            (Icc_prod_Icc _ _ _ _).symm]
          exact isPreconnected_Icc.prod isPreconnected_Icc)
      have hsign : ∀ (w : ℝ → ℝ), ContinuousOn w (Icc a b) → (∀ p, W p 0 ≠ w (W p 1)) →
          ((0 < W p₁ 0 - w (W p₁ 1)) ↔ 0 < W p₀ 0 - w (W p₀ 1)) := fun w hw hne => by
        have hG : Continuous fun p => W p 0 - w (W p 1) :=
          ((PiLp.continuous_apply 2 _ 0).comp hW).sub
            (hw.comp_continuous ((PiLp.continuous_apply 2 _ 1).comp hW) hin)
        have key : ∀ x x', W x 0 - w (W x 1) ≤ 0 → 0 ≤ W x' 0 - w (W x' 1) → False :=
          fun x x' h1 h2 => by
            obtain ⟨p, -, hp⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ x) (mem_univ x')
              hG.continuousOn continuousOn_const h1 h2
            exact sub_ne_zero.2 (hne p) hp
        constructor <;> intro h1 <;> by_contra h2
        exacts [key p₀ p₁ (not_lt.1 h2) h1.le, key p₁ p₀ (not_lt.1 h2) h1.le]
      have hne : ∀ p_, W p_ 0 ≠ p (W p_ 1) := fun p_ => (hz _ (Or.inr
        (mem_iUnion₂.2 ⟨_, hc₀P, p_, rfl⟩)) (hin p_)).1
      have hne' : ∀ p, W p 0 ≠ q (W p 1) := fun p => (hz _ (Or.inr
        (mem_iUnion₂.2 ⟨_, hc₀P, p, rfl⟩)) (hin p)).2
      obtain ⟨-, h1, h2⟩ := hp₁
      refine ⟨hin p₀, sub_pos.1 ((hsign p hp hne).1 (sub_pos.2 h1)), ?_⟩
      refine lt_of_le_of_ne (not_lt.1 fun h3 => ?_) (hne' p₀)
      exact absurd (sub_pos.1 ((hsign q hq hne').2 (sub_pos.2 h3))) (not_lt.2 h2.le)
  have hord : ∀ {A B : Set (EuclideanSpace ℝ (Fin 3))}, A ⊆ S → B ⊆ S →
      (∀ u ∈ A, ∀ v ∈ B, u 1 = v 1 → u 0 < v 0) →
      ∀ u ∈ f '' A, ∀ v ∈ f '' B, u 1 = v 1 → u 0 < v 0 := by
    rintro A B hA hB hAB _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ e
    rw [hm.height u (hA hu), hm.height v (hB hv)] at e
    exact hm.lt_of_lt u (hA hu) v (hB hv) (h.injective e) (hAB u hu v hv (h.injective e))
  have hUL : UL ⊆ {z | z 1 ∈ Icc a b} := fun z hz' => hz'.1
  have hUM : UM ⊆ {z | z 1 ∈ Icc a b} := fun z hz' => hz'.1
  have hUR : UR ⊆ {z | z 1 ∈ Icc a b} := fun z hz' => hz'.1
  obtain ⟨p', q', hp', hq', hpq', hA, hB, hC⟩ := exists_walls
    ((hcompact hl).image hm.continuous) (hMc.image hm.continuous)
    ((hcompact hr).image hm.continuous)
    (hord (hsub hUL) (hsub hUM) fun u hu v hv e => (hL hu).2.trans (e ▸ (hM hv).2.1))
    (hord (hsub hUL) (hsub hUR) fun u hu v hv e =>
      ((hL hu).2.trans (hpq _ (hL hu).1)).trans (e ▸ (hR hv).2))
    (hord (hsub hUM) (hsub hUR) fun u hu v hv e => (hM hu).2.2.trans (e ▸ (hR hv).2))
  -- where the points of the picture go
  have htri : ∀ z ∈ S, z 1 ∈ Icc a b → z ∈ (P.restrict UL).points ∨
      z ∈ (P.restrict UM).points ∨ z ∈ (P.restrict UR).points := fun z hzS hy => by
    have hzP : z ∈ P.points := by
      rcases hzS with ⟨d, hd, rfl⟩ | hz'
      · exact Or.inl ⟨d, hd.1, rfl⟩
      · obtain ⟨c₀, hc₀, hzc⟩ := mem_iUnion₂.1 hz'
        exact Or.inr (mem_iUnion₂.2 ⟨c₀, hc₀.1, hzc⟩)
    have hmem : ∀ {U : Set (EuclideanSpace ℝ (Fin 3))}, z ∈ U → z ∈
        (P.restrict U).points := fun hU => by
      rcases hzP with ⟨d, hd, rfl⟩ | hz'
      · exact Or.inl ⟨d, ⟨hd, hU⟩, rfl⟩
      · obtain ⟨c₀, hc₀, p₀, rfl⟩ := mem_iUnion₂.1 hz'
        exact Or.inr (mem_iUnion₂.2 ⟨c₀, ⟨hc₀, p₀, hU⟩, p₀, rfl⟩)
    obtain ⟨h1, h2⟩ := hz z hzP hy
    rcases lt_or_gt_of_ne h1 with h1 | h1
    · exact Or.inl (hmem ⟨hy, h1⟩)
    rcases lt_or_gt_of_ne h2 with h2 | h2
    exacts [Or.inr (Or.inl (hmem ⟨hy, h1, h2⟩)), Or.inr (Or.inr (hmem ⟨hy, h2⟩))]
  have hy : ∀ z ∈ S, f z 1 ∈ Icc (h a) (h b) ↔ z 1 ∈ Icc a b := fun z hzS => by
    simp only [hm.height z hzS, mem_Icc, h.le_iff_le]
  refine ⟨p', q', hp'.continuousOn, hq'.continuousOn, fun y _ => hpq' y, fun w hw hwy => ?_,
    hm.isVertical hUL (fun z hz' => hz'.1) (fun z hzS => ?_) hl,
    hm.isElementary hUM (fun z hz' => hz'.1) (fun z hzS => ?_) hmid,
    hm.isVertical hUR (fun z hz' => hz'.1) (fun z hzS => ?_) hr⟩
  · obtain ⟨z, hzS, rfl⟩ : w ∈ f '' S := by
      rcases hw with ⟨d, hd, rfl⟩ | hw'
      · obtain ⟨-, d₀, hd₀, he, -⟩ := hm.agree d ⟨hd, hwy⟩
        exact ⟨_, Or.inl ⟨d₀, hd₀, rfl⟩, he⟩
      · obtain ⟨c₀, hc₀, p₀, rfl⟩ := mem_iUnion₂.1 hw'
        obtain ⟨c₁, hc₁, rfl⟩ := hm.coupons_eq.subset ⟨hc₀, p₀, hwy⟩
        exact ⟨c₁.1 p₀, Or.inr (mem_iUnion₂.2 ⟨c₁, hc₁, p₀, rfl⟩), rfl⟩
    rcases htri z hzS ((hy z hzS).1 hwy) with h1 | h1 | h1
    · have := hA _ ⟨z, h1, rfl⟩
      exact ⟨this.ne, (this.trans (hpq' _)).ne⟩
    · exact ⟨(hB _ ⟨z, h1, rfl⟩).1.ne', (hB _ ⟨z, h1, rfl⟩).2.ne⟩
    · have := hC _ ⟨z, h1, rfl⟩
      exact ⟨((hpq' _).trans this).ne', this.ne'⟩
  all_goals
    constructor
    · intro hz'
      rcases htri z hzS ((hy z hzS).1 hz'.1) with h1 | h1 | h1
      · first
          | exact hL h1
          | exact absurd hz'.2 (not_lt.2 ((hA _ ⟨z, h1, rfl⟩).trans (hpq' _)).le)
          | exact absurd hz'.2.1 (not_lt.2 (hA _ ⟨z, h1, rfl⟩).le)
      · first
          | exact hM h1
          | exact absurd hz'.2 (not_lt.2 (hB _ ⟨z, h1, rfl⟩).1.le)
          | exact absurd hz'.2 (not_lt.2 (hB _ ⟨z, h1, rfl⟩).2.le)
      · first
          | exact hR h1
          | exact absurd hz'.2 (not_lt.2 ((hpq' _).trans (hC _ ⟨z, h1, rfl⟩)).le)
          | exact absurd hz'.2.2 (not_lt.2 (hC _ ⟨z, h1, rfl⟩).le)
    · intro hz'
      have hzy : f z 1 ∈ Icc (h a) (h b) := (hy z hzS).2 hz'.1
      rcases htri z hzS hz'.1 with h1 | h1 | h1
      · first
          | exact ⟨hzy, hA _ ⟨z, h1, rfl⟩⟩
          | exact absurd hz'.2 (not_lt.2 ((hL h1).2.trans (hpq _ hz'.1)).le)
          | exact absurd hz'.2.1 (not_lt.2 (hL h1).2.le)
      · first
          | exact ⟨hzy, hB _ ⟨z, h1, rfl⟩⟩
          | exact absurd hz'.2 (not_lt.2 (hM h1).2.1.le)
          | exact absurd hz'.2 (not_lt.2 (hM h1).2.2.le)
      · first
          | exact ⟨hzy, hC _ ⟨z, h1, rfl⟩⟩
          | exact absurd hz'.2 (not_lt.2 ((hpq _ hz'.1).trans (hR h1).2).le)
          | exact absurd hz'.2.2 (not_lt.2 (hR h1).2.le)

/-- **A word of slices goes to one.** -/
theorem isWordPicture (hm : IsOrderedMove f h P Q a b)
    {w : List (SlicedTangle.Slice κ Coupon)} {s : List (TangleEnd κ)}
    (hw : IsWordPicture P w s a b) : IsWordPicture Q w s (h a) (h b) := by
  induction w generalizing s a with
  | nil =>
    refine hm.isVertical subset_rfl subset_rfl (fun z hz => ?_) hw
    show f z 1 ∈ Icc (h a) (h b) ↔ z 1 ∈ Icc a b
    simp only [hm.height z hz, mem_Icc, h.le_iff_le]
  | cons x w ih =>
    obtain ⟨c, hc, hx, hrest⟩ := hw
    exact ⟨h c, ⟨h.strictMono hc.1, h.strictMono hc.2⟩,
      (hm.mono le_rfl hc.2.le).isSlice hx, ih (hm.mono hc.1.le le_rfl) hrest⟩

end IsOrderedMove

end RibbonSkein.OtherBridge
