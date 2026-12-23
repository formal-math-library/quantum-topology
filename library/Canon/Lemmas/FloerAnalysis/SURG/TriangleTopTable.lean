/-
Tables of lenses with one further crossing: generators, corners and measures.
-/
import Canon.Lemmas.FloerAnalysis.ISO.LensTable

/-!
# Tables of lenses with one further crossing

In the pairs of the upper families of the surgery triangle the first family has one circle in
every band, with two crossings, and one further circle, with one crossing.  So a common point of
the two tori is a choice of one crossing in every band together with the further one, and a
function given by its values on the lenses has its corners and measures from these choices.

## Main definitions

* `FloerAnalysis.Isotopy.LensTable.choiceTuple`: the tuple of a choice.

## Main results

* `FloerAnalysis.Isotopy.LensTable.exists_eq_choiceTuple`: common points come from choices.
* `FloerAnalysis.Isotopy.LensTable.pairValue_of_hasCorners`: the values on a pair of lenses.
* `FloerAnalysis.Isotopy.LensTable.measures_choiceTuple`: the sum of the three measures.
-/

open Set Function Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.Isotopy.LensTable

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ} {a b : Fin (n + 1) → Set S}
  {W : Set S} (T : RegionTable a b W (Fin n × Bool) ((Fin n × Bool) ⊕ Unit))

/-- The tuple of a choice of a crossing in every band, with the further crossing. -/
def choiceTuple (s : Fin n → Bool) : SymmetricProductSpace S (n + 1) :=
  SymmetricProductSpace.mk (Fin.snoc (α := fun _ => S)
    (fun i => (T.crossing (.inl (i, s i)) : S)) (T.crossing (.inr ()) : S))

open scoped Classical in
/-- How often a choice passes through a crossing in a band. -/
theorem count_choiceTuple (s : Fin n → Bool) (c : Fin n × Bool) :
    ((SymmetricProductSpace.points (choiceTuple T s)).count (T.crossing (.inl c) : S) : ℤ) =
      if s c.1 = c.2 then 1 else 0 := by
  classical
  obtain ⟨i, u⟩ := c
  rw [choiceTuple, DomainBoundary.count_points_mk, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Subtype.val_injective.eq_iff,
    T.crossing.injective.eq_iff, reduceCtorEq, if_false, add_zero, Sum.inl.injEq, Prod.mk.injEq]
  rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj h.1)
    fun h => absurd (Finset.mem_univ i) h]
  by_cases h : s i = u <;> simp [h]

/-- **Common points come from choices.**  When the circle with a name in the first family holds
the crossings of that band and the last one the further crossing, and the circles are disjoint,
every common point of the tori is the tuple of a choice. -/
theorem exists_eq_choiceTuple (hdisj : Pairwise fun k l => Disjoint (a k) (a l))
    (hband : ∀ c : Fin n × Bool, (T.crossing (.inl c) : S) ∈ a c.1.castSucc)
    (hlast : (T.crossing (.inr ()) : S) ∈ a (Fin.last n)) {x : SymmetricProductSpace S (n + 1)}
    (hx : x ∈ torus a ∩ torus b) : ∃ s, x = choiceTuple T s := by
  obtain ⟨⟨P, hP, rfl⟩, Q, hQ, hQP⟩ := hx
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hQP
  have hc : ∀ k, ∃ c, (T.crossing c : S) = P k := fun k =>
    (T.crossing.surjective ⟨P k, mem_iUnion.2 ⟨k, hP k⟩,
      mem_iUnion.2 ⟨τ k, (congrFun hτ k).symm ▸ hQ (τ k)⟩⟩).imp fun c hc => congrArg Subtype.val hc
  have hkl : ∀ {k l}, P k ∈ a l → k = l := fun {k l} h => by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) (hP k) h
  have hb : ∀ i : Fin n, ∃ u, (T.crossing (.inl (i, u)) : S) = P i.castSucc := fun i => by
    obtain ⟨⟨l, u⟩ | ⟨⟩, hcP⟩ := hc i.castSucc
    · obtain rfl := Fin.castSucc_injective n (hkl (hcP ▸ hband (l, u)))
      exact ⟨u, hcP⟩
    · exact absurd (hkl (hcP ▸ hlast)) (Fin.castSucc_ne_last i)
  choose s hs using hb
  refine ⟨s, congrArg SymmetricProductSpace.mk (funext (Fin.lastCases ?_ fun i => ?_))⟩
  · obtain ⟨⟨l, u⟩ | ⟨⟩, hcP⟩ := hc (Fin.last n)
    · exact absurd (hkl (hcP ▸ hband (l, u))).symm (Fin.castSucc_ne_last l)
    · rw [Fin.snoc_last, hcP]
  · rw [Fin.snoc_castSucc, hs]

variable {T} (hq : ∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
  (hq' : ∀ j, T.quarter (.inr ()) j = none)

include hq in
/-- The values on a pair of lenses are the difference of two choices there. -/
theorem pairValue_of_hasCorners [RiemannSurface S] {v : Fin n × Bool → ℤ} {s s' : Fin n → Bool}
    (h : DomainBoundary.HasCorners (curveUnion a) (curveUnion b) (T.spread v) (choiceTuple T s)
      (choiceTuple T s')) (i : Fin n) :
    pairValue v i = (if s i then 1 else 0) - if s' i then 1 else 0 := by
  classical
  have := DomainBoundary.HasCorners.alternatingSum_eq h (T.spread_constant v)
    (T.crossing (.inl (i, true))).2 one_ne_zero (T.straightening _) (T.axes _)
  rw [count_choiceTuple, count_choiceTuple, T.alternatingSum_eq,
    (quarterValue_sums hq v (i, true)).1] at this
  simpa using this

include hq hq'

/-- Values that add up to zero on every pair have the corners of a choice and itself. -/
theorem hasCorners_of_pairValue_eq_zero {v : Fin n × Bool → ℤ} (hv : ∀ i, pairValue v i = 0)
    (x : SymmetricProductSpace S (n + 1)) :
    DomainBoundary.HasCorners (curveUnion a) (curveUnion b) (T.spread v) x x := by
  intro p hp
  obtain ⟨c, hc⟩ := T.crossing.surjective ⟨p, hp⟩
  obtain rfl : (T.crossing c : S) = p := congrArg Subtype.val hc
  refine ⟨T.chart c, T.straightening c, T.axes c, ?_⟩
  rw [T.alternatingSum_eq, sub_self]
  obtain c | ⟨⟩ := c
  · rw [(quarterValue_sums hq v c).1, hv, mul_zero]
  · simp [RegionTable.quarterValue, hq']

/-- The mean of a spread function at a choice. -/
theorem pointMeasure_choiceTuple (v : Fin n × Bool → ℤ) (s : Fin n → Bool) :
    pointMeasure a b (T.spread v) (choiceTuple T s) = ∑ i, (pairValue v i : ℚ) / 4 := by
  rw [choiceTuple, pointMeasure, SymmetricProductSpace.points_mk, Multiset.map_coe,
    Multiset.sum_coe, List.map_ofFn, List.sum_ofFn, Fin.sum_univ_castSucc]
  simp only [comp_apply, Fin.snoc_castSucc, Fin.snoc_last, T.pointMeasureAt_eq,
    (quarterValue_sums hq v _).2]
  simp [RegionTable.quarterValue, hq']

/-- **The three measures** of a spread function at two choices add up to the sum of its values. -/
theorem measures_choiceTuple (v : Fin n × Bool → ℤ) (s s' : Fin n → Bool) :
    eulerMeasure a b (T.spread v) + pointMeasure a b (T.spread v) (choiceTuple T s) +
      pointMeasure a b (T.spread v) (choiceTuple T s') = ((∑ i, pairValue v i : ℤ) : ℚ) := by
  have hne : ∀ c ∉ range (Sum.inl : Fin n × Bool → (Fin n × Bool) ⊕ Unit), ∀ j,
      T.quarter c j = none := fun c hc j => by
    rcases c with c | ⟨⟩
    exacts [absurd ⟨c, rfl⟩ hc, hq' j]
  rw [T.eulerMeasure_eq, pointMeasure_choiceTuple hq hq', pointMeasure_choiceTuple hq hq',
    Fintype.sum_prod_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, corners_eq hq hne Sum.inl_injective, corners_eq hq hne Sum.inl_injective,
    pairValue]
  push_cast
  ring

end FloerAnalysis.Isotopy.LensTable

end
