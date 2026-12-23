/-
First lemmas: domains of two families from indicators of sides.
-/
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.FloerAnalysis.ISO.CrossingSides
import Canon.Lemmas.FurtherNotions.BoundaryCrossing

/-!
# Domains of two families from indicators of sides: first lemmas

## Main results

* `FloerAnalysis.HS.eulerMeasure_eq_sub_sum`: the Euler measure.
-/

noncomputable section

open Set Filter Topology Metric Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

variable {S : Type} [TopologicalSpace S] {d : ℕ}

variable {a b : Fin d → Circle → S} {f : S → ℤ} {i j : Fin d} {p : S} {e n m : ℤ}

/-! ### The Euler measure -/

/-- **The Euler measure less the corners.**  For a function that is zero outside finitely many
regions it is the sum of its values weighted by the Euler characteristics, less the sum of its
means at all the crossings. -/
theorem eulerMeasure_eq_sub_sum [ChartedSpace ℂ S] {a b : Fin d → Set S} {f : S → ℤ}
    {κ : Type*} [Fintype κ] {R : κ → Set S} (hR : ∀ k, R k ∈ regions a b)
    (hinj : Function.Injective R) {v : κ → ℤ} (hv : ∀ k, ∀ x ∈ R k, f x = v k)
    (hcover : ∀ x ∈ offCurves a b, f x ≠ 0 → ∃ k, x ∈ R k) {X : Finset S}
    (hX : ∀ p, p ∈ X ↔ IsCrossing a b p) :
    eulerMeasure a b f = ∑ k, (v k : ℚ) * AlgebraicTopology.eulerCharacteristic ↥(R k) -
      ∑ p ∈ X, pointMeasureAt a b f p := by
  classical
  have hne : ∀ k, (R k).Nonempty := fun k => by
    obtain ⟨x, hx, he⟩ := hR k
    exact ⟨x, he ▸ mem_connectedComponentIn hx⟩
  have huniq : ∀ {x : S} {k l : κ}, x ∈ R k → x ∈ R l → k = l := by
    intro x k l hk hl
    refine hinj ?_
    obtain ⟨p, -, hp⟩ := hR k
    obtain ⟨q, -, hq⟩ := hR l
    rw [← hp, ← hq]
    rw [← hp] at hk
    rw [← hq] at hl
    exact (connectedComponentIn_eq hk).trans (connectedComponentIn_eq hl).symm
  have hval : ∀ k, regionValue f (R k) = v k := fun k => by
    rw [regionValue, dif_pos (hne k), hv k _ (hne k).some_mem]
  let _ : Fintype {p : S // IsCrossing a b p} := Fintype.ofFinset X hX
  have hcorner : ∀ k, (cornerCount a b (R k) : ℤ) =
      ∑ p : {p : S // IsCrossing a b p}, ∑ j,
        if quadrantPoint (crossingChart p.2) j ∈ R k then (1 : ℤ) else 0 := by
    intro k
    rw [FurtherNotions.cornerCount_eq_ncard_crossings, ncard_eq_toFinset_card',
      ← Fintype.sum_prod_type', Finset.sum_boole]
    congr 2
    ext z
    simp
  have hquad : ∀ (p : {p : S // IsCrossing a b p}) (j : ZMod 4),
      quadrantPoint (crossingChart p.2) j ∈ offCurves a b := fun p j =>
    chartPoint_sector_notMem (Classical.choose_spec p.2) (CornerChart.middle_mem_sector j)
  have hpoint : ∀ (p : {p : S // IsCrossing a b p}) (j : ZMod 4),
      ∑ k, v k * (if quadrantPoint (crossingChart p.2) j ∈ R k then (1 : ℤ) else 0) =
        f (quadrantPoint (crossingChart p.2) j) := by
    intro p j
    by_cases h : ∃ k, quadrantPoint (crossingChart p.2) j ∈ R k
    · obtain ⟨k, hk⟩ := h
      rw [Finset.sum_eq_single k (fun l _ hl => by rw [if_neg fun hm => hl (huniq hm hk), mul_zero])
        fun h' => absurd (Finset.mem_univ k) h', if_pos hk, mul_one, hv k _ hk]
    · push Not at h
      rw [Finset.sum_eq_zero fun k _ => by rw [if_neg (h k), mul_zero]]
      by_contra h0
      obtain ⟨k, hk⟩ := hcover _ (hquad p j) (Ne.symm h0)
      exact h k hk
  have htot : ∑ k, (v k : ℚ) * ((cornerCount a b (R k) : ℚ) / 4) =
      ∑ p ∈ X, pointMeasureAt a b f p := by
    rw [Finset.sum_subtype X hX (fun p => pointMeasureAt a b f p)]
    have hcast : ∑ k, (v k : ℚ) * ((cornerCount a b (R k) : ℚ) / 4) =
        ((∑ k, v k * (cornerCount a b (R k) : ℤ) : ℤ) : ℚ) / 4 := by
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hcast]
    simp only [hcorner, Finset.mul_sum]
    rw [Finset.sum_comm]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pointMeasureAt, dif_pos p.2]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) (hpoint p j)
  rw [eulerMeasure, finsum_mem_eq_sum_of_subset _ (t := Finset.univ.image R) ?_ ?_,
    Finset.sum_image fun k _ l _ h => hinj h, ← htot, ← Finset.sum_sub_distrib]
  · exact Finset.sum_congr rfl fun k _ => by rw [hval]; ring
  · rintro Q ⟨hQ, hne'⟩
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
    obtain ⟨x, hx, rfl⟩ := hQ
    by_contra hQ
    refine hne' (mul_eq_zero_of_left ?_ _)
    have hn : (connectedComponentIn (offCurves a b) x).Nonempty :=
      ⟨x, mem_connectedComponentIn hx⟩
    rw [regionValue, dif_pos hn, Int.cast_eq_zero]
    by_contra h0
    obtain ⟨k, hk⟩ := hcover _ (connectedComponentIn_subset _ _ hn.some_mem) h0
    refine hQ ⟨k, ?_⟩
    obtain ⟨y, -, hy⟩ := hR k
    rw [← hy] at hk ⊢
    exact (connectedComponentIn_eq hk).trans (connectedComponentIn_eq hn.some_mem).symm
  · rw [Finset.coe_image]
    exact image_subset_iff.2 fun k _ => hR k

/-! ### Null domains -/

variable [ChartedSpace ℂ S]

variable [RiemannSurface S] [CompactSpace S] {a b : Fin d → Circle → S}
  {O : Set S} {x : SymmetricProductSpace S d}

omit [RiemannSurface S] [CompactSpace S] [ChartedSpace ℂ S] in
/-- A periodic domain has one value on every region. -/
theorem eq_regionValue_of_isPeriodicDomain {f : S → ℤ}
    (hP : IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) O f) :
    ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R, f s = regionValue f R := by
  rintro R ⟨p, hp, rfl⟩ s hs
  have hne : (connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) p).Nonempty := ⟨s, hs⟩
  rw [regionValue, dif_pos hne,
    DomainBoundary.eq_on_regions_of_isPeriodicDomain hP p hp s hs,
    DomainBoundary.eq_on_regions_of_isPeriodicDomain hP p hp _ hne.some_mem]

end FloerAnalysis.HS
