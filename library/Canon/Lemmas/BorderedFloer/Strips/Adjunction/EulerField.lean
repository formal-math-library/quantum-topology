/-
The index read from an angular field is twice the Euler measure.
-/
import Canon.Lemmas.BorderedFloer.CountModule.CurveClasses
import Canon.Lemmas.BorderedFloer.CurveProjection
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerCorners
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerEnds
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerZeros
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.FloerAnalysis.IND.RegionCount

/-!
# The index and the Euler measure

The turns of a domain along the pairing of an adapted height with an angular field have orders
that sum to zero.  The critical points of the height give the Euler characteristics of the
regions, the zeros of the field the sum over the zeros, the crossings and the ends the corners
and the corrections.  So the index read from the field is twice the Euler measure of the domain.

## Main results

* `BorderedFloer.Strips.Adjunction.maslovNumber_eq_two_mul_eulerMeasure`: the formula.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter HeegaardFloer BorderedFloer.DomainFiniteness
open FloerAnalysis FloerAnalysis.RegionIndex FloerAnalysis.TransverseField

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {V : H.Surface → ℂ} {n : H.Surface → ℤ}

open Classical in
/-- A weighted sum over points off the curves, region by region. -/
theorem sum_regions (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {ι : Type} (s : Finset ι) (g : ι → H.Surface) (w : ι → ℤ)
    (hg : ∀ i ∈ s, g i ∉ H.alphaSet ∪ H.betaSet) :
    ∑ R ∈ (finite_regions (H := H)).toFinset,
        regionValue n R * ∑ i ∈ s with g i ∈ R, w i = ∑ i ∈ s, w i * n (g i) := by
  have hoff : offCurves (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) =
      (H.alphaSet ∪ H.betaSet)ᶜ := offCurves_eq
  set c := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ with hc
  have hmem : ∀ i ∈ s, c (g i) ∈ (finite_regions (H := H)).toFinset := fun i hi => by
    rw [Set.Finite.mem_toFinset, regions, hoff]
    exact ⟨g i, hg i hi, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmem fun i => w i * n (g i)]
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [Set.Finite.mem_toFinset, regions, hoff] at hR
  obtain ⟨a, -, rfl⟩ := hR
  have hfil : s.filter (fun i => c (g i) = c a) = s.filter fun i => g i ∈ c a :=
    Finset.filter_congr fun i hi =>
      ⟨fun h => h ▸ mem_connectedComponentIn (hg i hi), fun h => (connectedComponentIn_eq h).symm⟩
  rw [hfil, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨his, hia⟩ := Finset.mem_filter.1 hi
  have hne : (c a).Nonempty := ⟨_, hia⟩
  rw [regionValue, dif_pos hne, mul_comm]
  congr 1
  have hs := hne.some_mem
  exact hn _ (hg i his) _ ((connectedComponentIn_eq hia).subset hs)

/-- At a point of the curves away from the puncture the field does not vanish. -/
theorem ne_zero_of_mem_curves (hV : IsAngularField H V) {p : H.Surface}
    (hp : p ∈ H.alphaSet ∪ H.betaSet) (hne : p ≠ H.puncture) : V p ≠ 0 := by
  intro h0
  rcases hp with hα | hβ
  · obtain ⟨i, s, rfl⟩ := exists_alphaCurve H hα hne
    exact cross_alphaCurve hV hne (by simp [h0])
  · obtain ⟨j, t, rfl⟩ : ∃ j t, H.beta j t = p := by
      simpa [AnalyticBorderedDiagram.betaSet] using hβ
    exact hV.cross_beta j t (by simp [h0])

/-- A chart with the two sets as axes shows a crossing of the two. -/
theorem mem_inter_of_isCrossingChart {p : H.Surface}
    {c : OpenPartialHomeomorph (univ : Set H.Surface) ℂ}
    (hc : Manifold3.IsCrossingChart univ H.alphaSet H.betaSet p c) :
    p ∈ H.alphaSet ∩ H.betaSet := by
  obtain ⟨-, h0, hax⟩ := hc
  obtain ⟨h1, h2⟩ := hax 0 (Metric.mem_ball_self one_pos)
  exact ⟨h0 ▸ h1.2 (by simp), h0 ▸ h2.2 (by simp)⟩

open Classical in
/-- **The Euler measure from a height and charts at the crossings.** -/
theorem four_mul_eulerMeasure_eq
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {h : H.Surface → ℝ} {C : Finset H.Surface}
    {ψ : H.Surface → OpenPartialHomeomorph H.Surface ℂ} {ε₁ ε₂ : H.Surface → ℝ}
    (hh : IsAdaptedHeight H V h C ψ ε₁ ε₂) {ν : H.Surface → ℤ}
    (hν : ∀ p ∈ C, (ν p : ℝ) = ε₁ p * ε₂ p)
    {c : H.Surface → OpenPartialHomeomorph (univ : Set H.Surface) ℂ}
    (hc : ∀ p ∈ H.alphaSet ∩ H.betaSet,
      Manifold3.IsCrossingChart univ H.alphaSet H.betaSet p (c p)) :
    4 * H.eulerMeasure n = ((4 * ∑ p ∈ C, ν p * n p -
      ∑ p ∈ (finite_crossings H).toFinset, ∑ j, n (quadrantPoint (c p) j) -
      ∑ q : Fin (4 * k), (n (H.sectorPoint q.castSucc) + n (H.sectorPoint q.succ)) : ℤ) : ℚ) := by
  set A : Fin 1 → Set H.Surface := fun _ => H.alphaSet with hA'
  set B : Fin 1 → Set H.Surface := fun _ => H.betaSet with hB'
  have hA : curveUnion A = H.alphaSet := iUnion_const _
  have hB : curveUnion B = H.betaSet := iUnion_const _
  set T := (finite_regions (H := H)).toFinset
  set X := (finite_crossings H).toFinset
  set E : Finset (H.Surface × ZMod 4) := X ×ˢ Finset.univ
  have hE : ∀ e ∈ E, quadrantPoint (c e.1) e.2 ∉ H.alphaSet ∪ H.betaSet := by
    intro e he hm
    have hc' := hc e.1 ((Set.Finite.mem_toFinset _).1 (Finset.mem_product.1 he).1)
    obtain ⟨him, hre, hball⟩ := AnalyticBorderedDiagram.quarterMiddle_spec e.2
    obtain ⟨h1, h2⟩ := hc'.2.2 _ hball
    exact hm.elim (fun ha => him (h1.1 ha)) fun hb => hre (h2.1 hb)
  have hC : ∀ p ∈ C, p ∉ H.alphaSet ∪ H.betaSet := hh.notMem
  have hχ : ∀ R ∈ T, AlgebraicTopology.eulerCharacteristic R = ∑ p ∈ C with p ∈ R, ν p :=
    fun R hR => eulerCharacteristic_region (A := A) (B := B) hh.smooth hh.nonneg
      (by rw [hA, hB]; exact hh.eq_zero) (by rw [hA, hB]; exact hh.critical)
      hh.quadratic hν ((Set.Finite.mem_toFinset _).1 hR)
  have hcorner : ∀ R ∈ T, (cornerCount A B R : ℤ) =
      ∑ e ∈ E with quadrantPoint (c e.1) e.2 ∈ R, (1 : ℤ) := by
    intro R hR
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj,
      IND.cornerCount_eq_ncard ((Set.Finite.mem_toFinset _).1 hR) (fun p => c p.1) fun p => by
        obtain ⟨d, hd⟩ := p.2
        rw [hA, hB] at hd ⊢
        exact hc _ (mem_inter_of_isCrossingChart hd),
      ← Set.ncard_image_of_injective _
        (Subtype.val_injective.prodMap (Function.injective_id (α := ZMod 4))),
      ← Set.ncard_coe_finset]
    congr 1
    ext ⟨p, j⟩
    simp only [mem_image, mem_ofPred_eq, Finset.coe_filter, Prod.map, Prod.mk.injEq, id,
      E, Finset.mem_product, Finset.mem_univ, and_true, X, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨⟨p', ⟨d, hd⟩⟩, j'⟩, hm, rfl, rfl⟩
      rw [hA, hB] at hd
      exact ⟨mem_inter_of_isCrossingChart hd, hm⟩
    · rintro ⟨hp, hm⟩
      exact ⟨⟨⟨p, c p, by rw [hA, hB]; exact hc p hp⟩, j⟩, hm, rfl, rfl⟩
  have h1 := sum_regions hn C id ν fun p hp => hC p hp
  have h2 := sum_regions hn E (fun e => quadrantPoint (c e.1) e.2) (fun _ => 1) hE
  have hsum : FloerAnalysis.eulerMeasure A B n =
      ((∑ p ∈ C, ν p * n p : ℤ) : ℚ) -
        ((∑ p ∈ X, ∑ j, n (quadrantPoint (c p) j) : ℤ) : ℚ) / 4 := by
    rw [FloerAnalysis.eulerMeasure, finsum_mem_eq_finite_toFinset_sum _ finite_regions,
      show (∑ p ∈ C, ν p * n p) = ∑ R ∈ T, regionValue n R * ∑ p ∈ C with p ∈ R, ν p from h1.symm,
      show (∑ p ∈ X, ∑ j, n (quadrantPoint (c p) j)) =
        ∑ R ∈ T, regionValue n R * ∑ e ∈ E with quadrantPoint (c e.1) e.2 ∈ R, (1 : ℤ) by
          rw [h2, Finset.sum_product]
          simp only [one_mul]]
    push_cast
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [hχ R hR]
    have h3 := congrArg (fun z : ℤ => (z : ℚ)) (hcorner R hR)
    push_cast at h3 ⊢
    rw [h3]
    ring
  rw [AnalyticBorderedDiagram.eulerMeasure, hsum]
  push_cast
  ring

/-- **The index read from an angular field is twice the Euler measure.** -/
theorem maslovNumber_eq_two_mul_eulerMeasure (hV : IsAngularField H V)
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {x y : H.Generator} (hxy : IndexAdditivity.HasCornerJumps n x y) :
    (maslovNumber H V n x y : ℚ) = 2 * H.eulerMeasure n := by
  classical
  have : Nonempty (OpenPartialHomeomorph (univ : Set H.Surface) ℂ) :=
    ⟨CornerChart.onUniv H.endChart⟩
  obtain ⟨h, C, ψ, ε₁, ε₂, hh⟩ := exists_adaptedHeight hV
  obtain ⟨φ, hφc, hφ1, hφ0⟩ := exists_weight hh hV.continuous
  set ν : H.Surface → ℤ := fun p => if 0 < ε₁ p * ε₂ p then 1 else -1
  have hν : ∀ p ∈ C, (ν p : ℝ) = ε₁ p * ε₂ p := fun p hp => by
    obtain ⟨-, -, -, hsign, -⟩ := hh.quadratic p hp
    rcases hsign with h | h | h <;> simp only [Prod.mk.injEq] at h <;> simp [ν, h.1, h.2]
  choose! c mc hcc hmc hmc2 using fun p (hp : p ∈ H.alphaSet ∩ H.betaSet) =>
    hasOrder_domainTurn_crossing hV hh hφc hφ1 hφ0 hn hxy hp
  obtain ⟨m₀, hm₀, hm₀2⟩ := hasOrder_domainTurn_puncture hV hh hφc hφ1 hφ0 hn
  set Zs : Set H.Surface := {a | V a = 0 ∧ a ≠ H.puncture} with hZs
  have hZ : Zs.Finite := hV.finite_zeros.subset fun a ha => ha.1
  set X := (finite_crossings H).toFinset with hX
  set Y := C ∪ hZ.toFinset with hY
  have hYoff : ∀ p ∈ Y, p ∉ H.alphaSet ∪ H.betaSet := by
    intro p hp hK
    rcases Finset.mem_union.1 hp with hp | hp
    · exact hh.notMem p hp hK
    · obtain ⟨h0, hne⟩ := hZ.mem_toFinset.1 hp
      exact ne_zero_of_mem_curves hV hK hne h0
  set ord : H.Surface → ℤ := fun p => 2 * n p * ((if p ∈ C then -ν p else 0) + fieldDegree V p)
  set m : H.Surface → ℤ := fun p =>
    if p = H.puncture then m₀ else if p ∈ X then mc p else ord p with hm
  have hXc : ∀ p ∈ X, p ∈ H.alphaSet ∩ H.betaSet := fun p hp =>
    (Set.Finite.mem_toFinset _).1 hp
  have hpX : H.puncture ∉ X := fun hp => puncture_notMem_betaSet (H := H) (hXc _ hp).2
  have hpY : H.puncture ∉ Y := fun hp => hYoff _ hp (vertices_subset (Or.inr rfl))
  have hXY : Disjoint X Y :=
    Finset.disjoint_left.2 fun p hp hp' => hYoff p hp' (Or.inl (hXc p hp).1)
  set P := insert H.puncture (X ∪ Y) with hP
  have hzero : ∑ p ∈ P, m p = 0 := by
    refine sum_order_eq_zero (F := domainTurn H V h φ n) ?_ (fun p _ => ?_) fun p hp => ?_
    · intro p hp
      rw [mem_compl_iff, hP, Finset.coe_insert, mem_insert_iff, Finset.mem_coe, Finset.mem_union,
        not_or, not_or] at hp
      refine (continuousAt_domainTurn hh hV.continuous hφc hφ1 hφ0 hn ?_
        fun _ => ⟨fun hC => hp.2.2 (Finset.mem_union_left _ hC), fun h0 =>
          hp.2.2 (Finset.mem_union_right _ (hZ.mem_toFinset.2 ⟨h0, hp.1⟩))⟩).continuousWithinAt
      rintro (hv | hv)
      exacts [hp.2.1 ((Set.Finite.mem_toFinset _).2 hv), hp.1 hv]
    · exact norm_ne_zero_iff.1 (by simp [norm_domainTurn])
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · simpa only [hm, if_true] using hm₀
      · rcases Finset.mem_union.1 hp with hp | hp
        · rw [hm]
          dsimp only
          rw [if_neg (ne_of_mem_of_not_mem hp hpX), if_pos hp]
          exact hmc p (hXc p hp)
        · rw [hm]
          dsimp only
          rw [if_neg (ne_of_mem_of_not_mem hp hpY), if_neg (Finset.disjoint_right.1 hXY hp)]
          refine hasOrder_domainTurn_zero hV hh hν hφ0 hn (hYoff p hp) ?_
          exact (Finset.mem_union.1 hp).imp_right fun hq => (hZ.mem_toFinset.1 hq).1
  rw [hP, Finset.sum_insert (by simp [hpX, hpY]), Finset.sum_union hXY,
    show m H.puncture = m₀ from if_pos rfl,
    Finset.sum_congr rfl fun p hp => show m p = mc p by
      rw [hm]; dsimp only; rw [if_neg (ne_of_mem_of_not_mem hp hpX), if_pos hp],
    Finset.sum_congr rfl fun p hp => show m p = ord p by
      rw [hm]; dsimp only
      rw [if_neg (ne_of_mem_of_not_mem hp hpY), if_neg (Finset.disjoint_right.1 hXY hp)]] at hzero
  -- the zeros and the critical points
  have hord : ∑ p ∈ Y, ord p = -2 * (∑ p ∈ C, ν p * n p) + 2 * fieldSum H V n := by
    have hfield : fieldSum H V n = ∑ p ∈ Y, fieldDegree V p * n p := by
      rw [fieldSum, finsum_mem_eq_finite_toFinset_sum _ hZ]
      refine Finset.sum_subset Finset.subset_union_right fun p hp hpZ => ?_
      have hne : V p ≠ 0 := fun h0 => hpZ (hZ.mem_toFinset.2
        ⟨h0, ne_of_mem_of_not_mem hp hpY⟩)
      rw [fieldDegree_eq_zero hV.continuous hne, zero_mul]
      filter_upwards [nhdsWithin_le_nhds (hV.finite_zeros.isClosed.isOpen_compl.mem_nhds
        (show p ∈ {a | V a = 0}ᶜ from hne))] with q hq using hq
    have hcrit : ∑ p ∈ Y, (if p ∈ C then ν p else 0) * n p = ∑ p ∈ C, ν p * n p := by
      rw [← Finset.sum_subset (s₁ := C) (s₂ := Y) Finset.subset_union_left fun p _ hpC => by
        rw [if_neg hpC, zero_mul]]
      exact Finset.sum_congr rfl fun p hp => by rw [if_pos hp]
    rw [hfield, ← hcrit, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [ord]
    split_ifs <;> ring
  -- the crossings
  have hcross : ∑ p ∈ X, 2 * mc p = (∑ p ∈ X, ∑ j, n (quadrantPoint (c p) j)) +
      2 * (turnSum H V y - turnSum H V x) := by
    have hcard : ∀ z : H.Generator, ∑ p ∈ X, z.1.indicator (1 : H.Surface → ℤ) p = H.genus := by
      intro z
      have hz : z.1.Finite :=
        (finite_crossings H).subset fun a ha => ⟨(z.2.1 ha).1.1, (z.2.1 ha).2⟩
      have h1 := IndexAdditivity.finsum_generator z fun _ => (1 : ℤ)
      simp only [mul_one] at h1
      rw [← h1, finsum_mem_eq_finite_toFinset_sum _ hz, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Set.ncard_eq_toFinset_card _ hz, CurveProjection.ncard_generator]
    rw [Finset.sum_congr rfl fun p hp => hmc2 p (hXc p hp), Finset.sum_add_distrib, turnSum,
      turnSum, IndexAdditivity.finsum_generator, IndexAdditivity.finsum_generator]
    congr 1
    rw [show (2 : ℤ) * _ = ((H.genus : ℤ) - H.genus) + 2 * _ by rw [sub_self, zero_add],
      ← hcard x]
    nth_rw 2 [show ((∑ p ∈ X, x.1.indicator (1 : H.Surface → ℤ) p)) =
      ∑ p ∈ X, y.1.indicator (1 : H.Surface → ℤ) p from (hcard x).trans (hcard y).symm]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have he := four_mul_eulerMeasure_eq hn hh hν hcc
  rw [← Finset.mul_sum] at hcross
  have key : 2 * maslovNumber H V n x y = 4 * ∑ p ∈ C, ν p * n p -
      ∑ p ∈ X, ∑ j, n (quadrantPoint (c p) j) -
      ∑ q : Fin (4 * k), (n (H.sectorPoint q.castSucc) + n (H.sectorPoint q.succ)) := by
    rw [maslovNumber]
    linarith
  rw [← hX, ← key] at he
  push_cast at he
  linarith

end BorderedFloer.Strips.Adjunction

end
