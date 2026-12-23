/-
The winding family and the cores: admissibility and the grading.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.RigidGrading
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.SURG.WindingTheta

/-!
# The grading of the winding family and the cores

A domain of the diagram of the winding family and the cores is a constant and a combination of
lenses, whose sums over the pairs are given by the corners.  So a periodic domain that avoids the
basepoint takes both signs, and `μ - 2 n` of a class at the basepoint depends only on its ends.
A positive lens at every band where a generator differs from the distinguished point gives a class
of nonnegative index from that point to the generator.

## Main results

* `FloerAnalysis.Isotopy.LensTable.measures_eq`: the measures of combinations of lenses.
* `FloerAnalysis.Surgery.WindingFrame.isAdmissible_thetaDiagram`: admissibility.
* `FloerAnalysis.Surgery.WindingFrame.exists_grading_thetaDiagram`: the grading.
* `FloerAnalysis.Surgery.WindingFrame.grading_le_theta`: the distinguished point has greatest
  degree.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3

namespace FloerAnalysis

namespace RegionTable

variable {D : PointedDiagram} {κ C : Type*}
  (T : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w) κ C)

/-- A crossing among the points of a generator has its mean from the table. -/
theorem pointMeasure_congr_quarterSums {v v' : κ → ℤ}
    (h : ∀ c, ∑ j, T.quarterValue v c j = ∑ j, T.quarterValue v' c j) (z : D.Generator) :
    pointMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v) z.1 =
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v') z.1 := by
  unfold pointMeasure
  refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
  have hX := D.isCrossing_of_mem_points z hp
  obtain ⟨c, hc⟩ := T.crossingEquiv.surjective ⟨p, hX⟩
  obtain rfl : (T.crossing c : D.Surface) = p := congrArg Subtype.val hc
  rw [T.pointMeasureAt_eq, T.pointMeasureAt_eq, h c]

end RegionTable

namespace Isotopy.LensTable

variable {D : PointedDiagram} {ι C : Type*} [Fintype ι]
  {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w) (ι × Bool) C}
  {e : ι × Bool → C} (hinj : Injective e)
  (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
  (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none)

include hinj he hne in
/-- **The measures of a combination of lenses** depend only on the sums over the pairs. -/
theorem measures_eq (v v' : ι × Bool → ℤ) (h : ∀ i, pairValue v i = pairValue v' i) :
    eulerMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v) =
        eulerMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v') ∧
      ∀ z : D.Generator, pointMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v) z.1 =
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v') z.1 := by
  refine ⟨?_, T.pointMeasure_congr_quarterSums fun c => ?_⟩
  · rw [T.eulerMeasure_eq, T.eulerMeasure_eq]
    simp only [corners_eq he hne hinj]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, Fintype.sum_bool, ← add_mul, ← add_mul]
    exact congrArg (· * _) (by exact_mod_cast h i)
  · by_cases hc : c ∈ range e
    · obtain ⟨c, rfl⟩ := hc
      rw [(quarterValue_sums he v c).2, (quarterValue_sums he v' c).2, h c.1]
    · simp [RegionTable.quarterValue, hne c hc]

end Isotopy.LensTable


namespace Surgery.WindingFrame

open Isotopy

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) (a b : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 4) (h0 : t ≠ 0)

/-- **Admissibility**: the two lenses of a band have opposite values in a periodic domain. -/
theorem isAdmissible_thetaDiagram : (F.thetaDiagram a b ht h0).IsAdmissible := by
  obtain ⟨n, T, hq, -, -, -⟩ := F.exists_lensTable a b ht h0
  intro f hf hnn y hy
  have hconst := DomainBoundary.eq_on_regions_of_isPeriodicDomain hf
  have heq := T.eqOn_spread hconst fun w hw => hf.2.1 w hw
  set v : Fin n × Bool → ℤ := fun c => regionValue f (T.region c)
  have hv : ∀ c, 0 ≤ v c := fun c => by
    obtain ⟨p, hp⟩ := T.region_nonempty c
    have hpo := RegionTable.mem_offCurves (T.region_mem c) hp
    rw [← T.spread_apply v hp, ← heq hpo]
    exact hnn p ⟨mem_univ _, hpo⟩
  have hzero : v = 0 := funext fun ⟨i, s⟩ => by
    have h := DomainBoundary.alternatingSum_eq_zero hf (T.crossing (.inl (i, true))).2
      (T.isCrossingChart (.inl (i, true)))
    simp only [CornerChart.alternatingSum] at h
    rw [heq (quadrantPoint_mem_offCurves (T.isCrossingChart _) 0),
      heq (quadrantPoint_mem_offCurves (T.isCrossingChart _) 1),
      heq (quadrantPoint_mem_offCurves (T.isCrossingChart _) 2),
      heq (quadrantPoint_mem_offCurves (T.isCrossingChart _) 3)] at h
    simp only [T.spread_quadrantPoint] at h
    rw [(LensTable.quarterValue_sums hq v (i, true)).1, if_pos rfl, one_mul, pairValue] at h
    have := hv (i, true)
    have := hv (i, false)
    dsimp only at h
    cases s <;> simp only [Pi.zero_apply] <;> omega
  have hyo : y ∈ offCurves (range ∘ (F.thetaDiagram a b ht h0).lower)
      (range ∘ (F.thetaDiagram a b ht h0).upper) := hy.2
  rw [heq hyo, hzero, RegionTable.spread]
  split_ifs <;> rfl

/-- **The grading**: `μ - 2 n` at the basepoint is the difference of a function of the
generators. -/
theorem exists_grading_thetaDiagram :
    ∃ M : (F.thetaDiagram a b ht h0).Generator → ℤ,
      ∀ (x y : (F.thetaDiagram a b ht h0).Generator)
        (φ : WhitneyClass (torus (range ∘ (F.thetaDiagram a b ht h0).lower))
          (torus (range ∘ (F.thetaDiagram a b ht h0).upper)) x.1 y.1) (μ m : ℤ),
        IsMaslovIndex (range ∘ (F.thetaDiagram a b ht h0).lower)
          (range ∘ (F.thetaDiagram a b ht h0).upper) φ μ →
        IsClassMultiplicity (range ∘ (F.thetaDiagram a b ht h0).lower)
          (range ∘ (F.thetaDiagram a b ht h0).upper)
          ((F.thetaDiagram a b ht h0).w ⟨0, one_pos⟩) φ m → μ - 2 * m = M x - M y := by
  obtain ⟨n, T, hq, hq', -, -⟩ := F.exists_lensTable a b ht h0
  set D := F.thetaDiagram a b ht h0
  have hsub : Subsingleton (Fin D.k) := inferInstanceAs (Subsingleton (Fin 1))
  have hne : ∀ c ∉ range (Sum.inl : Fin n × Bool → (Fin n × Bool) ⊕ Unit),
      ∀ j, T.quarter c j = none := by
    rintro (c | ⟨⟩) hc
    exacts [absurd ⟨c, rfl⟩ hc, hq']
  refine D.exists_grading_of_rigid _ fun x y φ φ' μ μ' m m' hμ hμ' hm hm' => ?_
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨f', hf'⟩ := exists_isDomain φ'
  have hw := D.w_notMem ⟨0, one_pos⟩
  -- a domain is a combination of lenses and the value at the basepoint
  have hdec : ∀ (g : D.Surface → ℤ) (χ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1) (l : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) χ g →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w ⟨0, one_pos⟩) χ l →
      ∃ v : Fin n × Bool → ℤ,
        EqOn g (fun q => T.spread v q + l) (offCurves (range ∘ D.lower) (range ∘ D.upper)) := by
    intro g χ l hg hl
    have hc : ∀ z ∉ curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper),
        ∀ q ∈ connectedComponentIn (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper))ᶜ z,
          g q - l = g z - l := fun z hz q hq' => by
      rw [hg.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
        (fun k => (D.isClosed_circles k).2) hz hq']
    refine ⟨_, fun q hq'' => sub_eq_iff_eq_add.1 (T.eqOn_spread hc ?_ hq'')⟩
    rintro _ ⟨i, rfl⟩
    rw [Subsingleton.elim i ⟨0, one_pos⟩, (hg _ hw l).1 hl, sub_self]
  obtain ⟨v, hv⟩ := hdec f φ m hf hm
  obtain ⟨v', hv'⟩ := hdec f' φ' m' hf' hm'
  -- the corners give the sums over the pairs
  have halt : ∀ (g : D.Surface → ℤ) (u : Fin n × Bool → ℤ) (l : ℤ),
      EqOn g (fun q => T.spread u q + l) (offCurves (range ∘ D.lower) (range ∘ D.upper)) →
      ∀ i, CornerChart.alternatingSum g (CornerChart.onUniv (T.chart (.inl (i, true)))) =
        pairValue u i := by
    intro g u l hu i
    simp only [CornerChart.alternatingSum,
      hu (quadrantPoint_mem_offCurves (T.isCrossingChart (.inl (i, true))) _),
      T.spread_quadrantPoint]
    have := (LensTable.quarterValue_sums hq u (i, true)).1
    rw [if_pos rfl, one_mul] at this
    dsimp only at this ⊢
    omega
  have hpair : ∀ i, pairValue v i = pairValue v' i := fun i => by
    rw [← halt f v m hv i, ← halt f' v' m' hv' i]
    have hK := hf.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    have hK' := hf'.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    rw [DomainBoundary.HasCorners.alternatingSum_eq hK
        (fun z hz q hq' => hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
          (fun k => (D.isClosed_circles k).2) hz hq')
        (T.crossing _).2 one_ne_zero (T.straightening _) (T.axes _),
      DomainBoundary.HasCorners.alternatingSum_eq hK'
        (fun z hz q hq' => hf'.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
          (fun k => (D.isClosed_circles k).2) hz hq')
        (T.crossing _).2 one_ne_zero (T.straightening _) (T.axes _)]
  obtain ⟨hE, hP⟩ := LensTable.measures_eq Sum.inl_injective hq hne v v' hpair
  have e := D.maslovIndex_eq_measures x y hμ hf
  have e' := D.maslovIndex_eq_measures x y hμ' hf'
  have hreg : ∀ u : Fin n × Bool → ℤ, ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ s ∈ R,
      T.spread u s = regionValue (T.spread u) R := fun u R hR s hs =>
    RegionTable.apply_eq_regionValue (T.spread_constant u) hR hs
  rw [eulerMeasure_congr hv, pointMeasure_congr hv, pointMeasure_congr hv,
    FloerAnalysis.eulerMeasure_add_const D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      D.contMDiff_lower D.contMDiff_upper (hreg v),
    pointMeasure_add_const _ m fun p => D.isCrossing_of_mem_points x,
    pointMeasure_add_const _ m fun p => D.isCrossing_of_mem_points y, hE, hP x, hP y,
    D.isOfType.eulerCharacteristic_eq_of_punctured] at e
  rw [eulerMeasure_congr hv', pointMeasure_congr hv', pointMeasure_congr hv',
    FloerAnalysis.eulerMeasure_add_const D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      D.contMDiff_lower D.contMDiff_upper (hreg v'),
    pointMeasure_add_const _ m' fun p => D.isCrossing_of_mem_points x,
    pointMeasure_add_const _ m' fun p => D.isCrossing_of_mem_points y,
    D.isOfType.eulerCharacteristic_eq_of_punctured] at e'
  have hk : (D.k : ℚ) = 1 := by exact_mod_cast (rfl : D.k = 1)
  have hd : (D.d : ℚ) + 1 = D.genus + D.k := by exact_mod_cast D.d_add_one
  rw [hk] at hd
  push_cast at e e'
  have key : ((μ - 2 * m : ℤ) : ℚ) = ((μ' - 2 * m' : ℤ) : ℚ) := by
    push_cast
    linear_combination e - e' + 2 * ((m : ℚ) - m') * hd
  exact_mod_cast key

/-- **The distinguished point has greatest degree.** -/
theorem grading_le_theta {M : (F.thetaDiagram a b ht h0).Generator → ℤ}
    (hM : ∀ (x y : (F.thetaDiagram a b ht h0).Generator)
      (φ : WhitneyClass (torus (range ∘ (F.thetaDiagram a b ht h0).lower))
        (torus (range ∘ (F.thetaDiagram a b ht h0).upper)) x.1 y.1) (μ m : ℤ),
      IsMaslovIndex (range ∘ (F.thetaDiagram a b ht h0).lower)
        (range ∘ (F.thetaDiagram a b ht h0).upper) φ μ →
      IsClassMultiplicity (range ∘ (F.thetaDiagram a b ht h0).lower)
        (range ∘ (F.thetaDiagram a b ht h0).upper)
        ((F.thetaDiagram a b ht h0).w ⟨0, one_pos⟩) φ m → μ - 2 * m = M x - M y)
    (y : (F.thetaDiagram a b ht h0).Generator) : M y ≤ M ⟨F.theta a b, F.theta_mem a b⟩ := by
  classical
  revert M hM y
  obtain ⟨n, T, hq, hq', hn, em, hem, hemr, hcr, hθ⟩ := F.exists_lensTable a b ht h0
  set D := F.thetaDiagram a b ht h0
  set θ : D.Generator := ⟨F.theta a b, F.theta_mem a b⟩
  intro M hM y
  have hne : ∀ i, em i ≠ F.μ := fun i =>
    (show em i ∈ ({F.μ}ᶜ : Set (Fin d)) from hemr ▸ mem_range_self i)
  -- the translate through each crossing, and the points of a generator
  set circ : (Fin n × Bool) ⊕ Unit → Fin d := Sum.elim (fun c => em c.1) fun _ => F.μ
  have hgen : ∀ z : D.Generator, ∃ P : Fin d → S, SymmetricProductSpace.mk P = z.1 ∧
      (∀ k, P k ∈ range (F.winding a b k)) ∧ ∀ k, ∃ c, (T.crossing c).1 = P k := by
    rintro ⟨_, ⟨P, hP, rfl⟩, Q, hQ, hQP⟩
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hQP
    refine ⟨P, rfl, hP, fun k => ?_⟩
    obtain ⟨c, hc⟩ := T.crossing.surjective ⟨P k, mem_iUnion.2 ⟨k, hP k⟩,
      mem_iUnion.2 ⟨τ k, (congrFun hτ k).symm ▸ hQ (τ k)⟩⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose P hPmk hP hPc using hgen
  have hone : ∀ {x : S} {k l : Fin d}, x ∈ range (F.winding a b k) →
      x ∈ range (F.winding a b l) → k = l := fun hk hl => by
    by_contra hkl
    exact Set.disjoint_left.1 ((F.isCurveFamily_winding a b).disjoint hkl) hk hl
  have hmer : ∀ z : D.Generator, (T.crossing (.inr ())).1 = P z F.μ := fun z => by
    obtain ⟨c | ⟨⟩, hc⟩ := hPc z F.μ
    · obtain ⟨u, hu⟩ := hcr c
      exact absurd (hone ⟨u, hu.trans hc⟩ (hP z F.μ)) (hne c.1)
    · exact hc
  have hcirc : ∀ c, (T.crossing c).1 ∈ range (F.winding a b (circ c)) := by
    rintro (c | ⟨⟩)
    exacts [hcr c, hmer θ ▸ hP θ F.μ]
  have hcount : ∀ (z : D.Generator) c, (SymmetricProductSpace.points z.1).count (T.crossing c).1 =
      if P z (circ c) = (T.crossing c).1 then 1 else 0 := by
    intro z c
    rw [← hPmk z]
    refine (DomainBoundary.count_points_mk (P z) _).trans ?_
    have hk : ∀ k, P z k = (T.crossing c).1 → k = circ c := fun k hk =>
      hone (hP z k) (hk ▸ hcirc c)
    split_ifs with h
    · exact Finset.card_eq_one.2 ⟨circ c, Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, fun k hk' => hk k (Finset.mem_filter.1 hk').2⟩⟩
    · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ hk' => h (hk k hk' ▸ hk'))
  have htrue : ∀ i, P θ (em i) = (T.crossing (.inl (i, true))).1 := fun i => by
    have h := (DomainBoundary.count_points_mk (fun j => F.winding a b j
      (Circle.exp (F.thetaAngle j))) _).symm.trans (hcount θ (.inl (i, true)))
    by_contra hfalse
    rw [show circ (.inl (i, true)) = em i from rfl, if_neg hfalse, Finset.card_eq_zero] at h
    exact Finset.filter_eq_empty_iff.1 h (Finset.mem_univ (em i)) (hθ i)
  have hpoints : ∀ (z : D.Generator) i, P z (em i) = (T.crossing (.inl (i, true))).1 ∨
      P z (em i) = (T.crossing (.inl (i, false))).1 := by
    intro z i
    obtain ⟨c, hc⟩ := hPc z (em i)
    have := hone (hcirc c) (hc ▸ hP z (em i))
    rcases c with ⟨j, _ | _⟩ | ⟨⟩
    · exact Or.inr (hem this ▸ hc.symm)
    · exact Or.inl (hem this ▸ hc.symm)
    · exact absurd this.symm (hne i)
  by_cases heq : ∀ i, P y (em i) = P θ (em i)
  · refine (congrArg M (Subtype.ext ?_)).le
    rw [← hPmk y, ← hPmk θ]
    refine congrArg _ (funext fun k => ?_)
    rcases eq_or_ne k F.μ with rfl | hk
    · exact (hmer y).symm.trans (hmer θ)
    · obtain ⟨i, rfl⟩ : k ∈ range em := hemr.symm ▸ hk
      exact heq i
  obtain ⟨i₀, -⟩ := not_forall.1 heq
  -- a lens at each band where the points differ
  set v : Fin n × Bool → ℤ := fun c =>
    if c.2 = true ∧ P y (em c.1) ≠ P θ (em c.1) then 1 else 0
  have hv : ∀ c, 0 ≤ v c := fun c => by simp only [v]; split_ifs <;> norm_num
  have hK : DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper) (T.spread v)
      θ.1 y.1 := by
    intro p hp
    obtain ⟨c, hc⟩ := T.crossing.surjective ⟨p, hp⟩
    obtain rfl := congrArg Subtype.val hc
    refine ⟨T.chart c, T.straightening c, T.axes c, (T.alternatingSum_eq v c).trans ?_⟩
    rw [hcount θ c, hcount y c]
    rcases c with ⟨i, s⟩ | ⟨⟩
    · rw [(LensTable.quarterValue_sums hq v (i, s)).1]
      simp only [pairValue, v, circ, Sum.elim_inl, Bool.false_eq_true, false_and, if_false,
        true_and, add_zero]
      have hne' : (T.crossing (.inl (i, true))).1 ≠ (T.crossing (.inl (i, false))).1 := fun e =>
        by simpa using T.crossing.injective (Subtype.ext e)
      rcases hpoints y i with e | e <;> cases s <;> simp [htrue i, e] <;>
        first | rfl | (split_ifs <;> first | rfl | exact absurd ‹_› hne' | exact absurd ‹_› hne'.symm |
          exact absurd rfl ‹_›)
    · simp [RegionTable.quarterValue, hq', circ, ← hmer θ, ← hmer y]
  obtain ⟨φ, hφ⟩ := D.exists_isDomain_of_hasCorners
    (hn (lt_of_le_of_lt (Nat.zero_le _) i₀.isLt)) θ y
    (fun p hp q hq => T.spread_constant v p hp q hq) hK
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  have h := hM θ y φ μ 0 hμ ((hφ _ (D.w_notMem _) 0).2 (T.spread_eq_zero v (mem_range_self _)
    (mem_connectedComponentIn (D.w_notMem _))).symm)
  have hμ0 : (0 : ℚ) ≤ μ := by
    rw [D.maslovIndex_eq_measures θ y hμ hφ]
    have hnn : ∀ z : D.Generator,
        0 ≤ pointMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v) z.1 := fun z => by
      refine Multiset.sum_nonneg fun q hq' => ?_
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq'
      rw [← hPmk z] at hp
      erw [SymmetricProductSpace.points_mk] at hp
      obtain ⟨k, rfl⟩ : ∃ k, P z k = p := List.mem_ofFn.1 (Multiset.mem_coe.1 hp)
      obtain ⟨c, hc⟩ := hPc z k
      rw [← hc, T.pointMeasureAt_eq]
      refine div_nonneg (Int.cast_nonneg_iff.2 (Finset.sum_nonneg fun j _ => ?_)) (by norm_num)
      rcases hj : T.quarter c j with _ | m <;> simp [RegionTable.quarterValue, hj, hv]
    refine add_nonneg (add_nonneg ?_ (hnn θ)) (hnn y)
    rw [T.eulerMeasure_eq]
    simp only [LensTable.corners_eq hq (fun c hc j => by
      rcases c with c | ⟨⟩
      exacts [absurd ⟨c, rfl⟩ hc, hq' j]) Sum.inl_injective]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (Int.cast_nonneg_iff.2 (hv c)) (by norm_num)
  have : 0 ≤ μ := by exact_mod_cast hμ0
  omega

end Surgery.WindingFrame

end FloerAnalysis
