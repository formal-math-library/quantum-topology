/-
The models of empty bigons and squares.
-/
import Canon.Lemmas.FloerAnalysis.NICE.PolygonModel
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.ConformalChart

/-!
# The models of empty polygons

An empty embedded bigon or square from `x` to `y` has a model: a chart of its closed disc with
the corners and sides at angles of the circle, on which the domain is one inside and zero
outside.

## Main results

* `FloerAnalysis.Cells.CurvePair.exists_bigonModel_of_isEmptyPolygon` and
  `FloerAnalysis.Cells.CurvePair.exists_squareModel_of_isEmptyPolygon`: the models.
-/

noncomputable section

open Set Metric Topology HeegaardFloer SymmetricProductSpace

namespace FloerAnalysis.Cells.CurvePair

open NICE (DiscChart IsParametrisationOf BigonModel SquareModel)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] [Nonempty S] {d : ℕ} (P : CurvePair S d)
  {x y : SymmetricProductSpace S d} {f : S → ℤ}

omit [PreconnectedSpace S] [Nonempty S] in
/-- The corners of a function with values zero and one are the crossings of point measure one
quarter, and it has no crossing with three quarters of value one. -/
theorem corners_eq (hf : P.IsRegionConstant f) (h01 : ∀ q ∈ P.off, f q = 0 ∨ f q = 1)
    (h3 : ∀ q, IsCrossing (P.circles false) (P.circles true) q →
      pointMeasureAt (P.circles false) (P.circles true) f q ≠ 3 / 4) :
    (Subtype.val '' {p : P.Crossing | P.IsCorner f p} =
      {q | IsCrossing (P.circles false) (P.circles true) q ∧
        pointMeasureAt (P.circles false) (P.circles true) f q = 1 / 4}) ∧
    ∀ p : P.Crossing,
      ¬ ∃ j, P.dartValue f (p, j) ≠ 1 ∧ ∀ k, k ≠ j → P.dartValue f (p, k) = 1 := by
  classical
  have hsum : ∀ (p : P.Crossing) (n : ℕ),
      (Finset.univ.filter fun j => P.dartValue f (p, j) = 1).card = n →
      pointMeasureAt (P.circles false) (P.circles true) f p = (n : ℚ) / 4 := by
    intro p n hn
    rw [pointMeasureAt_eq hf, ← hn, ← Finset.sum_boole]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases h01 _ (P.cornerPoint_mem_off (p, j)) with h | h
    · simp [dartValue, h]
    · simp [dartValue, h]
  have hone : ∀ p : P.Crossing, P.IsCorner f p ↔
      (Finset.univ.filter fun j => P.dartValue f (p, j) = 1).card = 1 := fun p => by
    simp only [IsCorner, Finset.card_eq_one, Finset.eq_singleton_iff_unique_mem, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact exists_congr fun j => and_congr_right fun _ => forall_congr' fun k => not_imp_not
  refine ⟨Subset.antisymm ?_ ?_, fun p hp => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨P.isCrossing_iff.2 p.2, by simpa using hsum p 1 ((hone p).1 hp)⟩
  · rintro q ⟨hq, hm⟩
    refine ⟨⟨q, P.isCrossing_iff.1 hq⟩, (hone _).2 ?_, rfl⟩
    have h := (hsum ⟨q, P.isCrossing_iff.1 hq⟩ _ rfl).symm.trans hm
    field_simp at h
    exact_mod_cast h
  · obtain ⟨j, hj, hall⟩ := hp
    refine h3 _ (P.isCrossing_iff.2 p.2) ?_
    have hcard : (Finset.univ.filter fun k => P.dartValue f (p, k) = 1).card = 3 := by
      have : (Finset.univ.filter fun k => P.dartValue f (p, k) = 1) = Finset.univ.erase j :=
        Finset.ext fun k => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          exact ⟨fun h h' => hj (h' ▸ h), hall k⟩
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ j)]
      rfl
    simpa using hsum p 3 hcard

/-- The disc of a function with values zero and one, whose part of value one has a disc as
closure and no corner of three quarters, with a chart of it. -/
theorem exists_polygonDisc {n : ℕ} (hf : P.IsRegionConstant f)
    (h01 : ∀ q ∈ P.off, f q = 0 ∨ f q = 1)
    (hΦ : Nonempty (↥(closure {q ∈ P.off | f q = 1}) ≃ₜ closedBall (0 : ℂ) 1))
    (hcard : {q | IsCrossing (P.circles false) (P.circles true) q ∧
      pointMeasureAt (P.circles false) (P.circles true) f q = 1 / 4}.encard = (2 * n : ℕ))
    (h3 : ∀ q, IsCrossing (P.circles false) (P.circles true) q →
      pointMeasureAt (P.circles false) (P.circles true) f q ≠ 3 / 4) :
    ∃ (C : DiscChart S) (e : ℂ → S), P.IsPolygonDisc f e ∧ IsParametrisationOf C e ∧
      {p : P.Crossing | P.IsCorner f p}.ncard = 2 * n := by
  obtain ⟨Φ⟩ := hΦ
  obtain ⟨hcor, hno⟩ := P.corners_eq hf h01 h3
  classical
  set e : ℂ → S := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then
    (Φ.symm ⟨z, hz⟩ : S) else Classical.arbitrary S
  have he : ∀ z : closedBall (0 : ℂ) 1, e z = Φ.symm z := fun z => dif_pos z.2
  have hec : ContinuousOn e (closedBall 0 1) :=
    continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp Φ.symm.continuous).congr fun z => (he z).symm)
  have hinj : InjOn e (closedBall 0 1) := fun z hz w hw hzw => congrArg Subtype.val
    (Φ.symm.injective (Subtype.ext ((he ⟨z, hz⟩).symm.trans (hzw.trans (he ⟨w, hw⟩)))))
  have himg : e '' closedBall 0 1 = P.polygonSet f := by
    refine Subset.antisymm ?_ fun q hq => ⟨Φ ⟨q, hq⟩, (Φ ⟨q, hq⟩).2, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [show e z = Φ.symm ⟨z, hz⟩ from he ⟨z, hz⟩]
      exact (Φ.symm ⟨z, hz⟩).2
    · exact (he _).trans (congrArg Subtype.val (Φ.symm_apply_apply ⟨q, hq⟩))
  obtain ⟨ho, hne⟩ := isOpen_image_ball_and_ne_univ hec hinj
  obtain ⟨C, hC, hCb, hCs⟩ := exists_discChart hec hinj ho hne
  have hsph : e '' sphere 0 1 = frontier (P.polygonSet f) := by
    rw [← himg, ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hec).isClosed.frontier_eq,
      ← hC.image_eq, NICE.interior_image, ← C.injOn.image_sdiff_subset ball_subset_closedBall,
      closedBall_sdiff_ball, hCs.image_eq]
  refine ⟨C, e, ⟨hf, h01, hno, hec, hinj, himg, hsph⟩, ⟨hec, hinj, hC.image_eq, hCs.image_eq⟩,
    ?_⟩
  rw [← ncard_image_of_injective _ Subtype.val_injective, hcor, Set.ncard, hcard]
  rfl

/-- The disc of an empty polygon, with a chart of it. -/
theorem exists_polygonDisc_of_isEmptyPolygon {n : ℕ}
    (h : IsPolygonDomain (P.circles false) (P.circles true) n x y f) :
    ∃ (C : DiscChart S) (e : ℂ → S), P.IsPolygonDisc f e ∧ IsParametrisationOf C e ∧
      {p : P.Crossing | P.IsCorner f p}.ncard = 2 * n ∧
      ∀ q, q ∈ points x ∨ q ∈ points y → q ∉ interior (P.polygonSet f) := by
  obtain ⟨⟨φ, hφ⟩, h01, hΦ, hcard, h3, hempty⟩ := h
  obtain ⟨C, e, he, hp, hn⟩ :=
    P.exists_polygonDisc (P.isRegionConstant_of_isDomain hφ) h01 hΦ hcard h3
  exact ⟨C, e, he, hp, hn, hempty⟩

/-- **The model of an empty bigon.** -/
theorem exists_bigonModel_of_isEmptyPolygon
    (h : IsPolygonDomain (P.circles false) (P.circles true) 1 x y f)
    (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true)) :
    ∃ M : BigonModel (P.circles false) (P.circles true) x y,
      (∀ q ∈ P.off, q ∈ M.chart.param '' ball 0 1 → f q = 1) ∧
      ∀ q ∈ P.off, q ∉ M.chart.param '' closedBall 0 1 → f q = 0 := by
  obtain ⟨C, e, he, hp, hn, hne⟩ := P.exists_polygonDisc_of_isEmptyPolygon h
  obtain ⟨φ, hφ⟩ := h.1
  obtain ⟨M, rfl⟩ := he.exists_bigonModel hp hxT hyT (P.hasDefect_of_isDomain hφ) hne hn
  exact ⟨M, fun q hq hqe => he.eq_one_of_mem_image_ball hq (hp.image_ball ▸ hqe),
    fun q hq hqe => he.eq_zero_of_notMem_image hq (hp.image_closedBall ▸ hqe)⟩

/-- **The model of an empty square.** -/
theorem exists_squareModel_of_isEmptyPolygon
    (h : IsPolygonDomain (P.circles false) (P.circles true) 2 x y f)
    (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true)) :
    ∃ M : SquareModel (P.circles false) (P.circles true) x y,
      (∀ q ∈ P.off, q ∈ M.chart.param '' ball 0 1 → f q = 1) ∧
      ∀ q ∈ P.off, q ∉ M.chart.param '' closedBall 0 1 → f q = 0 := by
  obtain ⟨C, e, he, hp, hn, hne⟩ := P.exists_polygonDisc_of_isEmptyPolygon h
  obtain ⟨φ, hφ⟩ := h.1
  obtain ⟨M, rfl⟩ := he.exists_squareModel hp hxT hyT (P.hasDefect_of_isDomain hφ) hne hn
  exact ⟨M, fun q hq hqe => he.eq_one_of_mem_image_ball hq (hp.image_ball ▸ hqe),
    fun q hq hqe => he.eq_zero_of_notMem_image hq (hp.image_closedBall ▸ hqe)⟩

end FloerAnalysis.Cells.CurvePair
