/-
The cell code of a nice admissible diagram on a Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeCells
import Canon.Lemmas.FloerAnalysis.LSP.DiscFamilies
import Canon.Lemmas.FloerAnalysis.LSP.EdgeStrip
import Canon.Lemmas.FloerAnalysis.NICE.CellsNoJump
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# The code of a nice diagram

Two crossing curve families on a connected Riemann surface whose regions off one basepoint are
bigons and squares are recorded by a cell code: the crossings, the next crossing along the
curves, and the corners in the region of the basepoint.  Its faces are bigons and squares, and
it is admissible when the diagram is.

## Main results

* `FloerAnalysis.CodeCells.exists_isCellCode`: the code.
-/

noncomputable section

open Set Metric Filter Topology HeegaardFloer HeegaardFloer.CurveFamily

namespace FloerAnalysis.CodeCells

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {P : Cells.CurvePair S g}

omit [RiemannSurface S] in
/-- The points of the circles of a pair as one map. -/
theorem range_uncurry_curve (b : Bool) :
    range (Function.uncurry (P.curve b)) = P.union b := by
  ext y
  simp [Cells.CurvePair.union, curveUnion, Function.uncurry]

omit [RiemannSurface S] in
/-- The region of a point in the notation of codes is its region for the pair. -/
theorem region_eq_regionOf (y : S) :
    region univ (P.union false ∪ P.union true) y = P.regionOf y := by
  rw [region, ← Set.compl_eq_univ_sdiff]; rfl

/-- Corner values constant along faces and zero on marked corners are constant on regions. -/
theorem eq_of_cornerRegion_eq [CompactSpace S] {w : S} (hn : P.IsNice {w}) {ψ : P.Dart → ℤ}
    (hface : P.dartMap.IsFaceConstant ψ) (hzero : ∀ e, P.IsMarked {w} e → ψ e = 0)
    {e e' : P.Dart} (h : P.cornerRegion e = P.cornerRegion e') : ψ e = ψ e' := by
  by_cases hm : P.IsMarked {w} e
  · rw [hzero e hm, hzero e' (by rwa [Cells.CurvePair.IsMarked, ← h])]
  · obtain ⟨-, -, -, hdisc, -⟩ := hn.pow_next_iff hm
    exact P.apply_eq_of_sameCycle hface (P.sameCycle_of_isDisc hdisc h.symm rfl)

/-- The faces of a nice diagram have two or four corners. -/
theorem card_faceOf_eq [CompactSpace S] {w : S} (hn : P.IsNice {w}) {m : ℕ}
    (σ : Fin m × ZMod 4 ≃ P.Dart) {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hnext : ∀ d, σ (faceNext edge d) = P.dartMap.next (σ d)) {d : Fin m × ZMod 4}
    (hd : ¬ P.IsMarked {w} (σ d)) : (faceOf edge d).card = 2 ∨ (faceOf edge d).card = 4 := by
  classical
  obtain ⟨n, hn24, -, -, hk⟩ := hn.pow_next_iff hd
  have hiter : ∀ k, σ ((faceNext edge)^[k] d) = P.dartMap.next^[k] (σ d) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hnext, ih]
  have hk' : ∀ k, (faceNext edge)^[k] d = d ↔ n ∣ k := fun k => by
    rw [← hk k, ← hiter, σ.injective.eq_iff]
  have hn0 : 0 < n := by omega
  have hper : Function.IsPeriodicPt (faceNext edge) n d := (hk' n).2 dvd_rfl
  have hmin : Function.minimalPeriod (faceNext edge) d = n :=
    Nat.dvd_antisymm hper.minimalPeriod_dvd ((hk' _).1 (Function.isPeriodicPt_minimalPeriod _ _))
  have hm : 1 ≤ m := Fin.pos d.1
  suffices faceOf edge d = (Finset.range n).image fun k => (faceNext edge)^[k] d by
    rw [this, Finset.card_image_of_injOn, Finset.card_range]
    · exact hn24
    · intro i hi j hj e
      exact Function.iterate_injOn_Iio_minimalPeriod (by simpa [hmin] using hi)
        (by simpa [hmin] using hj) e
  ext x
  simp only [faceOf, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, -, rfl⟩
    exact ⟨k % n, Nat.mod_lt _ hn0, hper.iterate_mod_apply k⟩
  · rintro ⟨k, hk2, rfl⟩
    exact ⟨k, by omega, rfl⟩

variable (P)

/-- **The code of a nice admissible diagram.**  Two crossing families of curves on a connected
compact Riemann surface, nice and admissible for one basepoint off them, have an admissible
code with bigon and square faces. -/
theorem exists_isCellCode [CompactSpace S] [PreconnectedSpace S] {w : S} (hw : w ∈ P.off)
    (hn : P.IsNice {w})
    (hadm : Manifold3.IsAdmissibleDiagram univ (P.curve false) (P.curve true) {w}) :
    ∃ (m : ℕ) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (circ : Fin m × Bool → Fin g)
      (B : Finset (Fin m × ZMod 4)),
      IsCellCode (univ : Set S) (Function.uncurry (P.curve false))
          (Function.uncurry (P.curve true)) w edge circ B ∧
        HasBigonSquareFaces edge B ∧ IsAdmissibleCode edge B := by
  classical
  let e₀ : Fin (Nat.card P.Crossing) ≃ P.Crossing := (Finite.equivFin P.Crossing).symm
  let σ : Fin (Nat.card P.Crossing) × ZMod 4 ≃ P.Dart := e₀.prodCongr (Equiv.refl _)
  set edge := fun d => σ.symm (P.flipDart (σ d)) with hedge
  set circ := fun pb : Fin (Nat.card P.Crossing) × Bool => (P.frame (e₀ pb.1)).index pb.2
  set B := Finset.univ.filter fun d => P.IsMarked {w} (σ d) with hB
  have hσ : ∀ p j, σ (p, j) = (e₀ p, j) := fun _ _ => rfl
  have hσedge : ∀ d, σ (edge d) = P.flipDart (σ d) := fun d => σ.apply_symm_apply _
  have hnext : ∀ d, σ (faceNext edge d) = P.dartMap.next (σ d) := fun d => by
    show σ ((edge d).1, (edge d).2 - 1) = _
    rw [P.dartMap_next, ← hσedge]
    obtain ⟨p, j⟩ := edge d
    rfl
  let χ := fun p => (P.frame (e₀ p)).chart
  set c := fun p => CornerChart.onUniv (χ p) with hcdef
  have hc : ∀ p, Manifold3.IsCrossingChart univ (P.union false) (P.union true) ((e₀ p : S)) (c p) :=
    fun p => P.isCrossingChart_frame (e₀ p)
  have hcorner : ∀ d, cornerSet (c d.1) d.2 = P.quarter (σ d) := fun d => by
    rw [cornerSet, Cells.CurvePair.quarter]
    rfl
  have hsub : ∀ d y, cornerSet (c d.1) d.2 ⊆ P.regionOf y ↔
      P.cornerRegion (σ d) = P.regionOf y := fun d y => by
    rw [hcorner]
    refine ⟨fun h => P.cornerPoint_mem_regionOf_iff.1 (h (P.cornerPoint_mem_quarter _)),
      fun h => h ▸ P.quarter_subset_cornerRegion _⟩
  have hmarked : ∀ d, d ∈ B ↔ P.cornerRegion (σ d) = P.regionOf w := fun d => by
    rw [hB, Finset.mem_filter, Cells.CurvePair.IsMarked, disjoint_singleton_right, not_not]
    exact ⟨fun h => (connectedComponentIn_eq h.2), fun h =>
      ⟨Finset.mem_univ _, h ▸ mem_connectedComponentIn hw⟩⟩
  have hwoff : w ∈ (univ : Set S) \ (P.union false ∪ P.union true) := by
    obtain ⟨h1, h2⟩ := Bool.forall_bool.1 (P.mem_off_iff.1 hw)
    exact ⟨mem_univ _, fun h => h.elim h1 h2⟩
  refine ⟨_, edge, circ, B, ⟨fun p => (e₀ p : S), c, ⟨?_, fun y => ?_⟩, fun p => ?_, ?_, ?_,
    fun d => ?_, ⟨?_, fun d => ?_⟩, fun d hd => ?_, fun y hy hwy => ?_⟩, fun d hd => ?_,
    fun φ hφ hpos => ?_⟩
  · exact Subtype.val_injective.comp e₀.injective
  · simp only [range_uncurry_curve]
    exact ⟨fun ⟨p, hp⟩ => hp ▸ (e₀ p).2, fun h => ⟨e₀.symm ⟨y, h⟩, congrArg Subtype.val (e₀.apply_symm_apply _)⟩⟩
  · exact ⟨⟨_, (P.frame (e₀ p)).path_angle false⟩, ⟨_, (P.frame (e₀ p)).path_angle true⟩⟩
  · intro p
    simp only [range_uncurry_curve]
    exact hc p
  · exact LSP.areCoherentlyOriented_of_isPositive (fun p => (P.frame (e₀ p)).isPositive)
      fun p => (P.frame (e₀ p)).target_eq
  · obtain ⟨h, hcont, hbot, hside⟩ := P.exists_edgeStrip (σ d)
    have hfr : ∀ a : Fin _ × ZMod 4, ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
        P.edgePath (σ a) t = ((c a.1).symm (r * Complex.I ^ a.2.val) : S) := fun a => by
      have hR := (P.frame (σ a).1).radius_pos
      have hl := (P.len_spec (σ a)).1
      refine ⟨(P.frame (σ a).1).radius / P.len (σ a), div_pos hR hl, fun t ht => ?_⟩
      have h1 : P.len (σ a) * t < (P.frame (σ a).1).radius := by
        have := ht.2
        rw [lt_div_iff₀ hl] at this
        linarith
      exact ⟨_, ⟨div_pos (mul_pos hl ht.1) hR, (div_lt_one hR).2 h1⟩,
        (P.edgePath_frameAxis (σ a) ht.1.le h1).trans rfl⟩
    refine ⟨?_, fun he => ?_, h, hcont, ?_, ?_, fun t ht => ⟨?_, ?_⟩, ?_, ?_, fun s hs => ?_⟩
    · show σ.symm _ = d
      rw [hσedge, P.flipDart_flipDart, σ.symm_apply_apply]
    · exact P.dartMap.flip_ne (σ d) ((hσedge d).symm.trans (congrArg σ he))
    · rw [hbot 0 ⟨le_rfl, zero_le_one⟩, P.edgePath_zero]
      rfl
    · rw [hbot 1 ⟨zero_le_one, le_rfl⟩, P.edgePath_one, ← hσedge]
      rfl
    · simp only [range_uncurry_curve, hbot t (Ioo_subset_Icc_self ht)]
      have := P.edgePath_mem_union (σ d) t
      cases hf : P.family (σ d) <;> rw [hf] at this
      exacts [Or.inl this, Or.inr this]
    · rintro ⟨p, hp⟩
      rw [hbot t (Ioo_subset_Icc_self ht)] at hp
      refine P.edgePath_not_mem_crossings (σ d) ht ?_
      rw [← show (e₀ p : S) = P.edgePath (σ d) t from hp]
      exact (e₀ p).2
    · obtain ⟨ε, hε, hε'⟩ := hfr d
      refine ⟨min ε 1, lt_min hε one_pos, fun t ht => ?_⟩
      rw [hbot t ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩]
      exact hε' t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    · obtain ⟨ε, hε, hε'⟩ := hfr (edge d)
      refine ⟨min ε 1, lt_min hε one_pos, fun t ht => ?_⟩
      obtain ⟨r, hr, he⟩ := hε' (1 - t)
        ⟨by linarith [ht.2], by linarith [ht.1, min_le_left ε 1]⟩
      refine ⟨r, hr, ?_⟩
      rw [hbot t ⟨by linarith [ht.1, min_le_right ε 1], ht.2.le⟩, ← he, hσedge,
        P.edgePath_flipDart, sub_sub_cancel]
    · obtain ⟨h0, h1, hoff⟩ := hside s hs
      refine ⟨(hcorner d).symm ▸ h0, ?_, fun t ht => ⟨mem_univ _, ?_⟩⟩
      · rw [hcorner, hnext]
        exact h1
      · simp only [range_uncurry_curve]
        obtain ⟨h2, h3⟩ := Bool.forall_bool.1 (P.mem_off_iff.1 (hoff t ht))
        exact fun h => h.elim h2 h3
  · simp only [range_uncurry_curve]
    exact hwoff
  · simp only [range_uncurry_curve, region_eq_regionOf]
    rw [hsub]
    exact hmarked d
  · simp only [range_uncurry_curve, region_eq_regionOf]
    have hm : ¬ P.IsMarked {w} (σ d) := fun h => hd (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨-, -, -, hdisc, -⟩ := hn.pow_next_iff hm
    refine ⟨P.cornerPoint (σ d), (hsub d _).2 rfl, ?_⟩
    rw [range_uncurry_curve, range_uncurry_curve, region_eq_regionOf]
    exact hdisc
  · simp only [range_uncurry_curve, region_eq_regionOf] at hy hwy ⊢
    have hyoff : y ∈ P.off := by
      rw [P.mem_off_iff, Bool.forall_bool]
      exact ⟨fun h => hy.2 (Or.inl h), fun h => hy.2 (Or.inr h)⟩
    obtain ⟨e, he⟩ := hn.exists_corner hyoff (disjoint_singleton_right.2 hwy)
    exact ⟨σ.symm e, (hsub _ _).2 (by rw [σ.apply_symm_apply]; exact he)⟩
  · exact card_faceOf_eq hn σ hnext fun h => hd (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  -- admissibility
  obtain ⟨hface, hzero, hsum⟩ := hφ
  set ψ : P.Dart → ℤ := fun e => φ (σ.symm e)
  have hψface : P.dartMap.IsFaceConstant ψ := fun e => by
    show φ (σ.symm (P.dartMap.next e)) = φ (σ.symm e)
    rw [← hface (σ.symm e)]
    congr 1
    rw [σ.symm_apply_eq, hnext, σ.apply_symm_apply]
  have hψzero : ∀ e, P.IsMarked {w} e → ψ e = 0 := fun e he =>
    hzero _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [σ.apply_symm_apply]⟩)
  set f : S → ℤ := fun q =>
    if h : ∃ e, P.cornerRegion e = P.regionOf q then ψ h.choose else 0
  have hf : ∀ e q, P.cornerRegion e = P.regionOf q → f q = ψ e := fun e q he => by
    have hex : ∃ e, P.cornerRegion e = P.regionOf q := ⟨e, he⟩
    simp only [f, dif_pos hex]
    exact eq_of_cornerRegion_eq hn hψface hψzero (hex.choose_spec.trans he.symm)
  have hfval : ∀ d, φ d = f (P.cornerPoint (σ d)) := fun d => by
    rw [hf (σ d) _ rfl]
    show φ d = φ _
    rw [σ.symm_apply_apply]
  have hcs : Manifold3.circleSet (P.curve false) = P.union false ∧
      Manifold3.circleSet (P.curve true) = P.union true := ⟨rfl, rfl⟩
  have hreg : ∀ y, connectedComponentIn (univ \ (P.union false ∪ P.union true)) y = P.regionOf y :=
    region_eq_regionOf
  have hperiodic : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (P.curve false))
      (Manifold3.circleSet (P.curve true)) {w} f := by
    rw [hcs.1, hcs.2]
    refine ⟨fun x hx y hy => ?_, fun y hy => ?_, fun p hp cp hcp q hq => ?_⟩
    · rw [hreg] at hy
      have heq : P.regionOf y = P.regionOf x := (connectedComponentIn_eq hy).symm
      simp only [f, heq]
    · rw [mem_singleton_iff.1 hy]
      by_cases hex : ∃ e, P.cornerRegion e = P.regionOf w
      · simp only [f, dif_pos hex]
        refine hψzero _ ?_
        rw [Cells.CurvePair.IsMarked, hex.choose_spec, disjoint_singleton_right, not_not]
        exact mem_connectedComponentIn hw
      · simp only [f, dif_neg hex]
    · obtain ⟨pc, rfl⟩ : ∃ pc : P.Crossing, (pc : S) = p := ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨r, ε₁, ε₂, hr, -, h₁, h₂, hs, -⟩ := exists_hasSigns (p := pc) hcp
      have hval : ∀ j, f (q j) =
          φ (e₀.symm pc, CornerChart.quarterFlip ε₁ ε₂ j) := fun j => by
        rw [hfval]
        set e : P.Dart := (pc, CornerChart.quarterFlip ε₁ ε₂ j)
        have he : σ (e₀.symm pc, CornerChart.quarterFlip ε₁ ε₂ j) = e := by
          rw [hσ, e₀.apply_symm_apply]
        rw [he, hf e _ rfl, hf e]
        have h := (cornerSet_subset_iff hcp hr h₁ h₂ hs j (P.cornerPoint e)).2 rfl (hq j)
        rw [region_eq_regionOf] at h
        exact (connectedComponentIn_eq h)
      have hp0 := hsum (e₀.symm pc)
      simp only [hval, Finset.notMem_empty, if_false, sub_self] at hp0 ⊢
      rw [Manifold3.sum_neg_one_pow_mul_quarter]
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
        norm_num [CornerChart.quarterFlip] <;>
        (try simp only [show (4 : ZMod 4) = 0 from rfl, show (5 : ZMod 4) = 1 from rfl,
          show (-1 : ZMod 4) = 3 from rfl, show (-2 : ZMod 4) = 2 from rfl]) <;>
        linarith
  intro d
  rw [hfval]
  refine hadm f hperiodic (fun y hy => ?_) _ ?_
  · by_cases hex : ∃ e, P.cornerRegion e = P.regionOf y
    · simp only [f, dif_pos hex]
      exact hpos _
    · simp only [f, dif_neg hex, le_refl]
  · obtain ⟨h1, h2⟩ := Bool.forall_bool.1 (P.mem_off_iff.1 (P.cornerPoint_mem_off (σ d)))
    exact ⟨mem_univ _, fun h => h.elim h1 h2⟩

end FloerAnalysis.CodeCells

end
