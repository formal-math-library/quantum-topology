/-
The surfaces of parts of the tubes of a layering.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Parity

/-!
# Parts of tubes

A span picks a part of some of the tubes of a layering.  It is clean if at each height that is no
level at most one part ends, with a cell that misses the other parts.  This file describes the
surface of a span height by height.

## Main definitions

* `LowDimensionalTopology.Tower.Layering.IsSpan`, `LowDimensionalTopology.Tower.Layering.IsClean`.
* `LowDimensionalTopology.Tower.Layering.cap`: the horizontal piece at a height.
-/

open Set Jordan

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Every point lies at a height over a point of the plane. -/
theorem exists_atLevel (x : Space3) : ∃ t z, atLevel t z = x :=
  ⟨x 2, ⟨x 0, x 1⟩, by ext i; fin_cases i <;> simp [atLevel]⟩

/-- The copy of a point at a fixed height is continuous. -/
theorem continuous_atLevel_right (t : ℝ) : Continuous (atLevel t) :=
  continuous_atLevel.comp (Continuous.prodMk_right t)

/-- Membership at a height in the copy of a set at a height. -/
theorem atLevel_mem_image {s t : ℝ} {z : ℂ} {A : Set ℂ} :
    atLevel t z ∈ atLevel s '' A ↔ t = s ∧ z ∈ A := by
  refine ⟨fun ⟨w, hw, h⟩ => ?_, fun ⟨h, hz⟩ => ⟨z, hz, h ▸ rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := atLevel_injective h
  exact ⟨rfl, hw⟩

/-- Membership at a height in a tube. -/
theorem atLevel_mem_tubeSet {m : ℕ} {p : ℕ → ℝ →ᵃ[ℝ] ℂ} {a b t : ℝ} {z : ℂ} :
    atLevel t z ∈ tubeSet m p a b ↔ t ∈ Icc a b ∧ z ∈ Plane.chain (fun j => p j t) 0 m := by
  refine ⟨fun ⟨s, hs, w, hw, h⟩ => ?_, fun ⟨h, hz⟩ => ⟨t, h, z, hz, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := atLevel_injective h
  exact ⟨hs, hw⟩

/-- A tube is compact. -/
theorem isCompact_tubeSet (m : ℕ) (p : ℕ → ℝ →ᵃ[ℝ] ℂ) (a b : ℝ) :
    IsCompact (tubeSet m p a b) := by
  have h : tubeSet m p a b = ⋃ j ∈ Ico 0 m, (fun q : ℝ × ℝ =>
      atLevel q.1 ((1 - q.2) • p j q.1 + q.2 • p (j + 1) q.1)) '' Icc a b ×ˢ Icc 0 1 := by
    ext x
    simp only [tubeSet, mem_ofPred_eq, Plane.chain, mem_iUnion, mem_image, segment_eq_image,
      exists_prop, Prod.exists, mem_prod]
    constructor
    · rintro ⟨t, ht, z, ⟨j, hj, s, hs, rfl⟩, rfl⟩
      exact ⟨j, hj, t, s, ⟨ht, hs⟩, rfl⟩
    · rintro ⟨j, hj, t, s, ⟨ht, hs⟩, rfl⟩
      exact ⟨t, ht, _, ⟨j, hj, s, hs, rfl⟩, rfl⟩
  rw [h]
  refine (finite_Ico 0 m).isCompact_biUnion fun j _ => (isCompact_Icc.prod isCompact_Icc).image ?_
  have hp : ∀ i, Continuous (p i) := fun i => AffineMap.continuous_of_finiteDimensional _
  have := hp j
  have := hp (j + 1)
  exact continuous_atLevel.comp (continuous_fst.prodMk (by fun_prop))

/-- A moving polygon sweeps a connected set over connected heights. -/
theorem isPreconnected_sweep {m : ℕ} {p : ℕ → ℝ →ᵃ[ℝ] ℂ} {I : Set ℝ} (hI : IsPreconnected I)
    (hp : ∀ t ∈ I, Plane.IsSimple m fun j => p j t) :
    IsPreconnected {x | ∃ t ∈ I, ∃ z ∈ Plane.chain (fun j => p j t) 0 m, atLevel t z = x} := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp [isPreconnected_empty]
  have hvc : Continuous fun t => atLevel t (p 0 t) :=
    continuous_atLevel.comp
      (continuous_id.prodMk (AffineMap.continuous_of_finiteDimensional _))
  have hv : IsPreconnected ((fun t => atLevel t (p 0 t)) '' I) := hI.image _ hvc.continuousOn
  refine isPreconnected_of_forall (atLevel t₀ (p 0 t₀)) ?_
  rintro x ⟨t, ht, z, hz, rfl⟩
  refine ⟨atLevel t '' Plane.chain (fun j => p j t) 0 m ∪ (fun t => atLevel t (p 0 t)) '' I,
    ?_, .inr ⟨t₀, ht₀, rfl⟩, .inl ⟨z, hz, rfl⟩, ?_⟩
  · rintro y (⟨w, hw, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨t, ht, w, hw, rfl⟩
    · exact ⟨s, hs, _, (hp s hs).vertex_mem 0, rfl⟩
  · exact IsPreconnected.union (atLevel t (p 0 t)) ⟨_, (hp t ht).vertex_mem 0, rfl⟩
      ⟨t, ht, rfl⟩
      ((hp t ht).isJordanCurve.isPreconnected.image _
        (continuous_atLevel_right t).continuousOn) hv

namespace Layering

variable (D : Layering) {σ τ : Fin D.tubeCount → Option (ℝ × ℝ)} {e e' : Fin D.tubeCount}
  {q r : ℝ × ℝ} {t : ℝ} {z : ℂ}

/-- Each part lies in the gap of its tube and has a positive height. -/
def IsSpan (σ : Fin D.tubeCount → Option (ℝ × ℝ)) : Prop :=
  ∀ e, ∀ q ∈ σ e, D.level (D.gap e) ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ D.level (D.gap e + 1)

/-- The tubes whose parts start at a height. -/
def starts (σ : Fin D.tubeCount → Option (ℝ × ℝ)) (t : ℝ) : Finset (Fin D.tubeCount) := by
  classical
  exact Finset.univ.filter fun e => ∃ q ∈ σ e, q.1 = t

/-- The tubes whose parts stop at a height. -/
def stops (σ : Fin D.tubeCount → Option (ℝ × ℝ)) (t : ℝ) : Finset (Fin D.tubeCount) := by
  classical
  exact Finset.univ.filter fun e => ∃ q ∈ σ e, q.2 = t

/-- The horizontal piece at a height. -/
def cap (σ : Fin D.tubeCount → Option (ℝ × ℝ)) (t : ℝ) : Set ℂ :=
  levelFill (D.starts σ t) (D.stops σ t) fun e => D.polygon e t

/-- At a height that is no level at most one part ends, and the other parts there miss its cell. -/
def IsClean (σ : Fin D.tubeCount → Option (ℝ × ℝ)) : Prop :=
  ∀ t, (∀ i, D.level i ≠ t) → ∀ e, e ∈ D.starts σ t ∨ e ∈ D.stops σ t →
    (∀ e', e' ∈ D.starts σ t ∨ e' ∈ D.stops σ t → e' = e) ∧
      ∀ e', e' ≠ e → ∀ q ∈ σ e', t ∈ Icc q.1 q.2 →
        Disjoint (cell (D.polygon e t)) (D.polygon e' t)

@[simp]
theorem mem_starts : e ∈ D.starts σ t ↔ ∃ q ∈ σ e, q.1 = t := by
  classical
  simp [starts]

@[simp]
theorem mem_stops : e ∈ D.stops σ t ↔ ∃ q ∈ σ e, q.2 = t := by
  classical
  simp [stops]

variable {D}

/-- A height where a part ends belongs to the part. -/
theorem IsSpan.exists_mem_of_ends (hσ : D.IsSpan σ) (he : e ∈ D.starts σ t ∨ e ∈ D.stops σ t) :
    ∃ q ∈ σ e, t ∈ Icc q.1 q.2 ∧ (q.1 = t ∨ q.2 = t) := by
  rcases he with he | he
  · obtain ⟨q, hq, h⟩ := D.mem_starts.1 he
    exact ⟨q, hq, ⟨h.le, h ▸ (hσ e q hq).2.1.le⟩, .inl h⟩
  · obtain ⟨q, hq, h⟩ := D.mem_stops.1 he
    exact ⟨q, hq, ⟨h ▸ (hσ e q hq).2.1.le, h.ge⟩, .inr h⟩

/-- A part lies in its gap. -/
theorem IsSpan.mem_gap (hσ : D.IsSpan σ) (hq : q ∈ σ e) (ht : t ∈ Icc q.1 q.2) :
    t ∈ Icc (D.level (D.gap e)) (D.level (D.gap e + 1)) :=
  ⟨(hσ e q hq).1.trans ht.1, ht.2.trans (hσ e q hq).2.2⟩

/-- Two parts at a height that is no level are in one gap. -/
theorem gap_eq_of_mem (ht : t ∈ Icc (D.level (D.gap e)) (D.level (D.gap e + 1)))
    (ht' : t ∈ Icc (D.level (D.gap e')) (D.level (D.gap e' + 1))) (hlev : ∀ i, D.level i ≠ t) :
    D.gap e = D.gap e' := by
  have h₁ := D.strictMono_level.lt_iff_lt.1 ((ht.1.lt_of_ne (hlev _)).trans_le ht'.2)
  have h₂ := D.strictMono_level.lt_iff_lt.1 ((ht'.1.lt_of_ne (hlev _)).trans_le ht.2)
  exact Fin.ext (by omega)

/-- The polygons of two parts at a height that is no level are disjoint. -/
theorem IsSpan.disjoint_polygon (hσ : D.IsSpan σ) (hlev : ∀ i, D.level i ≠ t) (hne : e ≠ e')
    (hq : q ∈ σ e) (ht : t ∈ Icc q.1 q.2) (hr : r ∈ σ e') (ht' : t ∈ Icc r.1 r.2) :
    Disjoint (D.polygon e t) (D.polygon e' t) :=
  D.disjoint e e' hne (gap_eq_of_mem (hσ.mem_gap hq ht) (hσ.mem_gap hr ht') hlev) t
    (hσ.mem_gap hq ht)

/-- The polygon of a tube in its gap is a Jordan curve. -/
theorem isJordanCurve_polygon (ht : t ∈ Icc (D.level (D.gap e)) (D.level (D.gap e + 1))) :
    IsJordanCurve (D.polygon e t) :=
  (D.isSimple e t ht).isJordanCurve

/-- The polygons are compact. -/
theorem isCompact_polygon : IsCompact (D.polygon e t) :=
  Plane.isCompact_chain

/-- The surface of a span. -/
theorem body_eq : D.body σ = (⋃ e, ⋃ q ∈ σ e, tubeSet (D.cornerCount e) (D.corner e) q.1 q.2) ∪
    ⋃ t : ℝ, atLevel t '' D.cap σ t := by
  classical
  simp only [body, cap, starts, stops]

/-- The surface of a span at a height. -/
theorem atLevel_mem_body : atLevel t z ∈ D.body σ ↔
    (∃ e, ∃ q ∈ σ e, t ∈ Icc q.1 q.2 ∧ z ∈ D.polygon e t) ∨ z ∈ D.cap σ t := by
  simp only [body_eq, mem_union, mem_iUnion, atLevel_mem_tubeSet, atLevel_mem_image, exists_prop,
    exists_eq_left']
  rfl

/-- A height without ends has no horizontal piece. -/
theorem cap_eq_empty (h : ∀ e, e ∉ D.starts σ t ∧ e ∉ D.stops σ t) : D.cap σ t = ∅ := by
  rw [cap, Finset.eq_empty_of_forall_notMem fun e => (h e).1,
    Finset.eq_empty_of_forall_notMem fun e => (h e).2, levelFill_empty]

/-- A height with one end has a cell. -/
theorem cap_eq_cell (hσ : D.IsSpan σ) (he : e ∈ D.starts σ t ∨ e ∈ D.stops σ t)
    (huniq : ∀ e', e' ∈ D.starts σ t ∨ e' ∈ D.stops σ t → e' = e) :
    D.cap σ t = cell (D.polygon e t) := by
  classical
  obtain ⟨q, hq, ht, -⟩ := hσ.exists_mem_of_ends he
  have hJ : IsJordanCurve (D.polygon e t) := isJordanCurve_polygon (hσ.mem_gap hq ht)
  have hnot : ¬ (e ∈ D.starts σ t ∧ e ∈ D.stops σ t) := by
    rintro ⟨h₁, h₂⟩
    obtain ⟨a, ha, rfl⟩ := D.mem_starts.1 h₁
    obtain ⟨b, hb, h⟩ := D.mem_stops.1 h₂
    obtain rfl := Option.mem_unique ha hb
    exact (hσ e a ha).2.1.ne h.symm
  rcases he with he | he
  · rw [cap, Finset.eq_singleton_iff_unique_mem.2 ⟨he, fun e' h => huniq e' (.inl h)⟩,
      Finset.eq_empty_of_forall_notMem fun e' h => hnot ⟨he, huniq e' (.inr h) ▸ h⟩,
      levelFill_singleton (J := fun e => D.polygon e t) hJ]
  · rw [cap, levelFill_comm,
      Finset.eq_singleton_iff_unique_mem.2 ⟨he, fun e' h => huniq e' (.inr h)⟩,
      Finset.eq_empty_of_forall_notMem fun e' h => hnot ⟨huniq e' (.inl h) ▸ h, he⟩,
      levelFill_singleton (J := fun e => D.polygon e t) hJ]

/-- A horizontal piece is compact. -/
theorem isCompact_cap : IsCompact (D.cap σ t) := by
  classical
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure (Bornology.IsBounded.closure ?_)
  exact ((isBounded_oddInside fun i _ => isCompact_polygon).union
    (isBounded_oddInside fun i _ => isCompact_polygon)).subset
      (sdiff_subset.trans symmDiff_le_sup)

/-- The parts end at finitely many heights. -/
theorem finite_ends : {t | ∃ e, e ∈ D.starts σ t ∨ e ∈ D.stops σ t}.Finite := by
  refine ((finite_range fun e => ((σ e).getD 0).1).union
    (finite_range fun e => ((σ e).getD 0).2)).subset ?_
  rintro t ⟨e, h | h⟩
  · obtain ⟨q, hq, rfl⟩ := D.mem_starts.1 h
    exact .inl ⟨e, by simp [Option.mem_def.1 hq]⟩
  · obtain ⟨q, hq, rfl⟩ := D.mem_stops.1 h
    exact .inr ⟨e, by simp [Option.mem_def.1 hq]⟩

/-- The tubes of a span other than one of them, with the horizontal pieces off some heights, make a
compact set. -/
theorem isCompact_rest (P : Fin D.tubeCount → Prop) (S : Set ℝ) :
    IsCompact ((⋃ e, ⋃ (_ : P e), ⋃ q ∈ σ e, tubeSet (D.cornerCount e) (D.corner e) q.1 q.2) ∪
      ⋃ t, ⋃ (_ : t ∈ S), atLevel t '' D.cap σ t) := by
  refine IsCompact.union (isCompact_iUnion fun e => ?_) ?_
  · by_cases he : P e
    · rcases h : σ e with _ | q
      · simp
      · simpa [he] using isCompact_tubeSet _ _ q.1 q.2
    · simp [he]
  · have h : (⋃ t, ⋃ (_ : t ∈ S), atLevel t '' D.cap σ t) =
        ⋃ t ∈ S ∩ {t | ∃ e, e ∈ D.starts σ t ∨ e ∈ D.stops σ t}, atLevel t '' D.cap σ t := by
      ext x
      simp only [mem_iUnion, mem_image, mem_inter_iff, mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨t, ht, z, hz, rfl⟩
        refine ⟨t, ⟨ht, ?_⟩, z, hz, rfl⟩
        by_contra hne
        push Not at hne
        rw [cap_eq_empty hne] at hz
        exact hz
      · rintro ⟨t, ⟨ht, -⟩, hx⟩
        exact ⟨t, ht, hx⟩
    rw [h]
    exact (finite_ends.subset inter_subset_right).isCompact_biUnion fun t _ =>
      isCompact_cap.image (continuous_atLevel_right t)

/-- At a clean height that is no level, the horizontal piece is one cell, which misses the other
parts. -/
theorem IsClean.disjoint_cap (hc : D.IsClean σ) (hσ : D.IsSpan σ) (hlev : ∀ i, D.level i ≠ t)
    (hq : q ∈ σ e') (ht : t ∈ Icc q.1 q.2) (hne : e' ∉ D.starts σ t ∧ e' ∉ D.stops σ t) :
    Disjoint (D.cap σ t) (D.polygon e' t) := by
  by_cases h : ∀ e, e ∉ D.starts σ t ∧ e ∉ D.stops σ t
  · rw [cap_eq_empty h]
    exact disjoint_bot_left
  · simp only [not_forall, not_and_or, not_not] at h
    obtain ⟨e, he⟩ := h
    obtain ⟨huniq, hdis⟩ := hc t hlev e he
    rw [cap_eq_cell hσ he huniq]
    exact hdis e' (fun h => he.elim (h ▸ hne.1) (h ▸ hne.2)) q hq ht

end Layering

end LowDimensionalTopology.Tower
