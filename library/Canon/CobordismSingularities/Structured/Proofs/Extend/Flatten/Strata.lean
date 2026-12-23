import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Correction.Laws
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.DeepCoord
import Canon.CobordismSingularities.Structured.Proofs.Extend.PushBand

/-!
# The strata after a step of flattening

The strata of codimension at most `i₀` get the values of the corrected strata and are pushed at
the radial coordinate of codimension `i₀ + 1`, where their collar grows by the depth.

## Main definitions

* `CobordismSingularities.Extend.flatStrata p i₀ A W d`: the strata after the step.

## Main results

* `CobordismSingularities.Extend.isBundleStratum_flatStrata`: they are strata.
* `CobordismSingularities.Extend.mem_image_fst_flatStrata`: their vectors.
* `CobordismSingularities.Extend.exists_isCollared_flatStrata`: the grown collar.
* `CobordismSingularities.Extend.image_proj_flatStrata`: the labels are unchanged.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ}

section Band

variable {X : StructuredShape n k} {p : X.Tuple m K l} {i : Fin k} {j : Fin ((i : ℕ) + 1)}
  {β : Fin m}

/-- A product with a half-line is the same at every radial coordinate. -/
theorem mem_coneGraph_iff_setPt {z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l} :
    z ∈ X.coneGraph i j (p.strata i.succ β) (p.walls i j β) ↔
      0 ≤ z.1.1.1 (radialCoord k i) ∧ (((setPt (radialCoord k i) 0 z.1.1, z.1.2), z.2) :
        X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l) ∈
          X.coneGraph i j (p.strata i.succ β) (p.walls i j β) := by
  constructor
  · rintro ⟨zS, hS, zE, hE, y, hy, a, b, ha, hb, e1, e2, e3⟩
    obtain ⟨-, -, hy1, -⟩ := wallFun_proj (mem_walls_iff.1 hy).1
    rw [(mem_walls_iff.1 hy).2] at hy1
    have hz : z.1.1.1 = Pi.single (radialCoord k i) a + y.1 := congrArg Prod.fst e1
    refine ⟨by simp [hz, hy1, ha], zS, hS, zE, hE, y, hy, 0, b, le_rfl, hb, ?_, e2, e3⟩
    refine Prod.ext ?_ (congrArg Prod.snd e1 :)
    show update z.1.1.1 (radialCoord k i) 0 = _
    rw [hz, single_add_eq_update hy1, update_idem, single_add_eq_update hy1]
  · rintro ⟨h0, zS, hS, zE, hE, y, hy, a, b, -, hb, e1, e2, e3⟩
    obtain ⟨-, -, hy1, -⟩ := wallFun_proj (mem_walls_iff.1 hy).1
    rw [(mem_walls_iff.1 hy).2] at hy1
    refine ⟨zS, hS, zE, hE, y, hy, z.1.1.1 (radialCoord k i), b, h0, hb,
      Prod.ext ?_ (congrArg Prod.snd e1 :), e2, e3⟩
    have he : update z.1.1.1 (radialCoord k i) 0 = Pi.single (radialCoord k i) a + y.1 :=
      congrArg Prod.fst e1
    rw [single_add_eq_update hy1] at he ⊢
    simpa [update_idem, update_eq_self] using
      congrArg (update · (radialCoord k i) (z.1.1.1 (radialCoord k i))) he

variable (p i j β)

/-- A collared stratum has an exact band at the wall. -/
theorem exists_isExactBand_strata :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      IsExactBand (radialCoord k i) ε (p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β) := by
  obtain ⟨ε, hc, hpos, hcol⟩ := p.2.2.2.2.1 i j β
  refine ⟨ε, hc, hpos, fun z hlt => ?_⟩
  by_cases hb : z.1.1.2 ∈ boxFamily p.intervals
  swap
  · exact ⟨fun h => absurd (p.subset_box _ β h) hb, fun h => absurd (p.subset_box _ β h.2) hb⟩
  rw [hcol z hlt, mem_coneGraph_iff_setPt, hcol _ (by simpa using hpos _ hb)]

end Band

variable {X : SingularityShape n k} {p : X.toStructured.Tuple m K l} {i₀ : Fin k} {A W : ℝ}
  {d : ExtSimplex l → ℝ}

variable (p i₀ A W d) in
/-- The strata after the step: up to the codimension `i₀` corrected and pushed. -/
def flatStrata (j : Fin (k + 1)) (β : Fin m) : Set (X.toStructured.Graph j l) :=
  if h : (j : ℕ) ≤ i₀ then
    pushBand (radialCoord k i₀) W d (correctedStrata p i₀ A W d ⟨j, Nat.lt_succ_of_le h⟩ β)
  else p.strata j β

/-- A pushed stratum. -/
theorem flatStrata_castLE (j : Fin ((i₀ : ℕ) + 1)) (β : Fin m) :
    flatStrata p i₀ A W d (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β =
      pushBand (radialCoord k i₀) W d (correctedStrata p i₀ A W d j β) :=
  dif_pos (Nat.le_of_lt_succ j.isLt)

/-- The deeper strata stay. -/
theorem flatStrata_of_lt {j : Fin (k + 1)} (h : (i₀ : ℕ) < j) (β : Fin m) :
    flatStrata p i₀ A W d j β = p.strata j β :=
  dif_neg (not_le.2 h)

/-- The pushed coordinate is one of the corners of the strata that are pushed. -/
theorem radialCoord_lt (j : Fin ((i₀ : ℕ) + 1)) : radialCoord k i₀ < k - (j : ℕ) := by
  have := j.isLt
  have := i₀.isLt
  simp only [radialCoord]
  omega

variable (h : IsCorrectable p i₀ A W d)

include h in
/-- The corrected strata have exact bands at the pushed wall. -/
theorem exists_isExactBand_corrected (j : Fin ((i₀ : ℕ) + 1)) (β : Fin m) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      IsExactBand (radialCoord k i₀) ε (correctedStrata p i₀ A W d j β) := by
  obtain ⟨ε₁, hc, hpos, hband⟩ := exists_isExactBand_strata p i₀ j β
  obtain ⟨ε, hc', hpos', hband', -⟩ := exists_isExactBand_correctedStrata h hc hpos hband
  exact ⟨ε, hc', hpos', hband'⟩

include h in
/-- **The strata after the step are strata.** -/
theorem isBundleStratum_flatStrata (j : Fin (k + 1)) :
    IsBundleStratum (k - (j : ℕ)) p.intervals fun β => flatStrata p i₀ A W d j β := by
  by_cases hj : (j : ℕ) ≤ i₀
  · simp only [flatStrata, dif_pos hj]
    exact isBundleStratum_pushBand
      (isBundleStratum_correctedStrata h ⟨j, Nat.lt_succ_of_le hj⟩)
      (radialCoord_lt ⟨j, Nat.lt_succ_of_le hj⟩) h.depth
      fun β => exists_isExactBand_corrected h ⟨j, Nat.lt_succ_of_le hj⟩ β
  · simp only [flatStrata, dif_neg hj]
    exact p.2.1 j

/-- The strata after the step keep to their coordinates. -/
theorem flatStrata_eq_zero {j : Fin (k + 1)} {β : Fin m} {z : X.toStructured.Graph j l}
    (hz : z ∈ flatStrata p i₀ A W d j β) {c : ℕ} (hc : c ∉ stratumCoords k (j : ℕ)) :
    z.1.1.1 c = 0 ∧ z.1.2.1 c = 0 := by
  by_cases hj : (j : ℕ) ≤ i₀
  · rw [flatStrata, dif_pos hj] at hz
    obtain ⟨-, ⟨z', hz', he⟩, -⟩ := hz
    have hne : c ≠ radialCoord k i₀ := fun e =>
      hc (e ▸ Or.inl (radialCoord_lt ⟨j, Nat.lt_succ_of_le hj⟩))
    obtain ⟨h1, h2⟩ := p.2.2.1 j β z' hz' c hc
    rw [he] at h1 h2
    exact ⟨(setPt_of_ne hne _ _).symm.trans h1, (update_of_ne hne _ _).symm.trans h2⟩
  · rw [flatStrata, dif_neg hj] at hz
    exact p.2.2.1 j β z hz c hc

include h in
/-- **The vectors of a pushed stratum** are those pushed to vectors of the stratum. -/
theorem mem_image_fst_flatStrata {j : Fin ((i₀ : ℕ) + 1)} {β : Fin m} {y : FamilyVector n l} :
    y ∈ Prod.fst '' flatStrata p i₀ A W d (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β ↔
      0 ≤ y.1.1 (radialCoord k i₀) ∧ movePush (radialCoord k i₀) W d y ∈ cornerVectors p j β := by
  rw [flatStrata_castLE, ← image_fst_correctedStrata h]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz.1, _, hz.2, rfl⟩
  · rintro ⟨h0, z, hz, he⟩
    exact ⟨(y, z.2), ⟨h0, show (_, z.2) ∈ _ by rw [← he]; exact hz⟩, rfl⟩

include h in
/-- The labels of a pushed stratum are those of the points to which they are pushed. -/
theorem proj_eq_flatStrata {j : Fin ((i₀ : ℕ) + 1)} {β : Fin m}
    {z z' : X.toStructured.Graph (j.castLE (Nat.succ_le_succ i₀.isLt.le)) l}
    (hz : z ∈ flatStrata p i₀ A W d (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β)
    (hz' : z' ∈ p.strata (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β)
    (he : (movePush (radialCoord k i₀) W d z.1).1 = z'.1.1) : z.2.proj = z'.2.proj := by
  rw [flatStrata_castLE] at hz
  exact proj_eq_of_mem_correctedStrata (z := (movePush (radialCoord k i₀) W d z.1, z.2)) h hz.2
    hz' he

include h in
/-- **The step keeps the sets of labels.** -/
theorem image_proj_flatStrata (j : Fin (k + 1)) (β : Fin m) :
    (fun z : X.toStructured.Graph j l => z.2.proj) '' flatStrata p i₀ A W d j β =
      (fun z : X.toStructured.Graph j l => z.2.proj) '' p.strata j β := by
  by_cases hj : (j : ℕ) ≤ i₀
  swap
  · rw [flatStrata, dif_neg hj]
  have hW := h.depth.pos
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [flatStrata, dif_pos hj] at hz
    exact ⟨_, hz.2.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hd0, -⟩ := h.depth.mem z.1.1.2.2
    have h0 : 0 ≤ z.1.1.1 (radialCoord k i₀) :=
      nonneg_of_mem_strata hz (radialCoord_lt ⟨j, Nat.lt_succ_of_le hj⟩)
    set u := z.1.1.1 (radialCoord k i₀) with hu
    obtain ⟨a, ha, hpush⟩ : ∃ a, 0 ≤ a ∧ push W (d z.1.1.2.2) a = u := by
      rcases h0.eq_or_lt with h1 | h1
      · exact ⟨0, le_rfl, by rw [push_eq_zero hW (h.depth.le_three _) hd0, ← h1]⟩
      · have h2 := lt_pushInv hW hd0 (h.depth.le_three _) h1
        exact ⟨_, hd0.trans h2.le, by rw [push_of_le hd0 h2.le, pushLine_pushInv hW hd0]⟩
    let y : FamilyVector n l := (setPt (radialCoord k i₀) a z.1.1,
      (update z.1.2.1 (radialCoord k i₀)
        ((pushRate W (d z.1.1.2.2) a)⁻¹ * z.1.2.1 (radialCoord k i₀)), z.1.2.2))
    have hy : movePush (radialCoord k i₀) W d y = z.1 := by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · show setPt _ (push W _ _) (setPt _ a z.1.1) = _
        rw [setPt_setPt, setPt_apply, setPt_snd, hpush, hu, setPt_self]
      · show update (update z.1.2.1 _ _) _ _ = _
        simp only [y, setPt_snd, setPt_apply, update_self, update_idem]
        rw [mul_inv_cancel_left₀ (one_pos.trans_le (one_le_pushRate hW hd0 _)).ne', update_eq_self]
    obtain ⟨w, hw, hwy⟩ := (mem_image_fst_flatStrata h (j := ⟨j, Nat.lt_succ_of_le hj⟩) (β := β)
      (y := y)).2 ⟨by simpa [y] using ha, ⟨z, hz, hy.symm⟩⟩
    refine ⟨w, hw, proj_eq_flatStrata h (j := ⟨j, Nat.lt_succ_of_le hj⟩) hw hz ?_⟩
    rw [hwy, hy]

include h in
/-- **The collar at the pushed wall grows by the depth.** -/
theorem exists_isCollared_flatStrata (j : Fin ((i₀ : ℕ) + 1)) (β : Fin m) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      X.toStructured.IsCollared i₀ j (fun t => min (d t.2 + ε t) (3 * W))
        (p.strata i₀.succ β)
        (flatStrata p i₀ A W d (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β) (p.walls i₀ j β) := by
  obtain ⟨εc, hcc, hcpos, hcol⟩ := p.2.2.2.2.1 i₀ j β
  obtain ⟨ε₁, hc₁, hpos₁, hband⟩ := exists_isExactBand_strata p i₀ j β
  obtain ⟨ε₂, hc₂, hpos₂, hband', hiff⟩ :=
    exists_isExactBand_correctedStrata h hc₁ hpos₁ hband
  refine ⟨fun t => min (εc t) (ε₂ t), hcc.inf hc₂, fun t ht => lt_min (hcpos t ht) (hpos₂ t ht),
    fun z hlt => ?_⟩
  by_cases hb : z.1.1.2 ∈ boxFamily p.intervals
  swap
  · refine ⟨fun hz => absurd ((isBundleStratum_flatStrata h _).subset_box β hz) hb, fun hz => ?_⟩
    obtain ⟨zS, hS, _, _, _, _, _, _, _, _, e1, _⟩ := hz
    rw [show z.1.1.2 = zS.1.1.2 from (congrArg Prod.snd e1 :)] at hb
    exact absurd (p.subset_box _ β hS) hb
  obtain ⟨h1, h3⟩ := lt_min_iff.1 hlt
  have hd0 := (h.depth.mem z.1.1.2.2).1
  rw [flatStrata_castLE, mem_pushBand_iff_of_lt h.depth hband' (hpos₂ _ hb) h3.le
    (h1.trans_le (by linarith [min_le_right (εc z.1.1.2) (ε₂ z.1.1.2)])),
    hiff _ (by simpa using hpos₂ _ hb), hcol _ (by simpa using hcpos _ hb)]
  exact mem_coneGraph_iff_setPt.symm

include h in
/-- At depth zero the strata are kept. -/
theorem flatStrata_of_depth_eq_zero (hd : ∀ s, d s = 0) (j : Fin (k + 1)) (β : Fin m) :
    flatStrata p i₀ A W d j β = p.strata j β := by
  by_cases hj : (j : ℕ) ≤ i₀
  · rw [flatStrata, dif_pos hj, pushBand_of_depth_eq_zero hd,
      correctedStrata_of_depth_eq_zero h hd]
    · rfl
    · intro z hz
      rw [correctedStrata_of_depth_eq_zero h hd] at hz
      exact nonneg_of_mem_strata hz (radialCoord_lt ⟨j, Nat.lt_succ_of_le hj⟩)
  · rw [flatStrata, dif_neg hj]

include h in
/-- The strata after the step commute with the maps of simplices. -/
theorem flatStrata_spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) (j : Fin (k + 1))
    (β : Fin m) :
    flatStrata (p.spatial f) i₀ A W (fun s => d (ExtSimplex.map f s)) j β =
      GraphInf.map f ⁻¹' flatStrata p i₀ A W d j β := by
  by_cases hj : (j : ℕ) ≤ i₀
  · simp only [flatStrata, dif_pos hj, correctedStrata_spatial h f]
    exact pushBand_preimage_map _ _ _ _ _
  · simp only [flatStrata, dif_neg hj]
    rfl

end CobordismSingularities.Extend
