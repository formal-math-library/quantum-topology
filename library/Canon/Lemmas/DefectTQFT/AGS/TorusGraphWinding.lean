import Canon.Lemmas.DefectTQFT.AGS.HandleWinding
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# The loops of a graph embedded in a surface are not contractible

An annulus round the loop of the second handle of the punctured torus is crossed once by the loop
of the first.  The map to the circle that turns once across it is `1` outside a compact set, so it
extends from an open embedded copy to every Hausdorff space around it.  The mirror symmetry of
the surface gives the same for the loop of the second handle.

## Main results

* `DefectTQFT.AGS.exists_crossing_maps`: for an open embedding of the surface of the standard
  pattern of genus one two maps of the whole space to the circle: on one the first loop is not
  null-homotopic and the second is, on the other the second is not.
-/

open Set Topology

noncomputable section

namespace DefectTQFT.AGS

/-- The size of the square round the middle of the second handle through a point. -/
def squareSize (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max |q 0 - 5 / 2| |q 1 + 1 / 2|

/-- The fraction of a turn at a point, rising across the annulus between two squares. -/
def squareTurn (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max 0 (min 1 ((squareSize q - 4 / 5) / (2 / 5)))

theorem continuous_squareTurn : Continuous squareTurn := by
  unfold squareTurn squareSize
  fun_prop

theorem exp_squareTurn_eq_one {q : EuclideanSpace ℝ (Fin 2)}
    (h : squareSize q ≤ 4 / 5 ∨ 6 / 5 ≤ squareSize q) :
    Circle.exp (2 * Real.pi * squareTurn q) = 1 := by
  rcases h with h | h
  · rw [squareTurn, max_eq_left ((min_le_right _ _).trans (by linarith))]
    simp
  · rw [squareTurn, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one, Circle.exp_two_pi]

/-- The map of the surface to the circle: the turn across the annulus, but `1` on the band of the
first handle below the strip. -/
def crossingFun (m : GluingPattern.Carrier.{0} (standardPattern 1)) : Circle :=
  haveI := Classical.propDecidable (m.down.1.2 = m.down.1.1 1 ∧ m.down.1.1 1 < 0)
  if m.down.1.2 = m.down.1.1 1 ∧ m.down.1.1 1 < 0 then 1
  else Circle.exp (2 * Real.pi * squareTurn m.down.1.1)

theorem band_zero_abscissa {q : EuclideanSpace ℝ (Fin 2)}
    (h : q ∈ GluingPattern.markedInterval.band (standardPattern 1) (0 : Fin (2 * 1))) :
    (-1 ≤ q 1 → q 0 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∨ q 0 ∈ Ioo (9 / 4 : ℝ) (11 / 4)) := by
  intro hq
  obtain ⟨⟨ha, hb⟩, -⟩ := toEquiv_standardPattern_one
  rcases h.2 with ⟨-, h | h⟩ | ⟨h, -⟩
  · rw [ha] at h
    exact Or.inl ⟨by have := h.1; norm_num at this; linarith,
      by have := h.2; norm_num at this; linarith⟩
  · rw [hb] at h
    exact Or.inr ⟨by have := h.1; norm_num at this; linarith,
      by have := h.2; norm_num at this; linarith⟩
  · linarith

theorem band_one_abscissa {q : EuclideanSpace ℝ (Fin 2)}
    (h : q ∈ GluingPattern.markedInterval.band (standardPattern 1) (1 : Fin (2 * 1))) :
    (-1 ≤ q 1 → q 0 ∈ Ioo (5 / 4 : ℝ) (7 / 4) ∨ q 0 ∈ Ioo (13 / 4 : ℝ) (15 / 4)) := by
  intro hq
  obtain ⟨-, ha, hb⟩ := toEquiv_standardPattern_one
  rcases h.2 with ⟨-, h | h⟩ | ⟨h, -⟩
  · rw [ha] at h
    exact Or.inl ⟨by have := h.1; norm_num at this; linarith,
      by have := h.2; norm_num at this; linarith⟩
  · rw [hb] at h
    exact Or.inr ⟨by have := h.1; norm_num at this; linarith,
      by have := h.2; norm_num at this; linarith⟩
  · linarith

theorem continuous_crossingFun : Continuous crossingFun := by
  classical
  have hp : Continuous fun m : GluingPattern.Carrier.{0} (standardPattern 1) => m.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  have h0 : Continuous fun m : GluingPattern.Carrier.{0} (standardPattern 1) => m.down.1.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp hp)
  have h1 : Continuous fun m : GluingPattern.Carrier.{0} (standardPattern 1) => m.down.1.1 1 :=
    (PiLp.continuous_apply 2 _ 1).comp (continuous_fst.comp hp)
  have hz : Continuous fun m : GluingPattern.Carrier.{0} (standardPattern 1) => m.down.1.2 :=
    continuous_snd.comp hp
  have he : Continuous fun m : GluingPattern.Carrier.{0} (standardPattern 1) =>
      Circle.exp (2 * Real.pi * squareTurn m.down.1.1) :=
    Circle.exp.continuous.comp (continuous_const.mul
      (continuous_squareTurn.comp (continuous_fst.comp hp)))
  refine Continuous.congr (f := fun m : GluingPattern.Carrier.{0} (standardPattern 1) =>
    if m.down.1.2 = m.down.1.1 1 ∧ m.down.1.1 1 < 0 then 1
    else Circle.exp (2 * Real.pi * squareTurn m.down.1.1))
    (Continuous.if (fun m hm => ?_) continuous_const he) fun m => by
      unfold crossingFun
      congr 1
  symm
  set A := {m : GluingPattern.Carrier.{0} (standardPattern 1) |
      m.down.1.2 = m.down.1.1 1 ∧ m.down.1.1 1 < 0}
  -- off the line `y = 0` the two conditions are open
  have hcl : closure A ⊆ {m | m.down.1.2 = m.down.1.1 1 ∧ m.down.1.1 1 ≤ 0} :=
    closure_minimal (fun x hx => ⟨hx.1, hx.2.le⟩)
      ((isClosed_eq hz h1).inter (isClosed_le h1 continuous_const))
  obtain ⟨hzy, hy⟩ := hcl (frontier_subset_closure hm)
  rcases hy.lt_or_eq with hy | hy
  · -- a point of the first band below the strip is inner
    refine absurd ?_ hm.2
    rw [mem_interior]
    refine ⟨{x | x.down.1.1 1 < 0 ∧ x.down.1.2 - (3 / 2) * x.down.1.1 1 > 0}, fun x hx => ?_,
      (isOpen_lt h1 continuous_const).inter (isOpen_lt continuous_const
        (hz.sub (continuous_const.mul h1))), hy, by rw [hzy]; linarith⟩
    rcases x.down.2 with ⟨h, -, -⟩ | ⟨i, -, hi⟩
    · linarith [hx.1]
    · rw [min_eq_left hx.1.le] at hi
      fin_cases i
      · exact ⟨by simpa using hi, hx.1⟩
      · have := hx.2
        have := hx.1
        norm_num at hi
        linarith
  · -- on the line `y = 0` only the feet of the first band are limits
    rcases m.down.2 with ⟨h, -, -⟩ | ⟨i, hi, -⟩
    · linarith
    fin_cases i
    · refine exp_squareTurn_eq_one ?_
      unfold squareSize
      rw [hy]
      rcases band_zero_abscissa hi (by linarith) with h | h
      · refine Or.inr (le_max_of_le_left ?_)
        rw [abs_of_nonpos (by linarith [h.2])]
        linarith [h.2]
      · refine Or.inl (max_le ?_ (by norm_num))
        rw [abs_le]
        constructor <;> linarith [h.1, h.2]
    · exfalso
      have hU : {x : GluingPattern.Carrier.{0} (standardPattern 1) |
          -1 < x.down.1.1 1 ∧ (x.down.1.1 0 ∈ Ioo (5 / 4 : ℝ) (7 / 4) ∨
            x.down.1.1 0 ∈ Ioo (13 / 4 : ℝ) (15 / 4))} ∈ 𝓝 m :=
        ((isOpen_lt continuous_const h1).inter ((isOpen_Ioo.preimage h0).union
          (isOpen_Ioo.preimage h0))).mem_nhds
          ⟨show -1 < m.down.1.1 1 by linarith, band_one_abscissa hi (by linarith)⟩
      obtain ⟨x, ⟨hx1, hx⟩, hxz, hx0⟩ :=
        mem_closure_iff_nhds.1 (frontier_subset_closure hm) _ hU
      rcases x.down.2 with ⟨h, -, -⟩ | ⟨j, hj, hjz⟩
      · linarith
      rw [min_eq_left hx0.le, hxz] at hjz
      fin_cases j
      · rcases band_zero_abscissa hj hx1.le with h' | h' <;> rcases hx with h'' | h'' <;>
          linarith [h'.1, h'.2, h''.1, h''.2]
      · norm_num at hjz
        linarith

theorem mem_sheetSet_one {q : EuclideanSpace ℝ (Fin 2)}
    (h : squareSize q ∈ Icc (4 / 5 : ℝ) (6 / 5)) :
    q ∈ sheetSet (standardPattern 1) (1 : Fin (2 * 1)) := by
  obtain ⟨-, ha, hb⟩ := toEquiv_standardPattern_one
  obtain ⟨h, h'⟩ := h
  obtain ⟨hx, hy⟩ := max_le_iff.1 h'
  rw [abs_le] at hx hy
  rcases le_or_gt (q 1) 0 with hq | hq
  · refine Or.inr ⟨by linarith, ?_⟩
    rw [ha, hb]
    norm_num
    rcases le_max_iff.1 h with h | h <;> rcases le_abs.1 h with h | h
    · exact Or.inl ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
    · exact Or.inl ⟨by linarith, Or.inl ⟨by linarith, by linarith⟩⟩
    · linarith
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  · exact Or.inl ⟨hq, by linarith⟩

/-- The map is `1` outside the image of the annulus in the sheet of the second handle. -/
theorem crossingFun_support (m : GluingPattern.Carrier.{0} (standardPattern 1))
    (h : crossingFun m ≠ 1) :
    squareSize m.down.1.1 ∈ Icc (4 / 5 : ℝ) (6 / 5) ∧
      m.down.1.2 = 2 * min (m.down.1.1 1) 0 := by
  unfold crossingFun at h
  split_ifs at h with hc
  · exact absurd rfl h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra hh
    exact h (exp_squareTurn_eq_one (Or.inl (not_le.1 hh).le))
  · by_contra hh
    exact h (exp_squareTurn_eq_one (Or.inr (not_le.1 hh).le))
  rcases m.down.2 with ⟨hy, -, hz⟩ | ⟨i, -, hz⟩
  · rw [hz, min_eq_right hy.le, mul_zero]
  fin_cases i
  · norm_num at hz
    rcases lt_or_ge (m.down.1.1 1) 0 with hy | hy
    · exact absurd ⟨hz.trans (min_eq_left hy.le), hy⟩ hc
    · rw [hz, min_eq_right hy, mul_zero]
  · norm_num at hz
    exact hz

/-- Along the loop of the first handle the map turns once. -/
theorem crossingFun_handleLoop (t : unitInterval) :
    crossingFun (handleLoop (standardPattern 1) 0 t) = Circle.exp (2 * Real.pi *
      max 0 (min 1 (max (min (20 * (t : ℝ) - 19 / 2) (1 / 2)) (25 / 2 * (t : ℝ) - 33 / 4)))) := by
  classical
  obtain ⟨⟨ha, hb⟩, -⟩ := toEquiv_standardPattern_one
  set L := max 0 (min 1 (max (min (20 * (t : ℝ) - 19 / 2) (1 / 2)) (25 / 2 * (t : ℝ) - 33 / 4)))
    with hLdef
  have ht0 := t.2.1
  have ht1 := t.2.2
  rw [crossingFun]
  set q := planeLoop (standardPattern 1) 0 t with hqdef
  have hz : (handleLoop (standardPattern 1) 0 t).down.1.2 = min (q 1) 0 := by
    show ((((0 : Fin (2 * 1)) : ℕ) : ℝ) + 1) * min (q 1) 0 = _
    simp
  have hq : (handleLoop (standardPattern 1) 0 t).down.1.1 = q := rfl
  rw [hz, hq]
  have hcond : (min (q 1) 0 = q 1 ∧ q 1 < 0) ↔ q 1 < 0 :=
    ⟨fun h => h.2, fun h => ⟨min_eq_left h.le, h⟩⟩
  simp only [hcond]
  have hext : q = (planeLoop (standardPattern 1) 0).extend t := (Path.extend_apply _ t.2).symm
  have hearly : (t : ℝ) ≤ 7 / 16 → L = 0 := fun h => max_eq_left ((min_le_right _ _).trans
    (max_le ((min_le_left _ _).trans (by linarith)) (by linarith)))
  have hone : (t : ℝ) ≤ 7 / 16 →
      (q 1 < 0 ∨ squareSize q ≤ 4 / 5 ∨ 6 / 5 ≤ squareSize q) →
      (if q 1 < 0 then 1 else Circle.exp (2 * Real.pi * squareTurn q)) =
        Circle.exp (2 * Real.pi * L) := fun h hh => by
    rw [hearly h, mul_zero, Circle.exp_zero]
    split_ifs with hy
    · rfl
    · exact exp_squareTurn_eq_one (hh.resolve_left hy)
  rw [hext] at hone ⊢
  unfold planeLoop at hone ⊢
  rcases le_or_gt (t : ℝ) (1 / 2) with hA | hA
  · rw [Path.extend_trans_of_le_half _ _ hA] at hone ⊢
    rcases le_or_gt (2 * (t : ℝ)) (1 / 2) with hB | hB
    · rw [Path.extend_trans_of_le_half _ _ hB] at hone ⊢
      rcases le_or_gt (2 * (2 * (t : ℝ))) (1 / 2) with hC | hC
      · rw [Path.extend_trans_of_le_half _ _ hC] at hone ⊢
        refine hone (by linarith) (Or.inr (Or.inr (le_max_of_le_left ?_)))
        rcases le_or_gt (2 * (2 * (2 * (t : ℝ)))) (1 / 2) with hD | hD
        · rw [Path.extend_trans_of_le_half _ _ hD, extend_segment ⟨by linarith, by linarith⟩]
          simp [footVec, baseVec, ha]
          rw [abs_of_nonpos (by linarith)]
          linarith
        · rw [Path.extend_trans_of_half_le _ _ hD.le, extend_segment ⟨by linarith, by linarith⟩]
          simp [footVec, ha]
          norm_num
      · rw [Path.extend_trans_of_half_le _ _ hC.le,
          extend_segment ⟨by linarith, by linarith⟩] at hone ⊢
        exact hone (by linarith) (Or.inl (by simp [footVec]; norm_num))
    · rw [Path.extend_trans_of_half_le _ _ hB.le,
        extend_segment ⟨by linarith, by linarith⟩] at hone ⊢
      set p := footVec ((standardPattern 1).toEquiv (Sum.inr 0)) (-3 / 2) +
        (2 * (2 * (t : ℝ)) - 1) • (footVec ((standardPattern 1).toEquiv (Sum.inr 0)) (1 / 2) -
          footVec ((standardPattern 1).toEquiv (Sum.inr 0)) (-3 / 2)) with hp
      have p0 : p 0 = 5 / 2 := by simp [hp, footVec, hb]; norm_num
      have p1 : p 1 = 8 * (t : ℝ) - 7 / 2 := by simp [hp, footVec]; ring
      have hs : squareSize p = |8 * (t : ℝ) - 3| := by
        rw [squareSize, p0, p1, sub_self, abs_zero, max_eq_right (abs_nonneg _)]
        ring_nf
      rcases le_or_gt (t : ℝ) (7 / 16) with h7 | h7
      · refine hone h7 ?_
        rcases lt_or_ge (p 1) 0 with hy | hy
        · exact Or.inl hy
        · refine Or.inr (Or.inl ?_)
          rw [p1] at hy
          rw [hs, abs_le]
          constructor <;> linarith
      · rw [if_neg (by rw [p1]; linarith)]
        congr 2
        rw [squareTurn, hs, hLdef, abs_of_nonneg (by linarith),
          min_eq_left (by linarith : (20 : ℝ) * t - 19 / 2 ≤ 1 / 2),
          max_eq_left (by linarith : 25 / 2 * (t : ℝ) - 33 / 4 ≤ 20 * t - 19 / 2)]
        congr 2
        ring
  · rw [Path.extend_trans_of_half_le _ _ hA.le, extend_segment ⟨by linarith, by linarith⟩]
    set p := footVec ((standardPattern 1).toEquiv (Sum.inr 0)) (1 / 2) +
      (2 * (t : ℝ) - 1) • (baseVec - footVec ((standardPattern 1).toEquiv (Sum.inr 0)) (1 / 2))
      with hp
    have p0 : p 0 = 5 / 2 - (2 * (t : ℝ) - 1) * (5 / 2) := by
      simp [hp, footVec, baseVec, hb]; ring
    have p1 : p 1 = 1 / 2 := by simp [hp, footVec, baseVec]
    have hs : squareSize p = max (5 * (t : ℝ) - 5 / 2) 1 := by
      rw [squareSize, p0, p1, abs_of_nonpos (by linarith)]
      norm_num
      congr 1
      ring
    rw [if_neg (by rw [p1]; norm_num)]
    congr 2
    rw [squareTurn, hs, hLdef, min_eq_right (by linarith : (1 / 2 : ℝ) ≤ 20 * t - 19 / 2),
      ← max_sub_sub_right, ← max_div_div_right (by norm_num), max_comm (1 / 2 : ℝ)]
    congr 3
    · ring
    · norm_num

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- The map extends from an open embedded copy of the surface to every Hausdorff space around
it. -/
theorem exists_extend_crossingFun {e : C(GluingPattern.Carrier.{0} (standardPattern 1), S)}
    (he : IsOpenEmbedding e) : ∃ v : C(S, Circle), ∀ m, v (e m) = crossingFun m := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin 2)) := squareSize ⁻¹' Icc (4 / 5) (6 / 5)
  have hA : IsCompact A := by
    refine (isCompact_closedBall !₂[5 / 2, -1 / 2] 3).of_isClosed_subset
      (isClosed_Icc.preimage (by unfold squareSize; fun_prop)) fun q hq => ?_
    obtain ⟨hx, hy⟩ := max_le_iff.1 hq.2
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq,
      Real.sqrt_le_left (by norm_num), Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_le] at hx hy
    nlinarith
  let j : A → GluingPattern.Carrier.{0} (standardPattern 1) := fun q =>
    sheet (standardPattern 1) (1 : Fin (2 * 1)) ⟨q.1, mem_sheetSet_one q.2⟩
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hK : IsClosed (e '' range j) :=
    ((isCompact_range ((sheet _ _).continuous.comp (continuous_subtype_val.subtype_mk _))).image
      e.continuous).isClosed
  let v : S → Circle := Function.extend e crossingFun fun _ => 1
  refine ⟨⟨v, continuous_iff_continuousAt.2 fun s => ?_⟩,
    fun m => he.injective.extend_apply crossingFun (fun _ => 1) m⟩
  by_cases hs : s ∈ e '' range j
  · obtain ⟨m, -, rfl⟩ := hs
    refine (he.continuousAt_iff).1 ?_
    rw [show v ∘ e = crossingFun from Function.extend_comp he.injective crossingFun fun _ => 1]
    exact continuous_crossingFun.continuousAt
  · refine (continuousAt_const (y := (1 : Circle))).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hs] with x hx
    by_cases hr : x ∈ range e
    · obtain ⟨m, rfl⟩ := hr
      rw [show v (e m) = crossingFun m from he.injective.extend_apply _ _ m]
      by_contra hne
      obtain ⟨hm, hz⟩ := crossingFun_support m (Ne.symm hne)
      refine hx ⟨m, ⟨⟨m.down.1.1, hm⟩, ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_))⟩, rfl⟩
      show ((((1 : Fin (2 * 1)) : ℕ) : ℝ) + 1) * min (m.down.1.1 1) 0 = m.down.1.2
      rw [hz]
      norm_num
    · exact (Function.extend_apply' crossingFun (fun _ => (1 : Circle)) x hr).symm

omit [T2Space S] in
/-- A map to the circle kills the class of a loop of the graph exactly if a lift of its values on
the loop to the real line closes up. -/
theorem map_handleClass_eq_one_iff {e : C(GluingPattern.Carrier.{0} (standardPattern 1), S)}
    (v : C(S, Circle)) (i : Fin (2 * 1)) (Γ : C(unitInterval, ℝ))
    (hΓ : ∀ t, Circle.exp (Γ t) = v (e (handleLoop (standardPattern 1) i t))) :
    FundamentalGroup.Concat.map v rfl (FundamentalGroup.Concat.map e rfl
      (graphClassHom (standardPattern 1) (FreeGroup.of i))) = 1 ↔ Γ 1 = Γ 0 := by
  have h := Circle.fundamentalGroupEquiv_apply_eq_iff
    (((handleLoop (standardPattern 1) i).map e.continuous).map v.continuous) Γ hΓ 0
  simp only [Int.cast_zero, zero_mul, add_zero, ofAdd_zero, MulEquiv.map_eq_one_iff] at h
  refine Iff.trans ?_ h
  rw [graphClassHom, FreeGroup.lift_apply_of, ← MulOpposite.unop_inj]
  refine Iff.of_eq (congrArg₂ _ ?_ rfl)
  show FundamentalGroup.mapOfEq v rfl
    (FundamentalGroup.mapOfEq e rfl (FundamentalGroup.fromPath _)) = _
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  rfl

/-- The surface of the punctured torus has the mirror symmetry `x ↦ 4 - x`, which exchanges the
bands. -/
def mirror : C(GluingPattern.Carrier.{0} (standardPattern 1),
    GluingPattern.Carrier.{0} (standardPattern 1)) where
  toFun m := ULift.up ⟨(!₂[4 - m.down.1.1 0, m.down.1.1 1],
    3 * min (m.down.1.1 1) 0 - m.down.1.2), by
    obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := toEquiv_standardPattern_one
    rcases m.down.2 with ⟨hy, hy', hz⟩ | ⟨i, hi, hz⟩
    · exact Or.inl ⟨by simpa using hy, by simpa using hy', by simp [hz, min_eq_right hy.le]⟩
    · obtain ⟨hi, hi'⟩ := hi
      rw [hz]
      fin_cases i
      · refine Or.inr ⟨1, ⟨by simpa using hi, ?_⟩, by norm_num; ring⟩
        simp only [Fin.isValue, Fin.zero_eta, h0, h0', h1, h1', mem_Ioo,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hi' ⊢
        norm_num at hi' ⊢
        rcases hi' with ⟨hy, h | h⟩ | ⟨hy, h⟩
        · exact Or.inl ⟨hy, Or.inr ⟨by linarith, by linarith⟩⟩
        · exact Or.inl ⟨hy, Or.inl ⟨by linarith, by linarith⟩⟩
        · exact Or.inr ⟨hy, by linarith, by linarith⟩
      · refine Or.inr ⟨0, ⟨by simpa using hi, ?_⟩, by norm_num; ring⟩
        simp only [Fin.isValue, h0, h0', Fin.mk_one, h1, h1', mem_Ioo,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hi' ⊢
        norm_num at hi' ⊢
        rcases hi' with ⟨hy, h | h⟩ | ⟨hy, h⟩
        · exact Or.inl ⟨hy, Or.inr ⟨by linarith, by linarith⟩⟩
        · exact Or.inl ⟨hy, Or.inl ⟨by linarith, by linarith⟩⟩
        · exact Or.inr ⟨hy, by linarith, by linarith⟩⟩
  continuous_toFun := by
    have hp : Continuous fun m : GluingPattern.Carrier.{0} (standardPattern 1) => m.down.1 :=
      continuous_subtype_val.comp continuous_uliftDown
    fun_prop

theorem mirror_mirror (m : GluingPattern.Carrier.{0} (standardPattern 1)) :
    mirror (mirror m) = m := by
  refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ ?_))
  · ext j
    fin_cases j
    · show 4 - (4 - m.down.1.1 0) = m.down.1.1 0
      ring
    · rfl
  · show 3 * min (m.down.1.1 1) 0 - (3 * min (m.down.1.1 1) 0 - m.down.1.2) = m.down.1.2
    ring

/-- An open embedded copy of the surface of the punctured torus in a Hausdorff space has a map of
the whole space to the circle on which the loop of the first handle is not null-homotopic and
that of the second is, and one on which that of the second is not. -/
theorem exists_crossing_maps {e : C(GluingPattern.Carrier.{0} (standardPattern 1), S)}
    (he : IsOpenEmbedding e) :
    ∃ v w : C(S, Circle),
      FundamentalGroup.Concat.map v rfl (FundamentalGroup.Concat.map e rfl
        (graphClassHom (standardPattern 1) (FreeGroup.of (0 : Fin (2 * 1))))) ≠ 1 ∧
      FundamentalGroup.Concat.map v rfl (FundamentalGroup.Concat.map e rfl
        (graphClassHom (standardPattern 1) (FreeGroup.of (1 : Fin (2 * 1))))) = 1 ∧
      FundamentalGroup.Concat.map w rfl (FundamentalGroup.Concat.map e rfl
        (graphClassHom (standardPattern 1) (FreeGroup.of (1 : Fin (2 * 1))))) ≠ 1 := by
  classical
  obtain ⟨⟨-, -⟩, ha, hb⟩ := toEquiv_standardPattern_one
  obtain ⟨v, hv⟩ := exists_extend_crossingFun he
  let μ : GluingPattern.Carrier.{0} (standardPattern 1) ≃ₜ
      GluingPattern.Carrier.{0} (standardPattern 1) :=
    ⟨⟨mirror, mirror, mirror_mirror, mirror_mirror⟩, mirror.continuous, mirror.continuous⟩
  obtain ⟨w, hw⟩ := exists_extend_crossingFun (e := e.comp mirror) (he.comp μ.isOpenEmbedding)
  refine ⟨v, w, fun h => ?_, ?_, fun h => ?_⟩
  · have := (map_handleClass_eq_one_iff v 0 ⟨fun t => 2 * Real.pi * max 0 (min 1
        (max (min (20 * (t : ℝ) - 19 / 2) (1 / 2)) (25 / 2 * (t : ℝ) - 33 / 4))), by fun_prop⟩
      fun t => ((hv _).trans (crossingFun_handleLoop t)).symm).1 h
    norm_num at this
  · -- the band of the second handle is never `z = y` below the strip
    refine (map_handleClass_eq_one_iff v 1 ⟨fun t => 2 * Real.pi *
      squareTurn ((planeLoop (standardPattern 1) 1).extend t), ?_⟩ fun t => ?_).2 ?_
    · exact continuous_const.mul (continuous_squareTurn.comp
        ((planeLoop _ _).continuous_extend.comp continuous_subtype_val))
    · rw [hv, crossingFun, if_neg]
      · exact congrArg (fun r => Circle.exp (2 * Real.pi * squareTurn r)) (Path.extend_apply _ t.2)
      rintro ⟨hz, hy⟩
      change ((((1 : Fin (2 * 1)) : ℕ) : ℝ) + 1) * min (planeLoop (standardPattern 1) 1 t 1) 0 =
        planeLoop (standardPattern 1) 1 t 1 at hz
      change planeLoop (standardPattern 1) 1 t 1 < 0 at hy
      rw [min_eq_left hy.le] at hz
      norm_num at hz
      linarith
    · simp
  · -- the mirrored loop enters the annulus once on the first leg
    let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
      !₂[4 - (planeLoop (standardPattern 1) 1).extend t 0,
        (planeLoop (standardPattern 1) 1).extend t 1]
    have hq : Continuous q := by fun_prop
    have hS : Continuous fun t => squareTurn (q t) := continuous_squareTurn.comp hq
    have hhalf : squareTurn (q (1 / 2)) = 1 := by
      simp only [q]
      unfold planeLoop
      rw [Path.extend_trans_of_le_half _ _ (le_refl _), Path.extend_trans_of_half_le _ _
        (by norm_num), extend_segment ⟨by norm_num, by norm_num⟩]
      simp [squareTurn, squareSize, footVec, hb]
      norm_num
    have hstart : squareTurn (q 0) = 1 := by
      simp only [q, Path.extend_zero]
      simp [squareTurn, squareSize, baseVec]
      norm_num
    have hfoot : squareTurn (q (5 / 64)) = 0 := by
      simp only [q]
      unfold planeLoop
      rw [Path.extend_trans_of_le_half _ _ (by norm_num),
        Path.extend_trans_of_le_half _ _ (by norm_num),
        Path.extend_trans_of_le_half _ _ (by norm_num),
        Path.extend_trans_of_half_le _ _ (by norm_num), extend_segment ⟨by norm_num, by norm_num⟩]
      simp [squareTurn, squareSize, footVec, ha]
      norm_num
    let Γ : C(unitInterval, ℝ) := ⟨fun t => 2 * Real.pi *
      (if (t : ℝ) ≤ 5 / 64 then squareTurn (q t) else
        if (t : ℝ) ≤ 1 / 2 then 0 else squareTurn (q t) - 1), continuous_const.mul
      ((hS.comp continuous_subtype_val).if_le
        (continuous_const.if_le ((hS.comp continuous_subtype_val).sub continuous_const)
          continuous_subtype_val continuous_const fun t ht => by rw [one_div] at hhalf; simp [ht,
            hhalf])
        continuous_subtype_val continuous_const fun t ht => by
          simp [ht, hfoot]
          norm_num)⟩
    have hmid : ∀ t : unitInterval, 5 / 64 < (t : ℝ) → (t : ℝ) ≤ 1 / 2 →
        q t 1 < 0 ∨ 6 / 5 ≤ squareSize (q t) := fun t h h' => by
      simp only [q]
      unfold planeLoop
      rw [Path.extend_trans_of_le_half _ _ h']
      rcases le_or_gt (2 * (t : ℝ)) (1 / 2) with hB | hB
      · rw [Path.extend_trans_of_le_half _ _ hB]
        refine Or.inl ?_
        rcases le_or_gt (2 * (2 * (t : ℝ))) (1 / 2) with hC | hC
        · rw [Path.extend_trans_of_le_half _ _ hC,
            Path.extend_trans_of_half_le _ _ (by linarith),
            extend_segment ⟨by linarith, by linarith⟩]
          simp [footVec]
          linarith
        · rw [Path.extend_trans_of_half_le _ _ hC.le,
            extend_segment ⟨by linarith, by linarith⟩]
          simp [footVec]
          norm_num
      · rw [Path.extend_trans_of_half_le _ _ hB.le, extend_segment ⟨by linarith, by linarith⟩]
        refine Or.inr (le_max_of_le_left ?_)
        simp [footVec, hb]
        norm_num
    have hlow : ∀ t : unitInterval, (t : ℝ) ≤ 5 / 64 ∨ 1 / 2 < (t : ℝ) → 0 ≤ q t 1 :=
      fun t h => by
      simp only [q]
      unfold planeLoop
      rcases h with h | h
      · rw [Path.extend_trans_of_le_half _ _ (by linarith),
          Path.extend_trans_of_le_half _ _ (by linarith),
          Path.extend_trans_of_le_half _ _ (by linarith)]
        rcases le_or_gt (2 * (2 * (2 * (t : ℝ)))) (1 / 2) with hD | hD
        · rw [Path.extend_trans_of_le_half _ _ hD,
            extend_segment ⟨by linarith [t.2.1], by linarith⟩]
          simp [footVec, baseVec]
        · rw [Path.extend_trans_of_half_le _ _ hD.le,
            extend_segment ⟨by linarith, by linarith⟩]
          simp [footVec]
          linarith
      · rw [Path.extend_trans_of_half_le _ _ h.le,
          extend_segment ⟨by linarith, by linarith [t.2.2]⟩]
        simp [footVec, baseVec]
    refine absurd ((map_handleClass_eq_one_iff w 1 Γ fun t => ?_).1 h) ?_
    · have hm : w (e (handleLoop (standardPattern 1) 1 t)) =
          crossingFun (mirror (handleLoop (standardPattern 1) 1 t)) := by
        rw [← hw, ContinuousMap.comp_apply, mirror_mirror]
      rw [hm, crossingFun]
      have hq1 : (mirror (handleLoop (standardPattern 1) 1 t)).down.1.1 = q t := by
        simp only [q, Path.extend_apply _ t.2]
        rfl
      have hq2 : (mirror (handleLoop (standardPattern 1) 1 t)).down.1.2 = min (q t 1) 0 := by
        simp only [q, Path.extend_apply _ t.2]
        show 3 * min (planeLoop (standardPattern 1) 1 t 1) 0 - ((((1 : Fin (2 * 1)) : ℕ) : ℝ) + 1) *
          min (planeLoop (standardPattern 1) 1 t 1) 0 = _
        norm_num
        ring
      rw [hq1, hq2]
      show Circle.exp (2 * Real.pi * if (t : ℝ) ≤ 5 / 64 then squareTurn (q t) else
        if (t : ℝ) ≤ 1 / 2 then 0 else squareTurn (q t) - 1) = _
      by_cases hy : q t 1 < 0
      · have h1 : ¬ (t : ℝ) ≤ 5 / 64 := fun h' => absurd (hlow t (Or.inl h')) (not_le.2 hy)
        have h2 : (t : ℝ) ≤ 1 / 2 :=
          not_lt.1 fun h' => absurd (hlow t (Or.inr h')) (not_le.2 hy)
        rw [if_neg h1, if_pos h2, if_pos ⟨min_eq_left hy.le, hy⟩, mul_zero, Circle.exp_zero]
      refine Eq.trans ?_ (if_neg fun h' => hy h'.2).symm
      by_cases h1 : (t : ℝ) ≤ 5 / 64
      · rw [if_pos h1]
      by_cases h2 : (t : ℝ) ≤ 1 / 2
      · rw [if_neg h1, if_pos h2, exp_squareTurn_eq_one
          (Or.inr ((hmid t (not_le.1 h1) h2).resolve_left hy)), mul_zero, Circle.exp_zero]
      · rw [if_neg h1, if_neg h2, mul_sub, Circle.exp_sub, mul_one, Circle.exp_two_pi, div_one]
    · have h1 : q 1 = q 0 := by simp [q]
      simp [Γ, h1, hstart]
      norm_num

/-- The fundamental group of the circle, in either order of composition, is commutative. -/
theorem circle_concat_comm {z : Circle} (a b : FundamentalGroup.Concat Circle z) :
    a * b = b * a := by
  apply MulOpposite.unop_injective
  apply (Circle.fundamentalGroupEquiv z).injective
  simp only [MulOpposite.unop_mul, map_mul]
  exact mul_comm _ _

end DefectTQFT.AGS
