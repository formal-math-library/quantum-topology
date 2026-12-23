import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Normal
import Canon.CobordismProgram.Strata.Proofs.Generic.WallThinning
import Canon.CobordismProgram.Wall.Proofs.Planar.Good
import Canon.CobordismProgram.Wall.Proofs.Planar.SmallFunction

/-!
# Small changes of the first time which make a wall planar

Adding a function to the first time changes the determinant of the times at a frame by the
derivative of the function along the tangent vector which keeps the last time, so the functions
which make it positive form a convex set.  Over the box trimmed by one half, a good member which
is thin and thin along the wall has a small such function: the points where the last time is
critical along the wall then form a totally disconnected set.

## Main definitions

* `CobordismProgram.Walls.Planar.levelVector`: the tangent vector which keeps the last time.
* `CobordismProgram.Walls.Planar.IsFlatteningAt`, `IsFlattenable`.

## Main results

* `CobordismProgram.Walls.Planar.isOpen_setOf_isFlatteningAt`, `isOpen_isFlattenable`.
* `CobordismProgram.Walls.Planar.isFlattenable_of_thin`.
-/

open CategoryTheory Simplicial Set Filter Canon Canon.Bordism
open CobordismLow (Opens.value)
open CobordismProgram.Excision (IsAdmissible)
open CobordismProgram.Strata (IsWallThinOver)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow
open CobordismLow.DimensionTwo.Framed (Coords)
open CobordismLow.Generic (IsThinOver atParam memberOver)
open CobordismLow.Tower (trimGrid halfScale closedTimeBox)

variable {m M : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a}

/-- The combination of a frame which keeps the last time. -/
def levelVector (w : Fin 2 → Ambient 2) : Ambient 2 := (w 1).2 1 • w 0 - (w 0).2 1 • w 1

/-- The times between the intervals of the first direction, inside the box. -/
def timeGap (I : IntervalGrid k a.len) : Set ((Fin 2 → ℝ) × TopologicalSimplex a.len) :=
  I.box ∩ ⋂ j, {z | z.1 0 ∈ Icc ((I 0).lo j z.2) ((I 0).hi j z.2)}ᶜ

/-- The times between the intervals form an open set. -/
theorem isOpen_timeGap (I : IntervalGrid k a.len) : IsOpen (timeGap I) :=
  I.isOpen_box.inter (isOpen_iInter_of_finite fun j ↦
    ((isClosed_le (((I 0).continuous_lo j).comp continuous_snd)
      ((continuous_apply 0).comp continuous_fst)).inter
        (isClosed_le ((continuous_apply 0).comp continuous_fst)
          (((I 0).continuous_hi j).comp continuous_snd))).isOpen_compl)

/-- The points of the wall over the closed box trimmed by one half. -/
def wallWindow (σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a) :
    Set σ.family.total :=
  {p | p.1.1.1 0 = 0 ∧
    timeParam p.1 ∈ closedTimeBox (trimGrid (halfScale a.len) σ.family.intervals)}

/-- The wall over the closed trimmed box is compact. -/
theorem isCompact_wallWindow (σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a) :
    IsCompact (wallWindow σ) := by
  have hK : IsCompact (Subtype.val ⁻¹' (timeParam ⁻¹'
      closedTimeBox (trimGrid (halfScale a.len) σ.family.intervals)) : Set σ.family.total) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
    exact σ.family.isBordismFamily_total.proper _ (Tower.isCompact_closedTimeBox _)
      (Tower.closedTimeBox_trimGrid_subset_box _ (fun _ ↦ show (1 / 2 : ℝ) < 1 by norm_num) _)
  exact hK.inter_left (isClosed_eq (by fun_prop) continuous_const)

/-- Adding a function to the first time makes the times positive at a point, and moves it only
between the intervals of the first direction. -/
def IsFlatteningAt (g : Coords M → ℝ) (p : σ.family.total) : Prop :=
  0 < timesDet (frame σ p) +
      fderiv ℝ g (projLinear 2 M p.1.1) (projLinear 2 M (levelVector (frame σ p))) ∧
    ∀ θ ∈ Icc (0 : ℝ) 1,
      (p.1.1.2 + Pi.single 0 (θ * g (projLinear 2 M p.1.1)), p.1.2) ∈ timeGap σ.family.intervals

/-- The level vector is continuous along a family. -/
theorem continuous_levelVector (σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a) :
    Continuous fun p ↦ levelVector (frame σ p) := by
  have hw : ∀ i, Continuous fun p : σ.family.total ↦ frame σ p i := fun i ↦
    (continuous_apply i).comp (continuous_frame σ)
  exact ((((continuous_apply 1).comp (hw 1).snd)).smul (hw 0)).sub
    ((((continuous_apply 1).comp (hw 0).snd)).smul (hw 1))

/-- The coordinates are continuous along a family. -/
theorem continuous_coords (σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a) (M : ℕ) :
    Continuous fun p : σ.family.total ↦ projLinear 2 M p.1.1 :=
  (projLinear 2 M).continuous.comp continuous_subtype_val.fst

/-- The points where a smooth function flattens form an open set. -/
theorem isOpen_setOf_isFlatteningAt {g : Coords M → ℝ} (hg : ContDiff ℝ ∞ g) :
    IsOpen ({p | IsFlatteningAt g p} : Set σ.family.total) := by
  refine (isOpen_lt continuous_const ((continuous_timesDet.comp (continuous_frame σ)).add
    (((hg.continuous_fderiv (by simp)).comp (continuous_coords σ M)).clm_apply
      ((projLinear 2 M).continuous.comp (continuous_levelVector σ))))).inter
    (isOpen_iff_mem_nhds.2 fun p hp ↦ ?_)
  have hc : Continuous fun z : σ.family.total × ℝ ↦
      ((z.1.1.1.2 + Pi.single 0 (z.2 * g (projLinear 2 M z.1.1.1)), z.1.1.2) :
        (Fin 2 → ℝ) × TopologicalSimplex a.len) :=
    (((continuous_subtype_val.fst.snd).comp continuous_fst).add
      ((continuous_single 0).comp (continuous_snd.mul
        ((hg.continuous.comp (continuous_coords σ M)).comp continuous_fst)))).prodMk
      (continuous_subtype_val.snd.comp continuous_fst)
  exact isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ ↦
    hc.continuousAt.preimage_mem_nhds ((isOpen_timeGap _).mem_nhds (hp θ hθ))

/-- The parameters over which a smooth function flattens the wall form an open set. -/
theorem isOpen_setOf_forall_isFlatteningAt {g : Coords M → ℝ} (hg : ContDiff ℝ ∞ g) :
    IsOpen {t | ∀ p ∈ wallWindow σ, p.1.2 = t → IsFlatteningAt g p} := by
  convert (((isCompact_wallWindow σ).inter_right (isOpen_setOf_isFlatteningAt hg).isClosed_compl
    ).image continuous_subtype_val.snd).isClosed.isOpen_compl using 1
  refine Set.ext fun t ↦ ⟨fun h ⟨p, hp, hpt⟩ ↦ hp.2 (h p hp.1 hpt), fun h p hp hpt ↦ ?_⟩
  exact by_contra fun hn ↦ h ⟨p, ⟨hp, hn⟩, hpt⟩

/-- A member has some smooth function which flattens its wall over the trimmed box. -/
def IsFlattenable (z : StructuredFamily (fieldStructure (frameType 2 2)) m k ⦋0⦌) : Prop :=
  ∃ (M : ℕ) (g : Coords M → ℝ), ContDiff ℝ ∞ g ∧ ∀ p ∈ wallWindow z, IsFlatteningAt g p

/-- A function flattens a member at a point just when it flattens the family there. -/
theorem isFlatteningAt_atParam (y : StructuredFamily (fieldStructure (frameType 2 2)) m k a)
    (g : Coords M → ℝ) (t : TopologicalSimplex a.len) (q : (atParam y t).family.total) :
    IsFlatteningAt g q ↔
      IsFlatteningAt g (DimensionOne.pullPoint (a := ⦋0⦌) (ContinuousMap.const _ t) y.family q) :=
  and_congr Iff.rfl (forall₂_congr fun _ _ ↦ by
    simp only [timeGap, mem_inter_iff, mem_iInter, mem_compl_iff]
    exact Iff.rfl)

/-- A function flattens the member at a parameter when it flattens the family over it. -/
theorem forall_isFlatteningAt_atParam (y : StructuredFamily (fieldStructure (frameType 2 2)) m k a)
    (g : Coords M → ℝ) (t : TopologicalSimplex a.len) :
    (∀ q ∈ wallWindow (atParam y t), IsFlatteningAt g q) ↔
      ∀ p ∈ wallWindow y, p.1.2 = t → IsFlatteningAt g p := by
  refine ⟨fun h p hp hpt ↦ ?_, fun h q hq ↦ (isFlatteningAt_atParam y g t q).2 (h _ hq rfl)⟩
  subst hpt
  have hmem : ((p.1.1, stdSimplex.vertex 0) : Point 2 0) ∈ (atParam y p.1.2).family.total := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    exact mem_iUnion.2 ⟨β, hβ⟩
  exact (isFlatteningAt_atParam y g _ ⟨_, hmem⟩).1 (h ⟨_, hmem⟩ hp)

/-- Having a flattening function is open in the parameter. -/
theorem isOpen_isFlattenable (y : StructuredFamily (fieldStructure (frameType 2 2)) m k a) :
    IsOpen {t | IsFlattenable (atParam y t)} := by
  refine isOpen_iff_forall_mem_open.2 fun t ⟨M, g, hg, h⟩ ↦ ?_
  exact ⟨_, fun t' ht' ↦ ⟨M, g, hg, (forall_isFlatteningAt_atParam y g t').2 ht'⟩,
    isOpen_setOf_forall_isFlatteningAt hg, (forall_isFlatteningAt_atParam y g t).1 h⟩

/-- In a surface with a wall the wall has its times between the intervals of the first
direction. -/
theorem timeParam_mem_timeGap (hσ : ∀ (j : Fin (k 0 + 1)) (p : σ.family.total),
      p.1.1.2 0 ∈ Icc ((σ.family.intervals 0).lo j p.1.2) ((σ.family.intervals 0).hi j p.1.2) →
        wallCrossing 0 σ p) {p : σ.family.total} (h0 : p.1.1.1 0 = 0) :
    timeParam p.1 ∈ timeGap σ.family.intervals :=
  ⟨σ.family.isBordismFamily_total.mem_box p.1 p.2, mem_iInter.2 fun j hj ↦
    not_surjectsOntoWallTimesFrom_zero p (hσ j p hj h0)⟩

/-- The first time unmoved flattens a planar surface. -/
theorem isFlattenable_of_planarSide {z : StructuredFamily (fieldStructure (frameType 2 2)) m k ⦋0⦌}
    (h : IsAdmissible planarSide z) : IsFlattenable z :=
  ⟨0, 0, contDiff_const, fun p hp ↦ ⟨by simpa [timesPositive] using ((h.1 p).2 hp.1).1, fun θ _ ↦ by
    simpa [timeParam] using timeParam_mem_timeGap (h.2 0) hp.1⟩⟩

/-- A connected set of reals inside one with empty interior is a subsingleton. -/
theorem subsingleton_of_interior_eq_empty {S T : Set ℝ} (hS : _root_.IsPreconnected S) (hST : S ⊆ T)
    (hT : interior T = ∅) : S.Subsingleton := fun a ha b hb ↦ by
  have h := interior_mono ((hS.ordConnected.uIcc_subset ha hb).trans hST)
  rw [hT, uIcc, interior_Icc, subset_empty_iff, Ioo_eq_empty_iff] at h
  exact le_antisymm ((le_max_left a b).trans ((not_lt.1 h).trans (min_le_right a b)))
    ((le_max_right a b).trans ((not_lt.1 h).trans (min_le_left a b)))

variable {z : StructuredFamily (fieldStructure (frameType 2 2)) m k ⦋0⦌}

/-- In a member thin and thin along the wall the critical points of the last time on the wall are
totally disconnected. -/
theorem isTotallyDisconnected_wallCritical {lo hi : Fin 2 → ℝ}
    (hwin : ∀ p ∈ wallWindow z, p.1.1.2 ∈ Icc lo hi)
    (hthin : IsThinOver z.family (stdSimplex.vertex 0) lo hi)
    (hwall : IsWallThinOver z.family (stdSimplex.vertex 0) lo hi) :
    IsTotallyDisconnected ({p | wallSlope (frame z p.1) = 0} : Set (wallWindow z)) := by
  intro S hS hSc
  rw [← Subtype.val_injective.subsingleton_image_iff,
    ← Subtype.val_injective.subsingleton_image_iff]
  let e : wallWindow z → Ambient 2 := fun p ↦ p.1.1.1
  have he : Continuous e := continuous_subtype_val.fst.comp continuous_subtype_val
  have hpt : ∀ q : z.family.total, q.1 = (q.1.1, stdSimplex.vertex 0) := fun q ↦
    Prod.ext rfl (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)
  have hmem : ∀ p ∈ S, e p ∈ memberOver z.family (stdSimplex.vertex 0) lo hi ∧ (e p).1 0 = 0 ∧
      ∀ i, ¬Strata.SurjectsOntoWallTimesFrom
        (verticalTangent z.family.total (e p, stdSimplex.vertex 0)) i := fun p hp ↦ by
    refine ⟨⟨by rw [← hpt p.1]; exact p.1.2, hwin _ p.2⟩, p.2.1, Fin.forall_fin_two.2 ?_⟩
    rw [← hpt p.1, surjectsOntoWallTimesFrom_one_iff]
    exact ⟨not_surjectsOntoWallTimesFrom_zero p.1, fun h ↦ h (hS hp)⟩
  -- the last time is constant on the set, then the first one
  have hcoord : ∀ i, _root_.IsPreconnected ((fun x : Ambient 2 ↦ x.2 i) '' (e '' S)) := fun i ↦
    (hSc.image e he.continuousOn).image _ ((continuous_apply i).comp continuous_snd).continuousOn
  have h₁ : ∀ x ∈ e '' S, ∀ x' ∈ e '' S, x.2 1 = x'.2 1 := by
    refine fun x hx x' hx' ↦ subsingleton_of_interior_eq_empty (hcoord 1) (image_mono ?_)
      (hwall 1 0) (mem_image_of_mem _ hx) (mem_image_of_mem _ hx')
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hmem p hp).1, (hmem p hp).2.1,
      fun j hj ↦ absurd hj (not_lt.2 (Fin.le_last j)), (hmem p hp).2.2 1⟩
  have h₀ : ∀ x ∈ e '' S, ∀ x' ∈ e '' S, x.2 0 = x'.2 0 := by
    refine fun x hx x' hx' ↦ subsingleton_of_interior_eq_empty (hcoord 0) (image_mono ?_)
      (hwall 0 x.2) (mem_image_of_mem _ hx) (mem_image_of_mem _ hx')
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(hmem p hp).1, (hmem p hp).2.1, fun j hj ↦ ?_, (hmem p hp).2.2 0⟩
    obtain rfl : j = 1 := le_antisymm (Fin.le_last j) (Fin.one_le_of_ne_zero hj.ne')
    exact h₁ _ (mem_image_of_mem _ hp) x hx
  intro _ ⟨_, ⟨p, hp, rfl⟩, hxp⟩ _ ⟨_, ⟨p', hp', rfl⟩, hxp'⟩
  have := hthin.isTotallyDisconnected (e p).2 (e '' S) (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨(hmem q hq).1, funext (Fin.forall_fin_two.2
        ⟨h₀ _ (mem_image_of_mem _ hq) _ (mem_image_of_mem _ hp),
          h₁ _ (mem_image_of_mem _ hq) _ (mem_image_of_mem _ hp)⟩)⟩)
    (hSc.image e he.continuousOn) (mem_image_of_mem _ hp) (mem_image_of_mem _ hp')
  rw [← hxp, ← hxp', hpt p.1, hpt p'.1]
  exact congrArg (·, stdSimplex.vertex 0) this

/-- **A good member thin along the wall has a flattening function.** -/
theorem isFlattenable_of_thin (hz : IsAdmissible goodSide z) {lo hi : Fin 2 → ℝ}
    (hwin : ∀ p ∈ wallWindow z, p.1.1.2 ∈ Icc lo hi)
    (hthin : IsThinOver z.family (stdSimplex.vertex 0) lo hi)
    (hwall : IsWallThinOver z.family (stdSimplex.vertex 0) lo hi) : IsFlattenable z := by
  obtain ⟨N, hN⟩ := Strata.exists_isChartBound_succ z.family
  have : CompactSpace (wallWindow z) := isCompact_iff_compactSpace.1 (isCompact_wallWindow z)
  let f : wallWindow z → Coords (N + 1) := fun p ↦ projLinear 2 (N + 1) p.1.1.1
  let V : wallWindow z → Coords (N + 1) := fun p ↦
    projLinear 2 (N + 1) (levelVector (frame z p))
  let φ : Coords (N + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
  have hf : Continuous f := (continuous_coords z _).comp continuous_subtype_val
  have hinj : Function.Injective f := fun p p' h ↦ by
    have hs : p.1.1.2 = p'.1.1.2 := Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
    refine Subtype.ext (Subtype.ext ?_)
    rw [← inclPoint_projLinear (hN.zero _ p.1.2), ← inclPoint_projLinear (hN.zero _ p'.1.2)]
    exact congrArg _ (Prod.ext h hs)
  have hφV : ∀ p, φ (V p) = -wallSlope (frame z p) := fun p ↦ by
    simp [φ, V, projLinear, levelVector, wallSlope, wallDiff, wallCoord,
      CobordismGeneral.Slices.lastTimes, show Fin.last 1 = 1 from rfl]
    ring
  have hZ : IsTotallyDisconnected {p | φ (V p) = 0} := by
    simp only [hφV, neg_eq_zero]
    exact isTotallyDisconnected_wallCritical hwin hthin hwall
  have hne : ∀ p, φ (V p) = 0 → V p ≠ 0 := fun p hp hV ↦ by
    rw [hφV, neg_eq_zero] at hp
    set w := frame z p.1
    obtain ⟨hli, hmem⟩ : (frameType 2 2).IsAdmissible (verticalTangent z.family.total p.1.1) w :=
      (z.str : TangentField _ z.family.total).isAdmissible p.1
    have hb : 0 < (w 1).2 1 :=
      ((hz.1 p.1).2 p.2.1).resolve_right (by rw [hp, mul_zero]; exact lt_irrefl 0)
    have hv : levelVector w ∈ verticalTangent z.family.total p.1.1 :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (hmem 0)) (Submodule.smul_mem _ _ (hmem 1))
    obtain ⟨q, hq⟩ := exists_inclPoint (hN.zero p.1.1 p.1.2)
    rw [← hq, verticalTangent_inclPoint hN.zero] at hv
    obtain ⟨y, -, hy⟩ := hv
    change inclLinear 2 (N + 1) y = levelVector w at hy
    have hy0 : y = 0 := by
      have h : projLinear 2 (N + 1) (inclLinear 2 (N + 1) y) = 0 := hy ▸ hV
      rwa [show projLinear 2 (N + 1) (inclLinear 2 (N + 1) y) = y from projLinear_inclLinear _] at h
    rw [hy0, map_zero] at hy
    exact hb.ne' (Fintype.linearIndependent_iff.1 hli ![(w 1).2 1, -(w 0).2 1]
      (by simpa [Fin.sum_univ_two, levelVector, sub_eq_add_neg] using hy.symm) 0)
  -- the times of the wall stay between the intervals when moved a little
  obtain ⟨η, hη, hηG⟩ := (isCompact_range (X := wallWindow z)
    (f := fun p ↦ timeParam p.1.1) (continuous_timeParam.comp
      (continuous_subtype_val.comp continuous_subtype_val))).exists_cthickening_subset_open
    (isOpen_timeGap z.family.intervals) (by
      rintro _ ⟨p, rfl⟩
      exact timeParam_mem_timeGap (hz.2 0) p.2.1)
  obtain ⟨A, hA⟩ := (isCompact_range (X := wallWindow z) (f := fun p ↦ |timesDet (frame z p)|)
    ((continuous_timesDet.comp (continuous_frame z)).comp continuous_subtype_val).abs).bddAbove
  obtain ⟨g, hg, hgη, hgA⟩ := exists_small_fderiv_ge hf hinj
    ((projLinear 2 (N + 1)).continuous.comp
      ((continuous_levelVector z).comp continuous_subtype_val)) φ
    (fun p ↦ p.2.1) hZ hne hη (A + 1)
  refine ⟨N + 1, g, hg, fun p hp ↦ ⟨?_, fun θ hθ ↦ hηG ?_⟩⟩
  · have h₁ : A + 1 ≤ fderiv ℝ g (f ⟨p, hp⟩) (V ⟨p, hp⟩) := hgA ⟨p, hp⟩
    have h₂ : |timesDet (frame z p)| ≤ A := hA ⟨⟨p, hp⟩, rfl⟩
    have h₃ := neg_abs_le (timesDet (frame z p))
    simp only [f, V] at h₁
    linarith
  · refine Metric.mem_cthickening_of_dist_le _ (timeParam p.1) _ _ ⟨⟨p, hp⟩, rfl⟩ ?_
    simp only [timeParam, Prod.dist_eq, dist_self, max_le_iff, hη.le, and_true]
    rw [dist_self_add_left, Pi.norm_single, Real.norm_eq_abs, abs_mul, abs_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans (hgη _)

end CobordismProgram.Walls.Planar
