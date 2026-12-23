import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Move
import Canon.CobordismProgram.Wall.Proofs.Labels.Lift
import Canon.CobordismProgram.Wall.Proofs.Labels.Values

/-!
# Changing the last time and the labels of a wall in a box

A small function of the coordinates of a box of the wall, supported in a compact part over
parameters away from the boundary, is added to the last time of the wall, and any change of the
labels supported there is made along with it, by a deformation of the family through families with
a wall which fixes the boundary.

## Main results

* `CobordismProgram.Wall.exists_concatenation_walled`: deformations through families with a wall
  concatenate.
* `CobordismProgram.Wall.exists_wallBoxMove`: the time and the labels of the wall changed.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType)
open CobordismGeneral.FramedFunctions (Coords StraightBox IsCoordinates IsMovedStraight
  criticalSet exists_nonneg_cutoff exists_criticalSet_moved exists_isMovedStraight labelReading
  mixFrame mixFrame_one value_moveField CoordEnd)
open CobordismLow.Generic (Move IsChartBound atParam)
open CobordismLow.Opens (value)
open CobordismLow.Tower (Deformation)
open scoped Topology unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Wall

/-- Deformations through families with a wall fixing a set concatenate to one. -/
theorem exists_concatenation_walled {n m : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory}
    {L : Type} [TopologicalSpace L]
    {x y z : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}
    {S : Set (TopologicalSimplex b.len)} {G : Deformation x y} {H : Deformation y z}
    (hG : G.FixesOver S) (hG' : G.KeepsOver IsWalled univ) (hH : H.FixesOver S)
    (hH' : H.KeepsOver IsWalled univ) :
    ∃ K : Deformation x z, K.FixesOver S ∧ K.KeepsOver IsWalled univ := by
  obtain ⟨K, hK⟩ := CobordismLow.Tower.exists_concatenation G H
  exact ⟨K, fun s hs Q hQ ↦ hK Q {s} (hG s hs Q hQ) (hH s hs Q (hG.atParam_eq hs ▸ hQ)),
    hK IsWalled univ hG' hH'⟩

variable {n m N : ℕ} {k : Fin (n + 2) → ℕ} {b : SimplexCategory} {L : Type} [TopologicalSpace L]
  [AddCommGroup L] [Module ℝ L] [ContinuousSMul ℝ L] [ContinuousAdd L] [TietzeExtension.{0} L]
  {x : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b}
  {W : Set (Coords (n + 1) (N + 1) × TopologicalSimplex b.len)}
  {ξ : Coords (n + 1) (N + 1) × TopologicalSimplex b.len → Fin (n + 1) → ℝ}

omit [AddCommGroup L] [Module ℝ L] [ContinuousSMul ℝ L] [ContinuousAdd L]
  [TietzeExtension.{0} L] in
/-- A cut-off with compact support in the domain of a box of the wall and over the open box of the
times of the family, one on the points of a compact part. -/
theorem exists_wallCutoff (hx : IsWalled x) (B : StraightBox (wallFamily hx) W ξ)
    {Z : Set ((Fin (n + 1) → ℝ) × TopologicalSimplex b.len)} (hZ : IsCompact Z)
    (hZB : Z ⊆ B.source) :
    ∃ κ : Coords (n + 1) (N + 1) × TopologicalSimplex b.len → ℝ, IsSmoothAlongFibres κ univ ∧
      IsCompact (tsupport κ) ∧ tsupport κ ⊆ B.domain ∧
      (∀ q ∈ tsupport κ, (Fin.cons (q.1.1 0) q.1.2, q.2) ∈ x.family.intervals.box) ∧
      ∀ p ∈ B.image Z, κ p = 1 := by
  let T : Set (Coords (n + 1) (N + 1) × TopologicalSimplex b.len) := {p | ∀ i : Fin (n + 2),
    (x.family.intervals i).lo 0 p.2 < (Fin.cons (p.1.1 0) p.1.2 : Fin (n + 2) → ℝ) i ∧
      (Fin.cons (p.1.1 0) p.1.2 : Fin (n + 2) → ℝ) i <
        (x.family.intervals i).hi (Fin.last _) p.2}
  have hT : IsOpen T := by
    have hc : ∀ i : Fin (n + 2), Continuous fun p : Coords (n + 1) (N + 1) ×
        TopologicalSimplex b.len ↦ (Fin.cons (p.1.1 0) p.1.2 : Fin (n + 2) → ℝ) i := fun i ↦ by
      induction i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; fun_prop
      | succ i => simp only [Fin.cons_succ]; fun_prop
    simp only [T, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt (((x.family.intervals i).continuous_lo 0).comp continuous_snd) (hc i)).inter
        (isOpen_lt (hc i) (((x.family.intervals i).continuous_hi _).comp continuous_snd))
  obtain ⟨κ, hκ, hκc, hκU, -, hκ1⟩ := exists_nonneg_cutoff (B.isCompact_image hZ hZB)
    (B.isOpen_domain.inter hT) fun p ⟨z, hz, e⟩ ↦ by
      subst e
      refine ⟨B.mem_domain z (hZB hz), fun i ↦ ?_⟩
      have h := x.family.isBordismFamily_total.mem_box _
        (wallPoint hx ⟨_, B.mem_total z (hZB hz)⟩).2 i
      induction i using Fin.cases with
      | zero => simpa [wallPoint, inclPoint_eq, inclLinear, timeParam, Folded.wallLift_apply]
          using h
      | succ i => simpa [wallPoint, inclPoint_eq, inclLinear, timeParam, Folded.wallLift_apply]
          using h
  exact ⟨κ, hκ, hκc, fun q hq ↦ (hκU hq).1, fun q hq i ↦ (hκU hq).2 i, hκ1⟩

/-- **The time and the labels of the wall changed in a box.** -/
theorem exists_wallBoxMove (hx : IsWalled x) (hN : IsChartBound x.family (N + 1))
    (hξ : IsCoordinates (wallFamily hx) W ξ) (B : StraightBox (wallFamily hx) W ξ)
    {U : Set (Coords (n + 1) (N + 1) × TopologicalSimplex b.len)} (hU : IsOpen U)
    (hcrit : criticalSet (wallFamily hx) (N + 1) ⊆ U)
    {Z : Set ((Fin (n + 1) → ℝ) × TopologicalSimplex b.len)}
    (hZ : IsCompact Z) (hZB : Z ⊆ B.source) (hbd : ∀ z ∈ Z, ∀ j, z.2 j ≠ 0) :
    ∃ ε > 0, ∀ h : (Fin (n + 1) → ℝ) × TopologicalSimplex b.len → ℝ,
      IsSmoothAlongFibres h univ → (∀ z ∉ Z, h z = 0) →
      (∀ z, |h z| ≤ ε ∧ ‖fibreDeriv h z‖ ≤ ε) →
      ∀ dl : (Fin (n + 1) → ℝ) × TopologicalSimplex b.len → L,
        ContinuousOn dl B.source → (∀ z ∉ Z, dl z = 0) →
        ∃ (y : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b) (hy : IsWalled y)
          (G : Deformation x y) (F : Move (n + 1) (N + 1) (TopologicalSimplex b.len))
          (W' : Set (Coords (n + 1) (N + 1) × TopologicalSimplex b.len))
          (ξ' : Coords (n + 1) (N + 1) × TopologicalSimplex b.len → Fin (n + 1) → ℝ)
          (hM : IsMovedStraight (labelReading L) F (wallFamily hx) W ξ (wallFamily hy) W' ξ'),
          G.FixesOver {s | ∃ j, s j = 0} ∧ G.KeepsOver IsWalled univ ∧
          IsChartBound y.family (N + 1) ∧ IsCoordinates (wallFamily hy) W' ξ' ∧
          criticalSet (wallFamily hy) (N + 1) ⊆ (fun q ↦ (F.chartMap q, q.2)) '' U ∧
          (∀ z ∈ B.source, (hM.box B).time z = B.time z + h z) ∧
          (∀ z ∈ B.source, ∀ hx' hy',
            (value (wallFamily hy) ⟨inclPoint (N + 1) (F.chartMap (B.chart z, z.2), z.2), hy'⟩).2 =
              (value (wallFamily hx) ⟨inclPoint (N + 1) (B.chart z, z.2), hx'⟩).2 + dl z) ∧
          ∀ p ∉ B.image Z, inclPoint (N + 1) p ∈ (wallFamily hx).family.total →
            (∀ᶠ e in 𝓝 p.1, F.change (e, p.2) = 0) ∧ ∀ hx' hy',
              (value (wallFamily hy) ⟨inclPoint (N + 1) (F.chartMap p, p.2), hy'⟩).2 =
                (value (wallFamily hx) ⟨inclPoint (N + 1) p, hx'⟩).2 := by
  obtain ⟨κ, hκ, hκc, hκd, hκbox, hκ1⟩ := exists_wallCutoff hx B hZ hZB
  obtain ⟨ε₀, hε₀, hlift⟩ := exists_liftedMove hx hN hξ.chartBound hκc hκbox
  obtain ⟨η, hη, hcritη⟩ := exists_criticalSet_moved (labelReading L) hξ.chartBound
    (hU.inter hξ.straight.isOpen) (subset_inter hcrit hξ.criticalSet_subset)
    (hκc.image (by fun_prop : Continuous fun q : Coords (n + 1) (N + 1) ×
      TopologicalSimplex b.len ↦ (q.1.2, q.2))) (by
      rintro _ ⟨q, hq, rfl⟩ i
      have h := hκbox q hq i.succ
      simp only [Fin.cons_succ] at h
      exact h)
  obtain ⟨C, hC0, hchg⟩ := B.exists_change hξ.straight hZ hZB hκ hκc hκd hκ1
  refine ⟨min ε₀ (η / 2) / C, by positivity, fun h hh hh0 hhε dl hdl hdl0 ↦ ?_⟩
  set ε := min ε₀ (η / 2) / C
  have hCε : C * ε = min ε₀ (η / 2) := by
    simp only [ε]
    field_simp
  obtain ⟨g₁, hg₁, hg₁T, hg₁le, hon₁, hoff₁, hgP₁⟩ := hchg ε (by positivity) h hh hh0 hhε
  -- only the times are changed
  let π : Coords (n + 1) (N + 1) →L[ℝ] Coords (n + 1) (N + 1) :=
    (ContinuousLinearMap.inr ℝ (Fin (N + 1) → ℝ) (Fin (n + 1) → ℝ)).comp
      (ContinuousLinearMap.snd ℝ _ _)
  have hπ : ‖π‖ ≤ 1 := π.opNorm_le_bound zero_le_one fun v ↦ by
    rw [one_mul]
    simp [π, Prod.norm_def]
  let g : Coords (n + 1) (N + 1) × TopologicalSimplex b.len → Coords (n + 1) (N + 1) :=
    fun q ↦ π (g₁ q)
  have hgle : ∀ q, ‖g q‖ ≤ C * ε ∧ ‖fibreDeriv g q‖ ≤ C * ε := fun q ↦ by
    refine ⟨((π.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hπ)).trans (hg₁le q).1,
      ?_⟩
    rw [show fibreDeriv g q = π.comp (fibreDeriv g₁ q) from
      (π.hasFDerivAt.comp q.1 (hg₁.hasFDerivAt trivial)).fderiv]
    exact ((π.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hπ)).trans
      (hg₁le q).2
  have hmin : C * ε ≤ ε₀ := hCε.trans_le (min_le_left _ _)
  obtain ⟨y₁, hy₁, G₁, F, hF, hchange, hG₁, hG₁', hN₁, hw₁⟩ := hlift g (hg₁.comp_left π)
    (fun q hq ↦ by simp [g, hg₁T q hq]) (fun q ↦ ⟨(hgle q).1.trans hmin, (hgle q).2.trans hmin⟩)
    (fun q ↦ by simp [g, π]) (Prod.snd '' Z) (hZ.image continuous_snd)
    (by rintro _ ⟨z, hz, rfl⟩; exact hbd z hz) fun q hq ↦ hgP₁ q fun e ↦ hq (by simp [g, e])
  -- the labels of the moved wall
  obtain ⟨c₀, hc₀P, hc₀box, hc₀off⟩ := B.exists_valueChange hξ.straight hξ.chartBound hZ hZB hdl
    hdl0
  have hmem : ∀ {p}, p ∈ (wallFamily hy₁).family.total →
      p ∈ (Move.moveField (wallFamily hx) hF).family.total := fun hp ↦ hw₁ ▸ hp
  let cz : C((wallFamily hy₁).family.total, L) :=
    ⟨fun p ↦ c₀ (hF.oldPoint ⟨p.1, hmem p.2⟩),
      c₀.continuous.comp ((F.homeo.symm.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨y, hy, G₂, hf, hyf, hG₂, hval, hmember⟩ := exists_liftedValues hy₁
    (ContinuousMap.const _ (1 : CoordEnd n)) (fun _ ↦ by simp) (fun _ ↦ rfl) cz
    (CobordismLow.isClosed_setOf_exists_eq_zero (ι := Fin (b.len + 1))) (fun _ _ _ ↦ rfl)
    fun p ⟨j, hj⟩ ↦ hc₀P _ fun ⟨z, hz, e⟩ ↦ hbd z hz j (by
      rw [e]; exact hj)
  obtain ⟨K, hK, hK'⟩ := exists_concatenation_walled hG₁' hG₁ hG₂ fun s _ r ↦ (hmember s r).1
  -- the wall of the last family
  have hfam : (wallFamily hy).family = (Move.moveField (wallFamily hx) hF).family := by
    rw [hf, hw₁]
  have hto : ∀ {p}, p ∈ (wallFamily hy).family.total →
      p ∈ (Move.moveField (wallFamily hx) hF).family.total := fun hp ↦ hfam ▸ hp
  have hmoved : ∀ p (hp : p ∈ (wallFamily hy).family.total),
      value (wallFamily hy) ⟨p, hp⟩ =
        ((value (Move.moveField (wallFamily hx) hF) ⟨p, hto hp⟩).1,
          (value (Move.moveField (wallFamily hx) hF) ⟨p, hto hp⟩).2 +
            c₀ (hF.oldPoint ⟨p, hto hp⟩)) := fun p hp ↦ by
    rw [hval p hp]
    have key : ∀ {w w' : StructuredFamily (fieldStructure (labelType (n + 1) L)) m
        (fun i ↦ k i.succ) b}, w = w' → ∀ (h : p ∈ w.family.total) (h' : p ∈ w'.family.total),
          value w ⟨p, h⟩ = value w' ⟨p, h'⟩ := by
      rintro w _ rfl _ _; rfl
    rw [key hw₁ (hf ▸ hp) (hto hp)]
    exact Prod.ext (mixFrame_one _) rfl
  obtain ⟨W', ξ', hM⟩ := exists_isMovedStraight hξ.straight hξ.chartBound hF hfam
    fun p hp ↦ by rw [hmoved p hp]; rfl
  have hcr : criticalSet (wallFamily hy) (N + 1) ⊆
      (fun q ↦ (F.chartMap q, q.2)) '' (U ∩ W) := fun q' hq' ↦ by
    obtain ⟨q, hq, e⟩ := hcritη F hF
      (fun q hq ↦ by
        rw [hchange]
        simp [g, hg₁T q fun h' ↦ hq ⟨q, h', rfl⟩])
      (fun q ↦ by
        rw [hchange]
        exact ((hgle q).2.trans_eq hCε).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη)))
      q' (by
        obtain ⟨h₁, h₂⟩ :=
          (CobordismGeneral.FramedFunctions.mem_criticalSet_iff (labelReading L)).1 hq'
        refine (CobordismGeneral.FramedFunctions.mem_criticalSet_iff (labelReading L)).2
          ⟨hto h₁, fun i ↦ ?_⟩
        have := h₂ i
        rwa [hmoved _ h₁] at this)
    exact ⟨q, hq, e⟩
  have hold : ∀ q, ∀ (hx' : inclPoint (N + 1) q ∈ (wallFamily hx).family.total)
      (hy' : inclPoint (N + 1) (F.chartMap q, q.2) ∈ (wallFamily hy).family.total),
      (value (wallFamily hy) ⟨_, hy'⟩).2 =
        (value (wallFamily hx) ⟨_, hx'⟩).2 + c₀ ⟨_, hx'⟩ := fun q hx' hy' ↦ by
    rw [hmoved _ hy']
    change (value (Move.moveField (wallFamily hx) hF) ⟨_, hto hy'⟩).2 + c₀ _ = _
    rw [show hF.oldPoint ⟨inclPoint (N + 1) (F.chartMap q, q.2), hto hy'⟩ =
      ⟨inclPoint (N + 1) q, hx'⟩ from
      Subtype.ext (F.homeo.symm_apply_eq.2 (F.apply_inclPoint q).symm), value_moveField hF hx']
    rfl
  refine ⟨y, hy, K, F, W', ξ', hM, hK, hK',
    ⟨fun p hp ↦ hN₁.zero p (hyf ▸ hp), fun β ↦ hyf ▸ hN₁.part β, hyf ▸ hN₁.total⟩,
    ⟨hM.chartBound, hM.straight, fun q' hq' ↦ ?_⟩, hcr.trans (image_mono inter_subset_left),
    fun z hz ↦ ?_, fun z hz hx' hy' ↦ ?_, fun p hp hpx ↦ ⟨?_, fun hx' hy' ↦ ?_⟩⟩
  · obtain ⟨q, hq, rfl⟩ := hcr hq'
    exact (hM.mem_domain q).2 hq.2
  · rw [hM.time_box, hchange]
    simp [g, π, hon₁ z hz]
  · rw [hold _ hx' hy', hc₀box z hz]
  · rw [hchange]
    filter_upwards [hoff₁ p hp hpx] with e he
    simp [g, he]
  · rw [hold _ hx' hy', hc₀off p hp, add_zero]

end CobordismProgram.Wall
