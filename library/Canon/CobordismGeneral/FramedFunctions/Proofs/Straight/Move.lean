import Canon.CobordismGeneral.FramedFunctions.Proofs.ConvexRidge
import Canon.CobordismGeneral.FramedFunctions.Proofs.Labels
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Change
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Moved
import Canon.CobordismGeneral.FramedFunctions.Proofs.Tracking
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.FixedDeformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.MoveDeformation
import Canon.CobordismLow.Structured.Proofs.Generic.SmallMove
import Canon.Lemmas.CobordismLow.Generic.SimplexBoundary

/-!
# Changing the last time and the labels in a box

A small function of the coordinates of a box, supported in a compact part over parameters away
from the boundary, is added to the last time by a move, and any change of the labels supported
there is made along with it.  This is a deformation fixing the boundary, the coordinates and the
boxes move along, the critical points stay in a given neighbourhood, and off the support the
members, near each point, and the labels do not change.  The deformation is tracked by a move
which keeps every point in a given open set around the family.

## Main results

* `CobordismGeneral.FramedFunctions.exists_rampedMove`: small changes over interior parameters.
* `CobordismGeneral.FramedFunctions.exists_movedLabelDeformation`: the labels of a moved family.
* `CobordismGeneral.FramedFunctions.StraightBox.exists_boxMove`: the time and the labels changed.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Generic (Move IsChartBound atParam exists_smallMove)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N : ℕ} {b : SimplexCategory}

/-- A neighbourhood of the points of a family contains them moved along small changes supported
over a compact part of the box. -/
theorem exists_pos_forall_add_smul_mem {k : Fin n → ℕ} (σ : BordismFamily n m k b.len)
    {T : Set (Coords n N × TopologicalSimplex b.len)} (hT : IsCompact T)
    (hTbox : ∀ q ∈ T, (q.1.2, q.2) ∈ σ.intervals.box)
    {U : Set (Coords n N × TopologicalSimplex b.len)} (hU : IsOpen U)
    (hσU : ∀ q, inclPoint N q ∈ σ.total → q ∈ U) :
    ∃ δ > 0, ∀ g : Coords n N × TopologicalSimplex b.len → Coords n N, (∀ q ∉ T, g q = 0) →
      (∀ q, ‖g q‖ ≤ δ) → ∀ q, inclPoint N q ∈ σ.total → ∀ c : ℝ, |c| ≤ 1 →
        (q.1 + c • g q, q.2) ∈ U := by
  have hR : IsCompact (T ∩ inclPoint N ⁻¹' σ.total) := by
    refine hT.of_isClosed_subset ?_ inter_subset_left
    have he : T ∩ inclPoint N ⁻¹' σ.total = T ∩ inclPoint N ⁻¹' (σ.total ∩ timeParam ⁻¹'
        ((fun q : Coords n N × TopologicalSimplex b.len ↦ (q.1.2, q.2)) '' T)) :=
      Set.ext fun q ↦ ⟨fun h ↦ ⟨h.1, h.2, q, h.1, rfl⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
    rw [he]
    exact hT.isClosed.inter ((σ.isBordismFamily_total.proper _ (hT.image (by fun_prop))
      (by rintro _ ⟨q, hq, rfl⟩; exact hTbox q hq)).isClosed.preimage (continuous_inclPoint N))
  obtain ⟨δ, hδ, hsub⟩ := hR.exists_cthickening_subset_open hU fun q hq ↦ hσU q hq.2
  refine ⟨δ, hδ, fun g hg0 hgδ q hq c hc ↦ ?_⟩
  by_cases hqT : q ∈ T
  · refine hsub (Metric.mem_cthickening_of_dist_le _ q δ _ ⟨hqT, hq⟩ ?_)
    rw [Prod.dist_eq, dist_self, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) hc).trans (hgδ q)) hδ.le
  · simpa [hg0 q hqT] using hσU q hq

/-- **A small change made over interior parameters.** Changes small enough of the ambient
coordinates with support in a compact part of the box are made by moves, by deformations fixing
the boundary, when only parameters away from it have any change. -/
theorem exists_rampedMove {k : Fin n → ℕ} {D : FieldType n}
    {x : StructuredFamily (fieldStructure D) m k b} (hN : IsChartBound x.family N)
    {T : Set (Coords n N × TopologicalSimplex b.len)} (hT : IsCompact T)
    (hTbox : ∀ q ∈ T, (q.1.2, q.2) ∈ x.family.intervals.box)
    {U : Set (Coords n N × TopologicalSimplex b.len)} (hU : IsOpen U)
    (hxU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U) :
    ∃ ε > 0, ∀ g : Coords n N × TopologicalSimplex b.len → Coords n N,
      IsSmoothAlongFibres g univ → (∀ q ∉ T, g q = 0) →
      (∀ q, ‖g q‖ ≤ ε ∧ ‖fibreDeriv g q‖ ≤ ε) →
      ∀ P₁ : Set (TopologicalSimplex b.len), IsCompact P₁ → (∀ s ∈ P₁, ∀ j, s j ≠ 0) →
        (∀ q, g q ≠ 0 → q.2 ∈ P₁) →
        ∃ (F : Move n N (TopologicalSimplex b.len)) (hF : F.Fits x.1)
          (G₀ : CobordismLow.Tower.Deformation x (Move.moveField x hF)), F.change = g ∧
          G₀.FixesOver {s | ∃ j, s j = 0} ∧ IsTracked G₀ N U := by
  obtain ⟨ε₁, hε₁, hsmall⟩ := exists_smallMove x.family hN hT hTbox
  obtain ⟨δ, hδ, htube⟩ := exists_pos_forall_add_smul_mem x.family hT hTbox hU hxU
  refine ⟨min ε₁ δ, lt_min hε₁ hδ, fun g hg hgT hgε' P₁ hP₁ hbd hgP ↦ ?_⟩
  have hgε : ∀ q, ‖g q‖ ≤ ε₁ ∧ ‖fibreDeriv g q‖ ≤ ε₁ := fun q ↦
    ⟨(hgε' q).1.trans (min_le_left _ _), (hgε' q).2.trans (min_le_left _ _)⟩
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed
    (CobordismLow.isClosed_setOf_exists_eq_zero (ι := Fin (b.len + 1))) hP₁.isClosed
    (Set.disjoint_left.2 fun s hs hs' ↦ hs.elim (hbd s hs'))
  let ramp : ℝ → ℝ := fun θ ↦ min 1 (max 0 θ)
  have hramp : ∀ θ, |ramp θ| ≤ 1 := fun θ ↦
    abs_le.2 ⟨neg_one_lt_zero.le.trans (le_min zero_le_one (le_max_left _ _)), min_le_left _ _⟩
  let gu : Coords n N × (TopologicalSimplex b.len × ℝ) → Coords n N := fun q ↦
    ramp q.2.2 • g (q.1, q.2.1)
  have hgu : IsSmoothAlongFibres gu univ := HigherBord.isSmoothAlongFibres_smul isOpen_univ
    (IsSmoothAlongFibres.of_contDiff_param (g := fun v : Coords n N × ℝ ↦ v.2) contDiff_snd
      (show Continuous fun w : TopologicalSimplex b.len × ℝ ↦ ramp w.2 by fun_prop) univ)
    ((hg.pullback (g := fun w : TopologicalSimplex b.len × ℝ ↦ w.1) continuous_fst).mono
      (by simp))
  obtain ⟨Fu, hFu, hfit⟩ := hsmall
    (⟨Prod.fst, continuous_fst⟩ : C(TopologicalSimplex b.len × ℝ, _)) gu hgu
    (fun q hq ↦ by simp [gu, hgT (q.1, q.2.1) hq])
    (fun q ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hramp _)).trans (hgε _).1)
    fun q ↦ by
      have hd : fibreDeriv gu q = ramp q.2.2 • fibreDeriv g (q.1, q.2.1) :=
        fderiv_fun_const_smul
          ((hg.hasFDerivAt (q := (q.1, q.2.1)) trivial).differentiableAt) (ramp q.2.2)
      rw [hd, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hramp _)).trans (hgε _).2
  obtain ⟨G₀, hfam, hG₀⟩ := CobordismLow.Tower.exists_moveDeformation x Fu
    (fun e s ↦ by simp [hFu, gu, ramp]) hfit χ
  let w := CobordismLow.Tower.scaledValues χ (ContinuousMap.id _)
    (ContinuousMap.const (TopologicalSimplex b.len) (1 : unitInterval))
  have hchange : (Fu.pull w).change = g := funext fun q ↦ by
    change Fu.change (q.1, (q.2, ((1 : unitInterval) : ℝ) • χ q.2)) = g q
    rw [hFu]
    by_cases hq : g q = 0
    · simp [gu, hq]
    · simp [gu, ramp, hχ1 (hgP q hq)]
  have hx : pullField (ContinuousMap.id _) x = x :=
    StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl
  have key : ∀ (x' : StructuredFamily (fieldStructure D) m k b), x' = x →
      ∀ h' : (Fu.pull w).Fits x'.1, ∃ h : (Fu.pull w).Fits x.1,
        Move.moveField x' h' = Move.moveField x h := by
    rintro _ rfl h'
    exact ⟨h', rfl⟩
  obtain ⟨hF', heq⟩ := key _ hx (hfit b w)
  revert G₀
  rw [heq]
  intro G₀ hfam hG₀
  refine ⟨Fu.pull w, hF', G₀, hchange, fun s hs Q hQ ↦ hG₀ Q {s}
    (fun t ht ↦ hχ0 ((mem_singleton_iff.1 ht).symm ▸ hs))
    fun t ht ↦ (mem_singleton_iff.1 ht).symm ▸ hQ,
    IsTracked.of_move (Fu.pull ⟨fun v ↦ (v.1, (v.2 : ℝ) • χ v.1), by fun_prop⟩)
      (fun e s ↦ by simp [Move.pull, hFu, gu, ramp])
      (fun {a} u r ↦ ⟨hfit a (CobordismLow.Tower.scaledValues χ u r), hfam a u r⟩)
      (fun q hq r ↦ ?_) hN⟩
  change (q.1 + Fu.change (q.1, (q.2, (r : ℝ) • χ q.2)), q.2) ∈ U
  rw [hFu]
  exact htube g hgT (fun q ↦ (hgε' q).1.trans (min_le_right _ _)) _ hq _ (hramp _)

variable {k : Fin (n + 1) → ℕ} {L : Type} [TopologicalSpace L] [AddCommGroup L] [Module ℝ L]
  [ContinuousSMul ℝ L] [ContinuousAdd L]
  {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}
  {W : Set (Coords (n + 1) N × TopologicalSimplex b.len)}
  {ξ : Coords (n + 1) N × TopologicalSimplex b.len → Fin (n + 1) → ℝ}

omit [AddCommGroup L] [Module ℝ L] [ContinuousSMul ℝ L] [ContinuousAdd L] in
/-- A cut-off with compact support in the domain of a box and over the open box of times, one on
the points of a compact part. -/
theorem StraightBox.exists_boxCutoff (B : StraightBox x W ξ)
    {Z : Set ((Fin (n + 1) → ℝ) × TopologicalSimplex b.len)} (hZ : IsCompact Z)
    (hZB : Z ⊆ B.source) :
    ∃ κ : Coords (n + 1) N × TopologicalSimplex b.len → ℝ, IsSmoothAlongFibres κ univ ∧
      IsCompact (tsupport κ) ∧ tsupport κ ⊆ B.domain ∧
      (∀ q ∈ tsupport κ, (q.1.2, q.2) ∈ x.family.intervals.box) ∧ ∀ p ∈ B.image Z, κ p = 1 := by
  have htimes : IsOpen {p : Coords (n + 1) N × TopologicalSimplex b.len | ∀ i,
      (x.family.intervals i).lo 0 p.2 < p.1.2 i ∧
        p.1.2 i < (x.family.intervals i).hi (Fin.last _) p.2} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt (((x.family.intervals i).continuous_lo 0).comp continuous_snd) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (((x.family.intervals i).continuous_hi _).comp continuous_snd))
  obtain ⟨κ, hκ, hκc, hκU, -, hκ1⟩ := exists_nonneg_cutoff (B.isCompact_image hZ hZB)
    (B.isOpen_domain.inter htimes) fun p ⟨z, hz, e⟩ ↦ by
      subst e
      refine ⟨B.mem_domain z (hZB hz), fun i ↦ ?_⟩
      simpa [inclPoint_eq, inclLinear, timeParam] using
        x.family.isBordismFamily_total.mem_box _ (B.mem_total z (hZB hz)) i
  exact ⟨κ, hκ, hκc, fun q hq ↦ (hκU hq).1, fun q hq i ↦ (hκU hq).2 i, hκ1⟩

/-- The labels of a moved family changed by a function on the members which vanishes over the
boundary, by a deformation fixing it. -/
theorem exists_movedLabelDeformation {F : Move (n + 1) N (TopologicalSimplex b.len)}
    (hF : F.Fits x.1) (c₀ : C(x.family.total, L))
    (hc₀ : ∀ p, (∃ j, p.1.2 j = 0) → c₀ p = 0) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
      (G : CobordismLow.Tower.Deformation (Move.moveField x hF) y)
      (hy : y.family = (Move.moveField x hF).family), G.FixesOver {s | ∃ j, s j = 0} ∧
      (∀ s r, (G.member s r).family = (atParam (Move.moveField x hF) s).family) ∧
      (∀ p (hp : p ∈ y.family.total), (labelReading L).frame (value y ⟨p, hp⟩) =
        (labelReading L).frame (value (Move.moveField x hF) ⟨p, hy ▸ hp⟩)) ∧
      ∀ q, ∀ (hx : inclPoint N q ∈ x.family.total)
        (hy' : inclPoint N (F.chartMap q, q.2) ∈ y.family.total),
        (value y ⟨_, hy'⟩).2 = (value x ⟨_, hx⟩).2 + c₀ ⟨_, hx⟩ := by
  let cz : C((Move.moveField x hF).family.total, L) :=
    ⟨fun p ↦ c₀ (hF.oldPoint p),
      c₀.continuous.comp ((F.homeo.symm.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨y, G₁, hy, hmem, hval, hG₁⟩ := exists_labelDeformation (Move.moveField x hF) cz
  refine ⟨y, G₁, hy, fun s hs Q hQ ↦ hG₁ Q {s} (fun p hp ↦ hc₀ _ ?_)
    fun t ht ↦ (mem_singleton_iff.1 ht).symm ▸ hQ, hmem,
    fun p hp ↦ (congrArg Prod.fst (hval p hp) :),
    fun q hx hy' ↦ ?_⟩
  · rw [show (hF.oldPoint p).1.2 = p.1.2 from rfl, mem_singleton_iff.1 hp]
    exact hs
  · have hz : inclPoint N (F.chartMap q, q.2) ∈ (Move.moveField x hF).family.total := by
      rw [← hy]; exact hy'
    rw [hval _ hy']
    change (value (Move.moveField x hF) ⟨_, hz⟩).2 + c₀ (hF.oldPoint ⟨_, hz⟩) = _
    rw [show hF.oldPoint ⟨_, hz⟩ = ⟨inclPoint N q, hx⟩ from
      Subtype.ext (F.homeo.symm_apply_eq.2 (F.apply_inclPoint q).symm), value_moveField hF hx hz]
    rfl

/-- **The time and the labels changed in a box.** -/
theorem StraightBox.exists_boxMove (B : StraightBox x W ξ) (hξ : IsCoordinates x W ξ)
    {U : Set (Coords (n + 1) N × TopologicalSimplex b.len)} (hU : IsOpen U)
    (hcrit : criticalSet x N ⊆ U) {Z : Set ((Fin (n + 1) → ℝ) × TopologicalSimplex b.len)}
    (hZ : IsCompact Z) (hZB : Z ⊆ B.source) (hbd : ∀ z ∈ Z, ∀ j, z.2 j ≠ 0)
    {U₀ : Set (Coords (n + 1) N × TopologicalSimplex b.len)} (hU₀ : IsOpen U₀)
    (hxU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U₀) :
    ∃ ε > 0, ∀ h : (Fin (n + 1) → ℝ) × TopologicalSimplex b.len → ℝ,
      IsSmoothAlongFibres h univ → (∀ z ∉ Z, h z = 0) →
      (∀ z, |h z| ≤ ε ∧ ‖fibreDeriv h z‖ ≤ ε) →
      ∀ dl : (Fin (n + 1) → ℝ) × TopologicalSimplex b.len → L,
        ContinuousOn dl B.source → (∀ z ∉ Z, dl z = 0) →
        ∃ (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
          (G : CobordismLow.Tower.Deformation x y)
          (F : Move (n + 1) N (TopologicalSimplex b.len))
          (W' : Set (Coords (n + 1) N × TopologicalSimplex b.len))
          (ξ' : Coords (n + 1) N × TopologicalSimplex b.len → Fin (n + 1) → ℝ)
          (hM : IsMovedStraight (labelReading L) F x W ξ y W' ξ'),
          G.FixesOver {s | ∃ j, s j = 0} ∧ IsTracked G N U₀ ∧ IsCoordinates y W' ξ' ∧
          criticalSet y N ⊆ (fun q ↦ (F.chartMap q, q.2)) '' U ∧
          (∀ z ∈ B.source, (hM.box B).time z = B.time z + h z) ∧
          (∀ z ∈ B.source, ∀ hx hy,
            (value y ⟨inclPoint N (F.chartMap (B.chart z, z.2), z.2), hy⟩).2 =
              (value x ⟨inclPoint N (B.chart z, z.2), hx⟩).2 + dl z) ∧
          ∀ p ∉ B.image Z, inclPoint N p ∈ x.family.total →
            (∀ᶠ e in 𝓝 p.1, F.change (e, p.2) = 0) ∧ ∀ hx hy,
              (value y ⟨inclPoint N (F.chartMap p, p.2), hy⟩).2 =
                (value x ⟨inclPoint N p, hx⟩).2 := by
  -- a cut-off on the ambient space
  have hN := hξ.chartBound
  obtain ⟨κ, hκ, hκc, hκd, hκbox, hκ1⟩ := B.exists_boxCutoff hZ hZB
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_rampedMove hN hκc hκbox hU₀ hxU
  have hK : IsCompact ((fun q : Coords (n + 1) N × TopologicalSimplex b.len ↦ (q.1.2, q.2)) ''
      tsupport κ) := hκc.image (by fun_prop)
  obtain ⟨η, hη, hcritη⟩ := exists_criticalSet_moved (labelReading L) hN
    (hU.inter hξ.straight.isOpen) (subset_inter hcrit hξ.criticalSet_subset) hK (by
      rintro _ ⟨q, hq, rfl⟩
      exact hκbox q hq)
  obtain ⟨C, hC0, hchg⟩ :=
    B.exists_change hξ.straight hZ hZB hκ hκc hκd hκ1
  refine ⟨min ε₀ (η / 2) / C, by positivity, fun h hh hh0 hhε dl hdl hdl0 ↦ ?_⟩
  set ε := min ε₀ (η / 2) / C
  have hCε : C * ε = min ε₀ (η / 2) := by
    simp only [ε]
    field_simp
  obtain ⟨g, hg, hgT, hgle, hon, hoff, hgP⟩ := hchg ε (by positivity) h hh hh0 hhε
  have hmin : C * ε ≤ ε₀ := hCε.trans_le (min_le_left _ _)
  obtain ⟨F, hF, G₀, hchange, hG₀, htr₀⟩ := hsmall g hg hgT
    (fun q ↦ ⟨(hgle q).1.trans hmin, (hgle q).2.trans hmin⟩) (Prod.snd '' Z)
    (hZ.image continuous_snd) (by rintro _ ⟨z, hz, rfl⟩; exact hbd z hz) hgP
  -- the labels
  obtain ⟨c₀, hc₀P, hc₀box, hc₀off⟩ :=
    B.exists_valueChange hξ.straight hN hZ hZB hdl hdl0
  obtain ⟨y, G₁, hy, hG₁, hmem, hfr, hvy⟩ := exists_movedLabelDeformation hF c₀ fun p ⟨j, hj⟩ ↦
    hc₀P _ fun ⟨z, hz, e⟩ ↦ hbd z hz j (by rw [e]; exact hj)
  obtain ⟨W', ξ', hM⟩ := exists_isMovedStraight hξ.straight hN hF hy hfr
  obtain ⟨G, htr, -, hfix⟩ := exists_concatenation_tracked G₀ G₁ htr₀
    (.of_family hmem htr₀.choose_spec.mem_last (hy ▸ hM.chartBound))
  have hG := hfix _ hG₀ hG₁
  have hcr : criticalSet y N ⊆ (fun q ↦ (F.chartMap q, q.2)) '' (U ∩ W) := fun q' hq' ↦ by
    obtain ⟨q, hq, e⟩ := hcritη F hF
      (fun q hq ↦ by rw [hchange]; exact hgT q fun h' ↦ hq ⟨q, h', rfl⟩)
      (fun q ↦ by
        rw [hchange]
        exact ((hgle q).2.trans_eq hCε).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη)))
      q' (by
        obtain ⟨h₁, h₂⟩ := (FramedFunctions.mem_criticalSet_iff (labelReading L)).1 hq'
        refine (FramedFunctions.mem_criticalSet_iff (labelReading L)).2 ⟨hy ▸ h₁, fun i ↦ ?_⟩
        rw [← hfr _ h₁]
        exact h₂ i)
    exact ⟨q, hq, e⟩
  refine ⟨y, G, F, W', ξ', hM, hG, htr, ⟨hM.chartBound, hM.straight, fun q' hq' ↦ ?_⟩,
    hcr.trans (image_mono inter_subset_left), fun z hz ↦ ?_, fun z hz hx hy' ↦ ?_,
    fun p hp hpx ↦ ⟨?_, fun hx hy' ↦ ?_⟩⟩
  · obtain ⟨q, hq, rfl⟩ := hcr hq'
    exact (hM.mem_domain q).2 hq.2
  · rw [hM.time_box, hchange, hon z hz]
    simp
  · rw [hvy _ hx hy', hc₀box z hz]
  · rw [hchange]
    exact hoff p hp hpx
  · rw [hvy _ hx hy', hc₀off p hp, add_zero]

end CobordismGeneral.FramedFunctions
