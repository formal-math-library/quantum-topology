import Canon.CobordismLow.DimensionOne.Proofs.Circles.GapBump
import Canon.CobordismProgram.Strata.Proofs.WallShear.Tangent

/-!
# The last time along the wall

In a family of bordisms the wall is the part where the first coordinate of the position vanishes.
The family is transverse to it, also inside the cuts, when at each point of the wall some vertical
tangent vector leaves the wall and, over an interval in a direction, one which also keeps the times
from that direction on.  The last time is positive along the wall at a point when some vertical
tangent vector has both a positive first coordinate and a positive last time.  Over the intervals
this follows from transversality, and it holds on an open set, so it fails only on a compact set
with times in the gaps between the intervals.

## Main definitions

* `CobordismProgram.Strata.IsWallTransverse`, `CobordismProgram.Strata.IsPositiveAt`,
  `CobordismProgram.Strata.IsWallPositive`.
* `CobordismProgram.Strata.gapProduct`: the product of the gap bumps of all directions.

## Main results

* `CobordismProgram.Strata.IsWallTransverse.isPositiveAt`: the points over intervals.
* `CobordismProgram.Strata.exists_slope_bound`: one amount of shear makes every point positive.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.DimensionOne (gapBump)
open scoped Topology

noncomputable section

namespace CobordismProgram.Strata

variable {n m l : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory}

/-- A family is transverse to the wall, also inside its cuts. -/
structure IsWallTransverse (σ : BordismFamily (n + 1) m k l) : Prop where
  /-- At a point of the wall some tangent vector leaves the wall. -/
  exists_ne : ∀ p ∈ σ.total, p.1.1 0 = 0 → ∃ v ∈ verticalTangent σ.total p, v.1 0 ≠ 0
  /-- Over an interval one which keeps the times from its direction on leaves the wall. -/
  exists_ne_of_mem : ∀ p ∈ σ.total, p.1.1 0 = 0 → ∀ i j,
    p.1.2 i ∈ Icc ((σ.intervals i).lo j p.2) ((σ.intervals i).hi j p.2) →
      ∃ v ∈ verticalTangent σ.total p, v.1 0 ≠ 0 ∧ ∀ i', i ≤ i' → v.2 i' = 0

/-- With the last time increased by a multiple `a` of the first coordinate of the position, some
tangent vector increases both. -/
def IsPositiveAt (σ : BordismFamily (n + 1) m k l) (a : ℝ) (p : Point (n + 1) l) : Prop :=
  ∃ v ∈ verticalTangent σ.total p, 0 < v.1 0 ∧ 0 < v.2 (Fin.last n) + a * v.1 0

/-- The last time is positive along the whole wall. -/
def IsWallPositive (σ : BordismFamily (n + 1) m k l) : Prop :=
  ∀ p ∈ σ.total, p.1.1 0 = 0 → IsPositiveAt σ 0 p

/-- A larger multiple keeps positivity. -/
theorem IsPositiveAt.mono {σ : BordismFamily (n + 1) m k l} {a a' : ℝ} {p : Point (n + 1) l}
    (h : IsPositiveAt σ a p) (ha : a ≤ a') : IsPositiveAt σ a' p := by
  obtain ⟨v, hv, h₀, h₁⟩ := h
  exact ⟨v, hv, h₀, h₁.trans_le (by nlinarith)⟩

/-- At a point over an interval the last time is positive along the wall. -/
theorem IsWallTransverse.isPositiveAt {σ : BordismFamily (n + 1) m k b.len}
    (h : IsWallTransverse σ) {p : Point (n + 1) b.len} (hp : p ∈ σ.total) (h0 : p.1.1 0 = 0)
    {i : Fin (n + 1)} {j} (hij : p.1.2 i ∈ Icc ((σ.intervals i).lo j p.2)
      ((σ.intervals i).hi j p.2)) : IsPositiveAt σ 0 p := by
  obtain ⟨v, hv, hv0, hvt⟩ := h.exists_ne_of_mem p hp h0 i j hij
  obtain ⟨w, hw, hwt⟩ := σ.isBordismFamily_total.submersive p hp i j hij fun _ ↦ 1
  have hl : w.2 (Fin.last n) = 1 := hwt _ (Fin.le_last i)
  set ε : ℝ := (|w.1 0| + 1)⁻¹ with hεd
  have hε : 0 < ε := by positivity
  refine ⟨(v.1 0)⁻¹ • v + ε • w, add_mem (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hw),
    ?_, ?_⟩
  · have h₁ : ε * |w.1 0| < 1 := by
      rw [hεd, inv_mul_lt_iff₀ (by positivity)]
      linarith
    have h₂ : -(ε * |w.1 0|) ≤ ε * w.1 0 := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε.le
    simp [hv0]
    linarith
  · simp [hvt _ (Fin.le_last i), hl, hε]

/-- The product of the gap bumps of all directions. -/
def gapProduct (I : IntervalGrid k l) (q : (Fin (n + 1) → ℝ) × TopologicalSimplex l) : ℝ :=
  ∏ i, gapBump (I i) (q.1 i, q.2)

/-- The product is not negative. -/
theorem gapProduct_nonneg (I : IntervalGrid k l) (q) : 0 ≤ gapProduct I q :=
  Finset.prod_nonneg fun _ _ ↦ CobordismLow.DimensionOne.gapBump_nonneg _ _

/-- The product is continuous. -/
theorem continuous_gapProduct (I : IntervalGrid k l) : Continuous (gapProduct I) :=
  continuous_finsetProd _ fun i _ ↦ (CobordismLow.DimensionOne.continuous_gapBump _).comp
    (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)

/-- The product vanishes over every interval. -/
theorem gapProduct_eq_zero (I : IntervalGrid k l) {q : (Fin (n + 1) → ℝ) × TopologicalSimplex l}
    {i j} (h : q.1 i ∈ Icc ((I i).lo j q.2) ((I i).hi j q.2)) : gapProduct I q = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i)
    (CobordismLow.DimensionOne.gapBump_eq_zero _ (Or.inr ⟨j, h⟩))

/-- A compact part of the box contains all times where the product does not vanish. -/
theorem exists_isCompact_gaps (I : IntervalGrid k l) :
    ∃ K, IsCompact K ∧ K ⊆ I.box ∧ ∀ q, gapProduct I q ≠ 0 → q ∈ K := by
  choose B hB hBbox hBmem using fun i ↦ CobordismLow.DimensionOne.exists_isCompact_band (I i)
  refine ⟨((univ.pi fun i ↦ Prod.fst '' B i) ×ˢ univ) ∩ {q | ∀ i, (q.1 i, q.2) ∈ B i},
    ?_, fun q hq i ↦ hBbox i _ (hq.2 i), fun q hq ↦ ?_⟩
  · refine ((isCompact_univ_pi fun i ↦ (hB i).image continuous_fst).prod
      isCompact_univ).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ (hB i).isClosed.preimage (by fun_prop)
  · have hmem : ∀ i, (q.1 i, q.2) ∈ B i := fun i ↦ by
      refine hBmem i _ _ (by_contra fun hne ↦ hq ?_)
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (CobordismLow.DimensionOne.gapBump_eq_zero _ (Or.inl hne))
    exact ⟨⟨fun i _ ↦ ⟨_, hmem i, rfl⟩, trivial⟩, hmem⟩

/-- At a point of the wall where the last time is not positive the product is positive. -/
theorem IsWallTransverse.gapProduct_pos {σ : BordismFamily (n + 1) m k b.len}
    (h : IsWallTransverse σ) {p : Point (n + 1) b.len} (hp : p ∈ σ.total) (h0 : p.1.1 0 = 0)
    (hpos : ¬ IsPositiveAt σ 0 p) : 0 < gapProduct σ.intervals (timeParam p) := by
  have hno : ∀ i j, p.1.2 i ∉ Icc ((σ.intervals i).lo j p.2) ((σ.intervals i).hi j p.2) :=
    fun i j hij ↦ hpos (h.isPositiveAt hp h0 hij)
  refine Finset.prod_pos fun i _ ↦ CobordismLow.DimensionOne.gapBump_pos _ ⟨?_, ?_⟩ (hno i)
  · by_contra hle
    exact hno i 0 ⟨(σ.isBordismFamily_total.mem_box p hp i).1.le, not_lt.1 hle⟩
  · by_contra hle
    exact hno i _ ⟨not_lt.1 hle, (σ.isBordismFamily_total.mem_box p hp i).2.le⟩

/-- Positivity with a multiple which depends continuously on the point is open. -/
theorem isOpen_setOf_isPositiveAt (σ : BordismFamily (n + 1) m k b.len) {a : σ.total → ℝ}
    (ha : Continuous a) : IsOpen {p : σ.total | IsPositiveAt σ (a p) p.1} := by
  refine isOpen_iff_mem_nhds.2 fun p₀ ⟨v₀, hv₀, h₀, h₁⟩ ↦ ?_
  obtain ⟨v, hvc, hv0, hvT⟩ := exists_continuous_tangent σ p₀ hv₀
  have hf : ContinuousAt (fun p ↦ (v p).1 0) p₀ :=
    ((continuous_apply 0).comp continuous_fst).continuousAt.comp hvc
  have hg : ContinuousAt (fun p ↦ (v p).2 (Fin.last n) + a p * (v p).1 0) p₀ :=
    (((continuous_apply (Fin.last n)).comp continuous_snd).continuousAt.comp hvc).add
      (ha.continuousAt.mul hf)
  filter_upwards [hvT, hf.eventually_const_lt (show 0 < (v p₀).1 0 by rwa [hv0]),
    hg.eventually_const_lt (show 0 < (v p₀).2 (Fin.last n) + a p₀ * (v p₀).1 0 by rwa [hv0])]
    with p hp hp₀ hp₁ using ⟨v p, hp, hp₀, hp₁⟩

/-- **One amount of shear suffices.** Some multiple of the product of the gap bumps makes the last
time positive along the whole wall. -/
theorem exists_slope_bound {σ : BordismFamily (n + 1) m k b.len} (h : IsWallTransverse σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ σ.total, p.1.1 0 = 0 →
      IsPositiveAt σ (M * gapProduct σ.intervals (timeParam p)) p := by
  let φ : σ.total → ℝ := fun p ↦ gapProduct σ.intervals (timeParam p.1)
  have hφ : Continuous φ :=
    (continuous_gapProduct _).comp (continuous_timeParam.comp continuous_subtype_val)
  let B : Set σ.total := {p | p.1.1.1 0 = 0} ∩ {p | IsPositiveAt σ 0 p.1}ᶜ
  obtain ⟨K, hK, hKbox, hKmem⟩ := exists_isCompact_gaps σ.intervals
  have hB : IsCompact B := by
    have hC : IsCompact (Subtype.val ⁻¹' (timeParam ⁻¹' K) : Set σ.total) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
      exact σ.isBordismFamily_total.proper K hK hKbox
    refine hC.of_isClosed_subset
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isOpen_setOf_isPositiveAt σ continuous_const).isClosed_compl)
      fun p hp ↦ hKmem _ (h.gapProduct_pos p.2 hp.1 hp.2).ne'
  let U : ℕ → Set σ.total := fun M ↦ {p | IsPositiveAt σ (M * φ p) p.1}
  have hU : ∀ {M M' : ℕ}, M ≤ M' → U M ⊆ U M' := fun hM p hp ↦
    hp.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (gapProduct_nonneg _ _))
  obtain ⟨M, hM⟩ := hB.elim_directed_cover U
    (fun M ↦ isOpen_setOf_isPositiveAt σ (continuous_const.mul hφ))
    (fun p hp ↦ by
      obtain ⟨v, hv, hv0⟩ := h.exists_ne p.1 p.2 hp.1
      have hpos : 0 < φ p := h.gapProduct_pos p.2 hp.1 hp.2
      obtain ⟨M, hM⟩ := exists_nat_gt ((-((v.1 0)⁻¹ * v.2 (Fin.last n))) / φ p)
      refine mem_iUnion.2 ⟨M, (v.1 0)⁻¹ • v, Submodule.smul_mem _ _ hv, by simp [hv0], ?_⟩
      rw [div_lt_iff₀ hpos] at hM
      simp [hv0]
      linarith)
    fun M M' ↦ ⟨max M M', hU (le_max_left _ _), hU (le_max_right _ _)⟩
  refine ⟨M, M.cast_nonneg, fun p hp h0 ↦ ?_⟩
  by_cases hgood : IsPositiveAt σ 0 p
  · exact hgood.mono (mul_nonneg M.cast_nonneg (gapProduct_nonneg _ _))
  · have hq : IsPositiveAt σ (M * φ ⟨p, hp⟩) p := @hM ⟨p, hp⟩ ⟨h0, hgood⟩
    exact hq

end CobordismProgram.Strata
