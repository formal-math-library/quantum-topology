import Canon.CobordismProgram.Wall.Proofs.Folded.Filtration
import Canon.CobordismProgram.Wall.Proofs.Folded.Straighten

/-!
# A small rise exists

For a family with labelled frames and a wall some rise is small against the gaps left by halving
the intervals, and is made only where the members leave the levels of the first position inside
the intervals: the exceptions over the closed halved box form a compact set off the wall.

## Main results

* `CobordismProgram.Folded.exists_isStraightenable`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType)
open CobordismProgram.Excision (IsAdmissible)
open scoped Topology

noncomputable section

namespace CobordismProgram.Folded

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory} {L : Type} [TopologicalSpace L]

/-- Halving leaves a gap bounded below. -/
theorem exists_halved_margin {l : ℕ} (J : IntervalGrid k l) :
    ∃ μ > 0, ∀ i j s, (J i).lo j s + μ ≤ (halved J i).lo j s ∧
      (halved J i).hi j s + μ ≤ (J i).hi j s := by
  have hgap : ∀ (i : Fin (n + 1)) (j : Fin (k i + 1)), ∃ μ > 0,
      ∀ s, μ ≤ ((J i).hi j s - (J i).lo j s) / 4 := fun i j ↦ by
    have hne : (univ : Set (TopologicalSimplex l)).Nonempty := ⟨stdSimplex.vertex 0, trivial⟩
    obtain ⟨s₀, -, hs⟩ := isCompact_univ.exists_isMinOn hne
      ((((J i).continuous_hi j).sub ((J i).continuous_lo j)).div_const (4 : ℝ)).continuousOn
    exact ⟨_, by simp only [Pi.sub_apply]; linarith [(J i).lo_lt_hi j s₀], fun s ↦ hs (mem_univ s)⟩
  choose μ hμ hle using hgap
  let z : (Σ i : Fin (n + 1), Fin (k i + 1)) → ℝ := fun x ↦ μ x.1 x.2
  obtain ⟨⟨i₀, j₀⟩, hmin⟩ := Finite.exists_min z
  refine ⟨μ i₀ j₀, hμ i₀ j₀, fun i j s ↦ ?_⟩
  have h : μ i₀ j₀ ≤ μ i j := hmin ⟨i, j⟩
  have h' := hle i j s
  show _ ≤ (1 + (1 / 2 : ℝ)) / 2 * (J i).lo j s + (1 - (1 / 2 : ℝ)) / 2 * (J i).hi j s ∧
    (1 - (1 / 2 : ℝ)) / 2 * (J i).lo j s + (1 + (1 / 2 : ℝ)) / 2 * (J i).hi j s + _ ≤ _
  constructor <;> linarith

/-- The closed box of a grid is compact. -/
theorem isCompact_closedBox {l : ℕ} (J : IntervalGrid k l) :
    IsCompact {q : (Fin (n + 1) → ℝ) × TopologicalSimplex l |
      ∀ i, q.1 i ∈ Icc ((J i).lo 0 q.2) ((J i).hi (Fin.last (k i)) q.2)} := by
  have hlo : ∀ i, BddBelow (range fun s ↦ (J i).lo 0 s) := fun i ↦
    (isCompact_range ((J i).continuous_lo 0)).bddBelow
  have hhi : ∀ i, BddAbove (range fun s ↦ (J i).hi (Fin.last (k i)) s) := fun i ↦
    (isCompact_range ((J i).continuous_hi _)).bddAbove
  choose A hA using hlo
  choose B hB using hhi
  refine ((isCompact_univ_pi fun i ↦ isCompact_Icc (a := A i) (b := B i)).prod
    isCompact_univ).of_isClosed_subset ?_ fun q hq ↦ ⟨fun i _ ↦
      ⟨(hA i ⟨q.2, rfl⟩).trans (hq i).1, (hq i).2.trans (hB i ⟨q.2, rfl⟩)⟩, trivial⟩
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i ↦ ?_
  exact (isClosed_le (((J i).continuous_lo 0).comp continuous_snd)
    ((continuous_apply i).comp continuous_fst)).inter (isClosed_le
      ((continuous_apply i).comp continuous_fst) (((J i).continuous_hi _).comp continuous_snd))

/-- The times which some rise up to `μ` brings to the closed halved box. -/
def lowerBand {l : ℕ} (μ : ℝ) (J : IntervalGrid k l) :
    Set ((Fin (n + 1) → ℝ) × TopologicalSimplex l) :=
  (fun z : ((Fin (n + 1) → ℝ) × TopologicalSimplex l) × ℝ ↦
      (z.1.1 - Pi.single (Fin.last n) z.2, z.1.2)) ''
    ({q | ∀ i, q.1 i ∈ Icc ((halved J i).lo 0 q.2) ((halved J i).hi (Fin.last (k i)) q.2)} ×ˢ
      Icc (0 : ℝ) μ)

/-- Below a margin the times brought to the closed halved box form a compact set in the box. -/
theorem isCompact_lowerBand {l : ℕ} {μ : ℝ} {J : IntervalGrid k l} (hμ : 0 < μ)
    (hgap : ∀ i j s, (J i).lo j s + μ ≤ (halved J i).lo j s ∧
      (halved J i).hi j s + μ ≤ (J i).hi j s) :
    IsCompact (lowerBand (μ / 2) J) ∧ lowerBand (μ / 2) J ⊆ J.box := by
  refine ⟨((isCompact_closedBox _).prod isCompact_Icc).image
    ((continuous_fst.comp continuous_fst).sub
      ((continuous_single (Fin.last n)).comp continuous_snd) |>.prodMk
        (continuous_snd.comp continuous_fst)), ?_⟩
  rintro _ ⟨⟨⟨t, s⟩, τ⟩, ⟨ht, hτ⟩, rfl⟩ i
  obtain ⟨h₁, -⟩ := hgap i 0 s
  obtain ⟨-, h₂⟩ := hgap i (Fin.last (k i)) s
  obtain ⟨h₃, h₄⟩ := ht i
  rcases eq_or_ne i (Fin.last n) with rfl | hi
  · simp only [Pi.sub_apply, Pi.single_eq_same]
    constructor <;> linarith [hτ.1, hτ.2]
  · simp only [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero]
    constructor <;> linarith

/-- **A small rise exists.** -/
theorem exists_isStraightenable (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
    (hx : IsAdmissible (labelledWallSide n L) x) : ∃ δ, IsStraightenable x δ := by
  obtain ⟨μ, hμ, hgap⟩ := exists_halved_margin x.family.intervals
  -- the band is compact and lies in the box
  obtain ⟨hband, hbox⟩ := isCompact_lowerBand hμ hgap
  have hC := x.family.isBordismFamily_total.proper _ hband hbox
  -- the exceptions in an interval are a compact set off the wall
  have hbad : ∀ (i : Fin (n + 1)) (j : Fin (k i + 1)), ∃ ε > 0, ∀ q ∈ x.family.total,
      timeParam q ∈ lowerBand (μ / 2) x.family.intervals →
        q.1.2 i ∈ Icc ((x.family.intervals i).lo j q.2) ((x.family.intervals i).hi j q.2) →
          |q.1.1 0| < ε → ∀ w : Fin (n + 1) → ℝ,
            ∃ e ∈ verticalTangent x.family.total q, e.1 0 = 0 ∧
              ∀ i', i ≤ i' → e.2 i' = w i' := by
    intro i j
    let T := {p : x.family.total | ∀ (c : ℝ) (w : Fin (n + 1) → ℝ),
      ∃ v ∈ verticalTangent x.family.total p.1, v.1 0 = c ∧ ∀ i', i ≤ i' → v.2 i' = w i'}
    have hTo : IsOpen T := Wall.isOpen_setOf_surjective_wallCoordinate x.family i
    have hpre : IsCompact ((Subtype.val : x.family.total → Point (n + 1) b.len) ⁻¹'
        (timeParam ⁻¹' lowerBand (μ / 2) x.family.intervals)) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
      exact hC
    have hin : IsClosed {p : x.family.total |
        p.1.1.2 i ∈ Icc ((x.family.intervals i).lo j p.1.2) ((x.family.intervals i).hi j p.1.2)} :=
      (isClosed_le (((x.family.intervals i).continuous_lo j).comp
        (continuous_snd.comp continuous_subtype_val)) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (((x.family.intervals i).continuous_hi j).comp
          (continuous_snd.comp continuous_subtype_val)))
    let S : Set x.family.total := ((Subtype.val : x.family.total → Point (n + 1) b.len) ⁻¹'
      (timeParam ⁻¹' lowerBand (μ / 2) x.family.intervals)) ∩ {p | p.1.1.2 i ∈
        Icc ((x.family.intervals i).lo j p.1.2) ((x.family.intervals i).hi j p.1.2)} ∩ Tᶜ
    have hB : IsCompact ((fun p : x.family.total ↦ |p.1.1.1 0|) '' S) :=
      ((hpre.inter_right hin).inter_right hTo.isClosed_compl).image (by fun_prop)
    have h0 : (0 : ℝ) ∉ (fun p : x.family.total ↦ |p.1.1.1 0|) '' S := by
      rintro ⟨p, ⟨⟨-, hp⟩, hpT⟩, hp0⟩
      exact hpT (hx.2 i j p hp (abs_eq_zero.1 hp0))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hB.isClosed.isOpen_compl 0 h0
    refine ⟨ε, hε, fun q hq hqb hqi hq0 w ↦ ?_⟩
    have hqT : (⟨q, hq⟩ : x.family.total) ∈ T := by
      by_contra hne
      exact hball (show |q.1.1 0| ∈ Metric.ball (0 : ℝ) ε by simpa using hq0)
        ⟨⟨q, hq⟩, ⟨⟨hqb, hqi⟩, hne⟩, rfl⟩
    exact hqT 0 w
  choose ε hε hlev using hbad
  let z : (Σ i : Fin (n + 1), Fin (k i + 1)) → ℝ := fun x ↦ ε x.1 x.2
  obtain ⟨⟨i₀, j₀⟩, hmin⟩ := Finite.exists_min z
  set δ := min 1 (min (μ / 8) (ε i₀ j₀ / 3)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (lt_min (by linarith) (by linarith [hε i₀ j₀]))
  have hsq : 4 * δ ^ 2 ≤ μ / 2 := by
    have h₁ : δ ≤ 1 := min_le_left _ _
    have h₂ : δ ≤ μ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith
  refine ⟨δ, hδ0, min_le_left _ _, isWallTransverse_of_labelledWallSide hx,
    fun p hp ↦ hx.1 p hp, fun i j s ↦ ?_, fun q hq hq0 τ hτ hbox' i j hij w ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := hgap i j s
    constructor <;> linarith
  · refine hlev i j q hq ⟨((q.1.2 + Pi.single (Fin.last n) τ, q.2), τ),
      ⟨fun i' ↦ Ioo_subset_Icc_self (hbox' i'), hτ.1, hτ.2.trans hsq⟩, ?_⟩ hij ?_ w
    · exact Prod.ext (add_sub_cancel_right _ _) rfl
    · have h₁ : ε i₀ j₀ ≤ ε i j := hmin ⟨i, j⟩
      have h₂ : δ ≤ ε i₀ j₀ / 3 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [hε i₀ j₀]

end CobordismProgram.Folded
