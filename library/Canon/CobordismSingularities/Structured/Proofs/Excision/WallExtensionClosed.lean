import Canon.CobordismSingularities.Structured.Proofs.Excision.Config
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Extending smooth families from closed sets of parameters

On a metrisable space a smooth family given over a closed set extends to a smooth family over all
points, by Dugundji's construction: off the set it is a locally finite convex combination of the
members at nearest points, whose derivatives are the combinations of theirs.  So walls that are
regular over a closed set of parameters are regular.

## Main results

* `CobordismSingularities.exists_isSmoothFamily_extend`: the extension.
* `CobordismSingularities.Structured.Excision.isRegularWalls_of_subtype`: regularity from a closed
  set of parameters.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities

variable {A : Type} [TopologicalSpace A] [TopologicalSpace.MetrizableSpace A] {r r' : ℕ}

/-- **Extension from a closed set.** A smooth family over a closed set extends to a smooth family
over all points. -/
theorem exists_isSmoothFamily_extend {K : Set A} (hK : IsClosed K)
    {Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ)} (hΨ : IsSmoothFamily K Ψ) :
    ∃ Φ : A → (Fin r → ℝ) → (Fin r' → ℝ), IsSmoothFamily univ Φ ∧ EqOn Φ Ψ K := by
  classical
  let : MetricSpace A := TopologicalSpace.metrizableSpaceMetric A
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, ⟨fun a _ ↦ contDiff_const, fun q ↦ by
      rcases q with - | q
      · exact (continuous_const (y := (iteratedFDeriv ℝ 0 (fun _ : Fin r → ℝ ↦ (0 : Fin r' → ℝ))
          0))).continuousOn.congr fun p _ ↦ by ext; simp
      · exact (continuous_const (y := 0)).continuousOn.congr fun p _ ↦
          congrFun (iteratedFDeriv_const_of_ne q.succ_ne_zero (0 : Fin r' → ℝ)) p.2⟩,
        eqOn_empty _ _⟩
  -- balls away from the set, and points of the set nearly nearest to their centres
  let U : (Kᶜ : Set A) → Set (Kᶜ : Set A) := fun a ↦
    {x | dist (x : A) (a : A) < Metric.infDist (a : A) K / 2}
  have hpos : ∀ a : (Kᶜ : Set A), 0 < Metric.infDist (a : A) K := fun a ↦
    (hK.notMem_iff_infDist_pos hne).1 a.2
  choose c hcK hc using fun a : (Kᶜ : Set A) ↦
    (Metric.infDist_lt_iff hne).1 (show Metric.infDist (a : A) K < 2 * Metric.infDist (a : A) K by
      linarith [hpos a])
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U
    (fun a ↦ isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const)
    fun a _ ↦ mem_iUnion.2 ⟨a, show dist (a : A) a < _ by rw [dist_self]; linarith [hpos a]⟩
  let Φ : A → (Fin r → ℝ) → (Fin r' → ℝ) := fun x ↦ if h : x ∈ K then Ψ x else
    fun y ↦ ∑ a ∈ f.finsupport ⟨x, h⟩, f a ⟨x, h⟩ • Ψ (c a) y
  have hsmooth : ∀ x, ContDiff ℝ ∞ (Φ x) := fun x ↦ by
    by_cases h : x ∈ K
    · simpa only [Φ, dif_pos h] using hΨ.1 x h
    · simp only [Φ, dif_neg h]
      exact ContDiff.sum fun a _ ↦ (hΨ.1 _ (hcK a)).const_smul (f a ⟨x, h⟩)
  have hderiv : ∀ (q : ℕ) (x : A) (h : x ∉ K) (y : Fin r → ℝ),
      iteratedFDeriv ℝ q (Φ x) y =
        ∑ a ∈ f.finsupport ⟨x, h⟩, f a ⟨x, h⟩ • iteratedFDeriv ℝ q (Ψ (c a)) y := by
    intro q x h y
    have hq : ∀ a, ContDiff ℝ q (Ψ (c a)) := fun a ↦
      (hΨ.1 _ (hcK a)).of_le (by exact_mod_cast le_top)
    simp only [Φ, dif_neg h]
    rw [iteratedFDeriv_sum fun a _ ↦ (hq a).const_smul (f a ⟨x, h⟩), Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦
      iteratedFDeriv_const_smul_apply' (hq a).contDiffAt
  refine ⟨Φ, ⟨fun x _ ↦ hsmooth x, fun q ↦ ?_⟩, fun x hx ↦ dif_pos hx⟩
  rw [univ_prod_univ]
  rintro ⟨x₀, y₀⟩ -
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hx₀ : x₀ ∈ K
  · -- near a point of the set the members averaged are near it
    refine Metric.continuousAt_iff'.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hΨδ⟩ := Metric.continuousWithinAt_iff.1
      (hΨ.2 q (x₀, y₀) ⟨hx₀, mem_univ _⟩) ε hε
    filter_upwards [Metric.ball_mem_nhds (x₀, y₀) (show 0 < δ / 7 by linarith)] with ⟨x, y⟩ hxy
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hxy
    obtain ⟨hx, hy⟩ := hxy
    rw [show Φ x₀ = Ψ x₀ from dif_pos hx₀]
    by_cases h : x ∈ K
    · rw [show Φ x = Ψ x from dif_pos h]
      exact hΨδ (x := (x, y)) ⟨h, mem_univ _⟩
        (by rw [Prod.dist_eq, max_lt_iff]; dsimp only; exact ⟨by linarith, by linarith⟩)
    · show dist (iteratedFDeriv ℝ q (Φ x) y) _ < ε
      rw [hderiv q x h y, ← Metric.mem_ball]
      refine (convex_ball _ ε).sum_mem (fun a _ ↦ f.nonneg a _)
        (f.sum_finsupport (mem_univ _)) fun a ha ↦ ?_
      rw [PartitionOfUnity.mem_finsupport] at ha
      have hxa : dist x a < Metric.infDist (a : A) K / 2 := hf a (subset_closure ha)
      have hK₀ : Metric.infDist (a : A) K ≤ dist x a + dist x x₀ :=
        (Metric.infDist_le_dist_of_mem hx₀).trans
          ((dist_triangle_left (a : A) x₀ x).trans le_rfl)
      have hca : dist (c a) x₀ < δ := by
        have h₁ : dist (c a) x₀ ≤ dist (a : A) (c a) + dist x a + dist x x₀ := by
          calc dist (c a) x₀ ≤ dist (c a) x + dist x x₀ := dist_triangle _ _ _
            _ ≤ dist (a : A) (c a) + dist x a + dist x x₀ := by
              gcongr
              rw [dist_comm (a : A) (c a), dist_comm x (a : A)]
              exact dist_triangle _ _ _
        linarith [hc a]
      exact hΨδ (x := (c a, y)) ⟨hcK a, mem_univ _⟩
        (by rw [Prod.dist_eq, max_lt_iff]; dsimp only; exact ⟨hca, by linarith⟩)
  · -- off the set the sum is locally finite
    refine ContinuousOn.continuousAt ?_
      ((hK.isOpen_compl.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    let fst : ↥(Kᶜ ×ˢ (univ : Set (Fin r → ℝ))) → (Kᶜ : Set A) := fun z ↦ ⟨z.1.1, z.2.1⟩
    have hfst : Continuous fst := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have hsum : Continuous fun z : ↥(Kᶜ ×ˢ (univ : Set (Fin r → ℝ))) ↦
        ∑ᶠ a, f a (fst z) • iteratedFDeriv ℝ q (Ψ (c a)) z.1.2 := by
      refine continuous_finsum (fun a ↦ ((f a).continuous.comp hfst).smul ?_)
        ((f.locallyFinite.preimage_continuous hfst).subset fun a z hz ↦
          fun h0 ↦ hz (by simp [show f a (fst z) = 0 from h0]))
      exact ((hΨ.1 _ (hcK a)).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        (continuous_snd.comp continuous_subtype_val)
    refine hsum.congr fun z ↦ ?_
    rw [domRestrict_apply, hderiv q z.1.1 z.2.1 z.1.2]
    exact (f.sum_finsupport_smul_eq_finsum (x₀ := fst z)
      fun a _ ↦ iteratedFDeriv ℝ q (Ψ (c a)) z.1.2).symm

namespace Structured.Excision

variable {n : ℕ} {B Q P : Type} [TopologicalSpace B] [TopologicalSpace Q]
  [TopologicalSpace P] [TopologicalSpace.MetrizableSpace B] [TopologicalSpace.MetrizableSpace Q]

/-- **Regularity from a closed set of parameters.** A graph of walls over the parameters of a
closed set is regular when it is regular over them. -/
theorem isRegularWalls_of_subtype {C : Set Q} (hC : IsClosed C)
    {S : Set ((((B × Q) × P) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)))}
    (hS : ∀ w ∈ S, w.1.1.1.2 ∈ C)
    (h : IsRegularWalls ((fun w : (((B × C) × P) × ((ℕ → ℝ) × Ambient n)) ×
      ((ℕ → ℝ) × (ℕ → ℝ)) ↦ ((((w.1.1.1.1, (w.1.1.1.2 : Q)), w.1.1.2), w.1.2), w.2)) ⁻¹' S)) :
    IsRegularWalls S := by
  classical
  obtain ⟨⟨g, hg, hgeq⟩, hsm⟩ := h
  let K : Set (B × Q) := {x | x.2 ∈ C}
  have hK : IsClosed K := hC.preimage continuous_snd
  let lift : K → B × C := fun x ↦ (x.1.1, ⟨x.1.2, x.2⟩)
  have hlift : Continuous lift := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  let g' : ((B × Q) × P) × ((ℕ → ℝ) × Ambient n) → (ℕ → ℝ) × (ℕ → ℝ) := fun x ↦
    if hx : x.1.1.2 ∈ C then g (((x.1.1.1, ⟨x.1.1.2, hx⟩), x.1.2), x.2) else 0
  refine ⟨⟨g', continuousOn_iff_continuous_domRestrict.2 ?_, fun w hw ↦ ?_⟩, fun w₀ hw₀ ↦ ?_⟩
  · have hmem : ∀ x : Prod.fst '' S, x.1.1.1.2 ∈ C := by
      rintro ⟨_, w, hw, rfl⟩
      exact hS w hw
    let L : Prod.fst '' S → ((B × C) × P) × ((ℕ → ℝ) × Ambient n) := fun x ↦
      (((x.1.1.1.1, ⟨x.1.1.1.2, hmem x⟩), x.1.1.2), x.1.2)
    have hx : Continuous fun x : Prod.fst '' S ↦ x.1 := continuous_subtype_val
    have hL : Continuous L :=
      ((hx.fst.fst.fst.prodMk (hx.fst.fst.snd.subtype_mk _)).prodMk hx.fst.snd).prodMk hx.snd
    refine (hg.comp_continuous hL ?_).congr fun x ↦ ?_
    · rintro ⟨_, w, hw, rfl⟩
      exact ⟨((((w.1.1.1.1, ⟨w.1.1.1.2, hS w hw⟩), w.1.1.2), w.1.2), w.2), hw, rfl⟩
    · simp only [domRestrict_apply, g', dif_pos (hmem x)]
      rfl
  · simp only [g', dif_pos (hS w hw)]
    exact hgeq ((((w.1.1.1.1, ⟨w.1.1.1.2, hS w hw⟩), w.1.1.2), w.1.2), w.2) hw
  · obtain ⟨U, hU, hxU, r, r', Ψ, hΨ, hrep⟩ :=
      hsm ((((w₀.1.1.1.1, ⟨w₀.1.1.1.2, hS w₀ hw₀⟩), w₀.1.1.2), w₀.1.2), w₀.2) hw₀
    obtain ⟨O, hO, hOU⟩ := (Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal :
      Topology.IsInducing (Prod.map id Subtype.val : B × C → B × Q)).isOpen_iff.1 hU
    subst hOU
    -- extend from a closed neighbourhood within the set
    obtain ⟨N, hN, hNcl, hNO⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds hxU)
    let Ψ₀ : B × Q → (Fin r → ℝ) → (Fin r' → ℝ) := fun x ↦
      if hx : x.2 ∈ C then Ψ (x.1, ⟨x.2, hx⟩) else 0
    have hΨ₀ : IsSmoothFamily (N ∩ K) Ψ₀ := by
      refine ⟨fun x hx ↦ ?_, fun q ↦ continuousOn_iff_continuous_domRestrict.2 ?_⟩
      · simp only [Ψ₀, dif_pos (show x.2 ∈ C from hx.2)]
        exact hΨ.1 _ (hNO hx.1)
      · let mp : ↥((N ∩ K) ×ˢ (univ : Set (Fin r → ℝ))) → (B × C) × (Fin r → ℝ) :=
          fun z ↦ (lift ⟨z.1.1, z.2.1.2⟩, z.1.2)
        have hmp : Continuous mp :=
          (hlift.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
            (continuous_snd.comp continuous_subtype_val)
        refine ((hΨ.2 q).comp_continuous hmp fun z ↦ ⟨hNO z.2.1.1, mem_univ _⟩).congr fun z ↦ ?_
        simp only [domRestrict_apply, Ψ₀, dif_pos (show z.1.1.2 ∈ C from z.2.1.2)]
        rfl
    obtain ⟨Φ, hΦ, heq⟩ := exists_isSmoothFamily_extend (hNcl.inter hK) hΨ₀
    refine ⟨interior N, isOpen_interior, mem_interior_iff_mem_nhds.2 hN, r, r', Φ,
      ⟨fun x _ ↦ hΦ.1 x (mem_univ _), fun q ↦ (hΦ.2 q).mono (prod_mono (subset_univ _) le_rfl)⟩,
      fun w hw hwN h0 ↦ ?_⟩
    have hΦw : Φ w.1.1.1 = Ψ (w.1.1.1.1, ⟨w.1.1.1.2, hS w hw⟩) :=
      (heq ⟨interior_subset hwN, hS w hw⟩).trans (dif_pos (hS w hw))
    rw [hΦw]
    exact hrep ((((w.1.1.1.1, ⟨w.1.1.1.2, hS w hw⟩), w.1.1.2), w.1.2), w.2) hw
      (hNO (interior_subset hwN)) h0

end Structured.Excision

end CobordismSingularities
