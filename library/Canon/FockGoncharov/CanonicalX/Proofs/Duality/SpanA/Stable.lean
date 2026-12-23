import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicX.Base
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.MirrorCriteria
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.SpanA.Peel
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Decomposition
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Straighten

/-!
# Common stable charts on the `A`-space

A point of the `X`-space without negative hole sum is straightened by flips; there it is the sum
of arcs on single edges and of closed curves that avoid them. Flips on the edges of the curves
keep this form, the arcs do no harm to the segment criterion, and the mirror image turns stable
charts of the curves into charts of the other criterion. So with any two points of the `A`-space
the point has a common stable chart.

## Main results

* `hasCommonStableCharts`: the common charts.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph AtomicX

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- Exchanging the ends of edges keeps the first segment criterion. -/
theorem SameUpToEnds.leftRightNonneg {Γ' : TrivalentRibbonGraph E} (h : SameUpToEnds Γ Γ')
    {x v : E → ℤ} (H : LeftRightNonneg Γ x v) : LeftRightNonneg Γ' x v := by
  obtain ⟨σ, hσ, rfl⟩ := h
  have hl : ∀ d, (Γ.conj σ).left (σ d) = σ (Γ.left d) := fun d => by
    rw [left_conj Γ σ (mul_otherEnd_of_fst hσ)]
    simp
  have hr : ∀ d, (Γ.conj σ).right (σ d) = σ (Γ.right d) := fun d => by
    have he := Equiv.Perm.ext_iff.1 (mul_otherEnd_of_fst hσ) d
    simp only [Equiv.Perm.mul_apply] at he
    rw [right_apply, right_apply, ← he, conj_rot]
  have hit : ∀ (s : (E × Bool) × ℤ) (n : ℕ), (leafNext (Γ.conj σ) x)^[n] (σ s.1, s.2) =
      (σ ((leafNext Γ x)^[n] s).1, ((leafNext Γ x)^[n] s).2) := by
    intro s n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      rcases lt_or_ge ((leafNext Γ x)^[n] s).2 0 with hn | hn
      · rw [leafNext_of_neg _ x (by exact hn), leafNext_of_neg Γ x hn]
        simp only [hl, hσ]
      · rw [leafNext_of_nonneg _ x (by exact hn), leafNext_of_nonneg Γ x hn]
        simp only [hr, hσ]
  rintro ⟨d, j⟩ hs n hn
  obtain ⟨d, rfl⟩ := σ.surjective d
  simp only [segmentSum, hit (d, j), hσ] at hn ⊢
  simp only [hσ] at hs
  exact H (d, j) hs n hn

/-- The arcs of a splitting do no harm: the second criterion holds for the point when it holds
for twice its closed curves. -/
theorem AtomicX.IsSplit.rightLeftNonpos {x i u y : E → ℤ} (h : IsSplit Γ x i u)
    (H : RightLeftNonpos Γ (shear Γ i) y) : RightLeftNonpos Γ x y := by
  rw [← leftRightNonneg_iff_rightLeftNonpos] at H ⊢
  intro s hs n hn
  have h1 : 0 ≤ segmentSum Γ y (shear Γ i) s n := H s hs n hn
  have h2 : 0 ≤ segmentSum Γ y u s n := Finset.sum_nonneg fun j _ => h.nonneg _
  have h3 : segmentSum Γ y (shear Γ i) s n + 2 * segmentSum Γ y u s n =
      2 * segmentSum Γ y x s n := by
    simp only [h.shear_eq, segmentSum, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  omega

omit [Fintype E] [DecidableEq E] in
/-- The mirror image keeps the corners non-negative. -/
theorem AtomicX.HasNonnegCorners.mirror {a : E → ℤ} (h : HasNonnegCorners Γ a) :
    HasNonnegCorners (Reversal.mirror Γ) a := fun f => by
  simpa only [Reversal.rot_mirror, Γ.rot_rot_rot, add_comm] using h f

namespace SpanA

variable (Γ) in
/-- **Common stable charts on the `A`-space**: a point of the `X`-space without negative hole sum
and two points of the `A`-space have a chart in which both pairs satisfy the segment criterion. -/
theorem hasCommonStableCharts : HasCommonStableCharts Γ := by
  classical
  intro x v t hD
  obtain ⟨w₁, hw₁⟩ := Straighten.exists_straight Γ x hD
  have hD₁ : ∀ p, 0 ≤ (XTropicalPoint.ofCoord (tropXChart Γ x w₁) :
      XTropicalPoint (flips Γ w₁)).holeSum p := by
    intro p
    obtain ⟨P, rfl⟩ := (flipsHole Γ w₁).surjective p
    rw [IXFlip.holeSum_chart]
    exact hD P
  obtain ⟨u, hu⟩ := isSplit_of_straight _ hD₁ hw₁ fun p =>
    ⟨fun hp => isClosedPiece_of_mem_classPieces (Finset.Subset.refl _) hp,
      fun hp => mem_classPieces_closedReps hp⟩
  obtain ⟨i, hu⟩ : ∃ i, IsSplit (flips Γ w₁) (tropXChart Γ x w₁) i u := ⟨_, hu⟩
  set Δ := flips Γ w₁ with hΔ
  obtain ⟨w, hwi, hw⟩ := StableChart.hasStableCharts (Reversal.mirror Δ) i hu.corners.mirror
    {-shear Δ (tropAChart Γ v w₁), -shear Δ (tropAChart Γ t w₁)}
  have hu' := hu.chart w fun k hk => (hu.disjoint k).resolve_right (hwi k hk)
  have key : ∀ a, -shear Δ a ∈ ({-shear Δ (tropAChart Γ v w₁),
      -shear Δ (tropAChart Γ t w₁)} : Finset (E → ℤ)) →
      RightLeftNonpos (flips Δ w) (tropXChart Δ (tropXChart Γ x w₁) w)
        (shear (flips Δ w) (tropAChart Δ a w)) := fun a ha => by
    have h1 := hw _ ha
    rw [shear_tropAChart, Reversal.shear_mirror, Reversal.tropXChart_mirror,
      Reversal.tropXChart_mirror] at h1
    have h2 := (Reversal.rightLeftNonpos_iff_mirror (flips Δ w) _ _).2
      ((Reversal.sameUpToEnds_flips_mirror Δ w).leftRightNonneg h1)
    rw [← shear_tropAChart, ← shear_tropAChart] at h2
    exact hu'.rightLeftNonpos h2
  refine ⟨w₁ ++ w, ?_, ?_⟩ <;> rw [flips_append, tropXChart_append, tropAChart_append, ← hΔ]
  · exact key _ (Finset.mem_insert_self _ _)
  · exact key _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

end SpanA

end ConjectureProofs.FGDuality
