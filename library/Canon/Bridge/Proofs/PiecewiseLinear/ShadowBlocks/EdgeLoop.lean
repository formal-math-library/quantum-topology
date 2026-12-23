/-
The loop of a sphere at two vertices.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.ChainSets
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Neighbourhood
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.SphereNhd
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.TwoDiscs

/-!
# Loops of a sphere at two vertices

The cells of two vertices which span no face are, in a triangulated two-sphere, the middle halves
of two disjoint discs.  So there is a loop of bijections of the sphere that keeps both vertices,
carries both cells onto themselves and turns the first once.

## Main results

* `HandleCalculus.exists_star_loop`: the loop of the sphere.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.MarkedSphere
open scoped Real

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- In a sphere the cell of a vertex is the middle half of a disc that avoids a given compact set
which misses the cell. -/
theorem exists_star_disc {T : SimplicialComplex ℝ E} {c : Finset E → E} {w : E}
    {φ : (Fin 3 → ℝ) → E} (hT : T.faces.Finite)
    (hφ : IsPiecewiseAffineBijOn φ (plSphere 2) T.space) (hc : IsCentreMap T c)
    (hw : ({w} : Finset E) ∈ T.faces) {P : Set E} (hP : IsCompact P) (hPT : P ⊆ T.space)
    (hPw : Disjoint (dualCell T c {w}) P) :
    ∃ j, IsPiecewiseAffineBijOn j (plBall 2) (j '' plBall 2) ∧ j '' plBall 2 ⊆ T.space ∧
      Disjoint (j '' plBall 2) P ∧ j '' Metric.closedBall 0 (1 / 2) = dualCell T c {w} ∧
      j 0 = w := by
  obtain ⟨hD, hC⟩ := isPLCell_derivedNhd hT hφ hc (IsConeOrdered.single hw)
  have hone : derivedNhd T c ({w} : Set E) = dualCell T c {w} := by simp [derivedNhd]
  rw [hone] at hD hC
  set D := dualCell T c {w}
  set C := derivedNhd T c ({w} : Set E)ᶜ
  have hcover : T.space ⊆ D ∪ C := fun y hy ↦ by
    rw [← (isSubdivision_derived hc).space_eq] at hy
    obtain ⟨x, hx, hyx⟩ := mem_space_iff.1 hy
    obtain ⟨F, hF, hne, rfl⟩ := mem_derived.1 hx
    obtain ⟨m, hm, hmin⟩ := F.exists_min_image Finset.card hne
    obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces (hF.1 m hm)
    have hall : ∀ r ∈ F, v ∈ r := fun r hr ↦ (hF.2 m hm r hr).elim (fun h ↦ h hv)
      fun h ↦ Finset.eq_of_subset_of_card_le h (hmin r hr) ▸ hv
    rcases eq_or_ne v w with rfl | hne'
    · exact .inl (mem_dualCell.2 ⟨F, hF, hne,
        fun r hr ↦ Finset.singleton_subset_iff.2 (hall r hr), hyx⟩)
    · exact .inr (mem_derivedNhd.2 ⟨F, hF, hne, ⟨v, hne', hall⟩, hyx⟩)
  have hwD : w ∈ D := hc.apply_singleton hw ▸ centre_mem_dualCell hw
  have hwR : w ∉ D ∩ C := fun h ↦ by
    obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 h.2
    have h2 : w ∈ dualCell T c ({w} ∪ {v}) := dualCell_inter hc ▸ ⟨h.1, hwv⟩
    rw [dualCell_eq_chainSet, Canon.GluingSpines.mem_chainSet_iff hc (C := {{w}})
      ⟨by simp [hw], by simp⟩ (Finset.singleton_nonempty _)
      (x := w) ⟨fun _ ↦ 1, fun _ _ ↦ one_pos, by simp, by simp [hc.apply_singleton hw]⟩] at h2
    have := h2 (Finset.mem_coe.2 (Finset.mem_singleton_self _))
    simp only [mem_ofPred_eq, Finset.union_subset_iff, Finset.singleton_subset_iff,
      Finset.mem_singleton] at this
    exact hv this.2
  have hPC : P ⊆ C := fun y hy ↦ (hcover (hPT hy)).resolve_left fun h ↦ hPw.le_bot ⟨h, hy⟩
  obtain ⟨j, hj, hjT, hjP, hjD, hj0⟩ := exists_enlarge hD hC subset_rfl hP hPC
    (hPw.symm.mono_right inter_subset_left) hwD hwR
  refine ⟨j, hj, hjT.image_subset.trans (union_subset (dualCell_subset_space hc)
    (derivedNhd_subset_space hc)), hjP, hjD, hj0⟩

/-- **The loop of a sphere at two vertices.** -/
theorem exists_star_loop {T : SimplicialComplex ℝ E} {c : Finset E → E} {w w' : E}
    {φ : (Fin 3 → ℝ) → E} (hT : T.faces.Finite)
    (hφ : IsPiecewiseAffineBijOn φ (plSphere 2) T.space) (hc : IsCentreMap T c)
    (hw : ({w} : Finset E) ∈ T.faces) (hw' : ({w'} : Finset E) ∈ T.faces)
    (hww' : ({w, w'} : Finset E) ∉ T.faces) :
    ∃ H K j, IsFamily T.space H ∧ (∀ x ∈ T.space, H (x, 0) = x ∧ H (x, 1) = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (w, t) = w ∧ H (w', t) = w' ∧
        (fun x ↦ H (x, t)) '' dualCell T c {w} = dualCell T c {w} ∧
        (fun x ↦ H (x, t)) '' dualCell T c {w'} = dualCell T c {w'}) ∧
      IsPiecewiseAffineBijOn j (plBall 2) (j '' plBall 2) ∧
      j '' Metric.closedBall 0 (1 / 2) = dualCell T c {w} ∧ j 0 = w ∧
      IsFamily (plBall 2) K ∧ (∀ x ∈ plBall 2, K (x, 0) = x ∧ K (x, 1) = x) ∧
      (∀ x ∈ plBall 2, ∀ t ∈ Icc (0 : ℝ) 1, ‖K (x, t)‖ = ‖x‖) ∧
      (∀ x ∈ Metric.closedBall (0 : Fin 2 → ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
        H (j x, t) = j (K (x, t))) ∧
      ∀ x ∈ plBall 2, x ≠ 0 →
        Complex.logChange (fun t : unitInterval ↦ toComplex (K (x, (t : ℝ)))) =
          2 * π * Complex.I := by
  obtain ⟨P₀, hP₀, hP₀s⟩ := isCompactPolyhedron_dualCell (c := c) (s := ({w'} : Finset E)) hT
  have hD'c : IsCompact (dualCell T c {w'}) := hP₀s ▸
    isCompact_space_of_finite_faces hP₀
  obtain ⟨j, hj, hjT, hjP, hjD, hj0⟩ := exists_star_disc hT hφ hc hw hD'c
    (dualCell_subset_space hc) (disjoint_dualCell hc hww')
  obtain ⟨j', hj', hj'T, hj'P, hj'D, hj'0⟩ := exists_star_disc hT hφ hc hw'
    ((isCompact_plBall 2).image_of_continuousOn hj.isPiecewiseAffineOn.1) hjT hjP.symm
  obtain ⟨H, K, hH, hHend, hHt, hK, hKend, hKnorm, hHK, hKturn⟩ :=
    exists_twoDisc_loop hφ hj hjT hj' hj'T hj'P.symm
  refine ⟨H, K, j, hH, hHend, fun t ht ↦ ?_, hj, hjD, hj0, hK, hKend, hKnorm, hHK, hKturn⟩
  obtain ⟨h1, h2, h3, h4⟩ := hHt t ht
  rw [← hj0, ← hj'0]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [hj0, ← hjD]; exact h3
  · rw [hj'0, ← hj'D]; exact h4

end HandleCalculus
