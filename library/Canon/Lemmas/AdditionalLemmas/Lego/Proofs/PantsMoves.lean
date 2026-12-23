/-
The elementary moves of the standard markings of the pair of pants.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.Existence
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PantsMarkings
import Canon.Lemmas.FurtherNotions.LegoGraph.InverseHalfTwist

/-!
# The moves of the pair of pants

A braiding move of a standard marking of the pair of pants takes away a turn of one seam, and a
twist move adds a turn to two of them.  All these changes occur, so that every triple of numbers
belongs to a standard marking.

## Main results

* `AdditionalLemmas.Lego.exists_isBraidingMove`, `AdditionalLemmas.Lego.exists_isTwistMove`: the moves from a
  marking.
* `AdditionalLemmas.Lego.exists_isStandard_hasTurns`: every triple occurs.
-/

open scoped Manifold
open Surface hiding holeCentre
open Metric Set Surface.Planar Surface.PantsModel FurtherNotions.LegoGraph
open BordismPresentation BordismPresentation.SeamOrientation BordismPresentation.PantsParity
open BordismPresentation.Markings BordismPresentation.GenusZero

noncomputable section

namespace AdditionalLemmas.Lego

variable {M N : Marking eSurface} {φ : ℂ → Pants} {v u : Fin 3 → ℤ}

/-- A boundary circle has a lowest point. -/
theorem exists_corner_mem {d : Set Pants} (hd : IsBoundaryCircle (𝓡∂ 2) d) :
    ∃ j, lift (corner j) ∈ d := by
  obtain ⟨x, hx, rfl⟩ := hd
  obtain ⟨p, ⟨hp, hpx⟩, -⟩ := eSurface.existsUnique_markedPoint x hx
  obtain ⟨j, hj⟩ : (p : ℂ) ∈ range corner := range_corner ▸ hp
  exact ⟨j, by rwa [hj, lift_val]⟩

/-- The lowest points of a chart are lowest points. -/
theorem exists_corner_eq (hφ : IsPantsChart φ) (i : Fin 3) :
    ∃ j, φ (corner i) = lift (corner j) := by
  obtain ⟨R, hR, h⟩ := exists_isSymmetry hφ
  obtain ⟨π, hπ⟩ := hR.corners
  exact ⟨π i, (h _ (mem_carrier_iff.1 (corner_mem i))).trans (hπ i)⟩

/-- A chart which gives all seams is a standard chart. -/
theorem isStandardChart_of_seams_eq (hφ : IsPantsChart φ) (h : M.seams = chartSeams φ) :
    M.IsStandardChart φ := by
  have hφ' : IsPieceChart eSurface M.curves (M.points ∪ eSurface.markedPoints) 2 pantsHoles φ := by
    rwa [curves_eq_empty, points_eq_empty]
  exact ⟨hφ', (chart_of_curves_eq_empty (curves_eq_empty M) hφ').2.trans h⟩

/-- **A braiding move takes away a turn.** -/
theorem hasTurns_of_isBraidingMove (h : M.IsBraidingMove N) (hv : HasTurns M.seams v) :
    ∃ k, HasTurns N.seams (v - Pi.single k 1) := by
  obtain ⟨φ, hφ, -, -, hs⟩ := h
  obtain ⟨hφ', hN⟩ := isPantsChart_of_isStandardChart hφ
  rw [(chart_of_curves_eq_empty (curves_eq_empty N) hφ.1).2, sdiff_self, empty_union] at hs
  have hM : M.seams = chartSeams (φ ∘ halfTwistHomeo) :=
    hs.trans (image_congr fun s _ => (image_comp φ halfTwist s).symm)
  obtain ⟨u, hu⟩ := exists_hasTurns hφ'
  obtain ⟨k, hk⟩ := exists_corner_eq hφ' 1
  have h1 := hasTurns_comp_halfTwistHomeo hφ' hk hu
  have hσ : halfTwistHomeo ∈ pantsWords := Subgroup.subset_closure (by simp)
  rw [hM] at hv
  refine ⟨k, ?_⟩
  rwa [hasTurns_unique (isPantsChart_comp hφ' hσ) hv h1, add_sub_cancel_right, hN]

/-- **A twist move adds two turns.** -/
theorem hasTurns_of_isTwistMove (h : M.IsTwistMove N) (hv : HasTurns M.seams v) :
    ∃ j, HasTurns N.seams (v + (1 - Pi.single j 1)) := by
  obtain ⟨c, t, hc, ht, hi⟩ := h
  obtain hc | ⟨d, hd, hcd⟩ := hc
  · rw [curves_eq_empty] at hc
    exact hc.elim
  obtain ⟨j, hj⟩ := exists_corner_mem hd
  exact ⟨j, hi.2.2 ▸ hv.image_twist hd hj hcd ht⟩

/-- A standard marking has a standard chart with any given circle outside. -/
theorem exists_isStandardChart_outer (hM : M.IsStandard) (k : Fin 3) :
    ∃ φ, M.IsStandardChart φ ∧ φ outerPoint = lift (corner k) := by
  obtain ⟨φ, h⟩ := exists_isStandardChart hM
  obtain ⟨hφ, e⟩ := isPantsChart_of_isStandardChart h
  obtain ⟨R, hR, hRφ⟩ := exists_isSymmetry hφ
  obtain ⟨π, hπ⟩ := hR.corners
  let F := frame (π.symm k)
  have hF : seamImages F⁻¹ = seamImages 1 := by
    have h := seamImages_mul F⁻¹ F
    rw [seamImages_frame, ← seamImages_mul, inv_mul_cancel, mul_one] at h
    exact h.symm
  have hψ := (hR.mul (isSymmetry_frame (π.symm k)).inv).isPantsChart
  refine ⟨(R * F⁻¹) ∘ lift, isStandardChart_of_seams_eq hψ ?_, ?_⟩
  · rw [e, chartSeams_eq hRφ, chartSeams_eq (φ := (R * F⁻¹) ∘ lift) (R := R * F⁻¹) fun _ _ => rfl,
      seamImages_mul, hF, ← seamImages_mul, mul_one]
  · have h1 : F (lift (corner (π.symm k))) = lift outerPoint := by
      rw [frame_corner, add_sub_cancel_left]
      rfl
    change R (F.symm (lift outerPoint)) = _
    rw [← h1, F.symm_apply_apply, hπ, π.apply_symm_apply]

/-- **The braiding moves from a marking**: each turn can be taken away. -/
theorem exists_isBraidingMove (hM : M.IsStandard) (hv : HasTurns M.seams v) (k : Fin 3) :
    ∃ N : Marking eSurface, N.IsStandard ∧ M.IsBraidingMove N ∧
      HasTurns N.seams (v - Pi.single k 1) := by
  obtain ⟨φ, hφ, hk⟩ := exists_isStandardChart_outer hM k
  have hψ := isPieceChart_comp_halfTwist_symm hφ.1
  have e : (φ ∘ halfTwistHomeo.symm) ∘ halfTwistHomeo = φ :=
    funext fun z => congrArg φ (halfTwistHomeo.symm_apply_apply z)
  have hc := isStandardChart_chartSeamMarking hψ
  obtain ⟨hψ', hN⟩ := isPantsChart_of_isStandardChart hc
  obtain ⟨u, hu⟩ := exists_hasTurns hψ'
  have ho : halfTwistHomeo.symm outerPoint = outerPoint :=
    halfTwistHomeo.symm_apply_eq.2 halfTwist_outerPoint.symm
  have h1 := hasTurns_comp_halfTwistHomeo hψ' ((congrArg φ ho).trans hk) hu
  obtain ⟨hφ', hM'⟩ := isPantsChart_of_isStandardChart hφ
  rw [e] at h1
  refine ⟨_, isStandard_chartSeamMarking hψ hM, ⟨_, hc, rfl, rfl, ?_⟩, ?_⟩
  · rw [(chart_of_curves_eq_empty (curves_eq_empty _) hc.1).2, sdiff_self, empty_union, hM']
    exact image_congr fun s _ =>
      (congrArg (fun f => f '' s) e.symm).trans (image_comp _ halfTwistHomeo s)
  · rw [hM'] at hv
    rwa [hN, hasTurns_unique hφ' hv h1, add_sub_cancel_right]

/-- **The twist moves from a marking**: each pair of turns can be added. -/
theorem exists_isTwistMove (hM : M.IsStandard) (hv : HasTurns M.seams v)
    (j : Fin 3) : ∃ N : Marking eSurface, N.IsStandard ∧ M.IsTwistMove N ∧
      HasTurns N.seams (v + (1 - Pi.single j 1)) := by
  have hx : lift (corner j) ∈ (𝓡∂ 2).boundary Pants := eSurface.markedPoints_subset (by
    change ((lift (corner j) : Pants) : ℂ) ∈ vertices 2 pantsHoles
    rw [val_lift (corner_mem j), ← range_corner]
    exact mem_range_self j)
  have hd : IsBoundaryCircle (𝓡∂ 2)
      (connectedComponentIn ((𝓡∂ 2).boundary Pants) (lift (corner j))) :=
    ⟨_, hx, rfl⟩
  have hj := mem_connectedComponentIn hx
  obtain ⟨t, c, hcd, ht, -⟩ := exists_twist hd hj 0
  exact ⟨imageMarking t M, isStandard_imageMarking t hM,
    ⟨c, t, .inr ⟨_, hd, hcd⟩, ht, isImage_imageMarking t M⟩, hv.image_twist hd hj hcd ht⟩

/-- **Every triple of numbers belongs to a standard marking.** -/
theorem exists_isStandard_hasTurns (v : Fin 3 → ℤ) :
    ∃ M : Marking eSurface, M.IsStandard ∧ HasTurns M.seams v := by
  have hdown : ∀ {v}, (∃ M : Marking eSurface, M.IsStandard ∧ HasTurns M.seams v) → ∀ k,
      ∃ M : Marking eSurface, M.IsStandard ∧ HasTurns M.seams (v - Pi.single k 1) := by
    rintro v ⟨M, hM, hv⟩ k
    obtain ⟨N, hN, -, hu⟩ := exists_isBraidingMove hM hv k
    exact ⟨N, hN, hu⟩
  have hup : ∀ {v}, (∃ M : Marking eSurface, M.IsStandard ∧ HasTurns M.seams v) → ∀ k : Fin 3,
      ∃ M : Marking eSurface, M.IsStandard ∧ HasTurns M.seams (v + Pi.single k 1) := by
    rintro v ⟨M, hM, hv⟩ k
    obtain ⟨N, hN, -, hu⟩ := exists_isTwistMove hM hv (k + 1)
    convert hdown ⟨N, hN, hu⟩ (k + 2) using 4
    funext i
    fin_cases k <;> fin_cases i <;> simp
  have hline : ∀ {v} (k : Fin 3) (n : ℤ),
      (∃ M : Marking eSurface, M.IsStandard ∧ HasTurns M.seams v) →
      ∃ M : Marking eSurface, M.IsStandard ∧ HasTurns M.seams (v + Pi.single k n) := by
    intro v k n h
    induction n with
    | zero => simpa using h
    | succ n ih => simpa [add_assoc, ← Pi.single_add] using hup ih k
    | pred n ih => simpa [add_sub_assoc, ← Pi.single_sub] using hdown ih k
  obtain ⟨M, hM⟩ := exists_isStandard eSurface isOfType_pantsSurface (by norm_num)
  obtain ⟨u, hu⟩ := exists_hasTurns_seams hM
  convert hline 2 (v 2 - u 2) (hline 1 (v 1 - u 1) (hline 0 (v 0 - u 0) ⟨M, hM, hu⟩)) using 4
  funext k
  fin_cases k <;> simp

end AdditionalLemmas.Lego
