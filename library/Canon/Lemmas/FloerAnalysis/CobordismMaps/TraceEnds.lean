/-
The two ends of the trace of a tube.
-/
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTube
import Canon.Lemmas.FloerAnalysis.CobordismMaps.RoundedSide
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TraceMaps

/-!
# The ends of the trace of a tube

The bottom of the cylinder is the incoming end.  A dual tube of `T` gives the outgoing end: off
its closed solid torus the top of the cylinder at the corresponding point, on the tube the
parametrisation of the free side of the rounded handle.  The two ends are smooth, injective and
disjoint, with injective differentials, and their images make up the boundary.

## Main definitions

* `FloerAnalysis.traceIn T`, `FloerAnalysis.traceOut T D`.

## Main results

* `FloerAnalysis.traceOut_dualPolarMap`, `FloerAnalysis.traceOut_of_notMem_closedTube`.
* `FloerAnalysis.injective_sumElim_traceEnds`, `FloerAnalysis.range_sumElim_traceEnds`.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

open Kirby Kirby.HandleRounding Knot.Tube

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} (T : Knot.Tube K)

/-- The incoming end: the bottom of the cylinder. -/
def traceIn (x : X.carrier) : traceSpace T := traceCylinder T (x, 0)

/-- A point of the parametrised free side as a point of the rounded region. -/
def traceSidePoint (p : ℝ × ℂ) : region := ⟨outMap p, outMap_mem_region p⟩

variable (D : DualTube X X' T)

open Classical in
/-- The outgoing end given by a dual tube. -/
def traceOut (y : X'.carrier) : traceSpace T :=
  if y ∈ range (D.tube 0) then (traceGluing T).inl (D.tube.dualDescend traceSidePoint y)
  else traceCylinder T (D.toBase y, 1)

/-- The point of the free side only depends on the angle modulo `2π`. -/
theorem traceSidePoint_add_two_pi (t : ℝ) (w : ℂ) :
    traceSidePoint (t + 2 * Real.pi, w) = traceSidePoint (t, w) :=
  Subtype.ext (outMap_add_two_pi t w)

/-- The outgoing end on the tube. -/
theorem traceOut_apply (p : ℝ × ℂ) :
    traceOut T D (D.tube 0 p) = (traceGluing T).inl (traceSidePoint p) := by
  rw [traceOut, if_pos (mem_range_self _), D.tube.dualDescend_apply traceSidePoint_add_two_pi]

/-- The handle coordinates of the point of `T` that corresponds to a point of the dual tube. -/
theorem handleCoord_dualTurn (t : ℝ) (z : ℂ) :
    handleCoord T (T 0 (dualPolarMap (dualTurn (t, z)))) =
      (Complex.exp (((z.im - t : ℝ) : ℂ) * Complex.I),
        Real.exp z.re • Complex.exp ((t : ℂ) * Complex.I)) := by
  rw [handleCoord_apply]
  refine Prod.ext rfl ?_
  show conj (Complex.exp _) = _
  rw [← Complex.exp_conj, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [dualTurn_apply]

/-- The outgoing end on the tube, in the handle coordinates before rounding. -/
theorem traceOut_dualPolarMap (t : ℝ) (z : ℂ) :
    traceOut T D (D.tube 0 (dualPolarMap (t, z))) =
      traceHandle T (min (Real.exp z.re) 1 • Complex.exp (((z.im - t : ℝ) : ℂ) * Complex.I),
        max (Real.exp z.re) 1 • Complex.exp ((t : ℂ) * Complex.I)) := by
  rw [traceOut_apply, traceHandle, roundCorner_radii]
  refine congrArg (traceGluing T).inl (Subtype.ext ?_)
  exact (val_toRegion (outMap_mem_region _)).symm

/-- Off the closed solid torus the outgoing end is the top of the cylinder. -/
theorem traceOut_of_notMem_closedTube {y : X'.carrier} (hy : y ∉ D.tube.closedTube) :
    traceOut T D y = traceCylinder T (D.toBase y, 1) := by
  by_cases hr : y ∈ range (D.tube 0)
  · obtain ⟨p, rfl⟩ := hr
    have hp : 1 < ‖p.2‖ :=
      lt_of_not_ge fun h => hy ((D.tube.mem_closedTube_iff_one).2 ⟨p, h, rfl⟩)
    have hp0 : p.2 ≠ 0 := fun h => by rw [h, norm_zero] at hp; linarith
    obtain ⟨⟨t, z⟩, rfl⟩ : ∃ q, dualPolarMap q = p := ⟨_, dualPolarMap_log hp0⟩
    rw [norm_snd_dualPolarMap] at hp
    have hp' : 1 < Real.exp z.re := hp
    rw [traceOut_dualPolarMap, min_eq_right hp'.le, max_eq_left hp'.le, D.toBase_dualPolarMap,
      traceCylinder, if_pos ⟨show (3 : ℝ) / 4 < 1 by norm_num, mem_range_self _⟩]
    refine congrArg (traceHandle T) ?_
    rw [toHandle, timePoint, handleCoord_dualTurn]
    norm_num
  · rw [traceOut, if_neg hr]

/-- A point of the cylinder away from the attaching region is not a point of the handle. -/
theorem inr_ne_inl {z : X.carrier × unitInterval} (hz : z ∉ nearAttaching T) (p : region) :
    (traceGluing T).inr (toCylRegion T (cylSwap z)) ≠ (traceGluing T).inl p := by
  obtain ⟨q, hq⟩ := surjective_roundCorner (p : ℂ × ℂ)
  have hp : traceHandle T q = (traceGluing T).inl p :=
    congrArg (traceGluing T).inl (Subtype.ext (by rw [hq]; exact val_toRegion p.2))
  exact hp ▸ inr_ne_traceHandle T hz q

/-- The bottom of the cylinder is away from the attaching region. -/
theorem zero_notMem_nearAttaching (x : X.carrier) :
    (x, (0 : unitInterval)) ∉ nearAttaching T := fun h => by
  have : (3 : ℝ) / 4 < 0 := h.1
  norm_num at this

/-- The incoming end misses the handle. -/
theorem traceIn_ne_inl (x : X.carrier) (p : region) :
    traceIn T x ≠ (traceGluing T).inl p := by
  rw [traceIn, traceCylinder, if_neg (zero_notMem_nearAttaching T x)]
  exact inr_ne_inl T (zero_notMem_nearAttaching T x) p

/-- Off the tube the outgoing end misses the handle. -/
theorem traceOut_ne_inl {y : X'.carrier} (hy : y ∉ range (D.tube 0)) (p : region) :
    traceOut T D y ≠ (traceGluing T).inl p := by
  have hn : (D.toBase y, (1 : unitInterval)) ∉ nearAttaching T := fun h =>
    hy ((D.toBase_mem_range_iff y).1 h.2)
  rw [traceOut, if_neg hy, traceCylinder, if_neg hn]
  exact inr_ne_inl T hn p

/-- The inverse of the parametrisation of the free side, carried to the dual manifold. -/
def sideBack (q : region) : X'.carrier := attach D.tube (outInv q)

/-- The inverse of the parametrisation recovers the point of the dual tube. -/
theorem sideBack_traceSidePoint (p : ℝ × ℂ) : sideBack T D (traceSidePoint p) = D.tube 0 p := by
  have hpos : 0 < outerRadius ‖p.2‖ :=
    div_pos (by linarith [norm_nonneg p.2, profile_nonneg (‖p.2‖ - 1)]) two_pos
  have h := attach_smul_handleCoord D.tube (mem_range_self p) hpos
  rw [handleCoord_apply] at h
  rw [sideBack, traceSidePoint, outInv_outMap]
  exact h

/-- The two ends together are injective. -/
theorem injective_sumElim_traceEnds : Injective (Sum.elim (traceIn T) (traceOut T D)) := by
  refine Injective.sumElim (fun x x' h => congrArg Prod.fst (injective_traceCylinder T h))
    (fun y y' h => ?_) fun x y h => ?_
  · by_cases hy : y ∈ range (D.tube 0) <;> by_cases hy' : y' ∈ range (D.tube 0)
    · obtain ⟨p, rfl⟩ := hy
      obtain ⟨p', rfl⟩ := hy'
      rw [traceOut_apply, traceOut_apply] at h
      rw [← sideBack_traceSidePoint T D p, (traceGluing T).inl_injective h, sideBack_traceSidePoint]
    · obtain ⟨p, rfl⟩ := hy
      rw [traceOut_apply] at h
      exact absurd h.symm (traceOut_ne_inl T D hy' _)
    · obtain ⟨p', rfl⟩ := hy'
      rw [traceOut_apply] at h
      exact absurd h (traceOut_ne_inl T D hy _)
    · rw [traceOut, traceOut, if_neg hy, if_neg hy'] at h
      exact D.toBase.injective (congrArg Prod.fst (injective_traceCylinder T h))
  · by_cases hy : y ∈ range (D.tube 0)
    · obtain ⟨p, rfl⟩ := hy
      rw [traceOut_apply] at h
      exact traceIn_ne_inl T x _ h
    · rw [traceOut, if_neg hy] at h
      exact zero_ne_one (congrArg Prod.snd (injective_traceCylinder T h))

/-- The incoming end is smooth with injective differential. -/
theorem contMDiffAt_traceIn (x : X.carrier) :
    ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ (traceIn T) x ∧
      Injective (mfderiv (𝓡 3) (𝓡∂ 4) (traceIn T) x) := by
  obtain ⟨hs, hi⟩ := contMDiffAt_traceCylinder T (z := (x, 0))
    (fun h => zero_ne_one (α := ℝ) h.1)
  have hι : ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡∂ 1)) ∞ (fun x : X.carrier => (x, (0 : unitInterval))) :=
    contMDiff_id.prodMk contMDiff_const
  have h : ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ (traceIn T) x := hs.comp x hι.contMDiffAt
  refine ⟨h, ?_⟩
  rw [show traceIn T = traceCylinder T ∘ fun x => (x, 0) from rfl,
    mfderiv_comp x (hs.mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp))]
  refine hi.comp (Manifold.injective_mfderiv_of_comp_eventuallyEq (g := Prod.fst) (Φ := id)
    (I'' := 𝓡 3) (hι.mdifferentiableAt (by simp)) mdifferentiableAt_fst EventuallyEq.rfl ?_)
  rw [mfderiv_id]
  exact fun _ _ h => h

/-- The outgoing end is smooth with injective differential. -/
theorem contMDiffAt_traceOut (y : X'.carrier) :
    ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ (traceOut T D) y ∧
      Injective (mfderiv (𝓡 3) (𝓡∂ 4) (traceOut T D) y) := by
  by_cases hy : y ∈ range (D.tube 0)
  · set G : X'.carrier → region := D.tube.dualDescend traceSidePoint with hG
    obtain ⟨p, rfl⟩ := hy
    have hside : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 4) ∞ traceSidePoint p :=
      Manifold.DomainChart.contMDiffAt_of_comp_val exists_domainChart _ _ _
        contDiff_outMap.contMDiff.contMDiffAt
    have hGs : ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ G (D.tube 0 p) :=
      D.tube.contMDiffAt_dualDescend traceSidePoint_add_two_pi hside
    have hback : MDifferentiableAt (𝓡∂ 4) (𝓡 3) (sideBack T D) (G (D.tube 0 p)) := by
      rw [hG, D.tube.dualDescend_apply traceSidePoint_add_two_pi]
      have h2 : (outMap p).2 ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_outMap_snd, outerRadius]
        exact ne_of_gt (by linarith [norm_nonneg p.2, profile_nonneg (‖p.2‖ - 1)])
      have hsc : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => innerScale (sideRadius q)) (outMap p) := by
        by_cases ha : (outMap p).1 = 0
        · have hr : sideRadius (outMap p) < 9 / 10 := by
            have h0 : ‖(outMap p).1‖ = 0 := by rw [ha, norm_zero]
            have hs := norm_outMap_add p
            rw [norm_outMap_fst] at h0
            rw [sideRadius, hs]
            by_contra hge
            push Not at hge
            rcases abs_cases (‖p.2‖ - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
              linarith [CornerRounding.profile_le_abs (‖p.2‖ - 1)]
          have hc : Continuous sideRadius :=
            (continuous_fst.norm.add continuous_snd.norm).sub continuous_const
          exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (Filter.mem_of_superset
            ((isOpen_lt hc continuous_const).mem_nhds hr) fun q hq => innerScale_eq_one (le_of_lt hq))
        · exact contDiff_innerScale.contDiffAt.comp _
            (((contDiffAt_norm_fst ha).add (contDiffAt_norm_snd h2)).sub contDiffAt_const)
      have hinv : ContDiffAt ℝ ∞ outInv (outMap p) :=
        contDiffAt_snd.prodMk (Complex.conjCLE.contDiff.contDiffAt.comp _
          (((hsc.inv (innerScale_pos _).ne').smul contDiffAt_fst).mul
            (((contDiffAt_norm_snd h2).inv (norm_ne_zero_iff.2 h2)).smul contDiffAt_snd)))
      exact (((contMDiffAt_attach D.tube (q := outInv (outMap p))
        (show (outMap p).2 ≠ 0 from h2)).comp _ hinv.contMDiffAt).comp (traceSidePoint p)
          (Manifold.DomainChart.contMDiff_val exists_domainChart (traceSidePoint p))).mdifferentiableAt
            (by simp)
    have hGi : Injective (mfderiv (𝓡 3) (𝓡∂ 4) G (D.tube 0 p)) := by
      refine Manifold.injective_mfderiv_of_comp_eventuallyEq (g := sideBack T D) (Φ := id)
        (I'' := 𝓡 3) (hGs.mdifferentiableAt (by simp)) hback ?_ ?_
      · refine Filter.mem_of_superset ((D.tube.isOpenMap 0).isOpen_range.mem_nhds
          (mem_range_self p)) ?_
        rintro _ ⟨p', rfl⟩
        show sideBack T D (D.tube.dualDescend traceSidePoint (D.tube 0 p')) = _
        rw [D.tube.dualDescend_apply traceSidePoint_add_two_pi, sideBack_traceSidePoint]
        rfl
      · rw [mfderiv_id]
        exact fun _ _ h => h
    have hinl := Manifold.OpenGluing.isLocalDiffeomorphAt_inl (traceGluing_isSmooth T)
      (G (D.tube 0 p))
    have he : (traceGluing T).inl ∘ G =ᶠ[𝓝 (D.tube 0 p)] traceOut T D :=
      Filter.mem_of_superset ((D.tube.isOpenMap 0).isOpen_range.mem_nhds (mem_range_self p))
        fun z hz => (if_pos hz).symm
    refine ⟨(hinl.contMDiffAt.comp _ hGs).congr_of_eventuallyEq he.symm, ?_⟩
    rw [← he.mfderiv_eq, mfderiv_comp _ (hinl.mdifferentiableAt (by simp))
      (hGs.mdifferentiableAt (by simp))]
    exact (hinl.mfderivToContinuousLinearEquiv (by simp)).injective.comp hGi
  · have hcl : y ∉ D.tube.closedTube := fun h => by
      obtain ⟨p, -, hp⟩ := D.tube.mem_closedTube_iff_one.1 h
      exact hy ⟨p, hp⟩
    have hcore : y ∉ range (D.knot 0) := by
      rintro ⟨t, rfl⟩
      exact hy ⟨(t, 0), D.tube.core 0 t⟩
    have hbase : D.toBase y ∉ range (T 0) := fun h => hy ((D.toBase_mem_range_iff y).1 h)
    obtain ⟨hs, hi⟩ := contMDiffAt_traceCylinder T (z := (D.toBase y, 1))
      (fun h => hbase h.2.1)
    have hι : ContMDiffAt (𝓡 3) ((𝓡 3).prod (𝓡∂ 1)) ∞
        (fun z : X'.carrier => (D.toBase z, (1 : unitInterval))) y :=
      (D.contMDiffAt_toBase y hcore).prodMk contMDiffAt_const
    have hopen : D.tube.closedTubeᶜ ∈ 𝓝 y :=
      D.tube.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hcl
    have he : (traceCylinder T ∘ fun z => (D.toBase z, 1)) =ᶠ[𝓝 y] traceOut T D :=
      Filter.mem_of_superset hopen fun z hz => (traceOut_of_notMem_closedTube T D hz).symm
    refine ⟨(hs.comp y hι).congr_of_eventuallyEq he.symm, ?_⟩
    rw [← he.mfderiv_eq, mfderiv_comp y (hs.mdifferentiableAt (by simp))
      (hι.mdifferentiableAt (by simp))]
    refine hi.comp (Manifold.injective_mfderiv_of_comp_eventuallyEq (g := Prod.fst)
      (Φ := D.toBase) (I'' := 𝓡 3) (hι.mdifferentiableAt (by simp)) mdifferentiableAt_fst
      EventuallyEq.rfl ?_)
    exact ((D.isLocalDiffeomorphAt_toBase hcore).mfderivToContinuousLinearEquiv
      (by simp)).injective

/-- A point of the cylinder is a boundary point exactly at the times `0` and `1`. -/
theorem isBoundaryPoint_cylinder_iff (z : cylinderSpace X) :
    (𝓡∂ 4).IsBoundaryPoint z ↔ cylTime z = 0 ∨ cylTime z = 1 := by
  show z ∈ (𝓡∂ 4).boundary _ ↔ _
  rw [← (BordismB.cylinder X.toClosedOrientedManifold).range_sumElim_ends]
  constructor
  · rintro ⟨x | x, rfl⟩
    · exact Or.inl (congrArg (fun w : Icc (0 : ℝ) 1 × X.carrier => (w.1 : ℝ))
        (BordismB.inEnd_cylinder_apply X.toClosedOrientedManifold x))
    · exact Or.inr (congrArg (fun w : Icc (0 : ℝ) 1 × X.carrier => (w.1 : ℝ))
        (BordismB.outEnd_cylinder_apply X.toClosedOrientedManifold x))
  · rintro (h | h)
    · exact ⟨Sum.inl (cylPoint z),
        (BordismB.inEnd_cylinder_apply X.toClosedOrientedManifold _).trans
          (Prod.ext (Subtype.ext h.symm) rfl)⟩
    · exact ⟨Sum.inr (cylPoint z),
        (BordismB.outEnd_cylinder_apply X.toClosedOrientedManifold _).trans
          (Prod.ext (Subtype.ext h.symm) rfl)⟩

/-- The images of the two ends make up the boundary of the trace. -/
theorem range_sumElim_traceEnds :
    range (Sum.elim (traceIn T) (traceOut T D)) = (𝓡∂ 4).boundary (traceSpace T) := by
  have hD := traceGluing_isSmooth T
  have hinl : ∀ p : region,
      (𝓡∂ 4).IsBoundaryPoint ((traceGluing T).inl p) ↔ regionFun p = 0 := fun p =>
    ((Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD p).isBoundaryPoint_iff (by simp)).symm.trans
      (isBoundaryPoint_region_iff p)
  have hinr : ∀ z : cylRegion T, (𝓡∂ 4).IsBoundaryPoint ((traceGluing T).inr z) ↔
      cylTime (z : cylinderSpace X) = 0 ∨ cylTime (z : cylinderSpace X) = 1 := fun z =>
    ((Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD z).isBoundaryPoint_iff
      (by simp)).symm.trans ((𝓡∂ 4).isBoundaryPoint_iff_isBoundaryPoint_val.trans
        (isBoundaryPoint_cylinder_iff _))
  have hcyl : ∀ (x : X.carrier) (s : unitInterval), cylSwap (x, s) ∈ cylRegion T →
      ((s : ℝ) = 0 ∨ (s : ℝ) = 1) → (𝓡∂ 4).IsBoundaryPoint (traceCylinder T (x, s)) := by
    intro x s hm hs
    rw [traceCylinder_eq_inr T hm, hinr, val_toCylRegion T hm, cylTime_cylSwap]
    exact hs
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨x | y, rfl⟩
    · exact hcyl x 0
        ((nearAttaching_or_mem_cylRegion T _).resolve_left (zero_notMem_nearAttaching T x))
        (Or.inl rfl)
    · by_cases hy : y ∈ range (D.tube 0)
      · obtain ⟨p, rfl⟩ := hy
        show (𝓡∂ 4).IsBoundaryPoint (traceOut T D (D.tube 0 p))
        rw [traceOut_apply, hinl]
        exact regionFun_outMap p
      · show (𝓡∂ 4).IsBoundaryPoint (traceOut T D y)
        rw [traceOut, if_neg hy]
        exact hcyl _ 1 ((nearAttaching_or_mem_cylRegion T _).resolve_left
          fun h => hy ((D.toBase_mem_range_iff y).1 h.2)) (Or.inr rfl)
  · obtain ⟨p | z, rfl⟩ := (traceGluing T).surjective_proj w
    · obtain ⟨x, hx⟩ := exists_outMap_eq ((hinl p).1 hw)
      exact ⟨Sum.inr (D.tube 0 x), (traceOut_apply T D x).trans
        (congrArg (traceGluing T).inl (Subtype.ext hx))⟩
    · rcases (hinr z).1 hw with h | h
      · refine ⟨Sum.inl (cylPoint (z : cylinderSpace X)), ?_⟩
        have he : cylSwap (cylPoint (z : cylinderSpace X), (0 : unitInterval)) = z := by
          show cylMk (0 : ℝ) _ = _
          rw [← h, cylMk_cylTime_cylPoint]
        show traceCylinder T _ = _
        rw [traceCylinder_eq_inr T (he.symm ▸ z.2)]
        exact congrArg (traceGluing T).inr (Subtype.ext (by rw [he, val_toCylRegion T z.2]))
      · set y := D.toBase.symm (cylPoint (z : cylinderSpace X)) with hy
        have hcl : y ∉ D.tube.closedTube := fun hmem => by
          rw [← D.toBase_mem_closedTube_iff, hy, D.toBase.apply_symm_apply,
            Knot.Tube.mem_closedTube_iff_one] at hmem
          obtain ⟨q, hq, hqe⟩ := hmem
          refine z.2 ⟨by rw [h]; norm_num, ?_⟩
          rw [← hqe]
          exact (mem_torusOfRadius_iff T).2
            ⟨mem_range_self q, (norm_handleCoord_snd T q).trans_le (by linarith)⟩
        refine ⟨Sum.inr y, ?_⟩
        show traceOut T D y = _
        have he : cylSwap (cylPoint (z : cylinderSpace X), (1 : unitInterval)) = z := by
          show cylMk (1 : ℝ) _ = _
          rw [← h, cylMk_cylTime_cylPoint]
        rw [traceOut_of_notMem_closedTube T D hcl, hy, D.toBase.apply_symm_apply,
          traceCylinder_eq_inr T (he.symm ▸ z.2)]
        exact congrArg (traceGluing T).inr (Subtype.ext (by rw [he, val_toCylRegion T z.2]))

end FloerAnalysis

end
