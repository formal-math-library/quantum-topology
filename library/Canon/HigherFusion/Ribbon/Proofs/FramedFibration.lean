/-
Framed spread tubes with tangles form a trivial fibration over framed tangles.
-/
import Canon.HigherFusion.Ribbon.Proofs.SpreadFibration
import Canon.Lemmas.HigherFusion.Ribbon.FramedSpace

/-!
# Framed spread tubes with tangles over framed tangles

On the curves the paths of a framed spread tube are determined by those of the framed tangle:
moving the rows at time zero is invertible.  The paths so found, with given ones over the faces,
extend to a neighbourhood with the derivative of the normal coordinates as rows, and a spread
tube in that neighbourhood around the curves gives the filler.

## Main definitions

* `HigherFusion.unmovedFrame L h`: the path that moves to `h`, with rows `L` at time zero.

## Main results

* `HigherFusion.rlp_framedAlignedToTangle`: the trivial fibration.
-/

open CategoryTheory Simplicial Opposite HigherBord Set Filter
open scoped Topology Matrix unitInterval ContDiff

noncomputable section

namespace HigherFusion

/-- Rows prescribed twice are the last ones prescribed. -/
theorem setPlaneRows_setPlaneRows (A : Matrix (Fin 3) (Fin 3) ℝ)
    (L L' : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) :
    setPlaneRows (setPlaneRows A L) L' = setPlaneRows A L' := by
  ext i j
  cases i using Fin.lastCases with
  | last => rw [setPlaneRows_last, setPlaneRows_last, setPlaneRows_last]
  | cast i => rw [setPlaneRows_castSucc, setPlaneRows_castSucc]

/-- The path with rows `L` at time zero that the moving of rows takes to `h`. -/
def unmovedFrame (L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) (h : I → Matrix (Fin 3) (Fin 3) ℝ) (t : I) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  setPlaneRows (h 0) L *
    (setPlaneRows (h 0) ((1 - (t : ℝ)) • planeRows (h 0) + (t : ℝ) • L))⁻¹ * h t

section Unmoved

variable {L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ} {h : I → Matrix (Fin 3) (Fin 3) ℝ}
  (hh : ∀ t, 0 < (h t).det) (hL : AreAligned L (planeRows (h 0)))
include hh hL

/-- The matrices between the two rows have positive determinant. -/
theorem det_setPlaneRows_combination_pos (t : I) :
    0 < (setPlaneRows (h 0) ((1 - (t : ℝ)) • planeRows (h 0) + (t : ℝ) • L)).det :=
  det_setPlaneRows_pos (hh 0) (hL.combination t.2.1 t.2.2).1

/-- The unmoved path has positive determinants. -/
theorem det_unmovedFrame_pos (t : I) : 0 < (unmovedFrame L h t).det := by
  rw [unmovedFrame, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_pos (mul_pos (det_setPlaneRows_pos (hh 0) hL)
    (inv_pos.2 (det_setPlaneRows_combination_pos hh hL t))) (hh t)

omit hL in
/-- The unmoved path has the prescribed rows at time zero. -/
theorem planeRows_unmovedFrame_zero : planeRows (unmovedFrame L h 0) = L := by
  simp [unmovedFrame, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit (hh 0).ne')]

/-- The unmoved path has the same end. -/
theorem unmovedFrame_one : unmovedFrame L h 1 = h 1 := by
  simp [unmovedFrame, Matrix.mul_nonsing_inv _ (Ne.isUnit (det_setPlaneRows_pos (hh 0) hL).ne')]

/-- Moving the unmoved path gives back the path. -/
theorem movedFrame_unmovedFrame : movedFrame (planeRows (h 0)) (unmovedFrame L h) = h := by
  funext t
  have h0 : unmovedFrame L h 0 = setPlaneRows (h 0) L := by
    simp [unmovedFrame, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit (hh 0).ne')]
  have hu := Ne.isUnit (det_setPlaneRows_pos (hh 0) hL).ne'
  have hm := Ne.isUnit (det_setPlaneRows_combination_pos hh hL t).ne'
  rw [movedFrame, h0, setPlaneRows_setPlaneRows, setPlaneRows_planeRows, unmovedFrame]
  set A := setPlaneRows (h 0) L
  set B := setPlaneRows (h 0) ((1 - (t : ℝ)) • planeRows (h 0) + (t : ℝ) • L) with hB
  have hB' : B = (1 - (t : ℝ)) • h 0 + (t : ℝ) • A := by
    rw [hB, setPlaneRows_combination, setPlaneRows_planeRows]
  calc (1 - (t : ℝ)) • (h 0 * A⁻¹ * (A * B⁻¹ * h t)) + (t : ℝ) • (A * B⁻¹ * h t)
      = B * (B⁻¹ * h t) := by
        rw [Matrix.mul_assoc A, Matrix.mul_assoc (h 0), Matrix.nonsing_inv_mul_cancel_left _ _ hu,
          hB', Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    _ = h t := Matrix.mul_nonsing_inv_cancel_left _ _ hm

end Unmoved

/-- The unmoved path of a moved path is the path. -/
theorem unmovedFrame_movedFrame {ν : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ}
    {G : I → Matrix (Fin 3) (Fin 3) ℝ} (hG : ∀ t, 0 < (G t).det)
    (hν : AreAligned ν (planeRows (G 0))) :
    unmovedFrame (planeRows (G 0)) (movedFrame ν G) = G := by
  funext t
  have hu := Ne.isUnit (hG 0).ne'
  have h0 : movedFrame ν G 0 = setPlaneRows (G 0) ν := by
    simp [movedFrame, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu]
  have hm : IsUnit (setPlaneRows (G 0)
      ((1 - (t : ℝ)) • ν + (t : ℝ) • planeRows (G 0))).det := by
    refine Ne.isUnit (det_setPlaneRows_pos (hG 0) ?_).ne'
    exact convex_setOf_areAligned _ hν (AreAligned.refl _) (sub_nonneg.2 t.2.2) t.2.1
      (sub_add_cancel 1 _)
  rw [unmovedFrame, h0, planeRows_setPlaneRows, setPlaneRows_setPlaneRows,
    setPlaneRows_planeRows, setPlaneRows_setPlaneRows]
  set B := setPlaneRows (G 0) ((1 - (t : ℝ)) • ν + (t : ℝ) • planeRows (G 0)) with hB
  have hB' : movedFrame ν G t = B * ((G 0)⁻¹ * G t) := by
    rw [hB, setPlaneRows_combination, setPlaneRows_planeRows]
    simp only [movedFrame, Matrix.add_mul, Matrix.smul_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  rw [hB', Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hm,
    Matrix.mul_nonsing_inv_cancel_left _ _ hu]

/-- The unmoved paths of a continuous family are continuous. -/
theorem continuousOn_unmovedFrame {X : Type*} [TopologicalSpace X] {S : Set X}
    {L : X → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ} {h : X → I → Matrix (Fin 3) (Fin 3) ℝ}
    (hL : ContinuousOn L S) (hc : ContinuousOn (fun p : X × I => h p.1 p.2) (S ×ˢ univ))
    (hh : ∀ x ∈ S, ∀ t, 0 < (h x t).det)
    (hal : ∀ x ∈ S, AreAligned (L x) (planeRows (h x 0))) :
    ContinuousOn (fun p : X × I => unmovedFrame (L p.1) (h p.1) p.2) (S ×ˢ univ) := by
  have h0 : ContinuousOn (fun p : X × I => h p.1 0) (S ×ˢ univ) :=
    hc.comp (continuous_fst.prodMk continuous_const).continuousOn fun p hp => ⟨hp.1, trivial⟩
  have hL' : ContinuousOn (fun p : X × I => L p.1) (S ×ˢ univ) :=
    hL.comp continuousOn_fst fun p hp => hp.1
  have hr : Continuous planeRows := by
    let T : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
      { toFun := planeRows
        map_add' := fun A B => ContinuousLinearMap.ext fun v => funext fun i => by
          simp [planeRows_apply, Matrix.add_mulVec]
        map_smul' := fun c A => ContinuousLinearMap.ext fun v => funext fun i => by
          simp [planeRows_apply, Matrix.smul_mulVec] }
    exact T.continuous_of_finiteDimensional
  have ht : ContinuousOn (fun p : X × I => (p.2 : ℝ)) (S ×ˢ univ) :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have hB : ContinuousOn (fun p : X × I => setPlaneRows (h p.1 0)
      ((1 - (p.2 : ℝ)) • planeRows (h p.1 0) + (p.2 : ℝ) • L p.1)) (S ×ˢ univ) :=
    continuous_setPlaneRows.comp_continuousOn (h0.prodMk
      (((continuousOn_const.sub ht).smul (hr.comp_continuousOn h0)).add (ht.smul hL')))
  refine ((continuous_setPlaneRows.comp_continuousOn (h0.prodMk hL')).mul ?_).mul hc
  refine fun p hp => ((continuousAt_matrix_inv _ ?_).comp_continuousWithinAt (hB p hp) :)
  simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀
    (det_setPlaneRows_combination_pos (hh p.1 hp.1) (hal p.1 hp.1) p.2).ne'

variable {J : Cell} {p : ℕ}

/-- **Fillers of framed spread tubes around framed tangles.**  A spread tube around a framed
tangle, with paths over a closed set of parameters that move to those of the tangle, is shrunk to
a framed spread tube of the framed tangle with these paths there. -/
theorem exists_framedAligned_filler (y : FramedTangleSimplex J p) (a : AlignedSimplex J p)
    (ha : a.toTangle = y.toTangleSimplex) {S : Set (ExtSimplex p)} (hS : IsClosed S)
    (G : SpacePoint p → I → Matrix (Fin 3) (Fin 3) ℝ)
    (hG : ContinuousOn (fun z : SpacePoint p × I => G z.1 z.2)
      ({z | z ∈ a.W ∧ z.2 ∈ S} ×ˢ univ))
    (hdet : ∀ z ∈ a.W, z.2 ∈ S → ∀ t, 0 < (G z t).det)
    (hend : ∀ z ∈ a.W, z.2 ∈ S → G z 1 = rotationMatrix (y.rot z.2))
    (hrows : ∀ z ∈ a.W, z.2 ∈ S → planeRows (G z 0) = sliceDeriv a.φ z)
    (hmoved : ∀ z ∈ a.toTangle.points, z.2 ∈ S →
      movedFrame (a.tangle.normal (0, z)) (G z) = y.frame z) :
    ∃ b : FramedAlignedSimplex J p, b.toFramedTangle = y ∧
      ∀ z, z.2 ∈ S → (z ∈ b.W ↔ z ∈ a.W) ∧ b.φ z = a.φ z ∧ b.δ z = a.δ z ∧
        (z ∈ a.W → b.frame z = G z) := by
  classical
  obtain ⟨yt, rot, h, hh⟩ := y
  simp only at ha hend hmoved
  subst ha
  set M := a.toTangle.points
  have hMW : M ⊆ a.W := fun z hz => a.mem_of_mem_points hz
  have hMiff : ∀ z, z ∈ M ↔ z ∈ a.W ∧ a.φ z = 0 := fun z => a.mem_iff (0, z)
  have hW := a.isSpreadTube
  have hWJ : ∀ z ∈ a.W, z ∈ boxFamily (J.restrictParam a.param).I := fun z hz =>
    (hW.subset hz).1
  have hMcl : ∀ z ∈ boxFamily (J.restrictParam a.param).I, z ∈ closure M → z ∈ M := by
    intro z hz hcl
    have hsub : M ⊆ {u | u ∈ a.W ∧ ‖a.φ u‖ ≤ Real.exp (a.δ u)} := fun u hu => ⟨hMW hu, by
      rw [((hMiff u).1 hu).2, norm_zero]; exact (Real.exp_pos _).le⟩
    have hzW := (hW.closed z hz (closure_mono hsub hcl)).1
    refine (hMiff z).2 ⟨hzW, ?_⟩
    have h0 := ((hW.continuousOn z hzW).mono hMW).mem_closure_image hcl
    exact closure_minimal (t := {(0 : Fin 2 → ℝ)})
      (by rintro _ ⟨u, hu, rfl⟩; exact ((hMiff u).1 hu).2) isClosed_singleton h0
  have hLW : ContinuousOn (sliceDeriv a.φ) a.W := continuousOn_sliceDeriv hW.isOpen hW.smooth
  have hν : ∀ z ∈ M, planeRows (h z 0) = a.tangle.normal (0, z) := hh.rows
  have hal : ∀ z ∈ M, AreAligned (sliceDeriv a.φ z) (planeRows (h z 0)) := fun z hz => by
    rw [hν z hz]
    exact a.aligned _ hz
  -- the paths on the curves and over the closed set
  let G₁ : SpacePoint p → I → Matrix (Fin 3) (Fin 3) ℝ := fun z =>
    if z ∈ M then unmovedFrame (sliceDeriv a.φ z) (h z) else G z
  have hGS : ∀ z ∈ a.W, z.2 ∈ S → G₁ z = G z := fun z hz hzS => by
    by_cases hzM : z ∈ M
    · simp only [G₁, if_pos hzM]
      rw [← hmoved z hzM hzS, ← hrows z hz hzS]
      refine unmovedFrame_movedFrame (hdet z hz hzS) ?_
      rw [hrows z hz hzS]
      exact (a.aligned _ hzM).symm
    · exact if_neg hzM
  have hG₁c : ContinuousOn (fun z : SpacePoint p × I => G₁ z.1 z.2)
      ((M ∪ {z | z ∈ a.W ∧ z.2 ∈ S}) ×ˢ univ) := by
    rw [union_prod]
    rintro ⟨z, t⟩ hz
    have hzW : z ∈ a.W := hz.elim (fun h => hMW h.1) fun h => h.1.1
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hcl : ((z, t) : SpacePoint p × I) ∈ closure (M ×ˢ (univ : Set I))
      · have hzM : z ∈ M := hMcl z (hWJ z hzW) ((closure_prod_eq.subset hcl).1)
        exact ((continuousOn_unmovedFrame (hLW.mono hMW) hh.continuousOn hh.det_pos hal).congr
          fun u hu => congrFun (if_pos hu.1) u.2) _ ⟨hzM, trivial⟩
      · exact continuousWithinAt_of_notMem_closure hcl
    · by_cases hcl : ((z, t) : SpacePoint p × I) ∈
          closure ({u | u ∈ a.W ∧ u.2 ∈ S} ×ˢ (univ : Set I))
      · have hzS : z.2 ∈ S := closure_minimal (fun u hu => hu.2) (hS.preimage continuous_snd)
          (closure_prod_eq.subset hcl).1
        exact (hG.congr fun u hu => congrFun (hGS u.1 hu.1.1 hu.1.2) u.2) _ ⟨⟨hzW, hzS⟩, trivial⟩
      · exact continuousWithinAt_of_notMem_closure hcl
  have hmem : ∀ z ∈ M ∪ a.W ∩ (closure M ∪ Prod.snd ⁻¹' S),
      z ∈ M ∪ {z | z ∈ a.W ∧ z.2 ∈ S} := by
    rintro z (hz | ⟨hz, hzM | hzS⟩)
    · exact Or.inl hz
    · exact Or.inl (hMcl z (hWJ z hz) hzM)
    · exact Or.inr ⟨hz, hzS⟩
  have hrows₁ : ∀ z ∈ M ∪ {z | z ∈ a.W ∧ z.2 ∈ S}, planeRows (G₁ z 0) = sliceDeriv a.φ z := by
    rintro z (hz | ⟨hz, hzS⟩)
    · simp only [G₁, if_pos hz]
      exact planeRows_unmovedFrame_zero (hh.det_pos z hz)
    · rw [hGS z hz hzS]
      exact hrows z hz hzS
  obtain ⟨O, G', hO, hOW, hMO, hSO, hG'c, hG'det, hG'end, hG'rows, hG'eq, -⟩ :=
    exists_frame_extension (X := SpacePoint (J.restrictParam a.param).dim)
      (T := closure M ∪ Prod.snd ⁻¹' S) hW.isOpen hMW
      (fun z hz => hMcl z (hWJ z hz)) (isClosed_closure.union (hS.preimage continuous_snd))
      hLW (R := fun z => rotationMatrix (rot z.2))
      ((continuous_subtype_val.comp continuous_subtype_val).comp
        (rot.continuous.comp continuous_snd)).continuousOn
      (hG₁c.mono (prod_mono_left hmem))
      (fun z hz t => by
        rcases hmem z hz with hzM | ⟨hzW, hzS⟩
        · simp only [G₁, if_pos hzM]
          exact det_unmovedFrame_pos (hh.det_pos z hzM) (hal z hzM) t
        · rw [hGS z hzW hzS]
          exact hdet z hzW hzS t)
      (fun z hz => by
        rcases hmem z hz with hzM | ⟨hzW, hzS⟩
        · simp only [G₁, if_pos hzM]
          rw [unmovedFrame_one (hh.det_pos z hzM) (hal z hzM)]
          exact hh.frame_one z hzM
        · rw [hGS z hzW hzS]
          exact hend z hzW hzS)
      (fun z hz => hrows₁ z (hmem z (Or.inr hz)))
      (fun z hz => by
        rw [hrows₁ z (Or.inl hz)]
        exact AreAligned.refl _)
  -- the spread tube is shrunk into the neighbourhood
  obtain ⟨W', δ', hW', hW'O, hMW', hSW', hW'0, hδ'⟩ := exists_isSpreadTube_extension
    (J := J.restrictParam a.param) hS hO (hOW.trans hW.subset) hMO
    (hW.smooth.mono fun v hv => hOW hv) hW.smooth_log hMcl (fun z hz => ((hMiff z).1 hz).2)
    (fun z hz => eventually_of_mem (hO.mem_nhds (hMO hz)) fun u hu h0 =>
      (hMiff u).2 ⟨hOW hu, h0⟩)
    (fun z hz => hW.submersion z (hOW hz))
    (fun z hz hcl => by
      obtain ⟨hzW, hle⟩ := hW.closed z hz
        (closure_mono (fun u hu => show u ∈ {u | u ∈ a.W ∧ _} from ⟨hOW hu.1, hu.2.2⟩) hcl)
      exact ⟨hSO ⟨hzW, Or.inr (closure_minimal (fun u hu => hu.2.1) (hS.preimage continuous_snd)
        hcl)⟩, hle⟩)
    (fun z hz _ h0 => (hMiff z).2 ⟨hOW hz, h0⟩)
    (fun z hz _ hle t ht w => by
      by_cases hs : (J.restrictParam a.param).InSlab 2 z
      · obtain ⟨v, hv2, hv⟩ := hW.onto_horizontal z (hOW hz) hle hs t ht w
        exact ⟨v, hv, fun _ => hv2⟩
      · obtain ⟨v, hv⟩ := hW.onto z (hOW hz) hle t ht w
        exact ⟨v, hv, fun h => absurd h hs⟩)
  have hsl : ∀ z ∈ W', sliceDeriv (W'.indicator a.φ) z = sliceDeriv a.φ z := fun z hz => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(hW'.isOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds
      (show z.1 ∈ (fun u => (u, z.2)) ⁻¹' W' from hz)] with u hu
    exact indicator_of_mem (s := W') (a := (u, z.2)) hu a.φ
  have hframe : IsFrameOn W' rot (W'.indicator G') (sliceDeriv (W'.indicator a.φ)) := by
    refine ⟨fun z hz t => congrFun (indicator_of_notMem hz _) t,
      (hG'c.mono (prod_mono_left hW'O)).congr fun u hu => congrFun (indicator_of_mem hu.1 _) u.2,
      fun z hz t => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · rw [indicator_of_mem hz]
      exact hG'det z (hW'O hz) t
    · rw [indicator_of_mem hz]
      exact hG'end z (hW'O hz)
    · rw [indicator_of_mem hz, hsl z hz]
      exact hG'rows z (hW'O hz)
  let b : AlignedSimplex J p := ⟨⟨a.param, W', W'.indicator a.φ, δ', hW'⟩, a.tangle, a.tangle_I,
    fun u => ⟨fun hu => by
      have hu2 : u.2 ∈ M := show ((0, u.2) : Total 0 3 p) ∈ a.tangle.M by
        rwa [show ((0, u.2) : Total 0 3 p) = u from Prod.ext (Subsingleton.elim _ _) rfl]
      exact ⟨hMW' hu2, (indicator_of_mem (hMW' hu2) _).trans ((hMiff _).1 hu2).2⟩,
    fun ⟨hu, h0⟩ => by
      have hu2 := hW'0 u.2 hu ((indicator_of_mem hu a.φ).symm.trans h0)
      rwa [show u = ((0, u.2) : Total 0 3 p) from Prod.ext (Subsingleton.elim _ _) rfl]⟩,
    fun u hu => by
      show AreAligned (sliceDeriv (W'.indicator a.φ) u.2) (a.tangle.normal u)
      rw [hsl u.2 (hMW' (show ((0, u.2) : Total 0 3 p) ∈ a.tangle.M by
        rwa [show ((0, u.2) : Total 0 3 p) = u from Prod.ext (Subsingleton.elim _ _) rfl]))]
      exact a.aligned u hu⟩
  refine ⟨⟨b, rot, W'.indicator G', hframe⟩, ?_, fun z hzS => ?_⟩
  · refine FramedTangleSimplex.ext' rfl rfl (funext fun z => ?_)
    show M.indicator (fun z => movedFrame (a.tangle.normal (0, z)) (W'.indicator G' z)) z = h z
    by_cases hz : z ∈ M
    · refine (indicator_of_mem (show z ∈ b.toTangle.points from hz) _).trans ?_
      show movedFrame (a.tangle.normal (0, z)) (W'.indicator G' z) = h z
      rw [indicator_of_mem (hMW' hz),
        show G' z = G₁ z from funext (hG'eq z ⟨hMW hz, Or.inl (subset_closure hz)⟩),
        ← hν z hz]
      simp only [G₁, if_pos hz]
      exact movedFrame_unmovedFrame (hh.det_pos z hz) (hal z hz)
    · refine (indicator_of_notMem (show z ∉ b.toTangle.points from hz) _).trans ?_
      exact (funext fun t => hh.eq_zero z hz t).symm
  · have hiff : z ∈ W' ↔ z ∈ a.W := ⟨fun hz => hOW (hW'O hz), fun hz =>
      hSW' z (hSO ⟨hz, Or.inr hzS⟩) hzS⟩
    refine ⟨hiff, ?_, hδ' z hzS, fun hz => ?_⟩
    · by_cases hz : z ∈ W'
      · exact indicator_of_mem hz _
      · exact (indicator_of_notMem hz _).trans (hW.eq_zero z fun h => hz (hiff.2 h)).symm
    · exact (indicator_of_mem (hiff.2 hz) _).trans
        ((funext (hG'eq z ⟨hz, Or.inr hzS⟩)).trans (hGS z hz hzS))

/-- A framed tangle over a simplex has a framed spread tube with given compatible faces. -/
theorem exists_framedAlignedSimplex_faces {n : ℕ} (y : FramedTangleSimplex J (n + 1))
    (x : Fin (n + 2) → FramedAlignedSimplex J n)
    (hx : ∀ j, (x j).toFramedTangle = y.restrict (SimplexCategory.δ j).toOrderHom)
    (hcompat : ∀ i j m (f g : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌),
      f ≫ SimplexCategory.δ i = g ≫ SimplexCategory.δ j →
        (x i).restrict f.toOrderHom = (x j).restrict g.toOrderHom) :
    ∃ b : FramedAlignedSimplex J (n + 1),
      b.toFramedTangle = y ∧ ∀ j, b.restrict (SimplexCategory.δ j).toOrderHom = x j := by
  classical
  obtain ⟨a, ha, hax⟩ := exists_alignedSimplex_faces y.toTangleSimplex
    (fun j => (x j).toAlignedSimplex)
    (fun j => congrArg FramedTangleSimplex.toTangleSimplex (hx j))
    fun i j m f g h => congrArg FramedAlignedSimplex.toAlignedSimplex (hcompat i j m f g h)
  let S : Set (ExtSimplex (n + 1)) := {s | ∃ j, s.1 j = 0}
  let G : SpacePoint (n + 1) → I → Matrix (Fin 3) (Fin 3) ℝ := fun z =>
    if h : z.2 ∈ S then (x h.choose).frame (faceBack h.choose z) else 0
  have hGj : ∀ j z, z.2.1 j = 0 → G z = (x j).frame (faceBack j z) := fun j z hz => by
    have hzS : z.2 ∈ S := ⟨j, hz⟩
    simp only [G, dif_pos hzS]
    exact faceBack_eq (fun k => (x k).frame) (fun i j m f g h =>
      congrFun (congrArg FramedAlignedSimplex.frame (hcompat i j m f g h))) _ j z hzS.choose_spec hz
  have hWj : ∀ j z, z.2.1 j = 0 → (z ∈ a.W ↔ faceBack j z ∈ (x j).W) := fun j z hz => by
    have h : (overParam j.succAbove (faceBack j z) ∈ a.W) ↔ faceBack j z ∈ (x j).W :=
      Set.ext_iff.1 (congrArg (fun b => b.toSpreadSimplex.W) (hax j)) (faceBack j z)
    rwa [overParam_faceBack j hz] at h
  have hφj : ∀ j z, z.2.1 j = 0 → a.φ z = (x j).φ (faceBack j z) := fun j z hz => by
    have h : a.φ (overParam j.succAbove (faceBack j z)) = (x j).φ (faceBack j z) :=
      congrFun (congrArg (fun b => b.toSpreadSimplex.φ) (hax j)) (faceBack j z)
    rwa [overParam_faceBack j hz] at h
  have hclS : ∀ j : Fin (n + 2),
      IsClosed ((fun z : SpacePoint (n + 1) => z.2.1 j) ⁻¹' {0}) := fun j =>
    isClosed_eq ((continuous_apply j).comp' (continuous_subtype_val.comp' continuous_snd))
      continuous_const
  have hGc : ContinuousOn (fun z : SpacePoint (n + 1) × I => G z.1 z.2)
      ({z | z ∈ a.W ∧ z.2 ∈ S} ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine LocallyFinite.continuous (f := fun j : Fin (n + 2) =>
      (fun q : ({z | z ∈ a.W ∧ z.2 ∈ S} ×ˢ (univ : Set I) : Set _) => q.1.1.2.1 j) ⁻¹' {0})
      (locallyFinite_of_finite _) (eq_univ_of_forall fun q => mem_iUnion.2 q.2.1.2)
      (fun j => (hclS j).preimage (continuous_fst.comp continuous_subtype_val)) fun j => ?_
    refine ((x j).isFrame.continuousOn.comp
      (((continuous_overParam (Function.invFun j.succAbove)).comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)).continuousOn
      fun q hq => ⟨(hWj j q.1.1 hq).1 q.2.1.1, trivial⟩).congr fun q hq => ?_
    exact congrFun (hGj j q.1.1 hq) q.1.2
  have hdet : ∀ z ∈ a.W, z.2 ∈ S → ∀ t, 0 < (G z t).det := fun z hz hzS t => by
    obtain ⟨j, hj⟩ := hzS
    rw [hGj j z hj]
    exact (x j).isFrame.det_pos _ ((hWj j z hj).1 hz) t
  have hend : ∀ z ∈ a.W, z.2 ∈ S → G z 1 = rotationMatrix (y.rot z.2) := fun z hz hzS => by
    obtain ⟨j, hj⟩ := hzS
    rw [hGj j z hj, (x j).isFrame.frame_one _ ((hWj j z hj).1 hz),
      show (x j).rot = rotOver j.succAbove y.rot from congrArg FramedTangleSimplex.rot (hx j)]
    exact congrArg (fun u : SpacePoint (n + 1) => rotationMatrix (y.rot u.2))
      (overParam_faceBack j hj)
  have hrows : ∀ z ∈ a.W, z.2 ∈ S → planeRows (G z 0) = sliceDeriv a.φ z := fun z hz hzS => by
    obtain ⟨j, hj⟩ := hzS
    rw [hGj j z hj, (x j).isFrame.rows _ ((hWj j z hj).1 hz)]
    exact Filter.EventuallyEq.fderiv_eq
      (Filter.Eventually.of_forall fun w => (hφj j (w, z.2) hj).symm)
  have hmoved : ∀ z ∈ a.toTangle.points, z.2 ∈ S →
      movedFrame (a.tangle.normal (0, z)) (G z) = y.frame z := fun z hz hzS => by
    obtain ⟨j, hj⟩ := hzS
    have he : overParam j.succAbove (faceBack j z) = z := overParam_faceBack j hj
    have hT : (x j).tangle = y.tangle.spatial j.succAbove :=
      congrArg (fun c => c.toTangleSimplex.tangle) (hx j)
    have hat : a.tangle = y.tangle := congrArg TangleSimplex.tangle ha
    have hu : faceBack j z ∈ (x j).toAlignedSimplex.toTangle.points := by
      show ((0, faceBack j z) : Total 0 3 n) ∈ (x j).tangle.M
      rw [hT]
      show ((0, overParam j.succAbove (faceBack j z)) : Total 0 3 (n + 1)) ∈ y.tangle.M
      rw [he, ← hat]
      exact hz
    have h : (x j).tangleFrame (faceBack j z) = y.frame (overParam j.succAbove (faceBack j z)) :=
      congrFun (congrArg FramedTangleSimplex.frame (hx j)) (faceBack j z)
    rw [he, FramedAlignedSimplex.tangleFrame, indicator_of_mem hu] at h
    rw [hGj j z hj, ← h]
    congr 1
    rw [hat, hT]
    refine (congrArg (fun v => y.tangle.normal ((0 : Fin 0 → ℝ), v)) he.symm).trans ?_
    refine (OrientedTangSimplex.spatial_normal j.succAbove y.tangle
      (x := (0, faceBack j z)) ?_).symm
    exact (show ((0, faceBack j z) : Total 0 3 n) ∈ (y.tangle.spatial j.succAbove).M from
      hT ▸ hu)
  obtain ⟨b, hb, hbS⟩ := exists_framedAligned_filler y a ha
    (isClosed_setOf_exists_eq_zero (n + 1) : IsClosed S) G hGc hdet hend hrows hmoved
  refine ⟨b, hb, fun j => ?_⟩
  have hb' : b.tangle = a.tangle ∧ b.param = a.param ∧ b.rot = y.rot :=
    ⟨(congrArg (fun c => c.toTangleSimplex.tangle) hb).trans
        (congrArg TangleSimplex.tangle ha).symm,
      (congrArg (fun c => c.toTangleSimplex.param) hb).trans
        (congrArg TangleSimplex.param ha).symm,
      congrArg FramedTangleSimplex.rot hb⟩
  have hS : ∀ u : SpacePoint n, (overParam j.succAbove u).2 ∈ S := fun u =>
    ⟨j, overParam_succAbove_apply_self j u⟩
  refine FramedAlignedSimplex.ext' ((AlignedSimplex.ext' (SpreadSimplex.ext' ?_
    (Set.ext fun u => (hbS _ (hS u)).1) (funext fun u => (hbS _ (hS u)).2.1)
    (funext fun u => (hbS _ (hS u)).2.2.1)) ?_).trans (hax j)) ?_ (funext fun u => ?_)
  · exact congrArg (fun θ : Fin (n + 2) →o Fin (J.dim + 1) =>
      θ.comp (SimplexCategory.δ j).toOrderHom) hb'.2.1
  · exact congrArg (fun τ : OrientedTangSimplex J.len (n + 1) =>
      τ.spatial (SimplexCategory.δ j).toOrderHom) hb'.1
  · exact (congrArg (rotOver _) hb'.2.2).trans (congrArg FramedTangleSimplex.rot (hx j)).symm
  · change b.frame (overParam j.succAbove u) = (x j).frame u
    have hz := overParam_succAbove_apply_self j u
    by_cases hu : overParam j.succAbove u ∈ a.W
    · rw [(hbS _ (hS u)).2.2.2 hu, hGj j _ hz, faceBack_overParam]
    · funext t
      rw [b.isFrame.eq_zero _ (fun h => hu ((hbS _ (hS u)).1.1 h)) t]
      refine ((x j).isFrame.eq_zero u (fun h => hu ((hWj j _ hz).2 ?_)) t).symm
      rwa [faceBack_overParam]

/-- **Framed spread tubes with tangles over framed tangles form a trivial fibration.** -/
theorem rlp_framedAlignedToTangle (J : Cell) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (framedAlignedToTangle J) := by
  refine rlp_monomorphisms_of_faces _ (fun y => ?_) fun _ y x hx hcompat =>
    exists_framedAlignedSimplex_faces y x hx hcompat
  obtain ⟨a, ha⟩ := exists_alignedSimplex_zero (J := J) (FramedTangleSimplex.toTangleSimplex y)
  obtain ⟨b, hb, -⟩ := exists_framedAligned_filler y a ha (S := ∅) isClosed_empty 0
    continuousOn_const (fun _ _ h => h.elim) (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    fun _ _ h => h.elim
  exact ⟨b, hb⟩

end HigherFusion

end
