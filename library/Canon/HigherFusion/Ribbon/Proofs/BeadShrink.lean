import Canon.Lemmas.HigherFusion.Ribbon.FramedSpace
import Canon.Lemmas.HigherFusion.Ribbon.SpreadExtension

/-!
# Smaller sets and radii of framed spread tubes

A framed spread tube with a tangle shrinks into an open set that contains the tangle and the part
of the tube over a closed set of parameters, without change over these parameters.  The logarithm
of its radius may also be lowered by any function of the end height and the parameter that is
nowhere negative.

## Main results

* `HigherFusion.IsSpreadTube.lower`: lower logarithms.
* `HigherFusion.exists_framedAligned_shrink`: smaller sets.
-/

open scoped ContDiff Topology unitInterval
open Set Filter HigherBord

noncomputable section

namespace HigherFusion

variable {J : Cell}

/-- Derivatives in the slices of indicators on open sets. -/
theorem sliceDeriv_indicator {l : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set (SpacePoint l)} (hW : IsOpen W) (f : SpacePoint l → F) {x : SpacePoint l}
    (hx : x ∈ W) : sliceDeriv (W.indicator f) x = sliceDeriv f x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(hW.preimage (continuous_id.prodMk continuous_const)).mem_nhds
    (show x.1 ∈ (fun u => (u, x.2)) ⁻¹' W from hx)] with u hu
  exact indicator_of_mem (s := W) (a := (u, x.2)) hu f

/-- The derivative in the slices of a logarithm lowered by a function of the end height. -/
theorem sliceDeriv_sub_endHeight {δ : SpacePoint J.dim → ℝ}
    (hδ : ContDiffOn ℝ ∞ (fun v => δ (spaceRetract v)) (spaceRetract ⁻¹' boxFamily J.I))
    {g : ℝ × (Fin (J.dim + 1) → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {x : SpacePoint J.dim}
    (hx : x ∈ boxFamily J.I) :
    sliceDeriv (fun y => δ y - g (endHeight J y, y.2.1)) x =
      sliceDeriv δ x - sliceDeriv (fun y => g (endHeight J y, y.2.1)) x :=
  fderiv_fun_sub (hasFDerivAt_slice_of_contDiffOn J.isOpen_box hδ hx).differentiableAt
    ((hg.differentiable (by simp) _).comp x.1
      ((hasFDerivAt_slice_of_contDiffOn J.isOpen_box contDiffOn_endHeight hx).differentiableAt
        |>.prodMk (differentiableAt_const x.2.1)))

/-- **A spread tube stays one when the logarithm of its radius is lowered** by a function of the
end height and the parameter. -/
theorem IsSpreadTube.lower {W : Set (SpacePoint J.dim)} {φ : SpacePoint J.dim → Fin 2 → ℝ}
    {δ : SpacePoint J.dim → ℝ} (h : IsSpreadTube J W φ δ)
    {g : ℝ × (Fin (J.dim + 1) → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : ∀ z, 0 ≤ g z) :
    IsSpreadTube J W φ fun y => δ y - g (endHeight J y, y.2.1) := by
  set δ' : SpacePoint J.dim → ℝ := fun y => δ y - g (endHeight J y, y.2.1)
  have hle : ∀ y, ‖φ y‖ ≤ Real.exp (δ' y) → ‖φ y‖ ≤ Real.exp (δ y) := fun y hy =>
    hy.trans (Real.exp_le_exp.2 (sub_le_self _ (hg0 _)))
  have hs : ContDiffOn ℝ ∞ (fun v => δ' (spaceRetract v)) (spaceRetract ⁻¹' boxFamily J.I) :=
    h.smooth_log.sub (hg.comp_contDiffOn (contDiffOn_endHeight.prodMk
      ((contDiff_retractToSimplex _).comp contDiff_snd).contDiffOn))
  have hd : ∀ x ∈ boxFamily J.I, ∀ v, (J.InSlab 2 x → v 2 = 0) →
      sliceDeriv δ' x v = sliceDeriv δ x v := fun x hx v hv => by
    obtain ⟨e₁, e₂⟩ := sliceDeriv_endHeight hg hx
    rw [sliceDeriv_sub_endHeight h.smooth_log hg hx, sub_apply]
    by_cases hs : J.InSlab 2 x
    · rw [e₁ v (hv hs), sub_zero]
    · rw [e₂ hs, zero_apply, sub_zero]
  refine ⟨h.isOpen, h.subset, h.eq_zero, h.smooth, hs, h.submersion, fun x hx hcl => ?_,
    fun x hx hx' t ht w => ?_, fun x hx hx' hsl t ht w => ?_⟩
  · have hxW := (h.closed x hx (closure_mono (fun y hy =>
      show y ∈ {u | u ∈ W ∧ ‖φ u‖ ≤ Real.exp (δ u)} from ⟨hy.1, hle y hy.2⟩) hcl)).1
    have hc : ContinuousAt (fun y => ‖φ y‖ - Real.exp (δ' y)) x :=
      ((h.continuousOn.continuousAt (h.isOpen.mem_nhds hxW)).norm).sub
        (Real.continuous_exp.continuousAt.comp
          ((continuousOn_of_contDiffOn hs).continuousAt (J.isOpen_box.mem_nhds hx)))
    refine ⟨hxW, sub_nonpos.1 (le_of_not_gt fun hgt => ?_)⟩
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hcl _ (hc.preimage_mem_nhds (Ioi_mem_nhds hgt))
    exact (show (0 : ℝ) < _ from hy).not_ge (sub_nonpos.2 hy'.2)
  · by_cases hsl : J.InSlab 2 x
    · obtain ⟨v, hv2, hv⟩ := h.onto_horizontal x hx (hle x hx') hsl t ht w
      exact ⟨v, by rw [hd x (h.subset hx).1 v fun _ => hv2]; exact hv⟩
    · obtain ⟨v, hv⟩ := h.onto x hx (hle x hx') t ht w
      exact ⟨v, by rw [hd x (h.subset hx).1 v fun hs => absurd hs hsl]; exact hv⟩
  · obtain ⟨v, hv2, hv⟩ := h.onto_horizontal x hx (hle x hx') hsl t ht w
    exact ⟨v, hv2, by rw [hd x (h.subset hx).1 v fun _ => hv2]; exact hv⟩

/-- The curves of a spread tube with a tangle are closed in the box. -/
theorem AlignedSimplex.mem_points_of_mem_closure {p : ℕ} (a : AlignedSimplex J p)
    {x : SpacePoint p} (hx : x ∈ boxFamily (J.restrictParam a.param).I)
    (hcl : x ∈ closure a.toTangle.points) : x ∈ a.toTangle.points := by
  have hW := a.isSpreadTube
  have hsub : a.toTangle.points ⊆ {u | u ∈ a.W ∧ ‖a.φ u‖ ≤ Real.exp (a.δ u)} := fun u hu =>
    ⟨a.mem_of_mem_points hu, by
      rw [((a.mem_iff (0, u)).1 hu).2, norm_zero]; exact (Real.exp_pos _).le⟩
  have hxW := (hW.closed x hx (closure_mono hsub hcl)).1
  refine (a.mem_iff (0, x)).2 ⟨hxW, ?_⟩
  have h0 := ((hW.continuousOn x hxW).mono fun u hu =>
    a.mem_of_mem_points hu).mem_closure_image hcl
  exact closure_minimal (t := {(0 : Fin 2 → ℝ)})
    (by rintro _ ⟨u, hu, rfl⟩; exact ((a.mem_iff (0, u)).1 hu).2) isClosed_singleton h0

/-- **A framed spread tube with a tangle shrinks into a neighbourhood** of its tangle and of its
part over a closed set of parameters. -/
theorem exists_framedAligned_shrink {p : ℕ} (a : FramedAlignedSimplex J p)
    {S : Set (ExtSimplex p)} (hS : IsClosed S) {O : Set (SpacePoint p)} (hO : IsOpen O)
    (hOW : O ⊆ a.W) (hMO : a.toAlignedSimplex.toTangle.points ⊆ O)
    (hSO : ∀ z ∈ a.W, z.2 ∈ S → z ∈ O) :
    ∃ b : FramedAlignedSimplex J p, b.toFramedTangle = a.toFramedTangle ∧ b.W ⊆ O ∧
      (∀ z ∈ b.W, b.φ z = a.φ z ∧ sliceDeriv b.φ z = sliceDeriv a.φ z) ∧
      ∀ z, z.2 ∈ S → (z ∈ b.W ↔ z ∈ a.W) ∧ b.φ z = a.φ z ∧ b.δ z = a.δ z ∧
        b.frame z = a.frame z := by
  have hW := a.isSpreadTube
  set M := a.toAlignedSimplex.toTangle.points
  have hMiff : ∀ z, z ∈ M ↔ z ∈ a.W ∧ a.φ z = 0 := fun z => a.mem_iff (0, z)
  obtain ⟨W', δ', hW', hW'O, hMW', hSW', hW'0, hδ'⟩ := exists_isSpreadTube_extension
    (J := J.restrictParam a.param) hS hO (hOW.trans hW.subset) hMO
    (hW.smooth.mono fun v hv => hOW hv) hW.smooth_log
    (fun z hz => a.toAlignedSimplex.mem_points_of_mem_closure hz)
    (fun z hz => ((hMiff z).1 hz).2)
    (fun z hz => eventually_of_mem (hO.mem_nhds (hMO hz)) fun u hu h0 =>
      (hMiff u).2 ⟨hOW hu, h0⟩)
    (fun z hz => hW.submersion z (hOW hz))
    (fun z hz hcl => by
      obtain ⟨hzW, hle⟩ := hW.closed z hz
        (closure_mono (fun u hu => show u ∈ {u | u ∈ a.W ∧ _} from ⟨hOW hu.1, hu.2.2⟩) hcl)
      exact ⟨hSO z hzW (closure_minimal (fun u hu => hu.2.1) (hS.preimage continuous_snd) hcl),
        hle⟩)
    (fun z hz _ h0 => (hMiff z).2 ⟨hOW hz, h0⟩)
    (fun z hz _ hle t ht w => by
      by_cases hs : (J.restrictParam a.param).InSlab 2 z
      · obtain ⟨v, hv2, hv⟩ := hW.onto_horizontal z (hOW hz) hle hs t ht w
        exact ⟨v, hv, fun _ => hv2⟩
      · obtain ⟨v, hv⟩ := hW.onto z (hOW hz) hle t ht w
        exact ⟨v, hv, fun h => absurd h hs⟩)
  have hWa : W' ⊆ a.W := hW'O.trans hOW
  have hsl : ∀ z ∈ W', sliceDeriv (W'.indicator a.φ) z = sliceDeriv a.φ z := fun z hz =>
    sliceDeriv_indicator hW'.isOpen _ hz
  have hframe : IsFrameOn W' a.rot (W'.indicator a.frame) (sliceDeriv (W'.indicator a.φ)) := by
    refine ⟨fun z hz t => congrFun (indicator_of_notMem hz _) t,
      (a.isFrame.continuousOn.mono (prod_mono_left hWa)).congr fun u hu =>
        congrFun (indicator_of_mem hu.1 _) u.2, fun z hz t => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · exact (a.isFrame.det_pos z (hWa hz) t).trans_eq
        (congrArg (fun F : I → Matrix (Fin 3) (Fin 3) ℝ => (F t).det)
          (indicator_of_mem hz a.frame).symm)
    · exact (congrFun (indicator_of_mem hz a.frame) 1).trans (a.isFrame.frame_one z (hWa hz))
    · exact (congrArg (fun F : I → Matrix (Fin 3) (Fin 3) ℝ => planeRows (F 0))
        (indicator_of_mem hz a.frame)).trans ((a.isFrame.rows z (hWa hz)).trans (hsl z hz).symm)
  have hpair : ∀ u : Total 0 3 p, ((0, u.2) : Total 0 3 p) = u := fun u =>
    Prod.ext (Subsingleton.elim _ _) rfl
  let b : AlignedSimplex J p := ⟨⟨a.param, W', W'.indicator a.φ, δ', hW'⟩, a.tangle, a.tangle_I,
    fun u => ⟨fun hu => by
      have hu2 : u.2 ∈ M := show ((0, u.2) : Total 0 3 p) ∈ a.tangle.M by rwa [hpair]
      exact ⟨hMW' hu2, (indicator_of_mem (hMW' hu2) _).trans ((hMiff _).1 hu2).2⟩,
    fun ⟨hu, h0⟩ => hpair u ▸ hW'0 u.2 hu ((indicator_of_mem hu a.φ).symm.trans h0)⟩,
    fun u hu => by
      show AreAligned (sliceDeriv (W'.indicator a.φ) u.2) (a.tangle.normal u)
      rw [hsl u.2 (hMW' (show ((0, u.2) : Total 0 3 p) ∈ a.tangle.M by rwa [hpair]))]
      exact a.aligned u hu⟩
  refine ⟨⟨b, a.rot, W'.indicator a.frame, hframe⟩, ?_, hW'O,
    fun z hz => ⟨indicator_of_mem hz _, hsl z hz⟩, fun z hzS => ?_⟩
  · refine FramedTangleSimplex.ext' rfl rfl (funext fun z => ?_)
    show M.indicator (fun z => movedFrame (a.tangle.normal (0, z)) (W'.indicator a.frame z)) z =
      M.indicator (fun z => movedFrame (a.tangle.normal (0, z)) (a.frame z)) z
    refine congrFun (indicator_congr fun u hu => ?_) z
    exact congrArg (movedFrame _) (indicator_of_mem (hMW' hu) a.frame)
  · have hiff : z ∈ W' ↔ z ∈ a.W := ⟨fun hz => hWa hz, fun hz => hSW' z (hSO z hz hzS) hzS⟩
    refine ⟨hiff, ?_, hδ' z hzS, ?_⟩
    · by_cases hz : z ∈ W'
      · exact indicator_of_mem hz _
      · exact (indicator_of_notMem hz _).trans (hW.eq_zero z fun h => hz (hiff.2 h)).symm
    · by_cases hz : z ∈ W'
      · exact indicator_of_mem hz _
      · exact (indicator_of_notMem hz _).trans
          (funext (a.isFrame.eq_zero z fun h => hz (hiff.2 h))).symm

end HigherFusion

end
