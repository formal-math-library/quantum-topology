/-
Isotopies of the diagrams of finger discs.
-/
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves
import Canon.Lemmas.FloerAnalysis.BP.PlaneSeparable
import Canon.Lemmas.FloerAnalysis.BP.WithLower

/-!
# Isotopies of finger discs

An isotopy of the lower circles of a diagram that misses the marked points and the small circle of
a finger disc, and an isotopy of the finger circle that misses the marked points and the upper
circles, give moves between the diagrams of finger discs.

## Main results

* `FloerAnalysis.BP.IsDisc.comp_coordMap`: a disc with its first coordinate reparametrised.
* `FloerAnalysis.BP.IsFingerDisc.moveStep_lower`, `FloerAnalysis.BP.IsFingerDisc.moveStep_upper`.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- The map of the plane that applies `h` to the first coordinate. -/
def coordMap (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  ⟨h z.re, z.im⟩

/-- A disc after a change of the first coordinate by an increasing map. -/
theorem IsDisc.comp_coordMap {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {φ : ℂ → S} {O O' : Set ℂ} (hφ : IsDisc φ O) (hO' : IsOpen O') {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hh' : ∀ t, 0 < deriv h t) (hmap : MapsTo (coordMap h) O' O) :
    IsDisc (φ ∘ coordMap h) O' := by
  have hs : ContDiff ℝ ∞ (coordMap h) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((hh.comp Complex.reCLM.contDiff).prodMk Complex.imCLM.contDiff)
  refine ⟨hO', hφ.contMDiffOn.comp hs.contMDiff.contMDiffOn hmap,
    fun a ha b hb e => ?_, fun z hz => ?_⟩
  · have h1 := hφ.injOn (hmap ha) (hmap hb) e
    exact Complex.ext ((strictMono_of_deriv_pos hh').injective (congrArg Complex.re h1))
      (show (coordMap h a).im = (coordMap h b).im from congrArg Complex.im h1)
  · refine det_mfderiv_comp_pos (hs.contMDiff.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (hmap hz)) ?_ (hφ.det_pos _ (hmap hz))
    let L : ℂ →L[ℝ] ℂ := (deriv h z.re • Complex.reCLM).smulRight (1 : ℂ) +
      Complex.imCLM.smulRight Complex.I
    have hd : HasFDerivAt (coordMap h) L z := by
      have h1 : HasFDerivAt (fun w : ℂ => h w.re) (deriv h z.re • Complex.reCLM) z :=
        ((hh.differentiable (by simp)) z.re).hasDerivAt.comp_hasFDerivAt z
          Complex.reCLM.hasFDerivAt
      refine ((h1.smul_const (1 : ℂ)).add
        ((Complex.imCLM.hasFDerivAt (x := z)).smul_const Complex.I)).congr_of_eventuallyEq
          (Eventually.of_forall fun w => ?_)
      apply Complex.ext <;> simp [coordMap]
    refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det
      (mfderiv_eq_fderiv.trans hd.fderiv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (coordMap h) z = _)).symm
    show 0 < L.det
    rw [det_eq_im_conj_mul]
    simp [L, hh' z.re]

/-- A disc after a stage of a family supported in its domain. -/
theorem IsDisc.comp_stage {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {φ : ℂ → S} {O : Set ℂ} (hφ : IsDisc φ O) {Θ : ℝ → ℂ → ℂ}
    (hΘ : Manifold.IsSupportedFamily O Θ) (t : ℝ) : IsDisc (φ ∘ Θ t) O := by
  refine ⟨hφ.isOpen, hφ.contMDiffOn.comp (hΘ.contDiff t).contMDiff.contMDiffOn (hΘ.mapsTo t),
    fun a ha b hb e => (hΘ.bijective t).1 (hφ.injOn (hΘ.mapsTo t ha) (hΘ.mapsTo t hb) e),
    fun z hz => ?_⟩
  refine det_mfderiv_comp_pos ((hΘ.contDiff t).contMDiff.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (hΘ.mapsTo t hz)) ?_ (hφ.det_pos _ (hΘ.mapsTo t hz))
  exact lt_of_lt_of_eq (hΘ.det_fderiv_pos t z)
    (congrArg ContinuousLinearMap.det (mfderiv_eq_fderiv (f := Θ t) (x := z))).symm

/-- Circles off a set stay there. -/
theorem isSmoothCircleIsotopy_still {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {avoid : Set S} {n : ℕ} {γ : Fin n → Circle → S}
    (hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hdis : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hav : ∀ i, Disjoint (range (γ i)) avoid) : IsSmoothCircleIsotopy avoid γ γ :=
  ⟨fun i q => γ i q.2, fun i => (hemb i).contMDiff.comp contMDiff_snd, rfl, rfl,
    fun _ _ => ⟨fun i => ⟨hemb i, hav i⟩, hdis⟩⟩

namespace IsFingerDisc

variable {D : PointedDiagram} {R : Set D.Surface} {φ φ' : ℂ → D.Surface} {O O' : Set ℂ}

/-- The marked points of the diagram of a finger disc are off its upper circles. -/
theorem disjoint_upper_marked (h : IsFingerDisc D R φ O)
    (hR : Disjoint R (⋃ j, range (D.upper j))) :
    ∀ i, Disjoint (range (h.stabilised.upper i)) (range h.stabilised.w ∪ h.points) := by
  refine Fin.cases ?_ fun j => ?_
  · exact h.disjoint_range_marked (Or.inl rfl)
  · refine disjoint_right.2 fun x hx hxj => ?_
    have hu : x ∈ ⋃ j, range (D.upper j) := mem_iUnion.2 ⟨j, by simpa using hxj⟩
    have hdisc : ∀ z ∈ closedBall (0 : ℂ) 2, φ z ≠ x := fun z hz he =>
      disjoint_left.1 h.avoids (mem_image_of_mem φ hz) (Or.inl (Or.inl (he ▸ hu)))
    rcases hx with hx | (rfl | rfl) | hx
    · rw [h.range_w] at hx
      rcases hx with rfl | hx
      · exact hdisc 0 (mem_closedBall_self zero_le_two) rfl
      · obtain ⟨m, rfl⟩ := hx
        exact D.w_notMem m (Or.inr hu)
    · exact hdisc 1 (by simp) rfl
    · exact hdisc (-1) (by simp) rfl
    · exact disjoint_left.1 hR hx hu

/-- **An isotopy of the lower circles** that misses the marked points and the small circle gives a
move between the diagrams of one finger disc in the two diagrams. -/
theorem moveStep_lower (h : IsFingerDisc D R φ O) {γ : Fin D.d → Circle → D.Surface}
    {hγ : IsLowerFamily D γ} (h' : IsFingerDisc (withLower D γ hγ) R φ O')
    (hR : Disjoint R (⋃ j, range (D.upper j)))
    (hiso : IsSmoothCircleIsotopy
      (range h.stabilised.w ∪ h.points ∪ range (discCircle φ (-(1 / 2)))) D.lower γ) :
    MoveStep ⟨h.stabilised, h.points⟩ ⟨h'.stabilised, h'.points⟩ := by
  obtain ⟨T, -, hT, -, hcons⟩ := exists_cons_of_isSmoothCircleIsotopy hiso
  refine Or.inr (Or.inl ⟨Diffeomorph.refl 𝓘(ℂ) _ _, by simp; rfl, by simp; rfl, ?_, ?_⟩)
  · exact hcons _ _ h.pairData.a_isSmoothEmbedding (hT.mono_right subset_union_right).symm
      (h.disjoint_range_marked (Or.inr rfl)) (hT.mono_right subset_union_left).symm
  · exact isSmoothCircleIsotopy_still h.stabilised.upper_isSmoothEmbedding
      h.stabilised.upper_disjoint (h.disjoint_upper_marked hR)

/-- **An isotopy of the finger circle** that misses the marked points and the upper circles gives
a move between two finger discs with the same small circle and marked points. -/
theorem moveStep_upper (h : IsFingerDisc D R φ O) (h' : IsFingerDisc D R φ' O')
    (hR : Disjoint R ((⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)))
    (ha : range (discCircle φ' (-(1 / 2))) = range (discCircle φ (-(1 / 2))))
    (h0 : φ' 0 = φ 0) (h1 : φ' 1 = φ 1) (hm1 : φ' (-1) = φ (-1))
    (hiso : IsSmoothCircleIsotopy (range h.stabilised.w ∪ h.points ∪ ⋃ j, range (D.upper j))
      (fun _ : Fin 1 => discCircle φ (1 / 2)) (fun _ : Fin 1 => discCircle φ' (1 / 2))) :
    MoveStep ⟨h.stabilised, h.points⟩ ⟨h'.stabilised, h'.points⟩ := by
  have hw : range h'.stabilised.w = range h.stabilised.w := by rw [h.range_w, h'.range_w, h0]
  have hp : h'.points = h.points := by simp [points, h1, hm1]
  refine Or.inr (Or.inl ⟨Diffeomorph.refl 𝓘(ℂ) _ _, by simp [hw], by simp [hp], ?_, ?_⟩)
  · rw [hw, hp]
    have hl : range (range ∘ h'.stabilised.lower) = range (range ∘ h.stabilised.lower) := by
      rw [h.range_lower, h'.range_lower, ha]
    refine ⟨fun i q => h.stabilised.lower i q.2,
      fun i => (h.stabilised.lower_isSmoothEmbedding i).contMDiff.comp contMDiff_snd, rfl,
      hl.symm, fun _ _ => ⟨fun i => ⟨h.stabilised.lower_isSmoothEmbedding i, ?_⟩,
        h.stabilised.lower_disjoint⟩⟩
    induction i using Fin.cases with
    | zero => exact h.disjoint_range_marked (Or.inr rfl)
    | succ i =>
      refine disjoint_right.2 fun x hx hxi => ?_
      have hu : x ∈ ⋃ i, range (D.lower i) := mem_iUnion.2 ⟨i, by simpa using hxi⟩
      rcases hx with hx | (rfl | rfl) | hx
      · rw [h.range_w] at hx
        rcases hx with rfl | hx
        · exact disjoint_left.1 h.avoids_lower (mem_image_of_mem φ (by simp; norm_num)) hu
        · obtain ⟨m, rfl⟩ := hx
          exact D.w_notMem m (Or.inl hu)
      · exact h.tip hu
      · exact disjoint_left.1 h.avoids_lower
          (mem_image_of_mem φ (by simp; norm_num [dist_eq_norm])) hu
      · exact disjoint_left.1 hR hx (Or.inl hu)
  · rw [hw, hp]
    obtain ⟨F, hF, hF0, hF1, ht⟩ := hiso
    refine ⟨Fin.cons (F 0) fun j q => D.upper j q.2, Fin.cases (hF 0) fun j =>
      (D.upper_isSmoothEmbedding j).contMDiff.comp contMDiff_snd, ?_, ?_,
      fun t hmem => ⟨Fin.cases ⟨((ht t hmem).1 0).1, ((ht t hmem).1 0).2.mono_right
        subset_union_left⟩ fun j => ⟨D.upper_isSmoothEmbedding j,
          h.disjoint_upper_marked (hR.mono_right subset_union_right) j.succ⟩, ?_⟩⟩
    · have h00 : (range fun u => F 0 (0, u)) = range (discCircle φ (1 / 2)) := by
        simpa [range_unique] using hF0
      show _ = range (range ∘ h.stabilised.upper)
      rw [h.range_upper, ← h00]
      ext A
      simp [Fin.exists_fin_succ, eq_comm]
    · have h01 : (range fun u => F 0 (1, u)) = range (discCircle φ' (1 / 2)) := by
        simpa [range_unique] using hF1
      rw [h'.range_upper, ← h01]
      ext A
      simp [Fin.exists_fin_succ, eq_comm]
    · have hcj : ∀ j, Disjoint (range fun u => F 0 (t, u)) (range (D.upper j)) := fun j =>
        ((ht t hmem).1 0).2.mono_right fun x hx => Or.inr (mem_iUnion.2 ⟨j, hx⟩)
      intro i j hij
      induction i using Fin.cases with
      | zero => induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact hcj j
      | succ i => induction j using Fin.cases with
        | zero => exact (hcj i).symm
        | succ j => exact D.upper_disjoint fun e => hij (congrArg Fin.succ e)

end IsFingerDisc

end FloerAnalysis.BP

end
