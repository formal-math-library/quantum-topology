/-
A trajectory spliced to a solution of interpolating data, as a path with ends and as fields.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameContinuity
import Canon.InstantonFloer.Closed.Proofs.Spectral.SobolevJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBrokenLimit

/-!
# Spliced broken solutions as paths near which solutions are sought

A trajectory followed by a solution of interpolating data, and a solution followed by a trajectory,
spliced in the time of the solution, are smooth paths of connections which approach the outer ends
exponentially.  Read as fields of the first frame through the frame of the time they are the
spliced paths of the fields of the two pieces, as the splicing happens where the frames are
constant; so they are so in every order of the scale.

## Main results

* `FarTopology.InstantonClosed.isEndPath_leftPreglue`,
  `FarTopology.InstantonClosed.isEndPath_rightPreglue`: the paths.
* `FarTopology.InstantonClosed.map_fields_leftPreglue`,
  `FarTopology.InstantonClosed.map_fields_rightPreglue`: their fields.
-/

open Set InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {α β γ η : Form M} {L L' : ℝ → Form M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- A path with ends moved in time has the same ends. -/
theorem IsEndPath.comp_add_time {A : ℝ → Form M} (h : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (c : ℝ) : IsEndPath e α β fun t => A (t + c) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun t => h1 _, fun i => (h2 i).comp
    ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd), ?_, ?_⟩
  · refine isExpSmall_translate (isSmoothPairPath_sub h2 hα)
      (isCompact_Icc (a := (0 : ℝ)) (b := |c|)) (fun t ht => ?_) h3
    rcases le_or_gt (t + c) 0 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.le, by linarith [mem_Iic.1 ht, le_abs_self c]⟩
  · refine isExpSmall_translate (isSmoothPairPath_sub h2 hβ)
      (isCompact_Icc (a := -|c|) (b := (0 : ℝ))) (fun t ht => ?_) h4
    rcases le_or_gt 0 (t + c) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by linarith [mem_Ici.1 ht, neg_abs_le c], h.le⟩

/-- **A trajectory spliced to a solution, in the time of the solution**, is a path with the outer
ends. -/
theorem isEndPath_leftPreglue (H : Homotopy P π P' π')
    (hL : InstantonFloer.Closed.IsFlowLine P π α β L) (hL' : H.IsFlowLine β γ L')
    (hα : IsConnection α) (hγ : IsConnection γ) (hη : IsConnection η) (T : ℝ) :
    IsEndPath e α γ fun s => preglue η L L' T (s + T) :=
  (isEndPath_preglue hα hγ hη hL.1 hL.2.1 hL'.1 hL'.2.1 hL.2.2.2.1 hL'.2.2.2.2 T).comp_add_time
    hα hγ T

/-- **A solution spliced to a trajectory, in the time of the solution**, is a path with the outer
ends in the first frame. -/
theorem isEndPath_rightPreglue (H : Homotopy P π P' π') (hL : H.IsFlowLine α β L)
    (hL' : InstantonFloer.Closed.IsFlowLine P' π' β γ L') (hα : IsConnection α)
    (hγ : IsConnection γ) (hη : IsConnection η) (T : ℝ) :
    IsEndPath e α γ fun s => preglue η L L' T (s - T) :=
  (isEndPath_preglue hα hγ hη hL.1 hL.2.1 hL'.1 hL'.2.1 hL.2.2.2.1
    (isExpSmall_frame e hL'.2.1 hγ hL'.2.2.2.2) T).comp_add_time hα hγ (-T)

section Fields

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (Φ : PairFields e →ₗ[ℝ] X)

/-- The fields of a spliced form combine the fields of the pieces, where the frames agree wherever
a piece counts. -/
theorem map_fields_preglue (hη : IsConnection η) (hL : ∀ t, IsConnection (L t))
    (hL' : ∀ t, IsConnection (L' t)) {f f₁ f₂ : OrientedFrame o} {T t : ℝ} (h₁ : t < 1 → f₁ = f)
    (h₂ : -1 < t → f₂ = f) :
    Φ (frameFields e f
        (formField f (preglue η L L' T t) (isConnection_preglue hη hL hL' T t))) =
      spliceCutOff t • Φ (frameFields e f₁ (formField f₁ (L (t + T)) (hL _))) +
        (1 - spliceCutOff t) • Φ (frameFields e f₂ (formField f₂ (L' (t - T)) (hL' _))) := by
  have hsum : formField f (preglue η L L' T t) (isConnection_preglue hη hL hL' T t) =
      spliceCutOff t • formField f (L (t + T)) (hL _) +
        (1 - spliceCutOff t) • formField f (L' (t - T)) (hL' _) := toPair_injective <| by
    have key : ∀ (b : Form M) (hb : IsConnection b), toPair (formField f b hb) = (0, b) :=
      fun b hb => toPair_ofPair _ _
    simp only [map_add, map_smul, key]
    refine Prod.ext (by simp) ?_
    change preglue η L L' T t = _
    rw [preglue]
    simp only [Prod.snd_add, Prod.smul_snd]
    module
  rw [hsum, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  rcases le_or_gt 1 t with h | h
  · obtain rfl := h₂ (by linarith)
    simp [spliceCutOff_of_ge h]
  obtain rfl := h₁ h
  rcases le_or_gt t (-1) with h' | h'
  · simp [spliceCutOff_of_le h']
  · obtain rfl := h₂ h'
    rfl

/-- **The fields of a trajectory spliced to a solution** are the spliced fields, in every order of
the scale and around any point. -/
theorem map_fields_leftPreglue (H : Homotopy P π P' π') (hη : IsConnection η)
    (hL : ∀ t, IsConnection (L t)) (hL' : ∀ t, IsConnection (L' t)) (b : X) {T : ℝ} (hT : 1 ≤ T)
    (s : ℝ) :
    Φ (frameFields e (H.frame s) (formField (H.frame s) (preglue η L L' T (s + T))
        (isConnection_preglue hη hL hL' T _))) =
      preglue b (fun u => Φ (formField e (L u) (hL u)))
        (fun u => Φ (frameFields e (H.frame u) (formField (H.frame u) (L' u) (hL' u)))) T
        (s + T) := by
  rw [map_fields_preglue Φ hη hL hL' (f := H.frame s) (f₁ := e) (f₂ := H.frame (s + T - T))
    (fun h => (H.frame_left s (by linarith)).symm) fun _ => by rw [add_sub_cancel_right]]
  rw [frameFields_self, preglue]
  module

/-- **The fields of a solution spliced to a trajectory** are the spliced fields, in every order of
the scale and around any point. -/
theorem map_fields_rightPreglue (H : Homotopy P π P' π') (hη : IsConnection η)
    (hL : ∀ t, IsConnection (L t)) (hL' : ∀ t, IsConnection (L' t)) (b : X) {T : ℝ} (hT : 2 ≤ T)
    (s : ℝ) :
    Φ (frameFields e (H.frame s) (formField (H.frame s) (preglue η L L' T (s - T))
        (isConnection_preglue hη hL hL' T _))) =
      preglue b (fun u => Φ (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL u))))
        (fun u => Φ (frameFields e e' (formField e' (L' u) (hL' u)))) T (s - T) := by
  rw [map_fields_preglue Φ hη hL hL' (f := H.frame s) (f₁ := H.frame (s - T + T)) (f₂ := e')
    (fun _ => by rw [sub_add_cancel]) fun h => (H.frame_right s (by linarith)).symm]
  rw [preglue]
  module

end Fields

end FarTopology.InstantonClosed

end
