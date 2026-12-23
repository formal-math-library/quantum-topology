/-
Regions of a link diagram that lies in a region of another one.
-/
import Canon.Lemmas.BarNatan.RecordBeside
import Canon.Lemmas.BarNatan.Union.Island
import Canon.Lemmas.Manifold.ComplementCurvesBalls

/-!
# A link diagram in a region of another one

When the diagram of a frame lies in a disc inside a region of the diagram of another frame, the two
frames side by side show the record in which the first record lies in that region of the second one.

## Main results

* `BarNatan.OrientedTangleDiagram.IsPlaneRecord.beside_of_closedBall`.
-/

open Set Filter Bornology Diagram Metric
open scoped Topology

namespace BarNatan.OrientedTangleDiagram

variable {X P W : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {Z : Knot.Frame P.toCode}
  {C : Fin P.regions → Set (EuclideanSpace ℝ (Fin 2))} {r : Fin P.regions} {ρ ρ' : ℝ}

/-- Without a round disc that lies inside it, a region is still connected. -/
theorem isPreconnected_inter_compl_ball {V : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsPreconnected V)
    (hρ : 0 < ρ) (h : ρ < ρ') (hr : closedBall 0 ρ' ⊆ V) : IsPreconnected (V ∩ {p | ρ ≤ ‖p‖}) := by
  have h1 := hV.sdiff_iUnion_of_shell (κ := Unit) (A := fun _ => closedBall 0 ρ)
    (N := fun _ => ball 0 ρ') (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
    (fun _ => isOpen_ball) (fun _ => closedBall_subset_ball h)
    (fun _ => ball_subset_closedBall.trans hr)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) fun _ => by
      rw [show ball (0 : EuclideanSpace ℝ (Fin 2)) ρ' \ closedBall 0 ρ =
        {x | ρ < ‖x - 0‖ ∧ ‖x - 0‖ < ρ'} by ext x; simp [and_comm]]
      exact Manifold.isPreconnected_norm_sub_mem_Ioo (by simp [← Module.finrank_eq_rank]) 0 hρ.le
  rw [iUnion_const] at h1
  refine h1.subset_closure (fun p hp => ⟨hp.1, ?_⟩) fun p hp => ?_
  · exact (not_le.1 fun h => hp.2 (mem_closedBall_zero_iff.2 h)).le
  · by_cases hp' : p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ'
    · have h2 : p ∈ closure (closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ)ᶜ := by
        rw [closure_compl, interior_closedBall _ hρ.ne']
        exact fun h3 => (mem_ball_zero_iff.1 h3).not_ge hp.2
      exact closure_mono (inter_subset_inter_left _ (ball_subset_closedBall.trans hr))
        (isOpen_ball.inter_closure ⟨hp', h2⟩)
    · exact subset_closure ⟨hp.1, fun h3 => hp' (closedBall_subset_ball h h3)⟩

/-- **A link diagram in a region of another one.** -/
theorem IsPlaneRecord.beside_of_closedBall (hX : X.IsPlaneRecord F) (hP : P.HasRegions Z C)
    (hb : ¬ IsBounded (C (P.base none))) {c : Fin W.regions}
    (u : Union X (P.withBase r) (W.withBase c)) (hW : W.base none = u.regionRight (P.base none))
    (h : F.diagram.Apart Z.diagram) (hρ : 0 < ρ) (hρ' : ρ < ρ') (hF : ∀ i t, ‖F.diagram i t‖ < ρ)
    (hr : closedBall 0 ρ' ⊆ C r) : W.IsPlaneRecord (F.beside u.toCodeUnion Z h) := by
  obtain ⟨CX, hX, hXb⟩ := isPlaneRecord_iff_hasRegions.1 hX
  have hZ : ∀ j t, ρ < ‖Z.diagram j t‖ := fun j t => by
    by_contra! h0
    obtain ⟨q, -, hq⟩ := hP.2.1 r
    have h1 := hr (mem_closedBall_zero_iff.2 (h0.trans hρ'.le))
    rw [hq] at h1
    exact connectedComponentIn_subset _ _ h1 (mem_iUnion.2 ⟨j, t, rfl⟩)
  -- the outside of the disc lies in the outer region of the first diagram
  have hright : {p | ρ ≤ ‖p‖} ⊆ CX (X.base none) := fun p hp => by
    obtain ⟨q, hq, hC⟩ := hX.2.1 (X.base none)
    have hn : ∀ t : ℝ, 1 ≤ t → ‖t • p‖ = t * ‖p‖ := fun t ht => by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    refine subset_of_not_isBounded (isBounded_diagram F) hq hC hXb
      (isPreconnected_Ici.image (fun t : ℝ => t • p) (by fun_prop : Continuous _).continuousOn) ?_
      ?_
      ⟨1, le_refl (1 : ℝ), one_smul _ p⟩
    · rintro _ ⟨t, ht, rfl⟩ hK
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hK
      have h0 := hF i s
      rw [hs, hn t ht] at h0
      exact absurd h0 (not_lt.2 (hp.trans (le_mul_of_one_le_left (norm_nonneg p) ht)))
    · intro hb
      obtain ⟨R, hR⟩ := hb.exists_norm_le
      have h0 := hR _ ⟨1 + |R| / ρ, by simp; positivity, rfl⟩
      rw [hn _ (by simp; positivity)] at h0
      have h1 : (1 + |R| / ρ) * ρ ≤ (1 + |R| / ρ) * ‖p‖ := by gcongr; exact hp
      rw [add_mul, div_mul_cancel₀ _ hρ.ne'] at h1
      linarith [le_abs_self R]
  have h1 : IsPreconnected (CX (X.base none) ∩ {p | ‖p‖ ≤ ρ}) := by
    have hm : ∀ p : EuclideanSpace ℝ (Fin 2), 0 < max ρ ‖p‖ := fun p => lt_max_of_lt_left hρ
    have hc : Continuous fun p : EuclideanSpace ℝ (Fin 2) => (ρ / max ρ ‖p‖) • p :=
      (continuous_const.div (continuous_const.max continuous_norm) fun p => (hm p).ne').smul
        continuous_id
    obtain ⟨q, -, hC⟩ := hX.2.1 (X.base none)
    convert (hC ▸ isPreconnected_connectedComponentIn :
      IsPreconnected (CX (X.base none))).image _ hc.continuousOn using 1
    have hs : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ ρ → (ρ / max ρ ‖p‖) • p = p := fun p hp => by
      rw [max_eq_left hp, div_self hρ.ne', one_smul]
    ext p
    constructor
    · exact fun ⟨hp, hle⟩ => ⟨p, hp, hs p hle⟩
    · rintro ⟨p, hp, rfl⟩
      rcases le_total ‖p‖ ρ with hle | hle
      · show (ρ / max ρ ‖p‖) • p ∈ _
        rw [hs p hle]
        exact ⟨hp, hle⟩
      · have hn : ‖(ρ / max ρ ‖p‖) • p‖ = ρ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), max_eq_right hle,
            div_mul_cancel₀ _ (hρ.trans_le hle).ne']
        exact ⟨hright hn.ge, hn.le⟩
  have h2 : IsPreconnected (C r ∩ {p | ρ ≤ ‖p‖}) := by
    obtain ⟨q, -, hq⟩ := hP.2.1 r
    exact isPreconnected_inter_compl_ball (hq ▸ isPreconnected_connectedComponentIn) hρ hρ' hr
  obtain ⟨C', hC', h3, h4⟩ := hX.beside (Y := P.withBase r) (W := W.withBase c) hP u h
    continuous_norm
    hF hZ hright (fun p hp => hr (mem_closedBall_zero_iff.2 (hp.trans hρ'.le))) h1 h2
    (p₀ := EuclideanSpace.single 0 ρ) (by simp [hρ.le])
  refine isPlaneRecord_iff_hasRegions.2 ⟨C', hC', ?_⟩
  rw [hW]
  by_cases he : P.base none = r
  · rw [he, show u.regionRight r = (W.withBase c).base none from u.regionRight_base, h3]
    refine fun h0 => hb ((h0.union (isBounded_closedBall (x := 0) (r := ρ))).subset fun p hp => ?_)
    rcases le_total ρ ‖p‖ with hle | hle
    exacts [.inl ⟨hright hle, he ▸ hp⟩, .inr (mem_closedBall_zero_iff.2 hle)]
  · rwa [h4 _ he]

end BarNatan.OrientedTangleDiagram
