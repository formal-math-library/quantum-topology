/-
The cobordism that caps a pair of parallels off and bears it anew, along isotopies of tubes.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.TubeTransport
import Canon.Lemmas.StatementNotions.CapCup.Map
import Canon.Models.StatementNotions.CapCup

/-!
# Cup after cap along isotopies of tubes

An isotopy that carries one tube to another carries the curves of the cobordism `⌣ ∘ ⌢` of the one
to those of the other, so that the transports of the cables intertwine their maps.

## Main results

* `StatementNotions.IsCapCup.totalMap_comp_cableTransport`: the maps are intertwined.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna Lasagna.Shape

noncomputable section

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace StatementNotions

variable {m : ℕ} {L L' : Knot.Link (𝓡 3) S3 m} {T : Knot.Tube L} {T' : Knot.Tube L'}
  {Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {R : Type} [CommRing R] {N : ℕ}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

/-- The curves of the cobordism lie in the shell, in the open discs. -/
theorem mem_capCup_shell (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    ∀ q ∈ ofCurves (capCupComp k i) (capCupCurve k i), 1 / 2 ≤ q.2.1.1 ∧ ‖q.2.1.2‖ < 1 := by
  rintro _ ⟨x, u, hu, c, -, rfl⟩
  refine ⟨(capCupCurve_mem_Icc k i x hu).1, ?_⟩
  rcases x with a | _ | _
  · exact norm_strandPoint_lt_one a
  · exact norm_bornArc_lt_one k i (smoothTransition_mem_Icc _)
  · exact norm_bornArc_lt_one k i (smoothTransition_mem_Icc _)

/-- **Carried tubes have intertwined cobordisms** `⌣ ∘ ⌢`. -/
theorem IsCapCup.totalMap_comp_cableTransport (A : Theory.{0} R N)
    (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w))
    {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    {E' : Diagram (fun _ : Unit => cable T' (addPair k i)) (cable T' (addPair k i))}
    (hE : IsCapCup T i E) (hE' : IsCapCup T' i E') :
    A.totalMap E' ∘ₗ (A.cableTransport hi hT (addPair k i)).toLinearMap =
      (A.cableTransport hi hT (addPair k i)).toLinearMap ∘ₗ A.totalMap E := by
  obtain ⟨Φ, hΦo, hn, hΦ⟩ := exists_shellExtension hi
  have same : ∀ {L : Knot.Link (𝓡 3) S3 m} {T : Knot.Tube L}
      {E D : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))},
      IsCapCup T i E → IsCapCup T i D → A.totalMap E = A.totalMap D := fun h h' =>
    DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of]
      exact h.of_evaluate_eq A h' d v
  have diagram : ∀ {L : Knot.Link (𝓡 3) S3 m} (T : Knot.Tube L),
      ∃ D : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i)),
        (∀ z, (D.ball ()).toFun z = (1 / 2 : ℝ) • z) ∧
          D.surface.HasShape T (ofCurves (capCupComp k i) (capCupCurve k i)) ∧ IsCapCup T i D :=
    fun T => by
      obtain ⟨D, hb, hD⟩ := (isProfile_capCup k i).exists_diagram T (by norm_num)
      exact ⟨D, hb, hD, fun p _ => hb p, hD.carrier_eq.trans (carrier_capCup T k i),
        hD.normal_eq.trans (normal_capCup T k i)⟩
  obtain ⟨D, hb, hS, hD⟩ := diagram T
  obtain ⟨D', hb', hS', hD'⟩ := diagram T'
  obtain ⟨hc, hf, hnor⟩ := Shape.image_of_carried hT hΦ (mem_capCup_shell k i)
  rw [same hE hD, same hE' hD']
  refine A.totalMap_comp_transportSum _ hΦo hn hΦ _ (isMappedTo_cable hT _) ⟨?_, ?_, ?_,
    fun u => ?_, fun u p => ?_, fun _ => preserves_of_isotopicRefl hi,
    fun _ => isMappedTo_cable hT _⟩
  · rw [hS.carrier_eq, hS'.carrier_eq, hc]
  · rw [hS.frames_eq, hS'.frames_eq, hf]
  · rw [hS.normal_eq, hS'.normal_eq, hnor]
  · rw [Ball.image_eq_of_half (fun z _ => hb z), Ball.image_eq_of_half (fun z _ => hb' z),
      image_closedBall_of_norm_eq hn]
  · show Φ ((D.ball ()).toFun p) = (D'.ball ()).toFun (Ξ p)
    rw [hb, hb']
    exact hΦ p _ le_rfl

end StatementNotions

end
