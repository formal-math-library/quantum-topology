/-
Births and deaths of circles on labelled states.
-/
import Canon.Bridge.Proofs.BarNatan.CircleReading
import Canon.Bridge.Proofs.KhRTwo.AddedCircle
import Canon.Bridge.Proofs.KhRTwo.FormalValues
import Canon.Bridge.Proofs.KhRTwo.PlanarArcs
import Canon.Bridge.Proofs.Knot.Movie.BornPlane
import Canon.Lemmas.Knot.Cobordism.StepReverse

/-!
# The circle of a birth

The last link of a birth step is the first with one circle more, and the value of the cobordism in
Bar-Natan's theory puts the circle into the labelled states.  Deaths take it out.

## Main results

* `KhRTwo.isOver_of_isBirthStep`: the arcs of the first link are arcs of the last;
* `KhRTwo.exists_value_of_isBirthStep`, `KhRTwo.exists_value_of_isDeathStep`: the values.
-/

noncomputable section

open CategoryTheory Knot Set Canon
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology (formalChains keptPoint)

namespace KhRTwo

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}

/-- The arcs of the first link of a birth are arcs of the last. -/
theorem isOver_of_isBirthStep (h : IsBirthStep F G E s)
    {M : F.drawnDiagram.diagram.addCircle.Relabelling G.drawnDiagram.diagram}
    (hc : ∀ k : Fin F.drawnDiagram.diagram.numCrossings,
      G.drawnDiagram.drawing.crossingPoint (M.crossing k) = F.drawnDiagram.drawing.crossingPoint k)
    (hk : ∀ k : Fin F.drawnDiagram.diagram.numFreeCircles,
      G.drawnDiagram.drawing.circleSet (M.circle
        (k.castSucc : Fin (F.drawnDiagram.diagram.numFreeCircles + 1))) =
      F.drawnDiagram.drawing.circleSet k)
    {p : LinkHomology.MarkedPoint F.drawnDiagram.diagram.toUnorientedDiagram} {y : ℝ × ℝ}
    (hp : IsOver F.drawnDiagram p y) :
    IsOver G.drawnDiagram (M.point (keptPoint F.drawnDiagram.diagram p)) y := by
  obtain ⟨c, R, r, eC, j₀, φ, -, hRr, hfar, -, hφ, hlink, hall, hrange⟩ := h.exists_planeData
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have key := hp.of_part (W := G.drawnDiagram) (e := eC)
    (g := fun i t => φ i (2 * Real.pi * t) / (2 * Real.pi)) (fun i a b hab => ?_) (fun i t => ?_)
    (fun i u => ?_) (fun j t i u e => ?_) M.isPositive_eq hc hk
  · rcases p with _ | _ <;> exact key
  · exact div_lt_div_of_pos_right ((hφ i).strictMono (mul_lt_mul_of_pos_left hab h2)) h2
  · obtain ⟨w, hw⟩ := (hφ i).surjective (2 * Real.pi * t)
    exact ⟨w / (2 * Real.pi), by
      show φ i (2 * Real.pi * (w / (2 * Real.pi))) / (2 * Real.pi) = t
      rw [mul_div_cancel₀ _ h2.ne', hw, mul_div_cancel_left₀ _ h2.ne']⟩
  · show G.link (eC i) (2 * Real.pi * (_ / (2 * Real.pi))) = F.link i (2 * Real.pi * u)
    rw [mul_div_cancel₀ _ h2.ne']
    exact hlink i _
  · rcases hall j with rfl | ⟨j, rfl⟩
    · have hmem : F.diagram i (2 * Real.pi * u) ∈ Metric.sphere c R := by
        rw [← hrange, ← Diagram.coordPairL_injective
          ((G.shadow_eq _ t).symm.trans (e.trans (F.shadow_eq i u)))]
        exact mem_range_self _
      rw [Metric.mem_sphere, dist_eq_norm] at hmem
      linarith [hfar i (2 * Real.pi * u)]
    · obtain ⟨w, hw⟩ := (hφ j).surjective (2 * Real.pi * t)
      refine ⟨j, w / (2 * Real.pi), ?_⟩
      show F.link j (2 * Real.pi * (w / (2 * Real.pi))) = G.link (eC j) (2 * Real.pi * t)
      rw [mul_div_cancel₀ _ h2.ne', ← hw, hlink]

/-- **Births put a circle in.**  The last link of a birth step is the first with one circle more,
and in Bar-Natan's theory the cobordism has a value that puts the circle in. -/
theorem exists_value_of_isBirthStep (hs : s.kind = .birth) (h : IsBirthStep F G E s) :
    ∃ M : F.drawnDiagram.diagram.addCircle.Relabelling G.drawnDiagram.diagram,
      IsAddedCircle F.drawnDiagram G.drawnDiagram M ∧
      ∃ ψ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram,
        E.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
          formalChains ℤ ψ = circleIn M := by
  obtain ⟨-, -, -, -, M, -, -, -, -, -, -, hc, hl⟩ := h.exists_movie
  obtain ⟨hdart, hloop, hld, hdl⟩ := h.relations (fun k => M.crossing k) hc
    (fun k => M.circle (k.castSucc : Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1))) hl
  let μ : LinkHomology.DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2) :=
    ⟨_, _, LinkHomology.identityRelabelling _, .birth _, M⟩
  have hμ : μ.Underlies s := by
    refine ⟨hs.symm, fun x y => (hdart x y).trans (and_congr_left' ?_), fun k l =>
      (hloop k l).trans ?_, fun k y => iff_of_false (hld _ _) ?_, fun x l =>
      iff_of_false (hdl _ _) ?_⟩
    · refine Iff.trans ?_ (μ.stepRel_crossing_iff _ _).symm
      exact ⟨fun e => ⟨_, rfl, e.symm⟩, fun ⟨d, hd, e⟩ => by rw [← e]; exact congrArg M.crossing hd⟩
    · refine Iff.trans ?_ (μ.stepRel_circle_iff _ _).symm
      exact ⟨fun e => ⟨_, rfl, e.symm⟩, fun ⟨d, hd, e⟩ => by rw [← e]; exact congrArg M.circle hd⟩
    · exact fun e => ((μ.stepRel_circleSlot_iff _ _).1 e).choose_spec.1
    · rintro (⟨_, ⟨_, e, -⟩ | ⟨_, -, e⟩, -⟩ | ⟨_, -, e⟩) <;> exact e
  obtain ⟨_, ⟨c₁, c₂, h₁, h₂, h₃⟩, ⟨hp, _, φ, χ, ψ, hφ, hχ, hψ, rfl⟩, hv⟩ :=
    h.isStepValue hs hμ
  refine ⟨M, ⟨hc, fun p => ?_, fun p y => isOver_of_isBirthStep h hc hl⟩, _, hv, ?_⟩
  · refine (h₃ _).trans ((h₂ p).trans (Eq.trans ?_ (h₁ p)))
    rcases p with _ | _ <;> rfl
  · rw [formalChains_comp, formalChains_comp, formalChains_relabel _ hφ,
      LinkHomology.relabelChains_identityRelabelling hp, formalChains_relabel M hψ,
      formalChains_birth hχ]
    rfl

/-- **Deaths take a circle out.** -/
theorem exists_value_of_isDeathStep (hs : s.kind = .death) (h : IsDeathStep F G E s) :
    ∃ M : G.drawnDiagram.diagram.addCircle.Relabelling F.drawnDiagram.diagram,
      IsAddedCircle G.drawnDiagram F.drawnDiagram M ∧
      ∃ ψ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram,
        E.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
          formalChains ℤ ψ = circleOut M := by
  obtain ⟨-, -, -, -, M, -, -, -, -, -, -, hc, hl⟩ := h.exists_movie
  have hc' : ∀ k, F.toDrawing.crossingPoint (M.inverse.crossing k) = G.toDrawing.crossingPoint k :=
    fun k => (hc _).symm.trans (congrArg _ (M.crossing.apply_symm_apply k))
  obtain ⟨hdart, hloop, hld, hdl⟩ := h.reverse.relations (fun k => M.inverse.crossing k) hc'
    (fun k => M.inverse.circle (k.castSucc : Fin ((Y.1.toLinkDiagram Y.2).numFreeCircles + 1))) hl
  let μ : LinkHomology.DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2) :=
    ⟨_, _, M, .death _, LinkHomology.identityRelabelling _⟩
  have hμ : μ.Underlies s := by
    refine ⟨hs.symm, fun x y => (hdart y x).trans (and_congr ?_ eq_comm), fun k l =>
      (hloop l k).trans ?_, fun k y => iff_of_false (hdl _ _) ?_, fun x l =>
      iff_of_false (hld _ _) ?_⟩
    · refine (M.crossing.eq_symm_apply.trans ?_).trans (μ.stepRel_crossing_iff _ _).symm
      exact ⟨fun e => ⟨_, rfl, e⟩, fun ⟨_, hd, e⟩ => hd.symm.trans e⟩
    · refine (M.circle.eq_symm_apply.trans ?_).trans (μ.stepRel_circle_iff _ _).symm
      exact ⟨fun e => ⟨_, e, rfl⟩, fun ⟨_, hd, e⟩ => e ▸ hd⟩
    · exact fun e => ((μ.stepRel_circleSlot_iff _ _).1 e).choose_spec.1
    · rintro (⟨_, ⟨_, e, -⟩ | ⟨_, -, e⟩, -⟩ | ⟨_, -, e⟩) <;> exact e
  obtain ⟨_, ⟨c₁, c₂, h₁, h₂, h₃⟩, ⟨_, hp, φ, χ, ψ, hφ, hχ, hψ, rfl⟩, hv⟩ :=
    h.isStepValue hs hμ
  refine ⟨M.inverse, ⟨hc', fun p => ?_, fun p y => isOver_of_isBirthStep h.reverse hc' hl⟩, _, hv,
    ?_⟩
  · have h₄ := h₁ (M.inverse.point (LinkHomology.keptPoint (Y.1.toLinkDiagram Y.2) p))
    rw [show μ.pre = M from rfl, M.point_point_inverse] at h₄
    refine h₄.symm.trans ((h₂ p).trans (Eq.trans (h₃ p).symm ?_))
    rcases p with _ | _ <;> rfl
  · rw [formalChains_comp, formalChains_comp, formalChains_relabel M hφ,
      formalChains_relabel _ hψ, LinkHomology.relabelChains_identityRelabelling hp,
      formalChains_death hχ]
    rfl

end KhRTwo

end
