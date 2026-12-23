/-
The signs of the steps of the cube of foams against the edges of the Khovanov cube.
-/
import Canon.Bridge.Proofs.KhRTwo.CubeEdges
import Canon.Bridge.Proofs.KhRTwo.Naming
import Canon.Bridge.Proofs.LevineZemke.PointCalculus
import Canon.Lemmas.FoamCategories.KhRTwo.Choices
import Canon.Lemmas.FoamCategories.KhRTwo.StepMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdMiddleMaps

/-!
# Signs of steps

The resolutions of a drawn link are the states of the record of its mirror image.  In coordinates
at zero a step of the complex of foams is, up to a sign, the edge of the Khovanov cube there.

## Main results

* `KhRTwo.mirrorState_bijective`: resolutions are states.
* `KhRTwo.mirrorState_step`: steps are edges.
* `KhRTwo.ArcDictionary.exists_sign`: their maps agree up to signs.
-/

noncomputable section

open FoamCat FoamCat.KhRTwo FoamCat.Sl2 FloerLinks.TraceMatching GlFoam GlFoam.DrawnDiagram

namespace KhRTwo

set_option maxSynthPendingDepth 3

variable {X : DrawnLink}

section States

variable {σ : Fin X.diagram.numCrossings ≃ Fin (mirrorDrawn X).diagram.numCrossings}

/-- A crossing is in the state where the choice is the end of a step. -/
theorem mem_mirrorState {r : X.diagram.State} {c : Fin X.diagram.numCrossings} :
    σ c ∈ mirrorState σ r ↔ isLater r c = true := by
  classical
  exact (Finset.mem_filter_univ _).trans (by rw [σ.symm_apply_apply, isLater, decide_eq_true_eq])

/-- The crossings in the state of a resolution. -/
theorem mem_mirrorState_iff {r : X.diagram.State} {c : Fin X.diagram.numCrossings} :
    σ c ∈ mirrorState σ r ↔ ((r c : ℕ) = 0 ↔ X.diagram.IsPositive c) := by
  classical
  exact mem_mirrorState.trans (by rw [isLater, decide_eq_true_eq])

/-- **Resolutions are states.** -/
theorem mirrorState_bijective : Function.Bijective (mirrorState σ) := by
  refine ⟨fun r r' h => isLater_injective X.uncoloured (funext fun c => ?_), fun B => ?_⟩
  · rw [Bool.eq_iff_iff, ← mem_mirrorState (σ := σ), ← mem_mirrorState (σ := σ), h]
  · classical
    obtain ⟨r, hr⟩ := isLater_surjective X.uncoloured fun c => decide (σ c ∈ B)
    refine ⟨r, Finset.ext fun x => ?_⟩
    obtain ⟨c, rfl⟩ := σ.surjective x
    rw [mem_mirrorState, hr, decide_eq_true_eq]

/-- **Steps are edges.** -/
theorem mirrorState_step {c : Fin X.diagram.numCrossings} {r r' : X.diagram.State}
    (h : X.diagram.IsStepAt c r r') :
    σ c ∉ mirrorState σ r ∧ mirrorState σ r' = insert (σ c) (mirrorState σ r) := by
  obtain ⟨h₁, h₂⟩ := (isStepAt_iff X.uncoloured).1 h
  refine ⟨by rw [mem_mirrorState, h₁]; exact Bool.false_ne_true, Finset.ext fun x => ?_⟩
  obtain ⟨d, rfl⟩ := σ.surjective x
  rw [mem_mirrorState, h₂, Finset.mem_insert, mem_mirrorState, σ.injective.eq_iff]
  by_cases hd : d = c <;> simp [hd]

end States

/-- The corners of a crossing are on segments of every resolution. -/
theorem exists_corner (r : X.diagram.State) (c : Fin X.diagram.numCrossings) (k : Fin 4) :
    ∃ e : {e : Fin (X.diagram.resolution r).numEdges // (X.diagram.resolution r).thickness e = 1},
      X.diagram.pieceAt r e.1 = .inr (c, cornerPiece k) := by
  have h : X.diagram.pieceThickness r (.inr (c, cornerPiece k)) = 1 := by
    rw [pieceThickness_inr X.uncoloured]
    fin_cases k <;> rfl
  obtain ⟨e, he⟩ := X.diagram.exists_pieceAt (r := r) (by rw [h]; exact one_ne_zero)
  exact ⟨⟨e, (congrArg _ he).trans h⟩, he⟩

/-- A segment off the crossings is one of every resolution. -/
theorem exists_plain (r : X.diagram.State) {e : Fin X.diagram.numEdges} (he : X.diagram.IsPlain e) :
    ∃ f : {e : Fin (X.diagram.resolution r).numEdges // (X.diagram.resolution r).thickness e = 1},
      X.diagram.pieceAt r f.1 = .inl e := by
  have h : X.diagram.pieceThickness r (.inl e) = 1 := by
    simp [DrawnDiagram.pieceThickness, he, X.uncoloured e]
  obtain ⟨f, hf⟩ := X.diagram.exists_pieceAt (r := r) (by rw [h]; exact one_ne_zero)
  exact ⟨⟨f, (congrArg _ hf).trans h⟩, hf⟩

namespace ArcDictionary

variable (A : ArcDictionary X) {c : Fin X.diagram.numCrossings} {r r' : X.diagram.State}

/-- The circles at two corners of a crossing that a smoothing does not join are those of the
opposite slots. -/
theorem exists_corners (c : Fin X.diagram.numCrossings) (r : X.diagram.State) {k : Fin 8}
    (hk : k = if (r c : ℕ) = 0 then 1 else 6) :
    ∃ e e', X.diagram.pieceAt r e.1 = .inr (c, 0) ∧ X.diagram.pieceAt r e'.1 = .inr (c, k) ∧
      (A.circle r e = (mirrorDrawn X).diagram.circleOf _ (.inl (A.cross c, 0)) ∧
        A.circle r e' = (mirrorDrawn X).diagram.circleOf _ (.inl (A.cross c, 2)) ∨
      A.circle r e = (mirrorDrawn X).diagram.circleOf _ (.inl (A.cross c, 2)) ∧
        A.circle r e' = (mirrorDrawn X).diagram.circleOf _ (.inl (A.cross c, 0))) := by
  classical
  obtain ⟨e, he⟩ := exists_corner r c 0
  obtain ⟨e', he'⟩ := exists_corner r c (if (r c : ℕ) = 0 then 1 else 2)
  refine ⟨e, e', he, he'.trans ?_, ?_⟩
  · rw [hk]
    split_ifs <;> rfl
  have key := fun k => (congrArg ((mirrorDrawn X).diagram.circleThrough (mirrorState A.cross r))
    (IsNaming.smoothPartner_corner (fun _ => mem_mirrorState_iff) c k)).symm.trans
      (circleThrough_smoothPartner (Canon.LinkHomology.isPlanar_diagram _) _ _)
  rw [A.circle_of_corner r e c 0 he, A.circle_of_corner r e' c _ he']
  by_cases hp : X.diagram.IsPositive c <;> by_cases h0 : (r c : ℕ) = 0 <;>
    simp only [hp, h0, cornerSlot, if_true, if_false] at key ⊢
  · exact .inl ⟨rfl, (key 1).symm⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨(key 0).symm, rfl⟩
  · exact .inl ⟨(key 0).symm, (key 2).symm⟩

/-- Segments of two resolutions over one marked point. -/
theorem exists_segments (r r' : X.diagram.State)
    (q : Canon.LinkHomology.MarkedPoint (mirrorDrawn X).diagram.toUnorientedDiagram) :
    ∃ e e', X.diagram.pieceAt r e.1 = X.diagram.pieceAt r' e'.1 ∧
      A.circle r e = (mirrorDrawn X).diagram.circleOf _ q ∧
      A.circle r' e' = (mirrorDrawn X).diagram.circleOf _ q ∧
      pigmentSign (A.colour r) e.1 = pigmentSign (A.colour r') e'.1 := by
  obtain ⟨e₀, he₀, hq⟩ := A.exists_mark q
  obtain ⟨e, he⟩ := exists_plain r he₀
  obtain ⟨e', he'⟩ := exists_plain r' he₀
  exact ⟨e, e', he.trans he'.symm, (A.circle_of_plain r e e₀ he).trans (hq _),
    (A.circle_of_plain r' e' e₀ he').trans (hq _),
    (A.pigmentSign_colour r e.1 e₀ he).trans (A.pigmentSign_colour r' e'.1 e₀ he').symm⟩

/-- A step merges two circles or splits one. -/
theorem mergeOrSplit_step (h : X.diagram.IsStepAt c r r') : KhovanovB.CubeCommutes.MergeOrSplit
    ((mirrorDrawn X).diagram.toUnorientedDiagram.circleOf (mirrorState A.cross r))
    ((mirrorDrawn X).diagram.toUnorientedDiagram.circleOf (mirrorState A.cross r'))
    (.inl (A.cross c, 0)) (.inl (A.cross c, 2)) := by
  rw [(mirrorState_step h).2]
  exact mergeOrSplit_circleOf (Canon.LinkHomology.isPlanar_diagram _) (mirrorState_step h).1

variable {κ : ∀ r, StateSpace 2 ℤ (X.diagram.resolution r) →+
    (((mirrorDrawn X).diagram.toUnorientedDiagram.Circle (mirrorState A.cross r) → Bool) → ℤ)}

/-- **A step of the complex of foams is an edge of the cube**, up to a sign. -/
theorem exists_sign (hκ : ∀ r, IsReduction (A.circle r) (A.colour r) (κ r))
    (h : X.diagram.IsStepAt c r r') : ∃ s : ℤˣ, ∀ x,
      κ r' (StateSpace.foamMap 2 ℤ (X.diagram.stepFoam h) x) = (s : ℤ) •
        edgeLin ((mirrorDrawn X).diagram.toUnorientedDiagram.circleOf (mirrorState A.cross r))
          ((mirrorDrawn X).diagram.toUnorientedDiagram.circleOf (mirrorState A.cross r'))
          (.inl (A.cross c, 0)) (.inl (A.cross c, 2)) (κ r x) := by
  have hfg := A.mergeOrSplit_step h
  have hs := fun r => surjective_circleOf (K := (mirrorDrawn X).diagram.toUnorientedDiagram)
    (mirrorState A.cross r)
  by_cases hp : X.diagram.IsPositive c
  · have h₀ := (if_pos hp).mp h.2
    have h₁ : (r' c : ℕ) = 0 := by have := choice_le_one X.uncoloured r c; omega
    obtain ⟨-, s, -, hs⟩ := (hκ r').exists_signs (hκ r) X.uncoloured
      (fun d hd => (h.1 d hd).symm) h₀ hfg.symm (hs r') (hs r) (A.exists_segments r' r)
      (A.exists_corners c r' (by rw [h₁]; rfl)) (A.exists_corners c r (by rw [h₀]; rfl))
    exact ⟨s, fun x => by rw [foamMap_stepFoam_eq_fallMap hp]; exact hs x⟩
  · have h₀ := (if_neg hp).mp h.2
    have h₁ : (r c : ℕ) = 0 := by have := choice_le_one X.uncoloured r' c; omega
    obtain ⟨s, -, hs, -⟩ := (hκ r).exists_signs (hκ r') X.uncoloured h.1 h₀ hfg (hs r) (hs r')
      (A.exists_segments r r') (A.exists_corners c r (by rw [h₁]; rfl))
      (A.exists_corners c r' (by rw [h₀]; rfl))
    exact ⟨s, fun x => by rw [stepFoam, dif_neg hp]; exact hs x⟩

end ArcDictionary

end KhRTwo

end
