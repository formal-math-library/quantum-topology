/-
An isotopy or a handleslide of a stage is followed by edges.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.EquivalentPairs

/-!
# Isotopies and handleslides

A move of circles from a stage gives a pair of systems on its surface that is equivalent to the
circles of the stage and lies in the manifold as those of the new stage do.  So the admitted
vertices over the two stages reach one another in both directions.

## Main results

* `FloerAnalysis.MOV.Stage.IsOver.isSide`: a stage under a vertex is at a side.
* `FloerAnalysis.MOV.Stage.exists_equivalent_pullback`: one family after a move.
* `FloerAnalysis.HasRecordEdges.circle`: a move of circles is followed in both directions.
-/

open Set Function Topology Canon HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

open HeegaardFloer.CurveFamily MOV Isotopy

namespace MOV.Stage

variable {X : BasedThreeManifold} {A B : Stage X.toClosed} {f : Flavour} {s : X.SpinClass}

/-- A stage under a vertex is at a side. -/
theorem IsOver.isSide {n : FloerVertex X f s} (h : A.IsOver n.diagram) : IsSide A.side := by
  have hg : 0 < n.diagram.genus := HeegaardFloer.IsDiagramOverStage.genus_pos h.isDiagramOverStage
  have hs : IsSide (n.stage hg).side := isSide_ofDiagram (M := X.toClosed)
    (D := AnalyticBridge.pointed n.diagram (by omega)) (ι := n.diagram.inclusion)
    (H₁ := n.diagram.lowerBody) (H₂ := n.diagram.upperBody) rfl n.diagram.isDiagram
  have he : (n.stage hg).side = A.side := by
    show interior n.diagram.lowerBody = A.side
    rw [MOV.interior_fst_eq
      n.diagram.isDiagram.complexStructure.isHeegaardSplitting, h.upperBody_eq, compl_compl]
  rwa [he] at hs

/-- A family read on the surface before a move of circles is a system there and equivalent to
the old one. -/
theorem exists_equivalent_pullback (φ : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B.diagram.Surface)
    (hw : φ '' range A.diagram.w = range B.diagram.w) {n m : ℕ} (hnm : n = m)
    {γ : Fin n → Circle → A.diagram.Surface} {γ' : Fin m → Circle → B.diagram.Surface}
    (hγ : IsSystem (range A.diagram.w) γ) (hγ' : IsSystem (range B.diagram.w) γ')
    (h : range (fun i => range (φ ∘ γ i)) = range (range ∘ γ') ∨
      IsSmoothCircleIsotopy (range B.diagram.w) (fun i => φ ∘ γ i) γ' ∨
      IsSmoothHandleslide (range B.diagram.w) (fun i => φ ∘ γ i) γ') :
    IsSystem (range A.diagram.w) (fun i => φ.symm ∘ γ' (Fin.cast hnm i)) ∧
      A.AreEquivalent γ fun i => φ.symm ∘ γ' (Fin.cast hnm i) := by
  subst hnm
  simp only [Fin.cast_eq_self]
  have hw' : φ.symm '' range B.diagram.w = range A.diagram.w := by simp [← hw, image_image]
  have hδ : IsSystem (range A.diagram.w) fun i => φ.symm ∘ γ' i := hw' ▸ hγ'.map φ.symm
  refine ⟨hδ, ?_⟩
  have hiso : IsSmoothCircleIsotopy (range B.diagram.w) (fun i => φ ∘ γ i) γ' →
      A.AreEquivalent γ fun i => φ.symm ∘ γ' i := fun hi =>
    (AreEquivalent.of_isotopy (A := A) subset_rfl
      (hw' ▸ isSmoothCircleIsotopy_pullback rfl φ hi)).symm
  rcases h with h | h | h
  · exact hiso ((hw ▸ hγ.map φ).isSmoothCircleIsotopy (by
      rw [← h]
      rfl))
  · exact hiso h
  · intro k
    have hs := isSmoothHandleslide_pullback rfl φ h
    rw [hw', range_w_eq k] at hs
    rw [range_w_eq k] at hδ hγ
    exact ⟨.single (.inr ⟨_, isSmoothHandleslide_symm hs, hδ.isSmoothCircleIsotopy rfl⟩),
      .single (.inr ⟨_, hs, hγ.isSmoothCircleIsotopy rfl⟩)⟩

end MOV.Stage

namespace HasRecordEdges

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- **An isotopy or a handleslide is followed in both directions.** -/
theorem circle (H : HasRecordEdges X f s) (A B : Stage X.toClosed) (n n' : FloerVertex X f s)
    (h : A.IsCircleStep B) (hn : A.IsOver n.diagram) (hn' : B.IsOver n'.diagram) :
    n.IsReachable n' ∧ n'.IsReachable n := by
  obtain ⟨hside, e, hmap, hew, hmove⟩ := h
  have hd := MOV.d_eq_of_equiv e.toHomeomorph hew
  let φ := MOV.realDiffeomorph e
  have hφ : φ '' range A.diagram.w = range B.diagram.w := hew
  have hAs := A.isSystemPair_self
  have hBs := B.isSystemPair_self
  obtain ⟨⟨ha, hal⟩, hb, hbu⟩ := show
      (IsSystem (range A.diagram.w) (fun i => φ.symm ∘ B.diagram.lower (Fin.cast hd i)) ∧
        A.AreEquivalent A.diagram.lower fun i => φ.symm ∘ B.diagram.lower (Fin.cast hd i)) ∧
      IsSystem (range A.diagram.w) (fun i => φ.symm ∘ B.diagram.upper (Fin.cast hd i)) ∧
        A.AreEquivalent A.diagram.upper fun i => φ.symm ∘ B.diagram.upper (Fin.cast hd i) by
    refine ⟨Stage.exists_equivalent_pullback φ hφ hd hAs.lower hBs.lower ?_,
      Stage.exists_equivalent_pullback φ hφ hd hAs.upper hBs.upper ?_⟩
    · rcases hmove with h | h | h
      exacts [.inr (.inl h.1), .inl h.1, .inr (.inr h.2)]
    · rcases hmove with h | h | h
      exacts [.inr (.inl h.2), .inr (.inr h.2), .inl h.1]
  have himg : ∀ (c : Circle → B.diagram.Surface),
      A.map '' range (φ.symm ∘ c) = B.map '' range c := fun c => by
    rw [← range_comp, ← range_comp, ← comp_assoc, ← hmap, comp_assoc B.map]
    refine congrArg range (funext fun u => congrArg B.map ?_)
    exact φ.apply_symm_apply (c u)
  have hcr : Crosses (fun i => φ.symm ∘ B.diagram.lower (Fin.cast hd i))
      fun i => φ.symm ∘ B.diagram.upper (Fin.cast hd i) := fun i j =>
    crosses_comp φ.symm (fun i => (B.diagram.lower_isSmoothEmbedding i).contMDiff)
      (fun i => (B.diagram.upper_isSmoothEmbedding i).contMDiff) B.diagram.transverse
      (Fin.cast hd i) (Fin.cast hd j)
  let g : A.IsSystemPair (fun i => φ.symm ∘ B.diagram.lower (Fin.cast hd i))
      fun i => φ.symm ∘ B.diagram.upper (Fin.cast hd i) :=
    ⟨rfl, ha, hb, hcr, fun i => by rw [himg, ← hside]; exact B.boundsIn_lower _,
      fun i => by rw [himg, ← hside]; exact B.boundsIn_upper _⟩
  have hsets : ∀ (c : Fin B.diagram.d → Circle → B.diagram.Surface),
      (range fun i => range (A.map ∘ φ.symm ∘ c (Fin.cast hd i))) =
        range fun i => range (B.map ∘ c i) := fun c => by
    simp only [range_comp A.map, himg, ← range_comp B.map]
    exact (finCongr hd).surjective.range_comp fun i => range (B.map ∘ c i)
  have hg' : g.stage.IsOver n'.diagram :=
    ⟨by rw [hn'.lowerBody_eq, hside]; rfl, by rw [hn'.upperBody_eq, hside]; rfl,
      hn'.lower_eq.trans (hsets _).symm, hn'.upper_eq.trans (hsets _).symm, by
        show A.map '' range A.diagram.w = _
        rw [← hn'.basepoint_eq, ← hew, ← image_comp, hmap]⟩
  have hA : hAs.stage.IsOver n.diagram := ⟨hn.1, hn.2, hn.3, hn.4, hn.5⟩
  have hsideA := hn.isSide
  have hw : A.map '' range A.diagram.w = {X.basepoint} := by
    rw [hn.basepoint_eq, n.inclusion_basepoint]
  have hadmA : hAs.stage.IsAdmissibleFor X.orientation f s := hA.stage_isAdmissibleFor hsideA
  have hadmB : g.stage.IsAdmissibleFor X.orientation f s := hg'.stage_isAdmissibleFor hsideA
  exact ⟨H.reaches_of_equivalent hsideA hw hAs g hadmA hadmB hal hbu n n' hA hg',
    H.reaches_of_equivalent hsideA hw g hAs hadmB hadmA hal.symm hbu.symm n' n hg' hA⟩

end HasRecordEdges

end FloerAnalysis

end
