/-
The cube of the twins of a diagram on the face of the diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.Face
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.TwinBase

/-!
# The face of a diagram in the cube of its twins

A cube of graded spaces over the states of the twins of a diagram is, on the face of the diagram,
the reduced Khovanov cube of the diagram modulo two.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Theorem 6.3.

## Main results

* `FloerAnalysis.Rigidity.IsGradedCube.exists_reducedEquiv_face`: the identification.
-/

open Finset Function Diagram Diagram.PD KhovanovB

namespace FloerAnalysis.Rigidity

variable {D E : PD} {V : E.State → Type} [∀ s, AddCommGroup (V s)] [∀ s, Module (ZMod 2) (V s)]
  {part : ∀ s, ℤ → Submodule (ZMod 2) (V s)} {F : ∀ s t, V s →ₗ[ZMod 2] V t}

/-- **The face is the reduced Khovanov cube.** -/
theorem IsGradedCube.exists_reducedEquiv_face (h : IsGradedCube part F) (T : Twins D E)
    (hknobs : ∀ a b, D.Dependent a b → E.Dependent (T.knob a 1) (T.knob b 1))
    (hknob : ∀ c k, Relation.EqvGen E.Dependent (T.knob c 1) (T.knob c k))
    (hloops : D.loops = 0) (hJ : ∀ a b, D.Joined a b)
    (hdep : ∀ a b, Relation.EqvGen D.Dependent a b) {c₀ : D.Crossing} (hc₀ : D.Varies c₀)
    (p : D.Edge) :
    ∃ Ψ : ∀ s : D.State, V (T.state (Twins.faceModes s)) ≃ₗ[ZMod 2]
        ({x : ReducedState D p // x.1.state = s} → ZMod 2),
      ∀ (s : D.State) (c : D.Crossing), s c = false → ∀ a
        (y : {y : ReducedState D p // y.1.state = toggle s c}),
        Ψ (toggle s c) (F (T.state (Twins.faceModes s)) (T.state (Twins.faceModes (toggle s c))) a)
            y =
          ∑ x : {x : ReducedState D p // x.1.state = s}, Ψ s a x *
            ((edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c x.1.1 y.1.1 : ℤ) :
              ZMod 2) := by
  obtain ⟨part', h', hn⟩ := h.exists_isNormal_twins T hknobs hknob hloops hJ hdep hc₀
  have hι : ∀ s : D.State, SameCircles s (T.state (Twins.faceModes s)) T.pt := fun s => by
    have e := T.sameCircles_state (Twins.faceModes s)
    rwa [Twins.modeSmoothings_faceModes] at e
  obtain ⟨q, hq⟩ := exists_markedEdge hι p
  have hzero : ∀ (s : D.State) c, s c = false →
      T.state (Twins.faceModes s) (T.knob c 1) = false := fun s c hc => by
    rw [T.state_knob]
    simp [Twins.faceModes, hc]
  obtain ⟨e, he⟩ := exists_stdEquiv hι hzero
    (fun s c hc => (T.toggle_state_faceModes hc).symm) hq
  obtain ⟨ψ, hψ, hnat⟩ :=
    h'.exists_natural hn (hn.isMergeClosed_good h' T hloops hJ hdep) (p := q)
  refine ⟨fun s => ((LinearEquiv.ofBijective _
      (hψ _ (T.state_faceModes_mem_good s))).trans (e s).symm).trans
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Exterior.labelEquiv D p s).symm),
    fun s c hc a y => ?_⟩
  have hstep : toggle (T.state (Twins.faceModes s)) (T.knob c 1) =
      T.state (Twins.faceModes (toggle s c)) := T.toggle_state_faceModes hc
  have hedge : ψ (T.state (Twins.faceModes (toggle s c)))
      (F (T.state (Twins.faceModes s)) (T.state (Twins.faceModes (toggle s c))) a) =
      stdMap q (T.state (Twins.faceModes s)) (T.state (Twins.faceModes (toggle s c)))
        (ψ (T.state (Twins.faceModes s)) a) := by
    have e' := hnat (T.state (Twins.faceModes s)) (T.knob c 1) (T.state_faceModes_mem_good s)
      (by rw [hstep]; exact T.state_faceModes_mem_good _) (hzero s c hc) a
    rw [hstep] at e'
    exact e'
  simp only [LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    LinearEquiv.ofBijective_apply]
  obtain ⟨f, hf⟩ := (e s).surjective (ψ (T.state (Twins.faceModes s)) a)
  rw [hedge, ← hf, he s c hc, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    stdMap_labelEquiv hc (toggle_of_false hc)]

end FloerAnalysis.Rigidity
